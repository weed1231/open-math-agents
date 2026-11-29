import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Kummer carries for the central binomial coefficient (`R1.H2.R1.H2.R2.H2.R1.H3.R3`)

The step asks that a fixed fraction of the modular survivors `m` have, for `n ∈ {m, m + 9}` and every
prime `p > 17` with `p ^ 3 ≤ 2 n`, `v_p(n (n - 1) ⋯ (n - 8)) ≤ v_p(C(2n, n))`.

`H1` is the Kummer lower bound: the number of base-`p` carry positions `r ∈ [1, 2 m]` of `m + m`
(positions with `p ^ r ≤ 2 (m % p ^ r)`) is at most `v_p(C(2m, m))` (Kummer's theorem gives
equality).

`H2` is the step with `v_p(C(2n, n))` replaced by that number of carry positions.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R3



/-- Kummer: the carry positions of `m + m` in base `p` are counted by `v_p(C(2m, m))`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤
      m.centralBinom.factorization p

/-- The step with the central-binomial valuation replaced by the count of carry positions. -/
def H2 : Prop :=
  by
    classical
    exact ∃ D L : ℕ, ∀ N ≥ L,
      let S := (Finset.range N).filter (fun m => 9 ≤ m ∧ ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
            p ∣ n.descFactorial 9 → p^2 ≤ 2*(n % p^2))
      S.card ≤ D * (S.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → p^3 ≤ 2*n →
            (n.descFactorial 9).factorization p ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3 := by
  classical
  intro h1 h2
  obtain ⟨D, L, h⟩ := h2
  refine ⟨D, L, fun N hN => ?_⟩
  have hb := h N hN
  dsimp only at hb ⊢
  refine hb.trans (Nat.mul_le_mul_left D (Finset.card_le_card ?_))
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, fun n hn p hp h17 h3 => (hm.2 n hn p hp h17 h3).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R3
