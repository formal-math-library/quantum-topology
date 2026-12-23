import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalLattice
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TwistedPetals

/-!
# The comb is a row behind the idempotent of the handle

The comb at a point well inside the colours leads from no strand to the handle and the bundles
of its petals, and the idempotent of the handle fixes it.

## Main results

* `Canon.StrandShift.projection_mul_comb`, `Canon.StrandShift.isHom_comb`
-/

noncomputable section

namespace Canon.StrandShift

open StrandPoint ForkLabel AffineForm

section

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  {g j : ℕ}

/-- The idempotent of the handle fixes the comb. -/
theorem projection_mul_comb {q : Kˣ} (hδ : δ = -qInt q 2) {r : ℕ}
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) (hj : j < r)
    (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1)) :
    ∀ t, S.projection q j * S.comb q j σ l t = S.comb q j σ l t
  | 0 => S.projection_mul_self hδ hq hj
  | t + 1 => by rw [comb, ← mul_assoc, projection_mul_comb hδ hq hj σ l t]

end

/-- The bundles of a row of petals have in all as many legs as the row. -/
theorem sum_bundles {g : ℕ} (a : Fin g → ℕ) :
    ∀ n ≤ g, ∑ t ∈ Finset.range (2 * n), (if h : t / 2 < g then a ⟨t / 2, h⟩ else 0) =
      rowOffset a n
  | 0, _ => by simp
  | n + 1, hn => by
    rw [rowOffset_succ a (show n < g by omega), show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, sum_bundles a n (by omega)]
    simp only [show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega, dif_pos,
      show n < g by omega]
    omega

/-- The comb leads from no strand to the handle and the bundles of its petals. -/
theorem isHom_comb {K : Type} [Field K] {δ : K} {R : Type} [Ring R] [Algebra K R]
    (S : StrandShift δ R) {g j r : ℕ} (hj : Even j) (hg : 2 ≤ g) {A : Kˣ}
    (hδ : δ = -qInt (A ^ 2) 2) (hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0)
    {σ : Fin g ⊕ Fin (2 * g - 3) → ℤ} (hσ : IsInterior j r 0 σ) (l : Fin (j + 1)) :
    S.IsHom 0 (j + rowOffset (petalColours σ) g) (S.comb (A ^ 2) j σ l (2 * g)) := by
  let P : StrandPoint (Fin g ⊕ Fin (2 * g - 3)) :=
    { K := K, A := A, δ := δ, R := R, S := S, r := r, hδ := hδ, hq := hq, σ := σ }
  have hpath := isPath_bundlePath (g := g) hj l (2 * g)
  have hin := isInside_bundlePath hj hg P l (w := 0) hσ
  have h := P.isHom_pathElement hpath.1 hin
  have h0 : P.natValue (pathEnd (ofInt (j : ℤ)) (bundlePath j l (2 * g))) = 0 := by
    rw [natValue, hpath.2, eval_pathForm hj hg P.σ l le_rfl, pathColour, dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    rfl
  have h1 : P.slotWidth ((bundlePath j l (2 * g)).map slot) = rowOffset (petalColours σ) g := by
    rw [← sum_bundles _ g le_rfl, slotWidth, bundlePath, List.map_map, List.map_map,
      Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
      Multiset.sum_coe]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have htg : t / 2 < g := by rw [List.mem_range] at ht; omega
    simp only [Function.comp_apply, slot_bundleLabel, bundleSlot, natValue, dif_pos htg,
      eval_bundleColour P.σ htg, petalColours]
    rfl
  rw [h0, h1, show P.natValue (ofInt (j : ℤ)) = j by simp [natValue]] at h
  have e := pathElement_bundlePath hj hg P l (w := 0) hσ
  show P.S.IsHom 0 _ (P.S.comb (P.A ^ 2) j P.σ l (2 * g))
  rw [← e]
  exact ((StrandShift.isHom_projection (P.A ^ 2) P.S j).stable _).mul h

end Canon.StrandShift

end
