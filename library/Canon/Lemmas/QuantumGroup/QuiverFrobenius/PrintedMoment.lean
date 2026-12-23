/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Contraction

/-!
# The quantum moment map with the letters in the printed order

Definition 5.15 of Ganev, Jordan and Safronov gives the quantum moment map of an arrow as
`(1 + (q - q⁻¹) ∂ x)⁻¹` at its start and `1 + (q - q⁻¹) x ∂` at its end.  In `momentMap` the two
letters have the other order.  The two formulas agree up to a power of `q` at every vertex, for
every finite quiver.

## Main results

* `QuantumGroup.DetLocalizedQuantumQuiverAlgebra.momentMap_eq_smul_printed`: the moment map at the
  vertex `v` is `q ^ (2 n_v)` times the printed one, where `n_v` is the sum of the dimensions at the
  other ends of the arrows at `v` that are not loops.
* `QuantumGroup.DetLocalizedQuantumQuiverAlgebra.momentIdeal_eq_span_printed`: the moment ideal of
  the scalars `ξ_v` is that of the printed map for the scalars `q ^ (-2 n_v) ξ_v`.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.DetLocalizedQuantumQuiverAlgebra

open QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ)
  [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]

/-- The matrix printed for the arrow `e` at the vertex `v`: `(1 + (q - q⁻¹) ∂ x)⁻¹` at the start of
`e` and `1 + (q - q⁻¹) x ∂` at its end.  No formula is printed for a loop: there it is the factor of
`momentMap`. -/
def printedMoment (v : Q.I₀) (e : Q.I₁) :
    Matrix (Fin (d v)) (Fin (d v)) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    gen q Q d (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    gen q Q d (.inr e)
  if hs : Q.s e = v then
    if Q.t e = v then
      arrowMoment ((q : k) - ↑q⁻¹) (gen q Q d)
        (fun e => Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e))
        (fun e => Ring.inverse (targetFactor ((q : k) - ↑q⁻¹) (gen q Q d) e)) v e
    else atVertexMatrix hs (Ring.inverse (1 + ((q : k) - ↑q⁻¹) • sourceProduct q X D))
  else if ht : Q.t e = v then atVertexMatrix ht (1 + ((q : k) - ↑q⁻¹) • targetProduct q X D)
  else 1

/-- The dimension at the other end of the arrow `e` at the vertex `v`, if `e` is not a loop. -/
def otherDimension (v : Q.I₀) (e : Q.I₁) : ℕ :=
  if Q.s e = v then if Q.t e = v then 0 else d (Q.t e) else if Q.t e = v then d (Q.s e) else 0

variable {q Q d}

omit [Fintype Q.I₁] in
theorem arrowMoment_eq_smul_printedMoment (v : Q.I₀) (e : Q.I₁) :
    arrowMoment ((q : k) - ↑q⁻¹) (gen q Q d)
        (fun e => Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e))
        (fun e => Ring.inverse (targetFactor ((q : k) - ↑q⁻¹) (gen q Q d) e)) v e =
      (q : k) ^ (2 * otherDimension Q d v e) • printedMoment q Q d v e := by
  have hL := isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    gen q Q d (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    gen q Q d (.inr e)
  by_cases hs : Q.s e = v
  · by_cases ht : Q.t e = v
    · simp [printedMoment, otherDimension, hs, ht]
    have hst : Q.s e ≠ Q.t e := fun h => ht (h ▸ hs)
    have h : 1 + ((q : k) - ↑q⁻¹) • sourceProduct q X D =
      ((q ^ (2 * d (Q.t e) : ℤ) : kˣ) : k) • (1 + ((q : k) - ↑q⁻¹) • (X * D)) :=
      one_add_smul_sourceProduct (hL.edge e hst)
    have hf : sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e = 1 + ((q : k) - ↑q⁻¹) • (X * D) := by
      simp [sourceFactor, hst, X, D]
    have hi : Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e) =
        (q : k) ^ (2 * d (Q.t e)) •
          Ring.inverse (1 + ((q : k) - ↑q⁻¹) • sourceProduct q X D) := by
      have hu : IsUnit (1 + ((q : k) - ↑q⁻¹) • sourceProduct q X D) := by
        rw [h, ← hf, ← Units.smul_def, isUnit_smul_iff]
        exact ⟨⟨_, _, hL.source_mul e, hL.mul_source e⟩, rfl⟩
      have hm := congrArg (Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e) * ·)
        (Ring.mul_inverse_cancel _ hu)
      rw [mul_one, ← mul_assoc] at hm
      rw [← hm, congrArg (_ * ·) h, ← hf, mul_smul_comm, hL.mul_source e, smul_one_mul]
      norm_cast
    subst hs
    simp only [arrowMoment, printedMoment, otherDimension, ht, ↓reduceDIte, ↓reduceIte, hi,
      ← Units.val_pow_eq_pow_val]
    rfl
  · by_cases ht : Q.t e = v
    · have hst : Q.s e ≠ Q.t e := fun h => hs (h.trans ht)
      have h : 1 + ((q : k) - ↑q⁻¹) • targetProduct q X D =
        ((q ^ (-(2 * d (Q.s e)) : ℤ) : kˣ) : k) • (1 + ((q : k) - ↑q⁻¹) • (D * X)) :=
        one_add_smul_targetProduct (hL.edge e hst)
      have hf : targetFactor ((q : k) - ↑q⁻¹) (gen q Q d) e = 1 + ((q : k) - ↑q⁻¹) • (D * X) := by
        simp [targetFactor, hst, X, D]
      subst ht
      simp only [arrowMoment, printedMoment, otherDimension, hs, ↓reduceDIte, ↓reduceIte, hf]
      change 1 + ((q : k) - ↑q⁻¹) • (D * X) = _ • (1 + ((q : k) - ↑q⁻¹) • targetProduct q X D)
      rw [h, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
        ← _root_.zpow_add]
      simp
    · simp [printedMoment, otherDimension, hs, ht, arrowMoment]

variable (q Q d)

/-- The product of the printed matrices of all arrows at the vertex `v`, the largest arrow first. -/
def printedMomentMap (v : Q.I₀) :
    Matrix (Fin (d v)) (Fin (d v)) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  ((Finset.univ : Finset Q.I₁).sort.reverse.map (printedMoment q Q d v)).prod

/-- **The printed formula for every quiver**: the moment map at the vertex `v` is `q ^ (2 n_v)`
times the printed one, where `n_v` is the sum of the dimensions at the other ends of the arrows at
`v` that are not loops. -/
theorem momentMap_eq_smul_printed (v : Q.I₀) : momentMap q Q d v =
    (q : k) ^ (2 * ∑ e, otherDimension Q d v e) • printedMomentMap q Q d v := by
  have h (l : List Q.I₁) : (l.map fun e => (q : k) ^ (2 * otherDimension Q d v e) •
      printedMoment q Q d v e).prod = (q : k) ^ (2 * (l.map (otherDimension Q d v)).sum) •
        (l.map (printedMoment q Q d v)).prod := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, smul_mul_smul_comm, mul_add,
        pow_add]
  have hn : ((Finset.univ : Finset Q.I₁).sort.reverse.map (otherDimension Q d v)).sum =
      ∑ e, otherDimension Q d v e := by
    rw [List.map_reverse, List.sum_reverse, ← Multiset.sum_coe, ← Multiset.map_coe,
      Finset.sort_eq, Finset.sum]
  rw [momentMap_eq, momentProduct, funext (arrowMoment_eq_smul_printedMoment v), h, hn]
  rfl

/-- The moment ideal of the scalars `ξ_v` is that of the printed map for the scalars
`q ^ (-2 n_v) ξ_v`. -/
theorem momentIdeal_eq_span_printed (ξ : Q.I₀ → k) : momentIdeal q Q d ξ =
    Submodule.span (DetLocalizedQuantumQuiverAlgebra q Q d) {z | ∃ v i j, z =
      (printedMomentMap q Q d v - ((↑q⁻¹ : k) ^ (2 * ∑ e, otherDimension Q d v e) * ξ v) •
        (1 : Matrix (Fin (d v)) (Fin (d v)) (DetLocalizedQuantumQuiverAlgebra q Q d))) i j} := by
  have h (v) : momentMap q Q d v - ξ v • 1 = (q : k) ^ (2 * ∑ e, otherDimension Q d v e) •
      (printedMomentMap q Q d v - ((↑q⁻¹ : k) ^ (2 * ∑ e, otherDimension Q d v e) * ξ v) • 1) := by
    rw [momentMap_eq_smul_printed, smul_sub, smul_smul, ← mul_assoc, ← mul_pow, Units.mul_inv,
      one_pow, one_mul]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨v, i, j, rfl⟩
  · rw [h, Matrix.smul_apply]
    refine Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ?_)
    exact ⟨v, i, j, rfl⟩
  · have e := congrArg ((↑q⁻¹ : k) ^ (2 * ∑ e, otherDimension Q d v e) • ·) (h v)
    simp only [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul] at e
    rw [← e, Matrix.smul_apply]
    refine Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ?_)
    exact ⟨v, i, j, rfl⟩

end QuantumGroup.DetLocalizedQuantumQuiverAlgebra

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
