import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointClasses
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointUnit
import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.Proofs.PointSplitting

/-!
# Maps to shifts of the unit of the point

Over a field of characteristic zero every non-zero map from a sheaf on the point to a shift of the
unit is a split epimorphism, and non-zero natural numbers are invertible on the unit.

## Main results

* `SatakeTheory.Tori.isSplitEpi_shift_point`: the splitting;
* `SatakeTheory.Tori.isIso_nsmul_id_point`: natural numbers.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RK1

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- Sheaves on the point are sheaves on its de Rham prestack. -/
theorem isEquivalence_hoPullback_toPoint_deRham :
    (hoPullback (toPoint (deRham (point k)))).IsEquivalence := by
  have := isIso_proj_deRham_point k
  exact isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_of_isIso k _)

/-- **A non-zero map to a shift of the unit of the point splits.** -/
theorem isSplitEpi_shift_point {n : ℤ} {v : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    {y : v ⟶ (unitSheaf (point k))⟦n⟧} (hy : y ≠ 0) : IsSplitEpi y := by
  let T := hoPullback (toPoint (deRham (point k)))
  have : T.IsEquivalence := isEquivalence_hoPullback_toPoint_deRham k
  have := additive_hoPullback (toPoint (deRham (point k)))
  obtain ⟨i⟩ := nonempty_iso_hoPullback_shift (toPoint (deRham (point k))) n
  have : IsSplitEpi (T.map y ≫ i.hom) :=
    isSplitEpi_shiftedField (isShiftedField_shift isShiftedField_structureSheaf n) _ fun h =>
      hy (T.map_injective ((cancel_mono i.hom).1 (h.trans (by rw [T.map_zero, zero_comp]))))
  have : IsSplitEpi (T.map y) := by
    have h : T.map y = (T.map y ≫ i.hom) ≫ i.inv := by simp
    rw [h]
    infer_instance
  exact (T.isSplitEpi_iff y).1 this

/-- **Natural numbers are invertible on the unit of the point.** -/
theorem isIso_nsmul_id_point {N : ℕ} (hN : N ≠ 0) : IsIso (N • 𝟙 (unitSheaf (point k))) := by
  let T := hoPullback (toPoint (deRham (point k)))
  have : T.IsEquivalence := isEquivalence_hoPullback_toPoint_deRham k
  have := additive_hoPullback (toPoint (deRham (point k)))
  have e : T.obj (unitSheaf (point k)) = unitSheaf (deRham (point k)) := hoPullback_obj_unitSheaf _
  obtain ⟨σ, -⟩ := exists_ringEquiv_end (k := k) isShiftedField_structureSheaf
  have h := (IsUnit.mk0 (N : k) (by exact_mod_cast hN)).map σ
  rw [map_natCast] at h
  have h' := (isUnit_iff_isIso _).1 h
  rw [← nsmul_one] at h'
  have : IsIso (T.map (N • 𝟙 (unitSheaf (point k)))) := by
    rw [T.map_nsmul, T.map_id, e]
    exact h'
  exact isIso_of_fully_faithful T _

end SatakeTheory.Tori
