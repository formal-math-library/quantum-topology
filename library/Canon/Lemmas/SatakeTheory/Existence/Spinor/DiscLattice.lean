import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscResidue

/-!
# The functions on a disc in those on the punctured disc

The functions on the punctured disc of one point are those on the disc up to powers of a coordinate,
and split into functions on the disc and principal parts.

## Main results

* `SatakeTheory.DiscExpansion.exists_eq_baseHom_add`
* `SatakeTheory.DiscExpansion.exists_eq_pow_mul`
* `SatakeTheory.DiscExpansion.exists_retraction`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSpectral PowerSeries LaurentSeries
open LanglandsTheory.PointsDescend (toPunctureAll)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.DiscExpansion

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X} (E : DiscExpansion D)
  {T : (functionsFunctor.obj D : Type u)} (hT : E.series T = PowerSeries.X)
include hT

/-- A function on the disc is its value at the point up to a multiple of the coordinate. -/
theorem exists_eq_baseHom_add (x : (functionsFunctor.obj D : Type u)) :
    ∃ r y, x = D.baseHom r + T * y := by
  refine ⟨constantCoeff (E.series x), E.series.symm (.mk fun n => coeff (n + 1) (E.series x)),
    E.series.injective ?_⟩
  rw [map_add E.series, map_mul E.series, E.series_baseHom, hT, AlgEquiv.apply_symm_apply, add_comm]
  exact eq_X_mul_shift_add_const _

/-- The coordinate is invertible off the point. -/
theorem exists_inverse : ∃ w : (functionsFunctor.obj (punctureAll D) : Type u),
    w * (functionsFunctor.map (toPunctureAll D)).hom T = 1 := by
  refine ⟨E.laurent.symm (HahnSeries.single (-1) 1), E.laurent.injective ?_⟩
  rw [map_mul E.laurent, E.laurent_map, AlgEquiv.apply_symm_apply, hT, map_one E.laurent]
  change _ * HahnSeries.ofPowerSeries ℤ _ PowerSeries.X = 1
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
  rfl

/-- A function on the punctured disc is one on the disc up to a power of the coordinate. -/
theorem exists_eq_pow_mul {w : (functionsFunctor.obj (punctureAll D) : Type u)}
    (hw : w * (functionsFunctor.map (toPunctureAll D)).hom T = 1)
    (z : (functionsFunctor.obj (punctureAll D) : Type u)) :
    ∃ (m : ℕ) (a : (functionsFunctor.obj D : Type u)),
      z = w ^ m * (functionsFunctor.map (toPunctureAll D)).hom a := by
  obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers
    (PowerSeries.X : (D.algebra : Type u)⟦X⟧)) (E.laurent z)
  refine ⟨m, E.series.symm p, ?_⟩
  have h : z * (functionsFunctor.map (toPunctureAll D)).hom T ^ m =
      (functionsFunctor.map (toPunctureAll D)).hom (E.series.symm p) := E.laurent.injective <| by
    rw [map_mul E.laurent, map_pow E.laurent, E.laurent_map, E.laurent_map, hT,
      AlgEquiv.apply_symm_apply, ← map_pow]
    exact hp
  rw [← h, mul_left_comm, ← mul_pow, hw, one_pow, mul_one]

omit hT in
include E in
/-- The functions on the disc have a complement in those on the punctured disc. -/
theorem exists_retraction :
    letI := (DiscSections.baseAlgebra (punctureAll D)).toModule
    ∃ ρ : (functionsFunctor.obj (punctureAll D) : Type u) →ₗ[D.algebra]
      (functionsFunctor.obj D : Type u),
        ∀ a, ρ ((functionsFunctor.map (toPunctureAll D)).hom a) = a := by
  let := (DiscSections.baseAlgebra (punctureAll D)).toModule
  let p (z : (functionsFunctor.obj (punctureAll D) : Type u)) : (D.algebra : Type u)⟦X⟧ :=
    .mk fun n => (E.laurent z).coeff n
  refine ⟨{ toFun z := E.series.symm (p z)
            map_add' z z' := ?_
            map_smul' c z := E.series.injective ?_ }, fun a => E.series.symm_apply_eq.2 ?_⟩
  · rw [← map_add]
    refine congrArg E.series.symm (PowerSeries.ext fun n => ?_)
    simp only [p, map_add, coeff_mk, HahnSeries.coeff_add]
  · rw [RingHom.id_apply, E.series_smul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    refine PowerSeries.ext fun n => ?_
    have h : E.laurent (c • z) = c • E.laurent z := by
      rw [← HahnSeries.C_mul_eq_smul]
      exact (map_mul E.laurent _ _).trans (congrArg (· * E.laurent z) (E.laurent_baseHom c))
    simp only [p, h, map_smul, coeff_mk, HahnSeries.coeff_smul]
  · refine PowerSeries.ext fun n => ?_
    simp only [p, coeff_mk, E.laurent_map]
    exact LaurentSeries.coeff_coe_powerSeries _ n

end SatakeTheory.DiscExpansion
