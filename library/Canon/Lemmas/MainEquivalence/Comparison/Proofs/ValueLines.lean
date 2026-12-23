import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ComponentValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointSheafMaps

/-!
# Values at local systems form a line

Let the left adjoint of a Langlands functor be fully faithful.  Then the values at the sheaf of a
point of the stack of local systems are the maps from the structure sheaf to its shifts.  They form
a line in degree zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_ofSection_ne_zero`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet DerivedGeometry ClassicalLanglands
  LanglandsStatement DerivedGeometry.Prestack HopfAlgebra SatakeTheory.CoarseFunctor
open InfinityCat (IsStronglyInitial)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Λ Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- **The values at a point** form a line in degree zero, if the left adjoint is fully faithful. -/
theorem exists_ofSection_ne_zero (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (D : LanglandsDatum X P Pd) [IsIso D.adj.unit] {y : D.LS.points _⦋0⦌}
    (hy : IsStronglyInitial (D.LS.proj.app _ y)) {N : D.Sheaves} (hN : IsPointSheaf D.LS y N) :
    ∃ v : D.unit ⟶ N, LanglandsDatum.ofSection v ≠ 0 ∧
      (∀ b : D.Value N 0, ∃ r : k, b = r • LanglandsDatum.ofSection v) ∧
        ∀ j : ℤ, j ≠ 0 → ∀ b : D.Value N j, b = 0 := by
  obtain ⟨p, z, hz, rfl⟩ := exists_point_hom hy
  obtain ⟨a, ha⟩ := hN.exists_forall_bijective hz
  have := quasicategory_dgAlgebra k
  obtain ⟨O, rfl, -, ⟨ρ, hρ⟩, -, -, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field p)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  have := D.additive
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd D.isClassifyingStack D.isDetLine
    D.isSatakeMap D.hasLanglandsLaws D.adj
  have := D.adj.fullyFaithfulLOfIsIsoUnit.full
  have := D.adj.fullyFaithfulLOfIsIsoUnit.faithful
  have e (n : ℤ) : Nonempty (D.Value N n ≃ₗ[k]
      ((unitObject (point k)) ⟶ (unitObject (point k))⟦n⟧)) := by
    obtain ⟨e⟩ := (hoPull p).nonempty_shift_equiv (k := k) ha D.unit n
    let e' : (D.unit ⟶ N⟦n⟧) ≃ₗ[k] (D.vacuum ⟶ D.e.obj (N⟦n⟧)) :=
      .ofBijective (D.e.mapLinearMap k) ⟨D.e.map_injective, D.e.map_surjective⟩
    exact ⟨(Linear.homCongr k (Iso.refl _) ((D.e.commShiftIso n).symm.app N)).trans (e'.symm.trans
      (e.trans (Linear.homCongr k (eqToIso (hoPull_obj_unitObject p)) (Iso.refl _))))⟩
  obtain ⟨e₀⟩ := e 0
  let i : unitObject (point k) ≅ (unitObject (point k))⟦(0 : ℤ)⟧ :=
    (shiftFunctorZero _ ℤ).symm.app _
  obtain ⟨v, hv⟩ : ∃ v : D.unit ⟶ N, LanglandsDatum.ofSection v = e₀.symm i.hom :=
    ⟨D.e.preimage (e₀.symm i.hom ≫ (shiftFunctorZero D.Crystals ℤ).hom.app _), by
      simp [LanglandsDatum.ofSection]⟩
  refine ⟨v, ?_, fun b => ?_, fun j hj b => ?_⟩
  · rw [hv, ne_eq, LinearEquiv.map_eq_zero_iff]
    intro h
    have h₀ : Subsingleton (unitObject (point k) ⟶ unitObject (point k)) :=
      subsingleton_of_forall_eq 0 fun f => by
        rw [← Category.comp_id f, ← i.hom_inv_id, h, Limits.zero_comp, Limits.comp_zero]
    exact one_ne_zero (hρ.1 (h₀.elim (ρ 1) (ρ 0)))
  · obtain ⟨r, hr⟩ := exists_eq_smul_unitObject (e₀ b ≫ i.inv)
    refine ⟨r, e₀.injective ?_⟩
    rw [hv, map_smul, LinearEquiv.apply_symm_apply, ← Category.id_comp i.hom, ← Linear.smul_comp]
    exact (Iso.comp_inv_eq _).1 hr
  · obtain ⟨e⟩ := e j
    have : Subsingleton ((unitObject (point k))⟦(0 : ℤ)⟧ ⟶ (unitObject (point k))⟦j⟧) :=
      subsingleton_of_forall_eq 0 (hsh 0 j hj.symm)
    exact e.map_eq_zero_iff.1 ((cancel_epi i.inv).1 (Subsingleton.elim _ _))

end SatakeTheory.MainEquivalence

end
