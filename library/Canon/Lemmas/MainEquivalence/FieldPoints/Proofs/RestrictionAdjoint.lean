import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.Generation
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictedHeart

/-!
# Restriction of scalars of dg modules

Extension of scalars along a map of semifree dg algebras has a right adjoint, and the algebra
generates its derived category.

## Main results

* `SatakeTheory.MainEquivalence.isLeftAdjoint_extendScalars`
* `SatakeTheory.MainEquivalence.prop_of_freeModule`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat Pretriangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Restriction of scalars.** -/
theorem isLeftAdjoint_extendScalars (f : R.1 ⟶ S.1) : (extendScalars f).IsLeftAdjoint := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hx (v : (DGAlgebra k) _⦋0⦌) : IsStronglyInitial (Spec.dgIdentityPoint v) :=
    isStronglyInitial_dgPoint_of_point (isEquivalence_toAnimated k) _
      (have := animatedAlgebras.quasicategory k
       HomInitial.isStronglyInitial_identity _)
  have hy : (dgPoints.algebra _).app _ (Spec.dgIdentityPoint (algebraVertex R)) =
    algebraVertex R := rfl
  have hv : (dgPoints.algebra _).app _ (Spec.dgIdentityPoint (algebraVertex S)) =
    algebraVertex S := rfl
  obtain ⟨σ, η, hη⟩ := exists_specMap_edge hy f
  have hv' : (dgPoints.algebra _).app _ ((dgPointsMap σ).app _
    (Spec.dgIdentityPoint (algebraVertex S))) = algebraVertex S := rfl
  let E := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_moduleCategory R)
    (pointValue hy)
  let V := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_moduleCategory S)
    (pointValue hv)
  have : E.IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_pointValue hq.1 hy (hx _))
  have : V.IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_pointValue hq.1 hv (hx _))
  obtain ⟨_, _, -, -, -, ⟨⟨D, ⟨adj⟩⟩, -⟩⟩ :=
    exists_pushforward_of_isStronglyInitial σ (hx (algebraVertex S)) (hx (algebraVertex R))
  let adj' : StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (underlyingPullback σ) ⊣ StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      D.hom := adj.homotopyCategoryAdjunction
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_moduleCategory S) (areNaturallyEquivalent_pointValue f hy hv' η hη)
  rw [← underlyingPullback_comp_pointValue σ hv rfl hv',
    StableHomotopy.map_comp (hD := isStableCategory_qcoh _),
    StableHomotopy.map_comp (hD := isStableCategory_moduleCategory R)] at j
  exact ((E.asEquivalence.symm.toAdjunction.comp
    (adj'.comp V.asEquivalence.toAdjunction)).ofNatIsoLeft
      (Functor.isoWhiskerLeft _ j ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight E.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)).isLeftAdjoint

/-- **The algebra generates** its derived category. -/
theorem prop_of_freeModule
    (Q : ObjectProperty (StableHomotopy (isStableCategory_moduleCategory R))) [Q.IsLocalizing.{u}]
    (h : Q (freeModule R)) (X : StableHomotopy (isStableCategory_moduleCategory R)) : Q X := by
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
      (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p)
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
  have (n : ℤ) (Y : StableHomotopy (isStableCategory_moduleCategory R)) :
      Small.{u} ((freeModule R)⟦n⟧ ⟶ Y) := by
    obtain ⟨i⟩ := nonempty_shift_freeModule_iso R n
    have hi : Function.Injective fun f : (freeModule R)⟦n⟧ ⟶ Y => i.inv ≫ f :=
      fun f g => (Iso.cancel_iso_inv_left i f g).1
    obtain ⟨M, rfl⟩ := exists_hoObj_eq Y
    exact small_of_injective ((hoUnitHomologyEquiv (R := R) n M).injective.comp hi)
  have hc (n : ℤ) : Triangulated.CompactThick.factorsFiniteSums.{u}
      (StableHomotopy (isStableCategory_moduleCategory R)) ((freeModule R)⟦n⟧) := by
    obtain ⟨i⟩ := nonempty_shift_freeModule_iso R n
    exact (Triangulated.CompactThick.factorsFiniteSums.{u} _).prop_of_iso i.symm
      (factorsFiniteSums_shift_unit R n)
  exact Triangulated.CompactLocalizing.prop_of_compact_generators_of_small Q
    (fun _ : PUnit.{u + 1} => freeModule R)
    (fun _ n => Triangulated.CompactLocalizing.finitelySupported_of_factorsFiniteSums (hc n))
    (fun _ => h) (fun X hX => isZero_of_forall_hom_eq_zero (hX PUnit.unit)) X

end SatakeTheory.MainEquivalence
