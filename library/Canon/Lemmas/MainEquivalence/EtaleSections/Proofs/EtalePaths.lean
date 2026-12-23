import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Proofs.ClassifyingInjective
import Canon.Lemmas.MainEquivalence.AffineMaps.PathEnds
import Canon.Lemmas.MainEquivalence.AffineMaps.Proofs.Coverings

/-!
# Paths of the classifying stack of an étale group

The isomorphisms between two torsors of an étale group are étale and affine over the base: locally
both torsors are trivial, and the isomorphisms are the group.

## Main results

* `MainEquivalence.trivialFibrations_torsorSlice`: the affine of the trivial torsor.
* `MainEquivalence.isAffineMorphismWith_isEtale_ends`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

omit [CharZero k] in
/-- The arrows out of the trivial torsor are the affine of the ground ring. -/
theorem trivialFibrations_torsorSlice (hZ : leftFibrations Z.obj.hom) :
    trivialFibrations (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hZ
  let b := torsorVertex H η
  have := isIso_altSliceOfSlice b
  have hb : SSet.const b ≫ Z.obj.hom =
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) : Δ[0] ⟶ animatedAlgebras k) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl))))
  have h : sliceEnd b ≫ Z.obj.hom = altSliceOfSlice b ≫ altSlice.postcomp Z.obj.hom hb ≫
      altSlice.forget _ := by
    rw [altSlice.postcomp_forget, ← Category.assoc, altSliceOfSlice, altSlice.lift_forget']
  rw [h]
  exact trivialFibrations_comp (trivialFibrations_of_isIso _)
    (trivialFibrations_comp (altSlice.trivialFibrations_postcomp_vertex Z.property b hb)
      (HomInitial.trivialFibrations_forget
        (isStronglyInitial_ofAlgebraFunctor_ground k).isHomInitial))

/-- **The classifying stack of an étale group has étale paths.** -/
theorem isAffineMorphismWith_isEtale_ends [Algebra.Etale k H] (hη : IsClassifyingStack k H η) :
    IsAffineMorphismWith (pullback.fst Z.obj.hom Z.obj.hom ≫ Z.obj.hom)
      {e | animatedAlgebras.IsEtale e} (VerticalPath.ends Z.obj.hom) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations Z.obj.hom := Z.property
  have := quasicategory_of_leftFibrations hW
  have hqq := leftFibrations_diagonalObj hW
  have := quasicategory_of_leftFibrations hqq
  have := quasicategory_of_leftFibrations hW.leftFibrations_ends
  refine isAffineMorphismWith_isEtale hqq
    (LanglandsSpectral.isAffineMorphismWith_ends_classifyingStack hη) ?_
  let v := torsorVertex H η
  let r := sliceEnd v ≫ Z.obj.hom
  have hσ : leftFibrations (sliceEnd v) := leftFibrations_sliceEnd v
  obtain ⟨w, hw, hwH⟩ := exists_isStronglyInitial_torsorIntersection η hW
    (isInitialOver_torsorArrows_of_finiteType hη _)
  have hid := isStronglyInitial_identityArrow v
  obtain ⟨α⟩ := hid.nonempty_edge ((pullback.fst (sliceEnd v) (sliceEnd v)).app _ w)
  refine isAffineMorphismWith_piZeroMap_ends (P := fun f => f.Etale) RingHom.Etale.respectsIso
    RingHom.Etale.stableUnderComposition RingHom.Etale.containsIdentities
    RingHom.Etale.isStableUnderBaseChange RingHom.Etale.codescendsAlong_faithfullyFlat hW hσ
    (trivialFibrations_torsorSlice hW) (fun y => ?_)
    ((hasAffineDiagonal_of_isClassifyingStack hη).isAffineMorphism_ends hW) hid hw α ?_
  · obtain ⟨y', e, he, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor hT hη y
    obtain ⟨p, _, hp, -⟩ := SSet.leftFibrations.exists_edge_lift (q := sliceEnd v) hσ
      (identityArrow v) (d.ofEq (sliceEnd_identityArrow v).symm rfl)
    exact ⟨p, e.ofEq rfl hp.symm, he.2.2⟩
  -- the map of the universal pair is that of `k → k ⊗ H`
  have h₀ : r.app _ (identityArrow v) = discreteVertex (CommAlgCat.of k k) := by
    refine (congrArg (Z.obj.hom.app _) (sliceEnd_identityArrow v)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have h₁ : r.app _ ((pullback.fst (sliceEnd v) (sliceEnd v)).app _ w) =
      discreteVertex (CommAlgCat.of k (k ⊗[k] H)) := by
    refine Eq.trans ?_ hwH
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition_assoc (f := sliceEnd v) (g := sliceEnd v) Z.obj.hom) (op ⦋0⦌)) w
  let φ : CommAlgCat.of k k ⟶ CommAlgCat.of k (k ⊗[k] H) :=
    CommAlgCat.ofHom (Algebra.ofId k (k ⊗[k] H))
  have hφ : φ.hom.toRingHom.Etale :=
    RingHom.etale_algebraMap.2 (inferInstanceAs (Algebra.Etale k (k ⊗[k] H)))
  have hk : IsStronglyInitial (discreteVertex (CommAlgCat.of k k)) :=
    Eq.mpr (congrArg IsStronglyInitial (congrArg
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
      (isStronglyInitial_ofAlgebraFunctor_ground k)
  exact piZeroMap_edge_of_isStronglyInitial (P := fun f => f.Etale) RingHom.Etale.respectsIso
    RingHom.Etale.stableUnderComposition RingHom.Etale.containsIdentities (𝟙 _) hk
    (α := discreteEdge φ) ((DiscreteValues.ringHom_discreteEdge_iff φ
      RingHom.Etale.respectsIso).2 hφ) ((α.map r).ofEq h₀ h₁)

end MainEquivalence
