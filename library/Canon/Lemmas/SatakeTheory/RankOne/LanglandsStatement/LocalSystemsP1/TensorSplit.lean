import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSelf
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.TensorCones

/-!
# Tensor products of squares of split extensions

Over a field, the tensor product of the square of `T ⊕ N[m]` with the resolution of an algebra `B`
is, up to maps bijective on homology at every level, the square of the split extension of
`H₀(B ⊗ T)` by the extended module.  So a left fibration that is local along all these squares is
local along their tensor products.

## Main results

* `DerivedGeometry.isLocalAlong_tensorConeInclusion_splitSquare`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open DGQuotient SquareZeroIdeals

variable {k : Type u} [Field k] [CharZero k]

/-- **Locality along squares of split extensions passes to their tensor products.** -/
theorem isLocalAlong_tensorConeInclusion_splitSquare
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (T : Type u) [CommRing T] [Algebra k T]
    (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] (m : ℕ) (B : RanContractible.Algebras k)
    (hloc : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ),
      SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) W) :
    SSet.IsLocalAlong (tensorConeInclusion (splitSquareZero k T N m).squareCone B) W := by
  let A₀ := CommAlgCat.of k T
  let S : StrictSemifree k := ⟨(resolvedObj k A₀).1, (resolvedObj k A₀).2⟩
  let e : S.obj.zeroHomology ≃ₐ[k] T :=
    AlgEquiv.ofBijective (resolvedZeroProj A₀) (bijective_resolvedZeroProj A₀)
  let S' : StrictSemifree k := ⟨tensor ((resolutionAlgebras k).obj B) S.obj,
    isSemifree_tensor (isSemifree_semifreeResolution _) S.property⟩
  let g : S ⟶ S' := ObjectProperty.homMk (tensorRight _ S.obj)
  let c : Under S := Under.mk (𝟙 S)
  let c' : Under S := Under.mk g
  let f : c ⟶ c' := Under.homMk g (Category.id_comp g)
  have hg : IsFlatMap f.right.hom :=
    isFlatMap_tensorRight_of_fromGround S.obj (isFlatMap_fromGround_resolution B) S.property
  have hφ : Function.Bijective (underZeroMap e c) :=
    (show Function.Bijective (zeroHomologyMap (𝟙 S.obj)) by
      rw [zeroHomologyMap_id]; exact Function.bijective_id).comp e.symm.bijective
  let φ₀ := underZeroMap e c
  let ψ₀ : N →+ underModule e N c := (ExtendedModule.oneTmul φ₀ N).toAddMonoidHom
  have hψ₀ : ∀ t n, ψ₀ (t • n) = φ₀ t • ψ₀ n := fun t n =>
    (ExtendedModule.oneTmul φ₀ N).map_smulₛₗ t n
  have hψb : Function.Bijective ψ₀ := ExtendedModule.bijective_oneTmul hφ N
  let φi := (AlgEquiv.ofBijective φ₀ hφ).symm.toAlgHom
  let ψi : underModule e N c →+ N := (AddEquiv.ofBijective ψ₀ hψb).symm.toAddMonoidHom
  have hφi : ∀ t, φ₀ (φi t) = t := (AlgEquiv.ofBijective φ₀ hφ).apply_symm_apply
  have hψi' : ∀ n, ψ₀ (ψi n) = n := (AddEquiv.ofBijective ψ₀ hψb).apply_symm_apply
  have hψi : ∀ t n, ψi (t • n) = φi t • ψi n := fun t n => hψb.1 <| by
    rw [hψi', hψ₀, hφi, hψi']
  let α : coneFunctor (splitSquareZero k T N (m : ℤ)).squareCone ⟶ (splitFamily e N m).obj c :=
    splitConeNat φ₀ ψ₀ hψ₀ m
  have hα : ∀ l, IsHomologyBijective (α.app l) := isHomologyBijective_splitConeNat _ _ _ hφ hψb _
  let u₁ : S.obj ⟶ squareZeroShift k T N m :=
    (splitUnit e N m).app c ≫ shiftNat φi ψi hψi m
  have hu₁ : u₁ ≫ α.app WithInitial.star = (splitUnit e N m).app c := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((splitUnit e N m).app c ≫ ·) ?_).trans (Category.comp_id _)
    exact hom_ext_apply fun x => TrivSqZeroExt.ext
      ((fst_extensionMap φ₀ ψ₀ hψ₀ _).trans ((congrArg φ₀ (fst_extensionMap φi ψi hψi x)).trans
        (hφi _)))
      ((snd_extensionMap φ₀ ψ₀ hψ₀ _).trans ((congrArg ψ₀ (snd_extensionMap φi ψi hψi x)).trans
        (hψi' _)))
  have hlev : ∀ l, (u₁ ≫ (coneFunctor (splitSquareZero k T N (m : ℤ)).squareCone).map
      (WithInitial.starInitial.to l)) ≫ α.app l = (levelUnit (splitUnit e N m) l).app c := fun l =>
    (Category.assoc _ _ _).trans ((congrArg (u₁ ≫ ·) (α.naturality _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hu₁)))
  refine isLocalAlong_tensorConeInclusion_of_natTrans hT S.property
    (splitSquareZero k T N (m : ℤ)).squareCone B
    (X := coneFunctor (splitSquareZero k T N (m : ℤ)).squareCone)
    (Y := (splitFamily e N m).obj c') rfl (α ≫ (splitFamily e N m).map f) u₁
    ((splitUnit e N m).app c') ?_ (fun l => ?_) (fun l => splitFamily_connective e N m l c')
    (fun l => ?_) (fun l => ?_) hW
    (hloc c'.right.obj.zeroHomology (underModule e N c') m)
  · exact ((splitUnit e N m).naturality f).trans
      ((congrArg (· ≫ _) hu₁.symm).trans (Category.assoc _ _ _))
  · have h := squareZeroShift_connective k T N (Int.natCast_nonneg m)
    match l with
    | WithInitial.star => exact h
    | WithInitial.of WalkingCospan.left => exact cover_connective _ h
    | WithInitial.of WalkingCospan.right => exact commQuotient_connective _ h
    | WithInitial.of WalkingCospan.one => exact commQuotient_connective _ (cover_connective _ h)
  · let i := (RingEquiv.ofBijective _
      (bijective_homologyZeroMap_of_isHomologyBijective (hα l))).toCommRingCatIso
    refine (isPushout_splitUnit e N m l f).of_iso (Iso.refl _) i.symm (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · refine (Iso.comp_inv_eq (α := i)).2 ?_
      refine ((congrArg zeroRingMap (hlev l)).symm.trans (zeroRingMap_comp _ _)).trans ?_
      exact congrArg (· ≫ _) (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (Category.comp_id _).trans ?_
      refine (Iso.eq_inv_comp (α := i)).2 ?_
      exact (zeroRingMap_comp _ _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (isFlatMap_of_isHomologyBijective (hα l)).comp (isFlatMap_splitFamily e N m l f hg)

end SatakeTheory.RankOne.DerivedGeometry

end
