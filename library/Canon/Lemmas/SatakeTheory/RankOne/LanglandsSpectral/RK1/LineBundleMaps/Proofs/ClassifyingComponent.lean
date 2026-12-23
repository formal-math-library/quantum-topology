import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.ComponentEquivalence

/-!
# The component of the trivial torsor in a classifying stack

A map of a classifying stack of an affine algebraic group to a left fibration that on the trivial
torsors is a family with universal loops is an equivalence on the component of the trivial torsor.
Every trivial torsor lies in this component.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.7.

## Main results

* `LanglandsSpectral.LineBundleMaps.torsor_mem_componentSet`
* `LanglandsSpectral.LineBundleMaps.isEquivalenceOver_componentMap_of_hasUniversalLoops`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat InfinityCat.LeftLocalization SatakeTheory.RankOne.InfinityCat.LeftLocalization
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : Over (animatedAlgebras k : SSet.{u + 1})} (η : classifyingPoints k H ⟶ W)

omit [CharZero k] in
/-- The trivial torsors lie in the component of the trivial torsor over the ground field. -/
theorem torsor_mem_componentSet (R : TrivialTorsors k H) :
    η.left.app (op ⦋0⦌) (nerveEquiv.symm R) ∈ componentSet W (torsorVertex H η) := by
  have f : Translation.torsor (H := H) (CommAlgCat.of k k) ⟶ R :=
    ⟨CommAlgCat.ofHom (Algebra.ofId k R.base), 1, rfl⟩
  have e : trivialTorsor k H = nerveEquiv.symm (Translation.torsor (CommAlgCat.of k k)) :=
    ComposableArrows.ext₀ rfl
  have g : Nonempty (SSet.Edge (η.left.app (op ⦋0⦌) (trivialTorsor k H))
      (η.left.app (op ⦋0⦌) (nerveEquiv.symm R))) := by
    rw [e]
    exact ⟨(nerve.edgeMk f).map η.left⟩
  exact g

/-- **A map with universal loops on the trivial torsors is an equivalence on the component.** -/
theorem isEquivalenceOver_componentMap_of_hasUniversalLoops [Algebra.FiniteType k H]
    (hη : SSet.IsUniversalMapTo IsDerivedStack η) {S : Over (animatedAlgebras k : SSet.{u + 1})}
    (hS : SSet.leftFibrations S.hom) {ηS : classifyingPoints k H ⟶ S}
    (hloops : HasUniversalLoops (C := S.left) ηS.left) (Ψ : W ⟶ S)
    (hΨ : AreNaturallyEquivalentOver S.hom (η ≫ Ψ).left ηS.left) :
    IsEquivalenceOver (componentOver W (torsorVertex H η)).hom
      (componentOver S (Ψ.left.app _ (torsorVertex H η))).hom
      (componentMap Ψ (torsorVertex H η)).left := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have := hη.1.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let v := torsorVertex H η
  let R : TrivialTorsors k H := Translation.torsor (CommAlgCat.of k k)
  let a := (torsorArrows η).app _ (universalPair R)
  have h₁ := isInitialOver_torsorArrows_of_finiteType hη R
  have hn : AreNaturallyEquivalent ηS.left (η ≫ Ψ).left := hΨ.areNaturallyEquivalent.symm
  have hl : HasUniversalLoops (C := S.left) (η ≫ Ψ).left :=
    HasUniversalLoops.of_areNaturallyEquivalent (C := S.left)
      (F := (ηS.left : nerve (TrivialTorsors k H) ⟶ S.left))
      (F' := ((η ≫ Ψ).left : nerve (TrivialTorsors k H) ⟶ S.left)) hloops hn
  have h₂ := isInitialOver_torsorArrows_of_hasUniversalLoops (η ≫ Ψ) hl R
  -- the universal pair starts at the trivial torsor
  have ha : (slicePairsSource v).app _ a = v := by
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (show torsorArrows η ≫ slicePairsSource v = _ from
        (pullback.lift_snd_assoc _ _ _ _).trans (torsorArrow_source η _)) _) _).trans ?_)
    exact congrArg (η.left.app _) (ComposableArrows.ext₀ rfl)
  have sq := isPullback_pairsToArrows v v
  have hw₀ : SSet.yonedaEquiv.symm a ≫ pullback.snd (sliceEnd v) (arrowTarget W.left) ≫
      arrowSource W.left = 𝟙 _ ≫ SSet.const v := by
    rw [Category.id_comp, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    exact congrArg SSet.const ha
  let w := SSet.yonedaEquiv (sq.lift (SSet.yonedaEquiv.symm a) (stdSimplex.isTerminalObj₀.from _)
    (hw₀.trans (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))))
  have hw : (pairsToArrows v v).app _ w = a := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  refine isEquivalenceOver_componentMap Ψ v hη.1 hS ?_
    ((isInitialOver_pairsToArrows_iff v v w).1 (hw.symm ▸ h₁)) ?_
  · refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))
  · refine (isInitialOver_pairsToArrows_iff _ _ _).1 ((congrArg (IsInitialOver _) ?_).mpr h₂)
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (pairsMap_pairsToArrows Ψ v) _) w).trans
      (congrArg ((slicePairsMap Ψ.left v).app _) hw)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (torsorArrows_slicePairsMap η Ψ) _) _)

end SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

end
