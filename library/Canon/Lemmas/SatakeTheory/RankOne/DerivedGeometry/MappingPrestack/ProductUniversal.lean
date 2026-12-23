import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreExchange
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.PrestackTriples

/-!
# Stackification commutes with products with a left Kan extension

Let `η` be a universal map from the points of a prestack in groupoids to derived stacks, `W` a
derived stack such that maps into it form derived stacks, and `D` a left fibration that is the
extension of a diagram of points over discrete algebras.  Then restriction along the product of
`η` with `D` is an equivalence on maps into `W`.

## Main results

* `DerivedGeometry.ClassicalPrestack.isLocalAlong_pairsMap_of_isUniversalMapTo`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : ClassicalPrestack k)
  {Q W D D₀ : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Restriction along a universal map is a weak equivalence on the fibres of mapping objects into
a derived stack at discrete algebras. -/
theorem isWeakEquivalence_fibre_precomp_of_isUniversalMapTo
    (hE : InfinityCat.IsEquivalence (toAnimated k)) (hflat : ∀ x, Module.Flat k (X.p.obj x))
    (η : X.animatedPoints ⟶ Q) (hη : SSet.IsUniversalMapTo IsDerivedStack η)
    (hW : SSet.leftFibrations W.hom)
    (hMaps : ∀ Y : Over (animatedAlgebras k : SSet.{u + 1}), SSet.leftFibrations Y.hom →
      IsDerivedStack (mappingFibration Y W))
    (a : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (ha : ∃ A : CommAlgCat.{u} k,
      a = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)) :
    HigherCat.IsWeakEquivalence
      (pullback.map (mappingFibration Q W).hom (SSet.const (X := Δ[0]) a)
        (mappingFibration X.animatedPoints W).hom (SSet.const a)
        (precomp η W).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w (precomp η W)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨A, rfl⟩ := ha
  let a := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)
  let M := mappingFibration (Over.mk (sliceEnd a)) W
  have hM : SSet.leftFibrations M.hom := leftFibrations_hom hW
  refine isWeakEquivalence_fibre_precomp_of_slice η hη.1 a ?_
    (X.isWeakEquivalence_precomp_constTriple_animatedPoints A hE hflat hW)
  have := hM.kanComplex_mapOver X.animatedPoints.hom
  have := hM.kanComplex_mapOver Q.hom
  exact (SSet.isEquivalence_iff_isWeakEquivalence _).1
    ((SSet.isLocalAlong_iff_isEquivalence_precomp η M).1
      (hη.2.2 M hM (hMaps _ (leftFibrations_sliceEnd a))))

/-- **A universal map stays universal times an extension from discrete algebras.** -/
theorem isLocalAlong_pairsMap_of_isUniversalMapTo
    (hE : InfinityCat.IsEquivalence (toAnimated k)) (hflat : ∀ x, Module.Flat k (X.p.obj x))
    (η : X.animatedPoints ⟶ Q) (hη : SSet.IsUniversalMapTo IsDerivedStack η)
    (hW : SSet.leftFibrations W.hom)
    (hMaps : ∀ Y : Over (animatedAlgebras k : SSet.{u + 1}), SSet.leftFibrations Y.hom →
      IsDerivedStack (mappingFibration Y W))
    (hD : SSet.leftFibrations D.hom) (i : D₀ ⟶ D)
    (hi : ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), SSet.leftFibrations V.hom →
      SSet.IsLocalAlong i V)
    (hd : ∀ d : D₀.left _⦋0⦌, ∃ A : CommAlgCat.{u} k,
      D₀.hom.app _ d =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)) :
    SSet.IsLocalAlong (Over.homMk (pairsMap η.left (Over.w η) D.hom)
        (pairsMap_hom η.left (Over.w η) D.hom) :
      Over.mk (pullback.snd X.animatedPoints.hom D.hom ≫ D.hom) ⟶
        Over.mk (pullback.snd Q.hom D.hom ≫ D.hom)) W := by
  have := animatedAlgebras.quasicategory k
  have hfib : ∀ d : D₀.left _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map (mappingFibration Q W).hom (SSet.const (X := Δ[0]) (D₀.hom.app _ d))
        (mappingFibration X.animatedPoints W).hom (SSet.const (D₀.hom.app _ d))
        (precomp η W).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w (precomp η W)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := fun d ↦
    X.isWeakEquivalence_fibre_precomp_of_isUniversalMapTo hE hflat η hη hW hMaps _ (hd d)
  have hK := isWeakEquivalence_precomp_product η i hD hW hi hfib
  let σ : ∀ Z : Over (animatedAlgebras k : SSet.{u + 1}),
      pullback Z.hom D.hom ⟶ pullback D.hom Z.hom := fun Z ↦ (pullbackSymmetry _ _).hom
  have hσ : ∀ Z : Over (animatedAlgebras k : SSet.{u + 1}),
      σ Z ≫ pullback.snd D.hom Z.hom ≫ Z.hom = pullback.snd Z.hom D.hom ≫ D.hom := fun Z ↦
    (pullbackSymmetry_hom_comp_snd_assoc _ _ _).trans pullback.condition
  have : ∀ Z, IsIso (mapOver.precomp (σ Z) (hσ Z) W.hom) := fun Z ↦
    ⟨mapOver.precomp (pullbackSymmetry _ _).inv ((Iso.inv_comp_eq _).2 (hσ Z).symm) W.hom,
      by rw [precomp_comp]; exact precomp_id W.hom _ _ (pullbackSymmetry _ _).inv_hom_id,
      by rw [precomp_comp]; exact precomp_id W.hom _ _ (pullbackSymmetry _ _).hom_inv_id⟩
  have key : mapOver.precomp (pairsEnd η D) (pairsEnd_hom η D) W.hom ≫
      mapOver.precomp (σ X.animatedPoints) (hσ _) W.hom =
      mapOver.precomp (σ Q) (hσ Q) W.hom ≫ mapOver.precomp (pairsMap η.left (Over.w η) D.hom)
        (pairsMap_hom η.left (Over.w η) D.hom) W.hom := by
    rw [precomp_comp, precomp_comp]
    congr 1
    refine pullback.hom_ext ?_ ?_
    · simp only [σ, pairsEnd, pairsMap, Category.assoc, pullback.lift_fst,
        pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
    · simp only [σ, pairsEnd, pairsMap, Category.assoc, pullback.lift_snd,
        pullbackSymmetry_hom_comp_snd, pullback.lift_fst, pullbackSymmetry_hom_comp_snd_assoc]
  have hP : HigherCat.IsWeakEquivalence (mapOver.precomp (pairsMap η.left (Over.w η) D.hom)
      (pairsMap_hom η.left (Over.w η) D.hom) W.hom) :=
    (HigherCat.isWeakEquivalence_of_isIso (mapOver.precomp (σ Q) (hσ Q) W.hom)).of_comp_left
      (key ▸ hK.comp (HigherCat.isWeakEquivalence_of_isIso _))
  have := hW.kanComplex_mapOver (Over.mk (pullback.snd X.animatedPoints.hom D.hom ≫ D.hom)).hom
  have := hW.kanComplex_mapOver (Over.mk (pullback.snd Q.hom D.hom ≫ D.hom)).hom
  exact (SSet.isLocalAlong_iff_isEquivalence_precomp _ W).2
    ((SSet.isEquivalence_iff_isWeakEquivalence _).2 hP)

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack
