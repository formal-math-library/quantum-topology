import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.ExistsEvaluation
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.JoinValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.PulledFunctor
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.StepValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopMultiplication
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# The Satake functor over one label

Crystals on pairs of bundles, read over one step, with their products on triples.

## Main result

* `SatakeTheory.exists_oneLabelFunctor_stepSheaf`: a functor to these crystals with products is
  monoidal over one label.
-/

noncomputable section

universe u v w v₁ u₁

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
  InfinityCat.Operators SSet
open LanglandsTheory.UnitAssociative (steps spaceOperations spaceAlgebras)
open SatakeTheory.OneLabel

namespace SatakeTheory

/-- Functors to colours that agree as functors to the category of operators. -/
def coloursNatIso {E : Type u₁} [Category.{v₁} E] {P : E ⥤ FinPtd.{w}} {hP : IsOperatorCategory P}
    {𝒟 : Type*} [Category* 𝒟] {F G : 𝒟 ⥤ Colours hP}
    (e : F ⋙ Functor.Fiber.fiberInclusion ≅ G ⋙ Functor.Fiber.fiberInclusion) : F ≅ G :=
  NatIso.ofComponents (fun M => colourIso (e.app M)) fun f => Subtype.ext (e.hom.naturality f)

theorem isTriangle_threeOf {n : ℕ} {i j l : Fin n} (h : i < j) (h' : j < l) :
    IsTriangle (threeOf h h') (twoOf h) (twoOf h') (twoOf (h.trans h')) where
  first := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  last := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  start := rfl
  stop := rfl

theorem isTriangle_refl : IsTriangle (OrderIso.refl (Fin 3)).toOrderEmbedding
    (twoOf (by decide : (0 : Fin 3) < 1)) (twoOf (by decide : (1 : Fin 3) < 2))
      (twoOf (by decide : (0 : Fin 3) < 2)) where
  first := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  last := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  start := rfl
  stop := rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H)

open DerivedGeometry.ClassicalPrestack (deRhamMap) in
/-- Faces of faces of test chains, on de Rham prestacks. -/
theorem deRhamMap_testFace_comp {n m l : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2))
    (d : Fin (l + 2) ↪o Fin (m + 2)) :
    deRhamMap (testFace hH 𝒜 F c) ≫ deRhamMap (testFace hH 𝒜 F d) =
      deRhamMap (testFace hH 𝒜 F (d.trans c)) :=
  (deRhamMap_comp_eq _ _).trans (congrArg deRhamMap (testFace_comp hH 𝒜 F c d))

section Values

variable [SSet.Quasicategory (DGAlgebra k)] [SSet.Quasicategory (correspondenceFamily
  (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  (V : ∀ n, (testChainPoints hH 𝒜 F n).Evaluation hq)

/-- Arrows over the join of steps are seen on test chains. -/
theorem detectsArrows_testValues :
    (testValues hH 𝒜 F V).DetectsArrows (halfTwisted k H X) where
  existsUnique {n e} h₀ h₁ x y hx hy hx' hy' g hg := by
    obtain rfl : e = (PlacedSteps.wholeStep.{u + 1} n).place :=
      RelEmbedding.ext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    exact existsUnique_evaluate hH 𝒜 F (V n) hx hy hx' hy' hg

/-- The values over one step. -/
theorem nonempty_colours_iso (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))] {𝒟 : Type*} [Category* 𝒟]
    (U : 𝒟 ⥤ Crystals (loopPrestack k H (Fin 2))) :
    Nonempty ((testValues hH 𝒜 F V).colours (G := U ⋙ stepSheaf hH 𝒜 F hL)
        (fun f => isHomLift_stepSheaf_map hH 𝒜 F hL (U.map f))
          (OrderIso.refl (Fin 2)).toOrderEmbedding ≅
      (U ⋙ toSheafColours _) ⋙
        colourPullback (ClassicalPrestack.deRhamMap (testLoops hH 𝒜 F 0))) := by
  obtain ⟨e⟩ := nonempty_placedSheaf_iso hH 𝒜 F hL (V 0)
  exact ⟨coloursNatIso ((Functor.isoWhiskerLeft U e :) ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft U (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).symm)
      Functor.Fiber.fiberInclusion)⟩

end Values

attribute [local instance] additiveColours

variable {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [TensorCat.IsLocallyFinite k C]
  [TensorCat.IsSemisimple C] [Simple (𝟙_ C)] {U : C ⥤ Crystals (loopPrestack k H (Fin 2))}
  [(U ⋙ toSheafColours _).PreservesZeroMorphisms]

/-- **A functor to crystals on pairs of bundles is monoidal over one label** when its values have
products on chains of three bundles for all triples of levels, and universal ones on test chains. -/
theorem exists_oneLabelFunctor_stepSheaf
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
    (M : LoopMultiplication (PullbackComp.sheaves k) (U ⋙ toSheafColours _))
    (hU : ∀ {V W : C} (g : (U ⋙ stepSheaf hH 𝒜 F hL).obj V ⟶ (U ⋙ stepSheaf hH 𝒜 F hL).obj W),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) g →
          ∃! f, (U ⋙ stepSheaf hH 𝒜 F hL).map f = g)
    (huniv : ∀ V W, HasUniversalTest hH 𝒜 F (U ⋙ toSheafColours _) V W) :
    ∃ S : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))), S.toFunctor = U ⋙ stepSheaf hH 𝒜 F hL := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.Quasicategory (correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  have V n : (testChainPoints hH 𝒜 F n).Evaluation hq :=
    (PlacedPoints.nonempty_evaluation _ hq).some
  have (f : (loopPrestack k H (Fin 3)).deRham ⟶ (loopPrestack k H (Fin 2)).deRham) :
      (colourPullback f).Additive := additive_colourPullback f
  obtain ⟨κ₀⟩ := nonempty_colours_iso hH 𝒜 F V hL U
  exact PlacedValues.exists_oneLabelFunctor_of_products Prestack.pullback_comp
    (deRhamMap_testFace_comp hH 𝒜 F) _ _ κ₀ (detectsArrows_testValues hH 𝒜 F V)
    (isTupleClass_halfTwisted hH) (hasTuples_localHeckeSheaves hH).hasStepTuples
    (fun M => halfTwisted_stepSheaf hH 𝒜 F hL (U.obj M)) isTriangle_refl
    (testLoops_bundlePair hH 𝒜 F _) (testLoops_bundlePair hH 𝒜 F _)
    (testLoops_bundlePair hH 𝒜 F _)
    (isTriangle_threeOf (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2))
    (isTriangle_threeOf (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3))
    (isTriangle_threeOf (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3))
    (isTriangle_threeOf (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3))
    (deRhamMap_testLoops hH 𝒜 F _) (deRhamMap_testLoops hH 𝒜 F _) (deRhamMap_testLoops hH 𝒜 F _)
    (deRhamMap_testLoops hH 𝒜 F _) (deRhamMap_restrict_bundlePair ![0, 1, 2] 0 1 rfl rfl)
    (deRhamMap_restrict_bundlePair ![0, 1, 2] 1 2 rfl rfl)
    (deRhamMap_restrict_bundlePair ![0, 1, 2] 0 2 rfl rfl)
    (deRhamMap_restrict_bundlePair ![0, 2, 3] 0 1 rfl rfl)
    (deRhamMap_restrict_bundlePair ![0, 2, 3] 1 2 rfl rfl)
    (deRhamMap_restrict_bundlePair ![0, 2, 3] 0 2 rfl rfl)
    (deRhamMap_restrict_bundlePair ![1, 2, 3] 0 1 rfl rfl)
    (deRhamMap_restrict_bundlePair ![1, 2, 3] 1 2 rfl rfl)
    (deRhamMap_restrict_bundlePair ![1, 2, 3] 0 2 rfl rfl)
    (deRhamMap_restrict_bundlePair ![0, 1, 3] 0 1 rfl rfl)
    (deRhamMap_restrict_bundlePair ![0, 1, 3] 1 2 rfl rfl)
    (deRhamMap_restrict_bundlePair ![0, 1, 3] 0 2 rfl rfl) hU
    (μ := fun l => M.mul l.1 l.2.1 l.2.2) (fun l => M.naturality l.1 l.2.1 l.2.2)
    (fun a b c e => (M.unit a b c e : k)) M.assoc
    (fun V W => (M.eq_zero V W).imp fun n h l hl f hf => h l.1 l.2.1 l.2.2 hl f (hf.trans (by
      simp only [Functor.map_zero, Limits.comp_zero]))) huniv

end SatakeTheory

end
