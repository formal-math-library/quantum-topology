import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EdgeSigns
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestRoots
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.SectionValues

/-!
# Points over one operation of a diagram

The points over one operation that come from objects over the operations of a diagram are those of
the reading of the prestack in the fibre over this operation.

## Main results

* `SatakeTheory.pointsAt_ofReading`: **the comparison with the fibre.**
* `SatakeTheory.pointsAt_testChainPoints`: the points of test chains are those of their canonical
  roots.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsTheory AlgebraicGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.OneLabel SatakeTheory.LocalHecke
open SatakeTheory.PlacedSteps (PlacedOperation toSteps)

namespace SatakeTheory

section Chains

variable {k : Type u} [Field k] {J O : Type (u + 1)} [Category.{0} J] [Category.{0} O]
  {D : J ⥤ O} {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))

include hc in
/-- Points over an operation are given by their algebras and the objects under them. -/
theorem operationPoints_hom_ext {ρ : Operation π} {K : SSet.{u + 1}}
    {f g : K ⟶ operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ}
    (h : f ≫ operationPoints.base _ (pullback.snd a (toAnimated k)) ρ = g ≫
      operationPoints.base _ (pullback.snd a (toAnimated k)) ρ)
    (h' : f ≫ pullback.snd _ _ ≫ pullback.fst a (toAnimated k) ≫ c =
      g ≫ pullback.snd _ _ ≫ pullback.fst a (toAnimated k) ≫ c) : f = g := by
  have hf := stdSimplex.isTerminalObj₀.hom_ext (f ≫ pullback.fst _ _) (g ≫ pullback.fst _ _)
  simp only [operationPoints.base] at h
  refine pullback.hom_ext hf (pullback.hom_ext (hc.hom_ext ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)) ?_)
  · simpa only [Category.assoc] using h'
  · simp only [Category.assoc, lift_fst]
    rw [← pullback.condition, reassoc_of% hf]
  · simp only [Category.assoc, lift_snd]
    rw [pullback.condition, reassoc_of% h]
  · simpa only [Category.assoc] using h

variable (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hW : SSet.leftFibrations (lift ω a))

/-- **The points over one operation are those of the reading of the prestack in the fibre.** -/
theorem pointsAt_ofReading {Z : ClassicalPrestack k} {Θ : Z.obj × Operation (D ⋙ π) ⥤ C}
    (h₁ : Θ ⋙ p ⋙ CategoryTheory.Prod.fst _ _ =
      CategoryTheory.Prod.snd _ _ ⋙ Operation.along D π)
    (h₂ : Θ ⋙ p ⋙ CategoryTheory.Prod.snd _ _ = CategoryTheory.Prod.fst _ _ ⋙ Z.p)
    {o : Operation (D ⋙ π)} {ρ : Operation π} (h : (Operation.along D π).obj o = ρ)
    {G : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
    (hG : G.toFunctor ⋙ Functor.Fiber.fiberInclusion =
      Functor.prod' (𝟭 _) ((Functor.const _).obj o) ⋙ Θ) :
    (PlacedPoints.ofReading hc Θ h₁ h₂).pointsAt o h =
      Prestack.dgPointsMap (deRhamMap G) ≫ (fibreSpaceIso hlift hfac hc hW ρ).hom := by
  refine operationPoints_hom_ext hc ?_ ?_
  · rw [Category.assoc, fibreSpaceIso_hom_base]
    refine Eq.trans ?_ (Prestack.dgPointsMap_algebra _).symm
    rw [operationPoints.base, ← Category.assoc, PlacedPoints.pointsAt_snd, Category.assoc,
      (PlacedPoints.ofReading hc Θ h₁ h₂).points_base, lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, fibreSpaceIso_hom_chains, PlacedPoints.pointsAt, pullback.lift_snd_assoc,
      Category.assoc, PlacedPoints.ofReading, pullback.lift_fst_assoc, hc.lift_fst]
    exact congrArg (fun T : Z.obj ⥤ C =>
      ((Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ deRhamPoints Z) ≫ nerveMap T) hG.symm

end Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (n : ℕ)

/-- **The points of test chains over one operation** are those of their canonical roots. -/
theorem pointsAt_testChainPoints (o : PlacedOperation.{u + 1} (n + 1)) :
    (testChainPoints hH 𝒜 F n).pointsAt o (ρ := (toSteps (n + 1)).obj o) rfl =
      Prestack.dgPointsMap (deRhamMap (testRoots hH 𝒜 F hL n o)) ≫
        (localSpaceIso hL ((toSteps (n + 1)).obj o)).hom :=
  pointsAt_ofReading (isPullback_localChains k H X) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (leftFibrations_localPoints hL) _ _ _
      (Functor.Fiber.inducedFunctor_comp (testRoots_operation hH 𝒜 F n o))

/-- The same among the points of the local Hecke spaces. -/
theorem const_comp_testChainPoints (o : PlacedOperation.{u + 1} (n + 1)) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm o)) ≫ (testChainPoints hH 𝒜 F n).points =
      Prestack.dgPointsMap (deRhamMap (testRoots hH 𝒜 F hL n o)) ≫
        (localSpaceIso hL ((toSteps (n + 1)).obj o)).hom ≫ pullback.snd _ _ := by
  refine (PlacedPoints.pointsAt_snd _ o (ρ := (toSteps (n + 1)).obj o) rfl).symm.trans ?_
  rw [pointsAt_testChainPoints hH 𝒜 F hL n o, Category.assoc]

end SatakeTheory

end
