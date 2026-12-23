import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.FibrationModel
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.QuotientFibre

/-!
# Quotient stacks fibred over the classifying stack

Let `S` be a stack under the points of `pt/G` and `Q` a stack universal under those of `[F/G]`.
Up to an equivalence over animated algebras `Q` maps to `S` by a left fibration compatible with
the trivial torsors of points, and an invariant point of `F` gives a strict section of it when `S`
is the classifying stack.

## Main results

* `DerivedGeometry.isDerivedStack_of_rlp`: a trivial fibration over a stack is a stack.
* `DerivedGeometry.exists_quotientModel`: the left fibration.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.CatTransfer

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The source of a trivial fibration to a stack is a stack. -/
theorem isDerivedStack_of_rlp {W Q : Over (animatedAlgebras k)} (r : W ⟶ Q)
    (hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp r.left) (hQ : IsDerivedStack Q) :
    IsDerivedStack W := by
  have := animatedAlgebras.quasicategory k
  have hr' : leftFibrations r.left := fun _ _ j hj =>
    hr j (leftAnodyne_le_monomorphisms _ (leftHornInclusions_le_leftAnodyne _ hj))
  have hW : leftFibrations W.hom := by
    rw [← Over.w r]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hr' hQ.1
  refine (isDerivedStack_iff hW).2 fun c => isLocalAlong_of_restricts hW ?_
  exact Restricts.of_lifts r hr'
    ((isLocalAlong_iff_restricts c.inclusion hQ.1).1 ((isDerivedStack_iff hQ.1).1 hQ c))
    fun b => restricts_of_rlp _ hr

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {S Q : Over (animatedAlgebras k)}
  {A : ActedFunctor (affineGroupFunctor k H)}

/-- **A quotient stack fibres over the classifying stack.**  Up to an equivalence over animated
algebras its universal map lies strictly over the trivial torsors of points. -/
theorem exists_quotientModel (η : classifyingPoints k H ⟶ S)
    (η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ Q) (hS : IsDerivedStack S)
    (hη' : IsUniversalMapTo IsDerivedStack η') :
    ∃ (W : Over (animatedAlgebras k)) (φ : W ⟶ S) (e : Q ⟶ W)
      (η'' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W),
      leftFibrations φ.left ∧ IsEquivalenceOver Q.hom W.hom e.left ∧
        IsUniversalMapTo IsDerivedStack η'' ∧
        η''.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left ∧
        AreNaturallyEquivalentOver W.hom (η' ≫ e).left η''.left := by
  have := animatedAlgebras.quasicategory k
  let g : (ClassicalPrestack.quotient A).animatedPoints ⟶ S :=
    ClassicalPrestack.animatedPointsMap A.projection ≫ η
  obtain ⟨f, hf⟩ := (hη'.2.2 S hS.1 hS).exists_comp_areNaturallyEquivalentOver hS.1 g
  obtain ⟨W, φ, e, r, hW, hφ, hr, heφ, he, hloc⟩ := hη'.1.exists_leftFibration_model hS.1 f
  obtain ⟨K, K₀, K₁, hK, -⟩ := hf.exists_invertibleTransformation
  -- lift the homotopy to the trivial torsors from its start
  have := leftAnodyne_ι₀ (ClassicalPrestack.quotient A).animatedPoints.left φ.left hφ
  have sq : CommSq (η' ≫ e).left ι₀ φ.left K := ⟨by
    rw [K₀, ← Over.comp_left, Category.assoc, heφ]⟩
  let T := (ClassicalPrestack.quotient A).animatedPoints
  let cyl : Over (animatedAlgebras k) := Over.mk (fst T.left Δ[1] ≫ T.hom)
  have hl : sq.lift ≫ W.hom = fst _ _ ≫ T.hom := by
    rw [← Over.w φ, sq.fac_right_assoc, hK, Over.w (η' ≫ f)]
  let L : cyl ⟶ W := Over.homMk sq.lift hl
  let i₀ : T ⟶ cyl := Over.homMk ι₀ (ι₀_fst_assoc _ T.hom)
  let i₁ : T ⟶ cyl := Over.homMk ι₁ (ι₁_fst_assoc _ T.hom)
  have hL₀ : i₀ ≫ L = η' ≫ e := Over.OverMorphism.ext sq.fac_left
  refine ⟨W, φ, e, i₁ ≫ L, hφ, he, ⟨hW, isDerivedStack_of_rlp r hr hη'.2.1, fun V hV hPV => ?_⟩,
    ?_, areNaturallyEquivalentOver_of_overHomotopy (T := T) hW sq.lift sq.fac_left rfl hl⟩
  · have h₀ : IsLocalAlong i₀ V := isLocalAlong_of_leftAnodyne i₀ (leftAnodyne_ι₀ _) hV
    have hid : IsLocalAlong (𝟙 T) V := isLocalAlong_of_isIso hV _
    let p : cyl ⟶ T := Over.homMk (fst _ _) rfl
    have hp₀ : i₀ ≫ p = 𝟙 T := Over.OverMorphism.ext (ι₀_fst _)
    have hp₁ : i₁ ≫ p = 𝟙 T := Over.OverMorphism.ext (ι₁_fst _)
    have hp : IsLocalAlong p V := h₀.of_comp_left (hp₀ ▸ hid)
    have h₁ : IsLocalAlong i₁ V := IsLocalAlong.of_comp_right hp (hp₁ ▸ hid)
    exact h₁.comp (h₀.of_comp_left (hL₀ ▸ (hη'.2.2 V hV hPV).comp (hloc V hV)))
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) sq.fac_right).trans K₁)

end SatakeTheory.RankOne.DerivedGeometry
