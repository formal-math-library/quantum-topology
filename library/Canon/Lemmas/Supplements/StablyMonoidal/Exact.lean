import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.Supplements.StablyMonoidal.TensorFunctor

/-!
# Exactness of the tensor product

Functors that preserve zero objects and pushout squares keep doing so when they are replaced by
naturally equivalent ones.  So the tensor product of a stably symmetric monoidal ∞-category is
exact in each variable for every choice of the tensor functor.

## Main results

* `Supplements.StablyMonoidal.isExactFunctor_of_areNaturallyEquivalent`
* `Supplements.StablyMonoidal.isStablySymmetricMonoidal_iff_forall`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace Supplements.StablyMonoidal

variable {X Y O : SSet.{u}}

/-- A vertex equivalent to a zero object is a zero object. -/
theorem isZeroVertex_of_isInvertibleEdge [Quasicategory Y] {x y : Y _⦋0⦌} {e : Edge x y}
    (he : InfinityCat.IsInvertibleEdge e) (hx : IsZeroVertex Y x) : IsZeroVertex Y y := by
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨J⟩ := he.opEdge.nonempty_invStruct
  refine ⟨((isStronglyInitial_of_isHomInitial hx.1).of_invStruct I).isHomInitial, ?_⟩
  rw [isHomTerminal_iff_isHomInitial_op]
  exact ((isStronglyInitial_of_isHomInitial ((isHomTerminal_iff_isHomInitial_op _ _).1
    hx.2)).of_invStruct (e := J.inv) ⟨_, J.invHomId, J.homInvId⟩).isHomInitial

/-- **Exactness is invariant under natural equivalence.** -/
theorem isExactFunctor_of_areNaturallyEquivalent [Quasicategory X] [Quasicategory Y] {F G : X ⟶ Y}
    (e : AreNaturallyEquivalent F G) (hF : IsExactFunctor F) : IsExactFunctor G := by
  refine ⟨fun z hz => ?_, fun x'' x y'' y f'' g g'' f h τ₁ τ₂ hτ => ?_⟩
  · obtain ⟨d, hd⟩ := e.exists_edge z
    exact isZeroVertex_of_isInvertibleEdge hd (hF.1 z hz)
  · obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    let c := squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z
    have hc : ι₁ ≫ c = SSet.const (z.app _ (unitSquareVertex 1 1)) := by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_squareCollapse, const_comp, comp_const]
    have key (H : X ⟶ Y) : IsPushoutSquare (τ₁.map H) (τ₂.map H) ↔
        IsColimitCocone (c ≫ H) (H.app _ (z.app _ (unitSquareVertex 1 1))) := by
      rw [← (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map (z ≫ H))
        (τ₂ := (unitSquareTriangle 1 0).map (z ≫ H)) (σ₁ := τ₁.map H) (σ₂ := τ₂.map H)
        (congrArg (H.app _) h₁) (congrArg (H.app _) h₂)).2.2, isPushoutSquare_iff_squareSpan]
      simp only [c, Category.assoc]
      rfl
    exact (key G).2 ((IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hc).1
      ((key F).1 (hF.2 τ₁ τ₂ hτ)))

/-- **The tensor product of a stably symmetric monoidal ∞-category is exact in each variable for
every choice of the tensor functor.** -/
theorem isStablySymmetricMonoidal_iff_forall {p : O ⟶ finPointedNerve.{u}} :
    IsStablySymmetricMonoidal p ↔ IsSymmetricMonoidalInfinityCategory p ∧
      IsStableCategory (underlyingCategory p) ∧ ∀ (T : TensorFunctor p) y,
        IsExactFunctor (lift (𝟙 _) (SSet.const y) ≫ T.tensor) ∧
          IsExactFunctor (lift (SSet.const y) (𝟙 _) ≫ T.tensor) := by
  refine and_congr_right fun hp => and_congr_right fun hs => ⟨fun ⟨T, hT⟩ T' y => ?_, fun h => ?_⟩
  · have := hs.quasicategory
    have e := areNaturallyEquivalent_tensor hp T T'
    exact ⟨isExactFunctor_of_areNaturallyEquivalent (e.comp_left _) (hT y).1,
      isExactFunctor_of_areNaturallyEquivalent (e.comp_left _) (hT y).2⟩
  · obtain ⟨T⟩ := nonempty_tensorFunctor hp
    exact ⟨T, h T⟩

end Supplements.StablyMonoidal
