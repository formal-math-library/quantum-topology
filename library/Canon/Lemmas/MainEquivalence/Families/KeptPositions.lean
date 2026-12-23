import Canon.Lemmas.MainEquivalence.Families.KeptComponents

/-!
# Readings at all kept colours

Positions of operators are known from their range.  So a family on correspondences that is read at
the kept colours of some operators is read there after restriction to these colours.

## Main results

* `InfinityCat.PositionEmbedding.eq_of_range`: positions are known from their range.
* `SatakeTheory.MainEquivalence.IsKeptPoints.along`: points over kept colours between the values of a
  functor.
* `SatakeTheory.MainEquivalence.selectedReading_of_range`: readings at all kept colours.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.CoarseFunctor

noncomputable section

/-- **Positions are known from their range.** -/
theorem InfinityCat.PositionEmbedding.eq_of_range {D : Type w} [Category.{0} D]
    {F Φ Φ' : D ⥤ FinPtd.{w}} (ι : PositionEmbedding Φ F (𝟭 FinPtd.{w}))
    (ι' : PositionEmbedding Φ' F (𝟭 FinPtd.{w}))
    (h : ∀ X, Set.range (ι.toFun X) = Set.range (ι'.toFun X)) :
    (⟨Φ, ι⟩ : Σ Φ : D ⥤ FinPtd.{w}, PositionEmbedding Φ F (𝟭 FinPtd.{w})) = ⟨Φ', ι'⟩ := by
  obtain ⟨o, m, h₁, h₂⟩ := Φ
  obtain ⟨o', m', h₁', h₂'⟩ := Φ'
  obtain ⟨f, hf, hf'⟩ := ι
  obtain ⟨f', hg, hg'⟩ := ι'
  obtain rfl : o = o' := funext fun X => ULift.ext _ _ (by
    have e := (Nat.card_range_of_injective (hf X).injective).symm.trans
      ((congrArg (fun s : Set _ => Nat.card s) (h X)).trans
        (Nat.card_range_of_injective (hg X).injective))
    rwa [Nat.card_fin, Nat.card_fin] at e)
  obtain rfl : f = f' := funext fun X => (StrictMono.range_inj (hf X) (hg X)).1 (h X)
  obtain rfl : @m = @m' := by
    funext X Y g
    refine funext fun a => Option.ext fun b => ?_
    have e := (hf' g (f X a) b).symm.trans (hg' g (f X a) b)
    constructor
    · intro hb
      obtain ⟨a', ha', hb'⟩ := e.1 ⟨a, rfl, hb⟩
      exact (hf X).injective ha' ▸ hb'
    · intro hb
      obtain ⟨a', ha', hb'⟩ := e.2 ⟨a, rfl, hb⟩
      exact (hf X).injective ha' ▸ hb'
  rfl

namespace SatakeTheory.MainEquivalence

variable {O O' D D' : Type w} [Category.{0} O] [Category.{0} O'] [Category.{0} D] [Category.{0} D']
  {C : O ⥤ O'} {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} {κ : PositionEmbedding C π π'}
  {Ψ : D ⥤ O} {B E W W' Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {α : pullback (nerveMap (KeptOperation.toKept κ)) ω' ⟶ W}
  {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W} {a' : nerve (Operation ((Ψ ⋙ C) ⋙ π')) ⊗ Z ⟶ W'}

/-- Points over kept colours between the values of a functor. -/
theorem IsKeptPoints.along
    {hω' : a' ≫ ω' = fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ C) π')}
    (h : IsKeptPoints (κ := κ) (α := α) (a := a) hω') (T : D' ⥤ D) :
    IsKeptPoints (κ := κ) (Ψ := T ⋙ Ψ) (α := α)
      (a := nerveMap (Operation.along T (Ψ ⋙ π)) ▷ Z ≫ a)
      (a' := nerveMap (Operation.along T ((Ψ ⋙ C) ⋙ π')) ▷ Z ≫ a') (by
        rw [Category.assoc, hω', whiskerRight_fst_assoc]
        rfl) := by
  let A := Operation.along T ((Ψ ⋙ C) ⋙ π')
  refine Eq.trans ?_ (congrArg (nerveMap A ▷ Z ≫ ·) h)
  refine Eq.trans (congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
    rw [whiskerRight_fst_assoc]
    rfl
  · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm

variable (hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole κ))
  (hα' : α ≫ β = pullback.snd _ _ ≫ β')
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)
  (hω' : a' ≫ ω' = fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ C) π')) (hβ' : a' ≫ β' = snd _ _ ≫ b)

/-- **Readings at all kept colours** are readings of the restriction to these colours. -/
theorem selectedReading_of_range {Φ : D ⥤ FinPtd.{w}}
    (ι : PositionEmbedding Φ (Ψ ⋙ π) (𝟭 FinPtd.{w}))
    (hι : ∀ X, Set.range (ι.toFun X) = Set.range (κ.toFun (Ψ.obj X)))
    (h : IsKeptPoints (κ := κ) (α := α) (a := a) hω') :
    selectedReading ι p a hω hβ =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ correspondenceFamily.keep κ p α hα hα')
        (by
          rw [Category.assoc, correspondenceFamily.keep_proj, ← pullback.condition_assoc]
          rfl) ≫ familyReading p a' hω' hβ' := by
  refine Eq.trans ?_ (ofEmbedding_componentReading hα hα' hω hβ hω' hβ' h)
  let G := PartTuple.ofEmbedding (κ.comap Ψ)
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (ι.eq_of_range ((partPositions Ψ π).along G) hι)
  obtain rfl := eq_of_heq e
  refine Eq.trans ?_ (correspondenceFamily.span_along (Ψ₁ := wholeOperator Ψ π) (π₁ := π)
    (partPositions Ψ π) G p (selectedPoints _ _) (selectedPoints_operation
      (Ψ := wholeOperator Ψ π) (π := π) _ _ (componentPoints_operation a hω))
    (selectedPoints_base (Ψ := wholeOperator Ψ π) (π := π) _ _ (componentPoints_base a hβ))).symm
  refine correspondenceFamily.span_congr _ p _ _ _ ?_ _ _
  have e₁ := alongPoints_fst (partPositions Ψ π) G (ω₂ := constantOperations Z)
  have e₂ := alongPoints_snd (partPositions Ψ π) G (ω₂ := constantOperations Z)
  rw [selectedPoints, comp_lift_assoc, reassoc_of% e₁, reassoc_of% e₂, componentPoints,
    lift_whiskerRight_assoc, Category.assoc, Category.assoc]
  rfl

end SatakeTheory.MainEquivalence

end
