import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanComposite
import Canon.Lemmas.MainEquivalence.Families.ComponentReading

/-!
# Components of the readings of a family at kept colours

Restriction to some of the colours of a family on correspondences forgets the other components of
its readings: a component of kept colours depends only on them.

## Main results

* `SatakeTheory.MainEquivalence.ofEmbedding_componentReading`
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O O' D : Type w} [Category.{0} O] [Category.{0} O'] [Category.{0} D] {C : O ⥤ O'}
  {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} (κ : PositionEmbedding C π π') (Ψ : D ⥤ O)

/-- The operations of the kept colours of some operators. -/
def keptOperation : Operation ((Ψ ⋙ C) ⋙ π') ⥤ KeptOperation (κ.comap Ψ) where
  obj τ := ⟨τ.src, τ.tgt, τ.hom, τ.root⟩
  map f := (⟨f.pre, f.post, f.fac, ((κ.comap Ψ).map_eq_some f.post _ _).2
    ⟨_, rfl, f.map_root⟩⟩ : Operation.Hom (π := Ψ ⋙ π) ⟨_, _, _, _⟩ ⟨_, _, _, _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- As operations of kept colours they are the values of the operations. -/
theorem keptOperation_toKept : keptOperation κ Ψ ⋙ comapOperation κ Ψ ⋙ KeptOperation.toKept κ =
    Operation.along (Ψ ⋙ C) π' :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Operation.Hom.ext rfl rfl)

variable {κ Ψ} {B E W W' Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {α : pullback (nerveMap (KeptOperation.toKept κ)) ω' ⟶ W}
  (hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole κ))
  (hα' : α ≫ β = pullback.snd _ _ ≫ β')
  {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)
  {a' : nerve (Operation ((Ψ ⋙ C) ⋙ π')) ⊗ Z ⟶ W'}
  (hω' : a' ≫ ω' = fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ C) π')) (hβ' : a' ≫ β' = snd _ _ ≫ b)

/-- The points over kept colours are points over all colours. -/
def IsKeptPoints : Prop :=
  pullback.lift (fst _ _ ≫ nerveMap (keptOperation κ Ψ ⋙ comapOperation κ Ψ)) a' (by
    rw [hω', Category.assoc]
    exact congrArg (fst _ _ ≫ nerveMap ·) (keptOperation_toKept κ Ψ)) ≫ α =
  nerveMap (keptOperation κ Ψ ⋙ KeptOperation.toWhole (κ.comap Ψ)) ▷ Z ≫ a

variable {hω'} in
include hα' hβ in
/-- They lie over the same points of the base. -/
theorem IsKeptPoints.base (h : IsKeptPoints (κ := κ) (α := α) (a := a) hω') :
    a' ≫ β' = snd _ _ ≫ b := by
  have h' := congrArg (· ≫ β) h
  simp only [Category.assoc, hα', hβ, pullback.lift_snd_assoc, whiskerRight_snd_assoc] at h'
  exact h'

/-- **Components at kept colours** depend only on these colours. -/
theorem ofEmbedding_componentReading (h : IsKeptPoints (κ := κ) (α := α) (a := a) hω') :
    pullback.lift (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p) ≫
          nerveMap (PartTuple.ofEmbedding (κ.comap Ψ))) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) ≫ componentReading p a hω hβ =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ correspondenceFamily.keep κ p α hα hα')
        (by
          rw [Category.assoc, correspondenceFamily.keep_proj, ← pullback.condition_assoc]
          rfl) ≫ familyReading p a' hω' hβ' := by
  let G := PartTuple.ofEmbedding (κ.comap Ψ)
  let ι₃ : PositionEmbedding (𝟭 D ⋙ (Ψ ⋙ C) ⋙ π') (Ψ ⋙ π) (𝟭 FinPtd.{w}) :=
    (partPositions Ψ π).along G
  have hc : IsCompositeEmbedding (G := 𝟭 D) (Φ₁ := Ψ ⋙ C) (κ.comap Ψ)
    (allPositions ((Ψ ⋙ C) ⋙ π')) ι₃ := fun _ _ => rfl
  have h₁ := correspondenceFamily.span_along (Ψ₁ := wholeOperator Ψ π) (π₁ := π)
    (partPositions Ψ π) G p (selectedPoints _ _) (selectedPoints_operation
      (Ψ := wholeOperator Ψ π) (π := π) _ _ (componentPoints_operation a hω))
    (selectedPoints_base (Ψ := wholeOperator Ψ π) (π := π) _ _ (componentPoints_base a hβ))
  have h₂ := span_span hc p (comapPoints α Ψ) (comapPoints_operation α hα Ψ)
    (comapPoints_base α hα' Ψ) (familyReading.points a') (familyReading.points_operation a' hω')
    (familyReading.points_base a' hβ')
  refine h₁.trans (Eq.trans ?_ (h₂.symm.trans ?_))
  · refine correspondenceFamily.span_congr ι₃ p _ _ _ ?_ _ _
    have h' := congrArg (lift (pullback.fst (nerveMap (KeptOperation.toKept ι₃))
      (constantOperations Z) ≫ nerveMap (hc.second ⋙ KeptOperation.toWhole (allPositions _)))
        (pullback.snd _ _ ≫ snd _ _) ≫ ·) h
    have e := alongPoints_fst (partPositions Ψ π) G (ω₂ := constantOperations Z)
    have e' := alongPoints_snd (partPositions Ψ π) G (ω₂ := constantOperations Z)
    simp only [lift_whiskerRight_assoc, Category.assoc] at h'
    rw [selectedPoints, comp_lift_assoc, reassoc_of% e, reassoc_of% e', componentPoints,
      lift_whiskerRight_assoc, Category.assoc, Category.assoc]
    refine Eq.trans ?_ (h'.symm.trans ?_)
    · rfl
    · rw [compositePoints, comapPoints, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, lift_fst_assoc]
        rfl
      · simp only [Category.assoc, pullback.lift_snd, secondPoints, familyReading.points,
          comp_lift_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
        rfl
  · refine congrArg (· ≫ familyReading p a' hω' hβ') (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans (Eq.trans (Category.comp_id _)
        (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans ((snd_keep p α hα hα' Ψ).symm.trans
        (pullback.lift_snd _ _ _).symm)

end SatakeTheory.MainEquivalence

end
