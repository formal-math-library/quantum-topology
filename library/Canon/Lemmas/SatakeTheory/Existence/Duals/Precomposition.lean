import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin

/-!
# Monoidal functors followed by monoidal functors to the objects over one label

A monoidal functor between monoidal categories, followed by a monoidal functor to the objects over
one label, is one too.  It is commutative when both functors are.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.precomp`: the composite.
* `SatakeTheory.OneLabelFunctor.IsExchangedBy.precomp`: its convolutions in both orders.
* `SatakeTheory.OneLabelFunctor.IsExchanged.precomp`: composites of commutative functors are
  commutative.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor LaxMonoidal OplaxMonoidal MonoidalCategory LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {C' : Type u₂} [Category.{v₂} C']
  [MonoidalCategory C'] {𝒳 : Type u₃} [Category.{v₃} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  (hP : HasTuples P) (F : OneLabelFunctor C P) (D : C' ⥤ C) [D.Monoidal]

attribute [local instance] isHomLift_map isStronglyCocartesian_fst isStronglyCocartesian_snd
  isStronglyCocartesian_mul

/-- **A monoidal functor followed by a monoidal functor to the objects over one label.** -/
def precomp : OneLabelFunctor C' P where
  toFunctor := D ⋙ F.toFunctor
  isHomLift_map f := F.isHomLift_map (D.map f)
  pair V W := F.pair (D.obj V) (D.obj W)
  fst V W := F.fst (D.obj V) (D.obj W)
  snd V W := F.snd (D.obj V) (D.obj W)
  isStronglyCocartesian_fst V W := F.isStronglyCocartesian_fst _ _
  isStronglyCocartesian_snd V W := F.isStronglyCocartesian_snd _ _
  mul V W := F.mul (D.obj V) (D.obj W) ≫ F.toFunctor.map (μ D V W)
  isStronglyCocartesian_mul V W := by
    have : P.IsStronglyCocartesian (convolveSteps 1 ≫ 𝟙 (steps 1))
      (F.mul (D.obj V) (D.obj W) ≫ F.toFunctor.map (μ D V W)) := inferInstance
    rwa [Category.comp_id] at this
  mul_natural {V V' W W'} f g h hh h₁ h₂ := by
    have := F.mul_natural (D.map f) (D.map g) h h₁ h₂
    rw [reassoc_of% this]
    simp [← Functor.map_comp]
  mul_assoc {U V W T} a b l r ha hb hl hr hab l₁ l₂ r₁ r₂ := by
    obtain ⟨k, hk, k₁, k₂⟩ := exists_map_pair (F := F) hP (δ D U V) (𝟙 (D.obj W))
    obtain ⟨m, hm, m₁, m₂⟩ := exists_map_pair (F := F) hP (𝟙 (D.obj U)) (δ D V W)
    have h := F.mul_assoc a b (l ≫ k) (r ≫ m) hab
      (by rw [Category.assoc, k₁, reassoc_of% l₁]; simp [← Functor.map_comp])
      (by rw [Category.assoc, k₂, reassoc_of% l₂]; simp)
      (by rw [Category.assoc, m₁, reassoc_of% r₁]; simp)
      (by rw [Category.assoc, m₂, reassoc_of% r₂]; simp [← Functor.map_comp])
    rw [Category.assoc, Category.assoc, F.mul_natural _ _ m m₁ m₂,
      reassoc_of% (F.mul_natural _ _ k k₁ k₂)] at h
    have e : δ D U V ▷ D.obj W ≫ (α_ _ _ _).hom ≫ D.obj U ◁ μ D V W ≫ μ D U (V ⊗ W) =
        μ D (U ⊗ V) W ≫ D.map (α_ U V W).hom := by
      simp [← LaxMonoidal.associativity]
    simpa [← Functor.map_comp, e] using h =≫ F.toFunctor.map (D.obj U ◁ μ D V W ≫ μ D U (V ⊗ W))

variable {F} {D}

/-- The convolutions in both orders are compared by the images of one map. -/
theorem IsExchangedBy.precomp {V W : C'} {c : V ⊗ W ⟶ W ⊗ V}
    {d : D.obj V ⊗ D.obj W ⟶ D.obj W ⊗ D.obj V} (hd : F.IsExchangedBy d)
    (h : μ D V W ≫ D.map c = d ≫ μ D W V) : (F.precomp hP D).IsExchangedBy c := by
  intro s s₁ s₂
  obtain ⟨J, J', a, a', ρ, δ, ha, ha', hρ, hδ, e₁, e₂, e₃⟩ := hd s s₁ s₂
  have hδ' : P.IsStronglyCocartesian (mergeLabels 1 ≫ 𝟙 (steps 1))
    (δ ≫ F.toFunctor.map (μ D V W)) := inferInstance
  rw [Category.comp_id] at hδ'
  refine ⟨J, J', a, a', ρ, δ ≫ F.toFunctor.map (μ D V W), ha, ha', hρ, hδ', e₁,
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₂), ?_⟩
  refine Eq.trans ?_ ((e₃ =≫ F.toFunctor.map (μ D W V)).trans (Category.assoc _ _ _))
  change a' ≫ (δ ≫ F.toFunctor.map (μ D V W)) ≫ F.toFunctor.map (D.map c) = _
  simp [← Functor.map_comp, h]

/-- **Composites of commutative functors are commutative.** -/
theorem IsExchanged.precomp [BraidedCategory C] [BraidedCategory C'] {D : C' ⥤ C} [D.Braided]
    (hF : F.IsExchanged) : (F.precomp hP D).IsExchanged := fun V W =>
  IsExchangedBy.precomp hP (hF (D.obj V) (D.obj W)) (LaxBraided.braided V W)

end SatakeTheory.OneLabelFunctor
