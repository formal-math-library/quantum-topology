/-
Figures of disjoint unions.
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Published5.SphereSum.Balls

/-!
# Figures of disjoint unions

A figure of a disjoint union of two manifolds with a given part in each of them.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric Module
open scoped Manifold ContDiff

namespace Published5.IsSphereSum

open RibbonGraphB AlgebraicTopology

section Sum

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₁ M₂]
  [IsManifold I₁ ∞ M₂] {o₂ : Manifold.Orientation I₁ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I₁ ∞ M₁] [IsManifold I₁ ∞ M₂]
  [IsManifold I ∞ M] in
/-- The part of a figure of a disjoint union outside two sets. -/
theorem outside_sum {F₁ : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((unitSquare → M₁) × Arrow C)}
    {F₂ : Set (Σ x : M₂, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((unitSquare → M₂) × Arrow C)} {K₁ : Set M₁} {K₂ : Set M₂} {j : M₁ ⊕ M₂ → M} :
    outside I (outside I₁ F₁ ∅ Sum.inl ⊔ outside I₁ F₂ ∅ Sum.inr)
        (Sum.inl '' K₁ ∪ Sum.inr '' K₂) j =
      outside I F₁ K₁ (j ∘ Sum.inl) ⊔ outside I F₂ K₂ (j ∘ Sum.inr) := by
  have hl : ∀ x, mfderiv I₁ I₁ (Sum.inl : M₁ → M₁ ⊕ M₂) x = .id ℝ _ := fun x =>
    (Manifold.mfderiv_inl_comp (M' := M₂) id x).trans mfderiv_id
  have hr : ∀ x, mfderiv I₁ I₁ (Sum.inr : M₂ → M₁ ⊕ M₂) x = .id ℝ _ := fun x =>
    (Manifold.mfderiv_inr_comp (M := M₁) id x).trans mfderiv_id
  have el : ∀ z : Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C,
      (⟨(j ∘ Sum.inl) z.1, mfderiv I₁ I (j ∘ Sum.inl) z.1 z.2.1,
        mfderiv I₁ I (j ∘ Sum.inl) z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × C) =
      ⟨j (Sum.inl z.1), mfderiv I₁ I j (Sum.inl z.1) (mfderiv I₁ I₁ Sum.inl z.1 z.2.1),
        mfderiv I₁ I j (Sum.inl z.1) (mfderiv I₁ I₁ Sum.inl z.1 z.2.2.1), z.2.2.2⟩ := fun z => by
    rw [Manifold.mfderiv_comp_inl, hl]
    rfl
  have er : ∀ z : Σ x : M₂, TangentSpace I₁ x × TangentSpace I₁ x × C,
      (⟨(j ∘ Sum.inr) z.1, mfderiv I₁ I (j ∘ Sum.inr) z.1 z.2.1,
        mfderiv I₁ I (j ∘ Sum.inr) z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × C) =
      ⟨j (Sum.inr z.1), mfderiv I₁ I j (Sum.inr z.1) (mfderiv I₁ I₁ Sum.inr z.1 z.2.1),
        mfderiv I₁ I j (Sum.inr z.1) (mfderiv I₁ I₁ Sum.inr z.1 z.2.2.1), z.2.2.2⟩ := fun z => by
    rw [Manifold.mfderiv_comp_inr, hr]
    rfl
  have hlK : ∀ x, Sum.inl x ∈ Sum.inl '' K₁ ∪ Sum.inr '' K₂ ↔ x ∈ K₁ := fun x => by simp
  have hrK : ∀ x, Sum.inr x ∈ Sum.inl '' K₁ ∪ Sum.inr '' K₂ ↔ x ∈ K₂ := fun x => by simp
  have dl : ∀ w : unitSquare → M₁, Disjoint (range (Sum.inl ∘ w)) (Sum.inl '' K₁ ∪ Sum.inr '' K₂) ↔
      Disjoint (range w) K₁ := fun w => by
    simp only [disjoint_left, forall_mem_range, Function.comp_apply, hlK]
  have dr : ∀ w : unitSquare → M₂, Disjoint (range (Sum.inr ∘ w)) (Sum.inl '' K₁ ∪ Sum.inr '' K₂) ↔
      Disjoint (range w) K₂ := fun w => by
    simp only [disjoint_left, forall_mem_range, Function.comp_apply, hrK]
  refine Prod.ext (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨⟨z, ⟨hz, -⟩, rfl⟩ | ⟨z, ⟨hz, -⟩, rfl⟩, hK⟩, rfl⟩
    · exact Or.inl ⟨z, ⟨hz, fun h => hK ((hlK _).2 h)⟩, el z⟩
    · exact Or.inr ⟨z, ⟨hz, fun h => hK ((hrK _).2 h)⟩, er z⟩
  · rintro _ (⟨z, ⟨hz, hK⟩, rfl⟩ | ⟨z, ⟨hz, hK⟩, rfl⟩)
    · exact ⟨_, ⟨Or.inl ⟨z, ⟨hz, notMem_empty _⟩, rfl⟩, fun h => hK ((hlK _).1 h)⟩, (el z).symm⟩
    · exact ⟨_, ⟨Or.inr ⟨z, ⟨hz, notMem_empty _⟩, rfl⟩, fun h => hK ((hrK _).1 h)⟩, (er z).symm⟩
  · rintro _ ⟨_, ⟨⟨w, ⟨hw, -⟩, rfl⟩ | ⟨w, ⟨hw, -⟩, rfl⟩, hK⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw, (dl _).1 hK⟩, rfl⟩
    · exact Or.inr ⟨w, ⟨hw, (dr _).1 hK⟩, rfl⟩
  · rintro _ (⟨w, ⟨hw, hK⟩, rfl⟩ | ⟨w, ⟨hw, hK⟩, rfl⟩)
    · exact ⟨_, ⟨Or.inl ⟨w, ⟨hw, disjoint_empty _⟩, rfl⟩, (dl _).2 hK⟩, rfl⟩
    · exact ⟨_, ⟨Or.inr ⟨w, ⟨hw, disjoint_empty _⟩, rfl⟩, (dr _).2 hK⟩, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I₁ ∞ M₁] [IsManifold I₁ ∞ M₂] in
/-- The two parts of a figure of a disjoint union lie in different manifolds. -/
theorem disjoint_points_outside_inr (F : Set (Σ x : M₂, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
    Set ((unitSquare → M₂) × Arrow C)) :
    Disjoint (points (outside I₁ F ∅ (Sum.inr : M₂ → M₁ ⊕ M₂))) (range Sum.inl) := by
  rw [disjoint_left]
  rintro _ (⟨_, ⟨z, -, rfl⟩, rfl⟩ | h) ⟨x, hx⟩
  · exact Sum.inl_ne_inr hx
  · obtain ⟨_, ⟨w, -, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 h
    exact Sum.inl_ne_inr hx

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I₁ ∞ M₁] [IsManifold I₁ ∞ M₂] in
/-- The two parts of a figure of a disjoint union lie in different manifolds. -/
theorem disjoint_points_outside_inl (F : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
    Set ((unitSquare → M₁) × Arrow C)) :
    Disjoint (points (outside I₁ F ∅ (Sum.inl : M₁ → M₁ ⊕ M₂))) (range Sum.inr) := by
  rw [disjoint_left]
  rintro _ (⟨_, ⟨z, -, rfl⟩, rfl⟩ | h) ⟨x, hx⟩
  · exact Sum.inr_ne_inl hx
  · obtain ⟨_, ⟨w, -, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 h
    exact Sum.inr_ne_inl hx

/-- The points of a graph of a disjoint union with a given part in each of the two manifolds. -/
theorem preimage_support {T₁ : InManifold C o₁} {T₂ : InManifold C o₂}
    {T' : InManifold C (o₁.sum o₂)}
    (h : T'.figure = outside I₁ T₁.figure ∅ Sum.inl ⊔ outside I₁ T₂.figure ∅ Sum.inr) :
    Sum.inl ⁻¹' T'.support = T₁.support ∧ Sum.inr ⁻¹' T'.support = T₂.support := by
  refine ⟨ext fun x => ?_, ext fun x => ?_⟩
  · rw [T'.support_eq_figure, T₁.support_eq_figure]
    have := mem_points_outside_sup (I := I₁) Sum.inl_injective T₁.figure
      (disjoint_points_outside_inr T₂.figure) x
    rwa [← h] at this
  · rw [T'.support_eq_figure, T₂.support_eq_figure]
    have := mem_points_outside_sup (I := I₁) Sum.inr_injective T₂.figure
      (disjoint_points_outside_inl T₁.figure) x
    rwa [sup_comm, ← h] at this

end Sum

end Published5.IsSphereSum
