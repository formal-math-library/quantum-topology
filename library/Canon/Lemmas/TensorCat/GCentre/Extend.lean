import Canon.Lemmas.Semisimple.Completeness
import Canon.TensorCat.GFusion

/-!
# Natural families on one component of a grading

* `Grading.exists_natural_extension`: a family `β W : V ⊗ W ⟶ V' ⊗ W` natural in the objects `W`
  of one component extends to a family natural in all objects, which reads a morphism into or out
  of an object through its part of that degree.
* `Grading.IsRepresentativeSimples.nonempty_decomposition`,
  `Grading.IsRepresentativeSimples.homOrthogonal`: a representative family of simple objects in
  the vocabulary of finite direct sum decompositions.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  (γ : Grading G C)

/-- A family natural on one component extends to a family natural on the whole category. -/
theorem exists_natural_extension [MonoidalPreadditive C] {g : G} {V V' : C}
    (β : ∀ W, γ.component g W → (V ⊗ W ⟶ V' ⊗ W))
    (hβ : ∀ {W W'} (hW : γ.component g W) (hW' : γ.component g W') (f : W ⟶ W'),
      V ◁ f ≫ β W' hW' = β W hW ≫ V' ◁ f) :
    ∃ β' : ∀ W, V ⊗ W ⟶ V' ⊗ W,
      (∀ {W W'} (f : W ⟶ W'), V ◁ f ≫ β' W' = β' W ≫ V' ◁ f) ∧
        ∀ W (hW : γ.component g W), β' W = β W hW := by
  classical
  choose n d Y b hY hb he using γ.exists_decomposition
  have e := he
  let q : ∀ W i, W ⟶ Y W i := fun W i => (e W).some.hom ≫ (b W).π i
  let j : ∀ W i, Y W i ⟶ W := fun W i => (b W).ι i ≫ (e W).some.inv
  have tot : ∀ W, ∑ i, q W i ≫ j W i = 𝟙 W := fun W => by
    calc ∑ i, q W i ≫ j W i
        = (e W).some.hom ≫ (∑ i, (b W).π i ≫ (b W).ι i) ≫ (e W).some.inv := by
          simp [q, j, Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 W := by rw [IsBilimit.total (hb W).some]; simp
  let β' : ∀ W, V ⊗ W ⟶ V' ⊗ W := fun W => ∑ i,
    if h : d W i = g then V ◁ q W i ≫ β (Y W i) (h ▸ hY W i) ≫ V' ◁ j W i else 0
  have hout : ∀ (W : C) {Z : C} (hZ : γ.component g Z) (f : W ⟶ Z),
      β' W ≫ V' ◁ f = V ◁ f ≫ β Z hZ := by
    intro W Z hZ f
    calc β' W ≫ V' ◁ f = ∑ i, V ◁ (q W i ≫ j W i ≫ f) ≫ β Z hZ := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : d W i = g
          · rw [dif_pos h, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
              ← hβ _ hZ, ← MonoidalCategory.whiskerLeft_comp_assoc]
          · rw [dif_neg h, zero_comp, γ.eq_zero_of_ne h (hY W i) hZ (j W i ≫ f), comp_zero,
              MonoidalPreadditive.whiskerLeft_zero, zero_comp]
      _ = V ◁ f ≫ β Z hZ := by
          rw [← Preadditive.sum_comp, ← whiskerLeft_sum]
          simp only [← Category.assoc, ← Preadditive.sum_comp, tot, Category.id_comp]
  have hoff : ∀ (W : C) {c : G} {Z : C}, c ≠ g → γ.component c Z → ∀ f : W ⟶ Z,
      β' W ≫ V' ◁ f = 0 := by
    intro W c Z hc hZ f
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : d W i = g
    · rw [dif_pos h, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        γ.eq_zero_of_ne (by rw [h]; exact Ne.symm hc) (hY W i) hZ (j W i ≫ f),
        MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero]
    · rw [dif_neg h, zero_comp]
  refine ⟨β', fun {W W'} f => ?_, fun W hW => ?_⟩
  · have hr : β' W ≫ V' ◁ f = ∑ i, (β' W ≫ V' ◁ (f ≫ q W' i)) ≫ V' ◁ j W' i := by
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← whiskerLeft_sum,
        ← Preadditive.comp_sum, tot, Category.comp_id]
    rw [hr]
    change V ◁ f ≫ (∑ i, _) = _
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : d W' i = g
    · rw [dif_pos h, hout W (h ▸ hY W' i) (f ≫ q W' i)]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, q]
    · rw [dif_neg h, comp_zero, hoff W h (hY W' i) (f ≫ q W' i), zero_comp]
  · simpa using hout W hW (𝟙 W)

section Representatives

variable {k : Type w} [Field k] [Linear k C] {γ} {g : G} {n : ℕ} {S : Fin n → C}

/-- An object of a component is a finite direct sum of members of a representative family. -/
theorem IsRepresentativeSimples.nonempty_decomposition (h : γ.IsRepresentativeSimples k g S)
    {X : C} (hX : γ.component g X) : Nonempty (Decomposition S X) := by
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_decomposition X hX
  refine ⟨⟨m, s, fun a => b.ι a ≫ e.inv, fun a => e.hom ≫ b.π a, fun a => ?_,
    fun a a' ha => ?_, ?_⟩⟩
  · simp
  · simp [bicone_ι_π_ne b ha]
  · calc ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv
        = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 X := by rw [IsBilimit.total hb]; simp

/-- A representative family is Hom-orthogonal. -/
theorem IsRepresentativeSimples.homOrthogonal (h : γ.IsRepresentativeSimples k g S) :
    HomOrthogonal S := fun i j hij =>
  ⟨fun a b => (h.eq_zero i j hij a).trans (h.eq_zero i j hij b).symm⟩

end Representatives

end TensorCat.Grading
