import Canon.Lemmas.ModularExtension.ChargedTruncation.TruncationBasic
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The category cut out by a truncation

In an idempotent complete braided category the objects on which the two projectors of a
truncation add up to the identity form a category, `D ⊕ X`.  A chosen image of the sum of the
projectors cuts any object down to one of them; the tensor product of the cut category is the cut
tensor product.

* `HigherFusion.Truncation.cut`: the sum of the two projectors.
* `HigherFusion.Truncation.Cut`: the cut category.
* `HigherFusion.Truncation.cutObj`, with `cutι` and `cutρ`: cutting down an object.
* `HigherFusion.Truncation.cutTensor`, `cutTensorHom`, `cutUnit`: the cut tensor product.
* `HigherFusion.Truncation.cut_tensor_left`, `cut_tensor_right`: cutting commutes with `D`.
* `HigherFusion.Truncation.exists_parts`: an object of the cut category is split into its parts.
-/

universe v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)

/-- The projector to `D ⊕ X`. -/
def cut : 𝟭 Z ⟶ 𝟭 Z :=
  T.d + T.x

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The components of the projector to `D ⊕ X`. -/
theorem cut_app (a : Z) : T.cut.app a = T.d.app a + T.x.app a :=
  rfl

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projector to `X`, followed by the one to `D`, is zero. -/
theorem x_comp_d (a : Z) : T.x.app a ≫ T.d.app a = 0 :=
  (app_comp T.d (T.x.app a)).trans (T.d_comp_x a)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projector to `D ⊕ X` is idempotent. -/
theorem cut_comp_cut (a : Z) : T.cut.app a ≫ T.cut.app a = T.cut.app a := by
  simp [cut_app, T.d_comp_d, T.x_comp_x, T.d_comp_x, T.x_comp_d]

/-- The objects of `D ⊕ X`. -/
def inCut : ObjectProperty Z := fun a => T.cut.app a = 𝟙 a

/-- The category cut out by the truncation. -/
abbrev Cut : Type u :=
  T.inCut.FullSubcategory

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The objects of `D` are in the cut category. -/
theorem inCut_of_inD {a : Z} (ha : T.inD a) : T.inCut a := by
  have hx : T.x.app a = 0 := by
    have h := T.d_comp_x a
    rw [ha] at h
    exact (Category.id_comp _).symm.trans h
  unfold inCut
  rw [cut_app, hx, ha, add_zero]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The objects of `X` are in the cut category. -/
theorem inCut_of_inX {a : Z} (ha : T.inX a) : T.inCut a := by
  have hd : T.d.app a = 0 := by
    have h := T.d_comp_x a
    rw [ha] at h
    exact (Category.comp_id _).symm.trans h
  unfold inCut
  rw [cut_app, hd, ha, zero_add]

/-- The unit of the cut category. -/
def cutUnit : T.Cut :=
  ⟨𝟙_ Z, T.inCut_of_inD T.d_unit⟩

omit [BraidedCategory Z] in
/-- Cutting commutes with an object of `D` on the left. -/
theorem cut_tensor_left {e : Z} (he : T.inD e) (v : Z) :
    T.cut.app (e ⊗ v) = e ◁ T.cut.app v := by
  have h1 := T.whiskerRight_d_comp_d e v
  have h2 := T.whiskerRight_d_comp_x e v
  unfold inD at he
  rw [he] at h1 h2
  simp only [Functor.id_obj, id_whiskerRight, Category.id_comp, id_tensorHom] at h1 h2
  simp only [Functor.id_obj, cut_app, MonoidalPreadditive.whiskerLeft_add, h1, h2]

/-- Cutting commutes with an object of `D` on the right. -/
theorem cut_tensor_right {e : Z} (he : T.inD e) (v : Z) :
    T.cut.app (v ⊗ e) = T.cut.app v ▷ e := by
  rw [← cancel_mono (β_ v e).hom, ← app_comp, T.cut_tensor_left he]
  exact (BraidedCategory.braiding_naturality_left (T.cut.app v) e).symm

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- On two objects of `X` cutting is the projector to `D`. -/
theorem cut_tensor_inX {a b : Z} (ha : T.inX a) (hb : T.inX b) :
    T.cut.app (a ⊗ b) = T.d.app (a ⊗ b) := by
  have h := T.x_tensor_comp_x a b
  rw [ha, hb] at h
  simp only [Functor.id_obj, id_tensorHom_id, Category.id_comp] at h
  rw [cut_app, h, add_zero]

variable [IsIdempotentComplete Z]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- An object of the cut category is the sum of an object of `D` and one of `X`. -/
theorem exists_parts {a : Z} (ha : T.inCut a) :
    ∃ (a₀ a₁ : Z) (i₀ : a₀ ⟶ a) (r₀ : a ⟶ a₀) (i₁ : a₁ ⟶ a) (r₁ : a ⟶ a₁),
      T.inD a₀ ∧ T.inX a₁ ∧ r₀ ≫ i₀ + r₁ ≫ i₁ = 𝟙 a := by
  obtain ⟨a₀, i₀, r₀, h₀, e₀⟩ := IsIdempotentComplete.idempotents_split a _ (T.d_comp_d a)
  obtain ⟨a₁, i₁, r₁, h₁, e₁⟩ := IsIdempotentComplete.idempotents_split a _ (T.x_comp_x a)
  refine ⟨a₀, a₁, i₀, r₀, i₁, r₁, ?_, ?_, by rw [e₀, e₁]; exact ha⟩
  · calc T.d.app a₀ = (T.d.app a₀ ≫ i₀) ≫ r₀ := by
          exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h₀.symm).trans
            (Category.assoc _ _ _).symm)
      _ = i₀ ≫ (r₀ ≫ i₀) ≫ r₀ := by rw [← app_comp, e₀, Category.assoc]
      _ = 𝟙 a₀ := by simp [h₀]
  · calc T.x.app a₁ = (T.x.app a₁ ≫ i₁) ≫ r₁ := by
          exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h₁.symm).trans
            (Category.assoc _ _ _).symm)
      _ = i₁ ≫ (r₁ ≫ i₁) ≫ r₁ := by rw [← app_comp, e₁, Category.assoc]
      _ = 𝟙 a₁ := by simp [h₁]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- Cutting down an object: the projector splits through the cut category. -/
theorem exists_cutObj (a : Z) :
    ∃ (c : T.Cut) (i : c.obj ⟶ a) (r : a ⟶ c.obj), i ≫ r = 𝟙 c.obj ∧ r ≫ i = T.cut.app a := by
  obtain ⟨c, i, r, h, e⟩ := IsIdempotentComplete.idempotents_split a _ (T.cut_comp_cut a)
  refine ⟨⟨c, ?_⟩, i, r, h, e⟩
  calc T.cut.app c = (T.cut.app c ≫ i) ≫ r := by
        exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h.symm).trans
          (Category.assoc _ _ _).symm)
    _ = i ≫ (r ≫ i) ≫ r := by rw [← app_comp, e, Category.assoc]
    _ = 𝟙 c := by simp [h]

/-- An object cut down to the cut category. -/
noncomputable def cutObj (a : Z) : T.Cut :=
  (T.exists_cutObj a).choose

/-- The inclusion of the cut object. -/
noncomputable def cutι (a : Z) : (T.cutObj a).obj ⟶ a :=
  (T.exists_cutObj a).choose_spec.choose

/-- The projection to the cut object. -/
noncomputable def cutρ (a : Z) : a ⟶ (T.cutObj a).obj :=
  (T.exists_cutObj a).choose_spec.choose_spec.choose

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The inclusion followed by the projection is the identity. -/
@[reassoc (attr := simp)]
theorem cutι_ρ (a : Z) : T.cutι a ≫ T.cutρ a = 𝟙 (T.cutObj a).obj :=
  (T.exists_cutObj a).choose_spec.choose_spec.choose_spec.1

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projection followed by the inclusion is the projector. -/
@[reassoc (attr := simp)]
theorem cutρ_ι (a : Z) : T.cutρ a ≫ T.cutι a = T.cut.app a :=
  (T.exists_cutObj a).choose_spec.choose_spec.choose_spec.2

instance (a : Z) : IsSplitMono (T.cutι a) :=
  ⟨⟨⟨T.cutρ a, T.cutι_ρ a⟩⟩⟩

instance (a : Z) : IsSplitEpi (T.cutρ a) :=
  ⟨⟨⟨T.cutι a, T.cutι_ρ a⟩⟩⟩

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The inclusion absorbs the projector. -/
@[reassoc (attr := simp)]
theorem cutι_cut (a : Z) : T.cutι a ≫ T.cut.app a = T.cutι a := by
  rw [← cutρ_ι]
  exact T.cutι_ρ_assoc a (T.cutι a)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projection absorbs the projector. -/
@[reassoc (attr := simp)]
theorem cut_cutρ (a : Z) : T.cut.app a ≫ T.cutρ a = T.cutρ a := by
  rw [← cutρ_ι]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.cutι_ρ a)).trans (Category.comp_id _))

/-- The cut tensor product of two objects. -/
noncomputable def cutTensor (a b : T.Cut) : T.Cut :=
  T.cutObj (a.obj ⊗ b.obj)

/-- The cut tensor product of two morphisms. -/
noncomputable def cutTensorHom {a a' b b' : T.Cut} (g : a ⟶ a') (h : b ⟶ b') :
    T.cutTensor a b ⟶ T.cutTensor a' b' :=
  InducedCategory.homMk (T.cutι _ ≫ (g.hom ⊗ₘ h.hom) ≫ T.cutρ _)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The cut tensor product keeps identities. -/
theorem cutTensorHom_id (a b : T.Cut) : T.cutTensorHom (𝟙 a) (𝟙 b) = 𝟙 (T.cutTensor a b) :=
  InducedCategory.hom_ext (by simp [cutTensorHom, cutTensor])

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The cut tensor product keeps composition. -/
theorem cutTensorHom_comp {a a' a'' b b' b'' : T.Cut} (g : a ⟶ a') (g' : a' ⟶ a'') (h : b ⟶ b')
    (h' : b' ⟶ b'') :
    T.cutTensorHom (g ≫ g') (h ≫ h') = T.cutTensorHom g h ≫ T.cutTensorHom g' h' := by
  refine InducedCategory.hom_ext (Eq.symm ?_)
  change (T.cutι _ ≫ (g.hom ⊗ₘ h.hom) ≫ T.cutρ _) ≫ T.cutι _ ≫ (g'.hom ⊗ₘ h'.hom) ≫ T.cutρ _ =
    T.cutι _ ≫ ((g.hom ≫ g'.hom) ⊗ₘ (h.hom ≫ h'.hom)) ≫ T.cutρ _
  have e : T.cut.app _ ≫ (g'.hom ⊗ₘ h'.hom) ≫ T.cutρ _ = (g'.hom ⊗ₘ h'.hom) ≫ T.cutρ _ := by
    rw [← Category.assoc, ← app_comp]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (T.cut_cutρ _))
  simp only [Category.assoc, cutρ_ι_assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
  exact congrArg (fun m => T.cutι _ ≫ (g.hom ⊗ₘ h.hom) ≫ m) e

end Truncation

end HigherFusion
