/-
The comparisons are natural, multiplicative and commute with each other.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.Presentation

/-!
# Compatibility of the two comparisons

For a presentation of the unit the comparisons `D ⊗ Q'' ⟶ S Q` and `W ⊗ D ⟶ S W''` are natural
for mates, multiplicative over tensor products, and the two ways from `(V ⊗ D) ⊗ W''` to
`S (V'' ⊗ W)` agree.

* `TensorCat.Presentation.right_naturality`, `TensorCat.Presentation.left_naturality`.
* `TensorCat.Presentation.right_tensor`, `TensorCat.Presentation.left_tensor`.
* `TensorCat.Presentation.left_right_square`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory ExactPairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

namespace Presentation

variable (A : Presentation k C)
  {W W' W'' V V' V'' : C} [ExactPairing W W'] [ExactPairing W' W''] [ExactPairing V V']
  [ExactPairing V' V''] {Z Z' Z₂ : C}

/-- The right comparison is natural for mates. -/
theorem right_naturality {f : V ⟶ W} {f' : W' ⟶ V'} {f'' : V'' ⟶ W''} (hf : AreMates f f')
    (hf' : AreMates f' f'') {t : (V ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)
    {t' : (W ⟶ Z') →ₗ[k] k} (ht' : IsSerreTrace t') :
    A.obj ◁ f'' ≫ A.right W W' W'' ht' = A.right V V' V'' ht ≫ ht.map ht' f := by
  rw [← cancel_epi (A.proj ▷ V''), ← whisker_exchange_assoc, A.proj_right, A.proj_right_assoc,
    ← IsSerreTrace.map_right_mate A.ht₀ hf hf', ← IsSerreTrace.map_comp,
    ← IsSerreTrace.map_comp]
  congr 1
  rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

/-- The left comparison is natural for mates. -/
theorem left_naturality {f : V ⟶ W} {f' : W' ⟶ V'} {f'' : V'' ⟶ W''} (hf : AreMates f f')
    (hf' : AreMates f' f'') {t : (V'' ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)
    {t' : (W'' ⟶ Z') →ₗ[k] k} (ht' : IsSerreTrace t') :
    f ▷ A.obj ≫ A.left W W' W'' ht' = A.left V V' V'' ht ≫ ht.map ht' f'' := by
  rw [← cancel_epi (V ◁ A.proj), whisker_exchange_assoc, A.proj_left, A.proj_left_assoc,
    ← IsSerreTrace.map_left_mate A.ht₀ hf hf', ← IsSerreTrace.map_comp,
    ← IsSerreTrace.map_comp]
  congr 1
  rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

/-- The right comparison of a tensor product. -/
theorem right_tensor {t : (W ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)
    {t₂ : (W ⊗ V ⟶ Z₂) →ₗ[k] k} (ht₂ : IsSerreTrace t₂) :
    A.right (W ⊗ V) (V' ⊗ W') (W'' ⊗ V'') ht₂ =
      (α_ A.obj W'' V'').inv ≫ A.right W W' W'' ht ▷ V'' ≫
        (ht.traceRight V V' V'').map ht₂ (𝟙 (W ⊗ V)) := by
  rw [← cancel_epi (A.proj ▷ (W'' ⊗ V'')), A.proj_right,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, A.proj_right,
    ← IsSerreTrace.map_whiskerRight (A.ht₀.traceRight W W' W'') ht V V' V'',
    ← IsSerreTrace.map_comp, ← cancel_epi (α_ A.Z₀ W'' V'').hom, Iso.hom_inv_id_assoc,
    ← IsSerreTrace.map_right_associator A.ht₀ W W' W'' V V' V'', ← IsSerreTrace.map_comp]
  congr 1
  monoidal

/-- The left comparison of a tensor product. -/
theorem left_tensor {t : (V'' ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)
    {t₂ : (W'' ⊗ V'' ⟶ Z₂) →ₗ[k] k} (ht₂ : IsSerreTrace t₂) :
    A.left (W ⊗ V) (V' ⊗ W') (W'' ⊗ V'') ht₂ =
      (α_ W V A.obj).hom ≫ W ◁ A.left V V' V'' ht ≫
        (ht.traceLeft W W' W'').map ht₂ (𝟙 (W'' ⊗ V'')) := by
  rw [← cancel_epi ((W ⊗ V) ◁ A.proj), A.proj_left,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, A.proj_left,
    ← IsSerreTrace.map_whiskerLeft (A.ht₀.traceLeft V V' V'') ht W W' W'',
    ← IsSerreTrace.map_comp, ← cancel_epi (α_ W V A.Z₀).inv, Iso.inv_hom_id_assoc,
    ← IsSerreTrace.map_left_associator A.ht₀ W W' W'' V V' V'', ← IsSerreTrace.map_comp]
  congr 1
  monoidal

/-- The two ways to the Serre object of a product of a left and a right factor agree. -/
theorem left_right_square {t : (V'' ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)
    {t' : (W ⟶ Z') →ₗ[k] k} (ht' : IsSerreTrace t')
    {t₂ : (V'' ⊗ W ⟶ Z₂) →ₗ[k] k} (ht₂ : IsSerreTrace t₂) :
    (α_ V A.obj W'').hom ≫ V ◁ A.right W W' W'' ht' ≫
        (ht'.traceLeft V V' V'').map ht₂ (𝟙 (V'' ⊗ W)) =
      A.left V V' V'' ht ▷ W'' ≫ (ht.traceRight W W' W'').map ht₂ (𝟙 (V'' ⊗ W)) := by
  have : Epi ((V ◁ A.proj) ▷ W'') := (tensorRight W'').map_epi (V ◁ A.proj)
  rw [← cancel_epi ((V ◁ A.proj) ▷ W''), associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, A.proj_right,
    ← IsSerreTrace.map_whiskerLeft (A.ht₀.traceRight W W' W'') ht' V V' V'',
    ← IsSerreTrace.map_comp, ← IsSerreTrace.map_mixed_associator A.ht₀ W W' W'' V V' V'',
    ← IsSerreTrace.map_comp, ← comp_whiskerRight_assoc, A.proj_left,
    ← IsSerreTrace.map_whiskerRight (A.ht₀.traceLeft V V' V'') ht W W' W'',
    ← IsSerreTrace.map_comp]
  congr 1
  monoidal

end Presentation

end TensorCat
