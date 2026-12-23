/-
Morphisms of Serre objects induced under partial traces.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.PartialTrace

/-!
# Serre objects and tensor products

With the Serre traces of `TensorCat.IsSerreTrace.traceRight` and
`TensorCat.IsSerreTrace.traceLeft`, whiskering, mates and associators of represented objects
induce whiskering, mates and associators of Serre objects.

* `TensorCat.IsSerreTrace.map_whiskerRight`, `TensorCat.IsSerreTrace.map_whiskerLeft`.
* `TensorCat.IsSerreTrace.map_right_mate`, `TensorCat.IsSerreTrace.map_left_mate`.
* `TensorCat.IsSerreTrace.map_right_associator`, `TensorCat.IsSerreTrace.map_left_associator`,
  `TensorCat.IsSerreTrace.map_mixed_associator`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory ExactPairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {P Z P' Z' : C} {t : (P ⟶ Z) →ₗ[k] k} {t' : (P' ⟶ Z') →ₗ[k] k}
  (ht : IsSerreTrace t) (ht' : IsSerreTrace t')
  (W W' W'' : C) [ExactPairing W W'] [ExactPairing W' W'']
  (V V' V'' : C) [ExactPairing V V'] [ExactPairing V' V'']

namespace IsSerreTrace

/-- Whiskering on the right induces whiskering by the double dual. -/
theorem map_whiskerRight (f : P ⟶ P') :
    (ht.traceRight W W' W'').map (ht'.traceRight W W' W'') (f ▷ W) = ht.map ht' f ▷ W'' := by
  refine (eq_map _ _ _ fun a => ?_).symm
  change t' (ptrRight W W' W'' (a ≫ _)) = t (ptrRight W W' W'' (_ ≫ a))
  rw [ptrRight_comp_whiskerRight, map_spec, ptrRight_whiskerRight_comp]

/-- Whiskering on the left by a double dual induces whiskering. -/
theorem map_whiskerLeft (f : P ⟶ P') :
    (ht.traceLeft W W' W'').map (ht'.traceLeft W W' W'') (W'' ◁ f) = W ◁ ht.map ht' f := by
  refine (eq_map _ _ _ fun a => ?_).symm
  change t' (ptrLeft W W' W'' (a ≫ _)) = t (ptrLeft W W' W'' (_ ≫ a))
  rw [ptrLeft_comp_whiskerLeft, map_spec, ptrLeft_whiskerLeft_comp]

variable {W W' W'' V V' V''} {f : V ⟶ W} {f' : W' ⟶ V'} {f'' : V'' ⟶ W''}

/-- A morphism in the right factor induces the mate of its mate. -/
theorem map_right_mate (hf : AreMates f f') (hf' : AreMates f' f'') :
    (ht.traceRight V V' V'').map (ht.traceRight W W' W'') (P ◁ f) = Z ◁ f'' := by
  refine (eq_map _ _ _ fun a => ?_).symm
  change t (ptrRight W W' W'' (a ≫ _)) = t (ptrRight V V' V'' (_ ≫ a))
  rw [ptrRight_mate hf hf']

/-- The mate of a mate in the left factor induces the morphism. -/
theorem map_left_mate (hf : AreMates f f') (hf' : AreMates f' f'') :
    (ht.traceLeft V V' V'').map (ht.traceLeft W W' W'') (f'' ▷ P) = f ▷ Z := by
  refine (eq_map _ _ _ fun a => ?_).symm
  change t (ptrLeft W W' W'' (a ≫ _)) = t (ptrLeft V V' V'' (_ ≫ a))
  rw [ptrLeft_mate hf hf']

variable (W W' W'' V V' V'')

/-- The associator induces the associator of the double duals. -/
theorem map_right_associator :
    ((ht.traceRight W W' W'').traceRight V V' V'').map
        (ht.traceRight (W ⊗ V) (V' ⊗ W') (W'' ⊗ V'')) (α_ P W V).hom =
      (α_ Z W'' V'').hom := by
  refine (eq_map _ _ _ fun a => ?_).symm
  change t (ptrRight (W ⊗ V) (V' ⊗ W') (W'' ⊗ V'') (a ≫ _)) =
    t (ptrRight W W' W'' (ptrRight V V' V'' (_ ≫ a)))
  rw [ptrRight_tensor]
  simp

/-- The associator of double duals in the left factor induces the associator. -/
theorem map_left_associator :
    ((ht.traceLeft V V' V'').traceLeft W W' W'').map
        (ht.traceLeft (W ⊗ V) (V' ⊗ W') (W'' ⊗ V'')) (α_ W'' V'' P).inv =
      (α_ W V Z).inv := by
  refine (eq_map _ _ _ fun a => ?_).symm
  change t (ptrLeft (W ⊗ V) (V' ⊗ W') (W'' ⊗ V'') (a ≫ _)) =
    t (ptrLeft V V' V'' (ptrLeft W W' W'' (_ ≫ a)))
  rw [ptrLeft_tensor]
  simp

/-- The associator between the left and the right factor induces the associator. -/
theorem map_mixed_associator :
    ((ht.traceLeft V V' V'').traceRight W W' W'').map
        ((ht.traceRight W W' W'').traceLeft V V' V'') (α_ V'' P W).hom =
      (α_ V Z W'').hom := by
  refine (eq_map _ _ _ fun a => ?_).symm
  change t (ptrRight W W' W'' (ptrLeft V V' V'' (a ≫ _))) =
    t (ptrLeft V V' V'' (ptrRight W W' W'' (_ ≫ a)))
  rw [ptrLeft_ptrRight]
  simp

end IsSerreTrace

end TensorCat
