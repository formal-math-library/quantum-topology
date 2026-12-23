import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Basic

/-!
# Nonzero morphisms from tensor products of values

A nonzero morphism from a tensor product of values of two functors on fusion categories gives one
from a tensor product of values of simple objects.
-/

universe w v u u₁ u₂

open CategoryTheory MonoidalCategory Limits

namespace TensorCat

variable (k : Type w) [Field k] {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [IsFusion k A] {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [IsFusion k B] {Q : Type u} [Category.{v} Q] [Preadditive Q]
  [MonoidalCategory Q] [MonoidalPreadditive Q]

include k in
/-- A nonzero morphism from a tensor product of values gives one from values of simple objects. -/
theorem exists_simple_hom_tensor_ne_zero (F : A ⥤ Q) [F.Additive] (G : B ⥤ Q) [G.Additive] {a : A}
    {b : B} {N : Q} (f : F.obj a ⊗ G.obj b ⟶ N) (hf : f ≠ 0) :
    ∃ (a' : A) (b' : B) (f' : F.obj a' ⊗ G.obj b' ⟶ N), Simple a' ∧ Simple b' ∧ f' ≠ 0 := by
  obtain ⟨n, S, s, hS, ⟨hs⟩, ⟨i⟩⟩ := exists_bicone_simple k a
  obtain ⟨m, T, t, hT, ⟨ht⟩, ⟨j⟩⟩ := exists_bicone_simple k b
  by_contra! h
  refine hf ((cancel_epi (F.map i.inv ⊗ₘ G.map j.inv)).1 ?_)
  generalize (F.map i.inv ⊗ₘ G.map j.inv) ≫ f = g
  have h₁ (x : Fin n) (y : Fin m) : (F.map (s.ι x) ⊗ₘ G.map (t.ι y)) ≫ g = 0 :=
    h _ _ _ (hS x) (hT y)
  rw [comp_zero, ← Category.id_comp g, ← id_tensorHom_id, ← F.map_id, ← G.map_id,
    ← IsBilimit.total hs, ← IsBilimit.total ht, F.map_sum, G.map_sum, sum_tensor,
    Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [tensor_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [F.map_comp, G.map_comp, ← tensorHom_comp_tensorHom, Category.assoc, h₁, comp_zero]

end TensorCat
