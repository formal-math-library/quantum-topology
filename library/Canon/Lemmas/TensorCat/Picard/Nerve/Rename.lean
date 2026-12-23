/-
2-groups of bimodule categories with their objects named by another family.
-/
import Canon.TensorCat.Picard.BimodClass

/-!
# Naming the objects of a 2-group

* `TensorCat.BimodClass.rename S f hf`: the 2-group `S` with its objects named by the family `f`, in
  which every object occurs.
-/

noncomputable section

namespace TensorCat.BimodClass

open Function

universe w v u t s

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} (S : BimodClass.{w, v, u, t} k C)
  {O : Type s} (f : O → S.Obj) (hf : f.Surjective)

/-- The 2-group `S` with its objects named by a family `f` in which every object occurs, perhaps
several times. -/
def rename : BimodClass.{w, v, u, s} k C where
  Obj := O
  toBimod x := S.toBimod (f x)
  unit := surjInv hf S.unit
  unit_isEquivalent := by rw [surjInv_eq hf]; exact S.unit_isEquivalent
  IsHom := S.IsHom
  isEquivalence_of_isHom := S.isEquivalence_of_isHom
  isHom_id _ := S.isHom_id _
  isHom_comp := S.isHom_comp
  isHom_of_iso := S.isHom_of_iso
  isHom_inverse := S.isHom_inverse
  IsComposite := S.IsComposite
  exists_isComposite _ _ := hf.exists.1 (S.exists_isComposite _ _)
  exists_inverse_obj _ := by rw [surjInv_eq hf]; exact hf.exists.1 (S.exists_inverse_obj _)
  exists_leftUnit _ := by rw [surjInv_eq hf]; exact S.exists_leftUnit _
  exists_rightUnit _ := by rw [surjInv_eq hf]; exact S.exists_rightUnit _
  isComposite_postcomp := S.isComposite_postcomp
  isHom_of_isInduced := S.isHom_of_isInduced
  isHom_of_isAssociator := S.isHom_of_isAssociator

end TensorCat.BimodClass

end
