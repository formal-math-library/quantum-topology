import Canon.Lemmas.StringNet.ListMap

/-!
# Relabelling tensor products of lists

A tool for comparing coloured graphs dual to two cell decompositions of a surface. The tensor
product of a family of objects along a list only depends on the objects at the members of the
list: `StringNet.listObj_eq_of_map` is the equality of the tensor products along a list and along
its image under a function, for two families that agree along the function, and
`StringNet.listMap_comp_eqToHom` says that tensor products of morphisms are compatible with
it.
-/

universe v u w

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Relabel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L L' : Type w}

/-- The morphism of an equality of two tensor products is the tensor product of the morphisms
of the equalities of the factors. -/
theorem eqToHom_tensorObj {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') :
    eqToHom (congrArg₂ (fun A B : C => A ⊗ B) hX hY) = eqToHom hX ⊗ₘ eqToHom hY := by
  subst hX hY
  simp

/-- The tensor product of a family of objects along a list is the tensor product of a second
family along the image of the list under a function, when the two families agree along the
function. -/
theorem listObj_eq_of_map {P' : L' → C} {P : L → C} {ι : L' → L} (hP : ∀ x, P' x = P (ι x)) :
    ∀ {W' : List L'} {W : List L}, W'.map ι = W → listObj P' W' = listObj P W
  | [], _, rfl => rfl
  | x :: _, _, rfl => congrArg₂ (fun A B : C => A ⊗ B) (hP x) (listObj_eq_of_map hP rfl)

/-- Tensor products of morphisms along a list and along its image under a function are
compatible with the equalities of the tensor products of their sources and of their targets. -/
theorem listMap_comp_eqToHom {P' Q' : L' → C} {P Q : L → C} {ι : L' → L}
    (hP : ∀ x, P' x = P (ι x)) (hQ : ∀ x, Q' x = Q (ι x)) (G' : ∀ x, P' x ⟶ Q' x)
    (G : ∀ y, P y ⟶ Q y) (hG : ∀ x, G' x ≫ eqToHom (hQ x) = eqToHom (hP x) ≫ G (ι x))
    {W' : List L'} {W : List L} (hW : W'.map ι = W) :
    listMap G' W' ≫ eqToHom (listObj_eq_of_map hQ hW) =
      eqToHom (listObj_eq_of_map hP hW) ≫ listMap G W := by
  subst hW
  induction W' with
  | nil => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | cons x W' ih =>
    change (G' x ⊗ₘ listMap G' W') ≫
        eqToHom (congrArg₂ (fun A B : C => A ⊗ B) (hQ x) (listObj_eq_of_map hQ rfl)) =
      eqToHom (congrArg₂ (fun A B : C => A ⊗ B) (hP x) (listObj_eq_of_map hP rfl)) ≫
        (G (ι x) ⊗ₘ listMap G (W'.map ι))
    rw [eqToHom_tensorObj (hQ x) (listObj_eq_of_map hQ rfl),
      eqToHom_tensorObj (hP x) (listObj_eq_of_map hP rfl), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, hG x, ih]

end Relabel

end StringNet
