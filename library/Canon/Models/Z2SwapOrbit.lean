import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.TypeTags.Finite

namespace Canon.Models.Z2SwapOrbit

open CategoryTheory

/-- The action of `ℤ/2` on `Fin 3`: the generator swaps `0` and `1` and fixes `2`. -/
def swap (c : Multiplicative (ZMod 2)) (n : Fin 3) : Fin 3 :=
  if c = 1 then n else if n = 0 then 1 else if n = 1 then 0 else n

/-- `swap` is a left action. -/
theorem swap_mul : ∀ c c' n, swap (c * c') n = swap c (swap c' n) := by
  decide

/-- `swap` is a right action (`ℤ/2` is commutative). -/
theorem swap_mul_right : ∀ c c' n, swap (c * c') n = swap c' (swap c n) := by
  decide

/-- The unit acts on `Fin 3` by the identity. -/
theorem swap_one : ∀ n, swap 1 n = n := by
  decide

/-- The swap is an involution. -/
theorem swap_swap : ∀ c n, swap c (swap c n) = n := by
  decide

/-- Every element of `ℤ/2` is its own inverse. -/
theorem mul_self : ∀ c : Multiplicative (ZMod 2), c * c = 1 := by
  decide

/-- The diagonal action on pairs: the swap on both coordinates. -/
def act (c : Multiplicative (ZMod 2)) (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (swap c p.1, swap c p.2)

/-- The unit acts on pairs by the identity. -/
theorem act_one : ∀ p, act 1 p = p := by
  decide

/-- The diagonal action is an action. -/
theorem act_mul : ∀ c c' p, act (c * c') p = act c' (act c p) := by
  decide

/-- The objects of the action groupoid `(Fin 3 × Fin 3) // ℤ/2`. -/
def Obj : Type := Fin 3 × Fin 3

/-- The action groupoid of the diagonal action: a morphism `p ⟶ p'` is an element `c` of `ℤ/2`
with `act c p = p'`; composition multiplies the labels. -/
abbrev category : Category Obj where
  Hom p p' := {c : Multiplicative (ZMod 2) // act c p = p'}
  id p := ⟨1, act_one p⟩
  comp f g := ⟨f.1 * g.1, (act_mul _ _ _).trans ((congrArg (act g.1) f.2).trans g.2)⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- Two morphisms of the action groupoid with the same label are equal. -/
theorem hom_ext {p p' : Obj} (f g : @Quiver.Hom Obj category.toQuiver p p') (h : f.1 = g.1) :
    f = g :=
  Subtype.ext h

/-- The balancing morphism `(swap c m, n) ⟶ (m, swap c n)`, labelled `c`. -/
def balanceHom (m : Fin 3) (c : Multiplicative (ZMod 2)) (n : Fin 3) :
    @Quiver.Hom Obj category.toQuiver (swap c m, n) (m, swap c n) :=
  ⟨c, by simp only [act, swap_swap]⟩

/-- The inverse balancing morphism `(m, swap c n) ⟶ (swap c m, n)`, labelled `c`. -/
def balanceInv (m : Fin 3) (c : Multiplicative (ZMod 2)) (n : Fin 3) :
    @Quiver.Hom Obj category.toQuiver (m, swap c n) (swap c m, n) :=
  ⟨c, by simp only [act, swap_swap]⟩

/-- `ℤ/2` acts on the left of `Discrete (Fin 3)` by the swap (not freely: `2` is fixed). -/
abbrev swapAction : MonoidalCategory.MonoidalLeftAction (Discrete (Multiplicative (ZMod 2)))
    (Discrete (Fin 3)) where
  actionObj c d := ⟨swap c.as d.as⟩
  actionHomLeft f _ := Discrete.eqToHom (by rw [Discrete.eq_of_hom f])
  actionHomRight _ _ _ f := Discrete.eqToHom (by rw [Discrete.eq_of_hom f])
  actionAssocIso _ _ _ := Discrete.eqToIso (swap_mul _ _ _)
  actionUnitIso _ := Discrete.eqToIso (swap_one _)
  actionHom_def := by intros; exact Subsingleton.elim _ _
  actionHomRight_id := by intros; exact Subsingleton.elim _ _
  id_actionHomLeft := by intros; exact Subsingleton.elim _ _
  actionHom_comp := by intros; exact Subsingleton.elim _ _
  actionAssocIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  actionUnitIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  whiskerLeft_actionHomLeft := by intros; exact Subsingleton.elim _ _
  whiskerRight_actionHomLeft := by intros; exact Subsingleton.elim _ _
  associator_actionHom := by intros; exact Subsingleton.elim _ _
  leftUnitor_actionHom := by intros; exact Subsingleton.elim _ _
  rightUnitor_actionHom := by intros; exact Subsingleton.elim _ _

/-- `ℤ/2` acts on the right of `Discrete (Fin 3)` by the swap (not freely: `2` is fixed). -/
abbrev swapRightAction : MonoidalCategory.MonoidalRightAction (Discrete (Multiplicative (ZMod 2)))
    (Discrete (Fin 3)) where
  actionObj d c := ⟨swap c.as d.as⟩
  actionHomLeft f _ := Discrete.eqToHom (by rw [Discrete.eq_of_hom f])
  actionHomRight _ _ _ f := Discrete.eqToHom (by rw [Discrete.eq_of_hom f])
  actionAssocIso _ _ _ := Discrete.eqToIso (swap_mul_right _ _ _)
  actionUnitIso _ := Discrete.eqToIso (swap_one _)
  actionHom_def := by intros; exact Subsingleton.elim _ _
  actionHomRight_id := by intros; exact Subsingleton.elim _ _
  id_actionHomLeft := by intros; exact Subsingleton.elim _ _
  actionHom_comp := by intros; exact Subsingleton.elim _ _
  actionAssocIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  actionUnitIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  actionHomRight_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_actionHomLeft := by intros; exact Subsingleton.elim _ _
  actionHom_associator := by intros; exact Subsingleton.elim _ _
  actionHom_leftUnitor := by intros; exact Subsingleton.elim _ _
  actionHom_rightUnitor := by intros; exact Subsingleton.elim _ _

/-- A functor of `Discrete (Fin 3)` that commutes with the swap on objects is `ℤ/2`-linear. -/
abbrev swapRightLinear (Φ : Discrete (Fin 3) ⥤ Discrete (Fin 3))
    (h : ∀ (d : Discrete (Fin 3)) (c : Multiplicative (ZMod 2)),
      swap c (Φ.obj d).as = (Φ.obj ⟨swap c d.as⟩).as) :
    letI := swapRightAction
    Φ.RightLinear (Discrete (Multiplicative (ZMod 2))) :=
  letI := swapRightAction
  { μᵣ d c := Discrete.eqToHom (h d c.as)
    μᵣ_naturality_right := by intros; exact Subsingleton.elim _ _
    μᵣ_naturality_left := by intros; exact Subsingleton.elim _ _
    μᵣ_associativity := by intros; exact Subsingleton.elim _ _
    μᵣ_unitality := by intros; exact Subsingleton.elim _ _
    δᵣ d c := Discrete.eqToHom (h d c.as).symm
    δᵣ_naturality_right := by intros; exact Subsingleton.elim _ _
    δᵣ_naturality_left := by intros; exact Subsingleton.elim _ _
    δᵣ_associativity := by intros; exact Subsingleton.elim _ _
    δᵣ_unitality_inv := by intros; exact Subsingleton.elim _ _
    μᵣ_comp_δᵣ := by intros; exact Subsingleton.elim _ _
    δᵣ_comp_μᵣ := by intros; exact Subsingleton.elim _ _ }

/-- The generator of `ℤ/2` fixes `(2, 2)`. -/
theorem act_gen_two_two : act (Multiplicative.ofAdd 1) (2, 2) = (2, 2) := by
  decide

/-- The generator is not the unit of `ℤ/2`. -/
theorem gen_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  decide

end Canon.Models.Z2SwapOrbit
