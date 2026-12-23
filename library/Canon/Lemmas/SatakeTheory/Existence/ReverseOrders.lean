import Canon.Lemmas.SatakeTheory.Existence.JoinOperations

/-!
# Turning round the orders of operations

An operation of the factorisation operad orders its inputs at every cluster of its output.
Turning all these orders round is a functor from the category of operators to itself, its own
inverse, which changes neither positions nor labels.  It fixes the operations without steps in
order and takes a join of steps in one order to the join in the opposite order.

## Main definitions and results

* `SatakeTheory.reverseOrders`: the functor.
* `SatakeTheory.reverseOrders_map_eq`: operations that compare no inputs are fixed.
* `SatakeTheory.reverseOrders_joinSteps`: joins are taken to joins in the opposite order.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- The operation with all its orders turned round. -/
def reverseHom {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) : X ⟶ Y where
  index := Hom.index f
  label := Hom.label f
  reflects := Hom.reflects f
  isHecke_eq_false := Hom.isHecke_eq_false f
  exists_eq_label := Hom.exists_eq_label f
  before b j a a' := Hom.before f b j a' a
  before_congr b j j' h := by rw [Hom.before_congr f b j j' h]
  meets_of_before b j a a' h := (Hom.meets_of_before f b j a' a h).symm
  acyclic a h := Hom.acyclic f a (Relation.transGen_swap.1 h)
  before_trans b j a a' a'' h h' := Hom.before_trans f b j a'' a' a h' h
  before_total b j a a' h h' hne := Hom.before_total f b j a' a h' h hne.symm

/-- The functor that turns round all orders of operations. -/
def reverseOrders : FactorisationOperad.{w} ⥤ FactorisationOperad.{w} where
  obj X := X
  map f := reverseHom f
  map_id X := rfl
  map_comp f g := by
    refine Hom.ext_of rfl (fun _ _ _ _ _ => rfl) fun c j a a' => ?_
    refine ⟨fun ⟨h, h', h''⟩ => ⟨h', h, ?_⟩, fun ⟨h, h', h''⟩ => ⟨h', h, ?_⟩⟩
    · obtain ⟨b, hb, i, h₁, h₂, h₃⟩ | ⟨b, b', h₁, h₂, h₃⟩ := h''
      · exact Or.inl ⟨b, hb, i, h₂, h₁, h₃⟩
      · exact Or.inr ⟨b', b, h₂, h₁, h₃⟩
    · obtain ⟨b, hb, i, h₁, h₂, h₃⟩ | ⟨b, b', h₁, h₂, h₃⟩ := h''
      · exact Or.inl ⟨b, hb, i, h₂, h₁, h₃⟩
      · exact Or.inr ⟨b', b, h₂, h₁, h₃⟩

/-- Turning round twice changes nothing. -/
theorem reverseOrders_comp_self : reverseOrders.{w} ⋙ reverseOrders = 𝟭 _ :=
  rfl

/-- The positions stay. -/
theorem reverseOrders_comp_toFinPtd : reverseOrders.{w} ⋙ toFinPtd = toFinPtd :=
  rfl

/-- An operation that compares no inputs is fixed. -/
theorem reverseOrders_map_eq {X Y : FactorisationOperad.{w}} (f : X ⟶ Y)
    (h : ∀ b j a a', ¬ Hom.before f b j a a') : reverseOrders.map f = f :=
  Hom.ext_of rfl (fun _ _ _ _ _ => rfl) fun b j a a' => iff_of_false (h b j a' a) (h b j a a')

/-- The join of steps in the opposite order. -/
theorem reverseOrders_joinSteps (n : ℕ) (o : Equiv.Perm (Fin (n + 1))) :
    reverseOrders.map (joinSteps.{w} n o) = joinSteps n (o.trans Fin.revPerm) :=
  Hom.ext_of rfl (fun _ _ _ _ _ => rfl) fun _ _ (_ _ : Fin (n + 1)) => Fin.rev_lt_rev.symm

end SatakeTheory

end
