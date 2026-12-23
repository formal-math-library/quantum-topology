import Canon.Lemmas.StatementNotions.Supercohomology.CellMaps
import Canon.Lemmas.StatementNotions.Supercohomology.FreeQuotient
import Canon.Lemmas.StatementNotions.Supercohomology.QuotientSuperspace
import Canon.Lemmas.StatementNotions.Supercohomology.WittCover

/-!
# Free actions of cocycles on cells

The cocycles of degree one with values in `ℤ/2` on the simplices form a simplicial group.  It can
act on the cells on the objects of a simplicial category.  If the objects with cells are equivalent,
by an equivariant map, to objects with other cells, on which the cocycles act simply transitively,
then the orbits of objects with cells are equivalent to the objects.

## Main definitions

* `HigherFusion.SimplicialCells.ShiftAction`: actions of cocycles on cells.
* `HigherFusion.SimplicialCells.ShiftAction.IsTorsor`: the cells on every object are a torsor.
* `HigherFusion.SimplicialCells.ShiftAction.orbits`: the superspace of orbits.

## Main results

* `HigherFusion.SimplicialCells.ShiftAction.isEquivariantWeakEquivalence_forgetOrbits`: the orbits
  are equivalent to the objects.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherFusion
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace StatementNotions

/-- The cocycles of degree one on a simplex with values in `ℤ/2`. -/
def Shifts (n : SimplexCategoryᵒᵖ) :
    AddSubgroup (Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2) where
  carrier := {z | ∀ a b c, z b c + z a c + z a b = 0}
  zero_mem' _ _ _ := by simp
  add_mem' {x y} hx hy a b c := by
    simp only [Pi.add_apply]
    linear_combination hx a b c + hy a b c
  neg_mem' {x} hx a b c := by
    simp only [Pi.neg_apply]
    linear_combination -hx a b c

/-- The restriction of a cocycle. -/
def pullShift {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (z : Shifts m) : Shifts n :=
  ⟨fun a b => z.1 (θ.unop.toOrderHom a) (θ.unop.toOrderHom b), fun _ _ _ => z.2 _ _ _⟩

/-- The cocycles of degree one as a simplicial set. -/
def shiftSpace : SSet.{u} where
  obj n := ULift (Shifts n)
  map θ := ↾fun z => ⟨pullShift θ z.down⟩

end StatementNotions

namespace HigherFusion.SimplicialCells

open StatementNotions

variable {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}}

/-- The superspace of a simplicial category with an involution. -/
noncomputable abbrev space (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) : Superspace.{u} :=
  Superspace.diagonal.obj (W ⋙ InvolutiveCat.superspace)

/-- An action of cocycles on cells. -/
structure ShiftAction (C : SimplicialCells W) where
  /-- The action. -/
  act {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} (z : Shifts n) : C.cells X → C.cells X
  act_zero {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} (c : C.cells X) : act 0 c = c
  act_add {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} (z z' : Shifts n) (c : C.cells X) :
    act (z + z') c = act z (act z' c)
  push_act {n : SimplexCategoryᵒᵖ} {X Y : (W.obj n).carrier} (f : X ⟶ Y) (z : Shifts n)
    (c : C.cells X) : C.push f (act z c) = act z (C.push f c)
  pull_act {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X : (W.obj m).carrier} (z : Shifts m)
    (c : C.cells X) : C.pull φ (act z c) = act (pullShift φ z) (C.pull φ c)

namespace ShiftAction

variable {C : SimplicialCells W} (a : C.ShiftAction) {n : SimplexCategoryᵒᵖ}

/-- The action of a cocycle on the objects with cells. -/
def shift (z : Shifts n) : C.total.obj n ⟶ C.total.obj n :=
  ⟨{ obj := fun X => ⟨X.base, a.act z X.cells⟩
     map := fun f => ⟨f.1, by rw [a.push_act, f.2]⟩ }, fun _ => rfl⟩

theorem shift_comp_map {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (z : Shifts m) :
    a.shift z ≫ C.total.map φ = C.total.map φ ≫ a.shift (pullShift φ z) :=
  have h (X : C.Total m) : ((C.total.map φ).1.obj ((a.shift z).1.obj X) : C.Total n) =
      (a.shift (pullShift φ z)).1.obj ((C.total.map φ).1.obj X) :=
    congrArg (Total.mk _) (a.pull_act φ z X.cells)
  Subtype.ext (Functor.hext h fun X Y _ => Total.hom_heq (h X) (h Y) HEq.rfl)

/-- The action of cocycles on strings. -/
noncomputable def actString : shiftSpace ⊗ (space C.total).X ⟶ (space C.total).X where
  app n := ↾fun x => (show ComposableArrows (C.Total n) n.unop.len from x.2) ⋙ (a.shift x.1.down).1
  naturality m n φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun F => φ.unop.toOrderHom.monotone.functor ⋙
      (show ComposableArrows (C.Total m) m.unop.len from x.2) ⋙ F.1)
        (a.shift_comp_map φ x.1.down).symm

theorem shift_zero : a.shift (0 : Shifts n) = 𝟙 _ :=
  have h (X : C.Total n) : (⟨X.base, a.act 0 X.cells⟩ : C.Total n) = X :=
    congrArg (Total.mk _) (a.act_zero X.cells)
  Subtype.ext (Functor.hext h fun X Y _ => Total.hom_heq (h X) (h Y) HEq.rfl)

theorem shift_add (z z' : Shifts n) : a.shift (z + z') = a.shift z' ≫ a.shift z :=
  have h (X : C.Total n) : (⟨X.base, a.act (z + z') X.cells⟩ : C.Total n) =
      ⟨X.base, a.act z (a.act z' X.cells)⟩ := congrArg (Total.mk _) (a.act_add z z' X.cells)
  Subtype.ext (Functor.hext h fun X Y _ => Total.hom_heq (h X) (h Y) HEq.rfl)

theorem actString_zero (x : (space C.total).X.obj n) : a.actString.app n (⟨0⟩, x) = x :=
  congrArg (fun F : C.total.obj n ⟶ C.total.obj n =>
    (show ComposableArrows (C.Total n) n.unop.len from x) ⋙ F.1) a.shift_zero

theorem actString_add (z z' : Shifts n) (x : (space C.total).X.obj n) :
    a.actString.app n (⟨z + z'⟩, x) = a.actString.app n (⟨z⟩, a.actString.app n (⟨z'⟩, x)) :=
  congrArg (fun F : C.total.obj n ⟶ C.total.obj n =>
    (show ComposableArrows (C.Total n) n.unop.len from x) ⋙ F.1) (a.shift_add z z')

/-- Strings in one orbit. -/
noncomputable def congruence : (space C.total).Congruence where
  setoid n :=
    { r x y := ∃ z, a.actString.app n (⟨z⟩, x) = y
      iseqv :=
        { refl x := ⟨0, a.actString_zero x⟩
          symm := by
            rintro x _ ⟨z, rfl⟩
            exact ⟨-z, by rw [← a.actString_add, neg_add_cancel, a.actString_zero]⟩
          trans := by
            rintro x _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
            exact ⟨z' + z, a.actString_add z' z x⟩ } }
  map θ := by
    rintro x _ ⟨z, rfl⟩
    exact ⟨pullShift θ z, congrArg (fun f => f (⟨z⟩, x)) (a.actString.naturality θ)⟩
  smul {n} w := by
    rintro x _ ⟨z, rfl⟩
    exact ⟨z, Superspace.hom_smulApp (InvolutiveCat.superspace.map (a.shift z)) w x⟩

/-- The superspace of orbits of objects with cells. -/
noncomputable abbrev orbits : Superspace.{u} := a.congruence.quotient

/-- The objects of the orbits. -/
noncomputable def forgetOrbits : a.orbits ⟶ space W :=
  a.congruence.desc (Superspace.diagonal.map
    (Functor.whiskerRight C.forget InvolutiveCat.superspace)) (by
      rintro n x _ ⟨z, rfl⟩
      rfl)

/-- A string of objects with cells is determined by its first object and the string of objects. -/
theorem string_ext {r : ℕ} {x y : ComposableArrows (C.Total n) r} (h : x.left = y.left)
    (h' : x ⋙ (C.forget.app n).1 = y ⋙ (C.forget.app n).1) : x = y :=
  Total.functor_ext (o := 0) (fun j => ⟨homOfLE (Fin.zero_le j)⟩) h' h

/-- The action is free. -/
def IsFree : Prop :=
  ∀ {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} {z : Shifts n} {c : C.cells X},
    a.act z c = c → z = 0

/-- The cells on every object are a torsor. -/
def IsTorsor : Prop :=
  ∀ {n : SimplexCategoryᵒᵖ} (X : (W.obj n).carrier), Nonempty (C.cells X) ∧
    ∀ c c' : C.cells X, ∃! z, a.act z c = c'

variable {a}

theorem IsFree.act_injective (ha : a.IsFree) {X : (W.obj n).carrier} {z z' : Shifts n}
    {c : C.cells X} (h : a.act z c = a.act z' c) : z = z' := by
  refine eq_of_sub_eq_zero (ha (c := a.act z' c) ?_)
  rw [← a.act_add, sub_add_cancel, h]

theorem IsFree.actString_injective (ha : a.IsFree) {z z' : Shifts n} {x : (space C.total).X.obj n}
    (h : a.actString.app n (⟨z⟩, x) = a.actString.app n (⟨z'⟩, x)) : z = z' := by
  have h₁ := congrArg (fun y : ComposableArrows (C.Total n) n.unop.len => y.left) h
  injection h₁ with _ h₁
  exact ha.act_injective h₁

/-- The orbits are the quotient of the strings by a free action. -/
noncomputable def IsFree.freeQuotient (ha : a.IsFree) :
    FreeQuotient shiftSpace a.congruence.toQuotient.hom where
  act := a.actString
  surjective _ := Quotient.mk_surjective
  act_comp := by
    ext n ⟨z, x⟩
    exact (Quotient.sound ⟨z.down, rfl⟩ : (Quotient.mk (a.congruence.setoid n) x) = _).symm
  existsUnique {n} x y h := by
    obtain ⟨z, hz⟩ := Quotient.exact h
    exact ⟨⟨z⟩, hz, fun z' hz' => ULift.ext _ _ (ha.actString_injective (hz'.trans hz.symm))⟩

/-- The objects are the quotient of the objects with cells if these are a torsor. -/
noncomputable def IsTorsor.freeQuotient (h : a.IsTorsor) :
    FreeQuotient shiftSpace (spaceMap C.forget) where
  act := a.actString
  surjective n x := by
    obtain ⟨c⟩ := (h (ComposableArrows.left (C := (W.obj n).carrier) x)).1
    have hp := (Types.isPullback_iff _ _ _ _).1
      ((C.isPullback_firstVertex n).map ((evaluation _ _).obj n))
    obtain ⟨y, hy, -⟩ := hp.2.2 x ⟨_, c⟩ rfl
    exact ⟨y, hy⟩
  act_comp := by
    ext n x
    rfl
  existsUnique {n} x y e := by
    let x' : ComposableArrows (C.Total n) n.unop.len := x
    let y' : ComposableArrows (C.Total n) n.unop.len := y
    have h₀ : x'.left.base = y'.left.base := Functor.congr_obj e 0
    obtain ⟨c, hc⟩ : ∃ c, y'.left = ⟨x'.left.base, c⟩ := by
      generalize y'.left = Y at h₀ ⊢
      obtain ⟨Y, d⟩ := Y
      subst h₀
      exact ⟨d, rfl⟩
    obtain ⟨z, hz, hu⟩ := (h x'.left.base).2 x'.left.cells c
    refine ⟨⟨z⟩, ?_, fun z' hz' => ?_⟩
    · exact string_ext ((congrArg (Total.mk _) hz).trans hc.symm) e
    · have h₁ : (⟨x'.left.base, a.act z'.down x'.left.cells⟩ : C.Total n) = ⟨x'.left.base, c⟩ :=
        (congrArg (fun y : ComposableArrows (C.Total n) n.unop.len => y.left) hz').trans hc
      injection h₁ with _ h₁
      exact ULift.ext _ _ (hu _ h₁)

variable {D : SimplicialCells W} {b : D.ShiftAction} {π : C.Map D}

/-- An action with an equivariant map to a torsor is free. -/
theorem IsTorsor.isFree (hb : b.IsTorsor)
    (h : ∀ {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} (z : Shifts n) (c : C.cells X),
      π.app (a.act z c) = b.act z (π.app c)) : a.IsFree := fun {_ X z c} hz =>
  ((hb X).2 (π.app c) (π.app c)).unique ((h z c).symm.trans (congrArg π.app hz)) (b.act_zero _)

/-- **The orbits of objects with cells are equivalent to the objects** if the objects with cells are
equivalent to objects with a torsor of cells, by an equivariant map. -/
theorem isEquivariantWeakEquivalence_forgetOrbits (hb : b.IsTorsor)
    (h : ∀ {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} (z : Shifts n) (c : C.cells X),
      π.app (a.act z c) = b.act z (π.app c)) (hπ : IsWeakEquivalence (spaceMap π.total)) :
    IsEquivariantWeakEquivalence a.forgetOrbits := by
  have ha : a.IsFree := hb.isFree h
  refine ha.freeQuotient.isWeakEquivalence hb.freeQuotient (spaceMap π.total) _ ?_ ?_ hπ
  · ext n x
    rfl
  · ext n ⟨z, x⟩
    exact string_ext (congrArg (Total.mk _) (h z.down _)) rfl

end ShiftAction

end HigherFusion.SimplicialCells
