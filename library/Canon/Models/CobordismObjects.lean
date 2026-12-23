import Canon.Topology.Knot.KhovanovRozansky.Cobordism

namespace CobordismObjects

open KhovanovRozansky OneCobordism

/-- The empty orientation map on `I = ∅`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def sEmpty : Empty → ℤˣ := Empty.elim

/-- The empty orientation map is balanced.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
theorem sEmpty_balanced : IsBalanced sEmpty := by
  simp only [IsBalanced, Nat.card_of_isEmpty]

/-- The boundary `(∅, sEmpty)` has no points.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
instance isEmpty_zeroManifold_sEmpty : IsEmpty (zeroManifold sEmpty sEmpty_balanced).Pt :=
  inferInstanceAs (IsEmpty Empty)

/-- The object of `Cob_∅` made of one circle.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def circleObj : OneManifold Empty sEmpty sEmpty_balanced where
  arc := Equiv.equivOfIsEmpty _ _
  circles := 1

/-- The circle of `circleObj`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def circ0 : Fin circleObj.circles := ⟨0, Nat.zero_lt_one⟩

/-- The identity morphism of `circleObj`: the annulus `circleObj × [0, 1]`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def annulus : TwoCobordism circleObj circleObj := TwoCobordism.cylinder circleObj

/-- `circleObj` has one circle, and no arcs: the closing permutation has no orbits.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
theorem circleObj_facts : (∀ j : Fin circleObj.circles, j = circ0) ∧
    IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid (circleObj.closing circleObj))) :=
  ⟨fun j => Fin.ext (by have := j.2; change j.1 < 1 at this; change j.1 = 0; omega),
    ⟨fun q => Quotient.inductionOn q fun t => isEmptyElim t⟩⟩

/-- The annulus with a handle: genus `1`, both boundary circles on its one component.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def handleAnnulus : TwoCobordism circleObj circleObj where
  Comp := Unit
  genus _ := 1
  comp _ := ()

/-- The orientation map on `I = {true, false}`: `true ↦ 1`, `false ↦ -1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def sBool : Bool → ℤˣ := fun b => if b then 1 else -1

/-- `sBool` is balanced: one point of each sign.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
theorem sBool_balanced : IsBalanced sBool := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The single tail of an arc on `(I, sBool)`: the minus point `false`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
theorem tail_sBool (t : Tail (OrientedZeroManifold.std 0) (zeroManifold sBool sBool_balanced)) :
    t = .inr ⟨false, by decide⟩ := by
  rcases t with x | ⟨b, h⟩
  · exact isEmptyElim x.1
  · cases b
    · rfl
    · exact absurd h (by decide)

/-- The single head of an arc on `(I, sBool)`: the plus point `true`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
theorem head_sBool (h : Head (OrientedZeroManifold.std 0) (zeroManifold sBool sBool_balanced)) :
    h = .inr ⟨true, by decide⟩ := by
  rcases h with x | ⟨b, h⟩
  · exact isEmptyElim x.1
  · cases b
    · exact absurd h (by decide)
    · rfl

/-- The object of `Cob_{I,s}`, `I = {true, false}`, made of one arc from `false` to `true`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def stripObj : OneManifold Bool sBool sBool_balanced where
  arc :=
    { toFun := fun _ => .inr ⟨true, by decide⟩
      invFun := fun _ => .inr ⟨false, by decide⟩
      left_inv := fun t => (tail_sBool t).symm
      right_inv := fun h => (head_sBool h).symm }
  circles := 0

/-- The identity morphism of `stripObj`: the strip `stripObj × [0, 1]`, a disc.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def strip : TwoCobordism stripObj stripObj := TwoCobordism.cylinder stripObj

end CobordismObjects
