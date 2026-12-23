import Canon.Lemmas.StatementNotions.Supercohomology.CellInvariants
import Canon.Lemmas.StatementNotions.Supercohomology.TrivialisedCocycles

/-!
# Cells with values in supercohomology

Let cocycles of degree one act on cells of the objects of a simplicial category `W`.  Let the cells
have supercohomology cocycles with a trivialisation of the Majorana layer as values, such that the
signs of morphisms translate the cocycles and the action changes the trivialisations.  If the
objects with cells are equivalent to these values, and to objects with a torsor of cells, then the
superspace of `W` is equivalent to `Σ⁴SH`.

## Main definitions

* `HigherFusion.SimplicialCells.Value`: values of cells.

## Main results

* `HigherFusion.SimplicialCells.areEquivalent_of_value`: the comparison.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion.SimplicialCells

open StatementNotions Supersimplex

variable {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{1}} {C D : SimplicialCells (signed W)}
  {a : C.ShiftAction} {b : D.ShiftAction} {m n : SimplexCategoryᵒᵖ}

/-- Values of cells in supercohomology cocycles with a trivialisation of the Majorana layer. -/
structure Value (a : C.ShiftAction) where
  /-- The value. -/
  app {n : SimplexCategoryᵒᵖ} {X : Signed W n} : C.cells X → TrivialisedCocycle n
  /-- Signs translate the value. -/
  push {n : SimplexCategoryᵒᵖ} {X Y : Signed W n} (f : X ⟶ Y) (c : C.cells X) :
    app (C.push f c) = (app c).translate f.2
  pull {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X : Signed W m} (c : C.cells X) :
    app (C.pull φ c) = trivialisedCocycles.map φ (app c)
  /-- Shifts act on the trivialisation. -/
  act {n : SimplexCategoryᵒᵖ} {X : Signed W n} (z : Shifts n) (c : C.cells X) :
    app (a.act z c) = (app c).shift z

namespace Value

variable (v : Value a)

/-- The value for morphisms without signs. -/
def invariant : C.unsigned.Invariant trivialisedCocycles where
  app c := v.app c
  push {n X Y} f c := by
    refine (v.push (n := n) (X := ⟨X⟩) (Y := ⟨Y⟩) (f, 0) c).trans ?_
    exact TrivialisedCocycle.ext (translate_zero _) rfl
  pull φ _ c := v.pull φ c

/-- The signs of a morphism of objects with cells. -/
def sign {X Y : C.Total n} (f : X ⟶ Y) : Fin (n.unop.len + 1) → ZMod 2 := f.1.2

/-- The signs of the edges from the first vertex of a string, at their last vertices. -/
def signs (x : ComposableArrows (C.Total n) n.unop.len) (i : Fin (n.unop.len + 1)) : ZMod 2 :=
  sign (x.map (homOfLE (Fin.zero_le i))) i

/-- The map of spaces of a value, which translates the value of the first object of a string by its
signs. -/
noncomputable def map : (space C.total).X ⟶ trivialisedCocycles where
  app n := ↾fun x : ComposableArrows (C.Total n) n.unop.len =>
    (v.app x.left.cells).translate (signs x)
  naturality m n θ := by
    ext x
    let x' : ComposableArrows (C.Total m) m.unop.len := x
    let φ := θ.unop.toOrderHom
    have h₁ : v.app (x'.obj (φ 0)).cells =
        (v.app x'.left.cells).translate (sign (x'.map (homOfLE (Fin.zero_le (φ 0))))) :=
      (congrArg v.app (x'.map (homOfLE (Fin.zero_le (φ 0)))).2).symm.trans (v.push _ _)
    have h₂ (i : Fin (n.unop.len + 1)) : sign (x'.map (homOfLE (Fin.zero_le (φ 0)))) (φ i) +
        sign (x'.map (homOfLE (φ.monotone (Fin.zero_le i)))) (φ i) = signs x' (φ i) :=
      (congrArg (fun f => sign f (φ i)) (x'.map_comp (homOfLE (Fin.zero_le (φ 0)))
        (homOfLE (φ.monotone (Fin.zero_le i))))).symm
    refine (congrArg (TrivialisedCocycle.translate _) ((v.pull θ _).trans
      (congrArg (trivialisedCocycles.map θ) h₁))).trans ?_
    refine TrivialisedCocycle.ext (Supersimplex.ext (funext₂ fun i j => ?_) rfl rfl rfl) rfl
    refine (add_assoc _ _ _).trans (congrArg _ ?_)
    rw [← h₂, ← h₂]
    exact add_add_add_comm _ _ _ _

/-- The signs of an element of `ℤ/2` that acts on an object with cells. -/
theorem sign_pow (z : Parity.{1}) (X : C.Total n) :
    sign ((C.total.obj n).involution.pow z X) = fun _ => z.down.toAdd := by
  obtain ⟨z⟩ := z
  have h : z = 1 ∨ z = Multiplicative.ofAdd 1 := by
    revert z
    unfold Multiplicative
    decide
  obtain rfl | rfl := h
  · exact congrArg sign ((C.total.obj n).involution.pow_one X)
  · exact congrArg sign (if_neg fun h => absurd (congrArg ULift.down h) (by decide))

/-- The map to `Σ⁴SH`. -/
noncomputable def toSuperspace : space C.total ⟶ Superspace.lift.obj supercohomologySpace where
  hom := v.map ≫ forgetCochain
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x => by
    refine congrArg ULift.up (.trans ?_
      (translate_add (potential (z ⋙ ParityCat.lower)) (signs (n := n) x) _))
    refine congrArg (translate · _) (funext fun i => ?_)
    exact (add_comm _ _).trans (congrArg (· + signs (n := n) x i)
      (congrFun (sign_pow (C := C) (n := n) (z.map (homOfLE (Fin.zero_le i))) _) i))

theorem map_actString (z : Shifts n) (x : (space C.total).X.obj n) :
    v.map.app n (a.actString.app n (⟨z⟩, x)) = (v.map.app n x).shift z :=
  congrArg (TrivialisedCocycle.translate (signs (n := n) x)) (v.act z _)

/-- The map of orbits to `Σ⁴SH`. -/
noncomputable def ofOrbits : a.orbits ⟶ Superspace.lift.obj supercohomologySpace :=
  a.congruence.desc v.toSuperspace (by
    rintro n x _ ⟨z, rfl⟩
    exact (congrArg (forgetCochain.app n) (v.map_actString z x)).symm)

theorem isWeakEquivalence_map (h : IsWeakEquivalence v.invariant.map) :
    IsWeakEquivalence v.map := by
  have e : spaceMap C.unsignedι ≫ (forgetInvolutionIso C.total).hom ≫ v.map = v.invariant.map := by
    ext n x
    exact TrivialisedCocycle.ext (translate_zero _) rfl
  refine (isWeakEquivalence_of_isIso (forgetInvolutionIso C.total).hom).of_comp_left
    (C.isWeakEquivalence_unsignedι.of_comp_left ?_)
  rwa [e]

theorem isEquivariantWeakEquivalence_ofOrbits (ha : a.IsFree)
    (h : IsWeakEquivalence v.invariant.map) : IsEquivariantWeakEquivalence v.ofOrbits := by
  refine ha.freeQuotient.isWeakEquivalence freeQuotientForgetCochain v.map _ rfl ?_
    (v.isWeakEquivalence_map h)
  ext n ⟨z, x⟩
  exact v.map_actString z.down x

end Value

/-- **The superspace of a simplicial category is equivalent to `Σ⁴SH`** if the objects with cells
are equivalent to their values in cocycles with a trivialisation of the Majorana layer, and to
objects with a torsor of cells, by a map that is equivariant for cocycles of degree one. -/
theorem areEquivalent_of_value (hb : b.IsTorsor) {π : C.Map D}
    (hπ : ∀ {n : SimplexCategoryᵒᵖ} {X : Signed W n} (z : Shifts n) (c : C.cells X),
      π.app (a.act z c) = b.act z (π.app c))
    (wπ : IsWeakEquivalence (spaceMap π.total)) {v : Value a}
    (wv : IsWeakEquivalence v.invariant.map) :
    Superspace.AreEquivalent (Superspace.lift.obj supercohomologySpace) (space W) := by
  have ha : a.IsFree := hb.isFree hπ
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, v.isEquivariantWeakEquivalence_ofOrbits ha wv⟩))
    (.trans _ _ _ (.rel _ _ ⟨_, ShiftAction.isEquivariantWeakEquivalence_forgetOrbits hb hπ wπ⟩)
      (.rel _ _ ⟨_, isEquivariantWeakEquivalence_forgetSigns W⟩))

end HigherFusion.SimplicialCells
