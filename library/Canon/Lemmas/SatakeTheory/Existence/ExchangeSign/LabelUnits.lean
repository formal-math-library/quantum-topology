import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.UnitChains

/-!
# Chains of trivial bundles glued at functions that vanish at the labels

Let a function be given for each label of an operation, on the discs of all nodes, which is
invertible where the label is punctured or far away.  If every step has a multiplicity at each label
that it reaches, the products of powers of these functions form a cocycle of units, so a cocharacter
glues trivial bundles at them.  Along a part whose steps have the same multiplicities the chain goes
to that of the part, with the trivial maps.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `SatakeTheory.LabelFunctions hx`: functions for the labels.
* `SatakeTheory.LabelFunctions.units`: the cocycle of units with given multiplicities.

## Main results

* `SatakeTheory.LabelFunctions.carries_one`: the cocycle of a part.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The multiplicity at a label of a set of steps. -/
def setMultiplicity {ρ : FactorisationOperation.{w}} (e : Fin ρ.src.index.card → Label ρ → ℤ)
    (U : Set (Fin ρ.src.index.card)) (j : Label ρ) : ℤ :=
  ∑ᶠ a ∈ U, e a j

/-- The multiplicity changes between nodes at punctured labels alone. -/
theorem mem_punctured_of_multiplicity_ne {ρ : FactorisationOperation.{w}}
    {e : Fin ρ.src.index.card → Label ρ → ℤ} (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)
    {n n' : ChainNode ρ} (h : n ≤ n') {j : Label ρ}
    (hj : setMultiplicity e n.inputs j ≠ setMultiplicity e n'.inputs j)
    (hn : Near ρ n'.support j) : j ∈ n'.punctured := by
  by_contra hp
  refine hj (finsum_congr fun a => ?_)
  by_cases ha : e a j = 0
  · simp [ha]
  · have : a ∈ n.inputs ↔ a ∈ n'.inputs := by
      by_contra ha'
      exact hp (h.2.2 a ha' j (he a j ha) hn)
    simp [this]

open Classical in
/-- An element as a unit where it is one. -/
def unitOrOne {A : Type*} [CommRing A] (a : A) : Aˣ :=
  if h : IsUnit a then h.unit else 1

theorem val_unitOrOne {A : Type*} [CommRing A] {a : A} (h : IsUnit a) : (unitOrOne a : A) = a := by
  rw [unitOrOne, dif_pos h]
  rfl

theorem map_unitOrOne {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {a : A}
    (h : IsUnit a) : Units.map f.toMonoidHom (unitOrOne a) = unitOrOne (f a) :=
  Units.ext ((congrArg f (val_unitOrOne h)).trans (val_unitOrOne (h.map f)).symm)

/-- Functions for the labels on the discs of all nodes, invertible where the label is punctured or
far away. -/
structure LabelFunctions {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Label ρ → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X (colour ρ) x) where
  /-- The function of a label. -/
  fn (j : Label ρ) (n : ChainNode ρ) : NodeFunctions x n
  map_fn (j : Label ρ) {n n' : ChainNode ρ} (h : n ≤ n') :
    (functionsFunctor.map (ChainNode.discHom hx h)).hom (fn j n) = fn j n'
  isUnit_fn (j : Label ρ) (n : ChainNode ρ) (h : Near ρ n.support j → j ∈ n.punctured) :
    IsUnit (fn j n)

namespace LabelFunctions

variable {ρ ρ' : FactorisationOperation.{w}} {R R' : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {x' : Label ρ' → (testScheme R' ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} {hx' : IsClusterDisjoint X (colour ρ') x'}
  (z : LabelFunctions hx) (z' : LabelFunctions hx')

variable (e : Fin ρ.src.index.card → Label ρ → ℤ) (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)
  (e' : Fin ρ'.src.index.card → Label ρ' → ℤ) (he' : ∀ a j, e' a j ≠ 0 → Reaches ρ' a j)

include he in
/-- Where the multiplicity changes the function is invertible. -/
theorem isUnit_of_multiplicity_ne {n n' : ChainNode ρ} (h : n ≤ n') {j : Label ρ}
    (hj : setMultiplicity e n'.inputs j - setMultiplicity e n.inputs j ≠ 0) :
    IsUnit (z.fn j n') :=
  z.isUnit_fn j n' (mem_punctured_of_multiplicity_ne he h fun h => hj (by rw [h, sub_self]))

/-- **The cocycle of products of powers of the functions of the labels.** -/
def units : NodeUnits hx where
  unit n n' := ∏ j, unitOrOne (z.fn j n') ^
    (setMultiplicity e n'.inputs j - setMultiplicity e n.inputs j)
  unit_self n := Finset.prod_eq_one fun j _ => by rw [sub_self, zpow_zero]
  unit_mul {n n' n''} h h' := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_zpow]
    by_cases hj : setMultiplicity e n'.inputs j - setMultiplicity e n.inputs j = 0
    · rw [hj, zpow_zero, one_mul, sub_eq_zero.1 hj]
    · rw [map_unitOrOne _ (z.isUnit_of_multiplicity_ne e he h hj)]
      refine (congrArg (fun a => unitOrOne a ^ _ * _) (z.map_fn j h')).trans ?_
      rw [← zpow_add]
      congr 1
      ring

variable {f : ρ ⟶ ρ'} {φ : R ⟶ R'} {hp : ∀ i, x' i = testHom φ ≫ x (labelMap f i)}

/-- **The cocycle of a part** is carried to that of the whole by the unit when the functions of the
labels correspond and the multiplicities change in the same way. -/
theorem carries_one
    (hz : ∀ j n, (functionsFunctor.map (nodeLift f φ hp n)).hom (z.fn (labelMap f j) (n.lift f)) =
      z'.fn j n)
    (hm : ∀ (n n' : ChainNode ρ') (_ : n ≤ n') (j : Label ρ),
      setMultiplicity e (n'.lift f).inputs j - setMultiplicity e (n.lift f).inputs j =
        ∑ i with labelMap f i = j,
          (setMultiplicity e' n'.inputs i - setMultiplicity e' n.inputs i)) :
    NodeUnits.Carries (z.units e he) (z'.units e' he') f φ hp fun _ => 1 := by
  intro n n' h
  rw [map_one, one_mul, mul_one]
  refine (map_prod (mapUnit (nodeLift f φ hp n')) _ _).trans ?_
  refine Eq.trans ?_ (Finset.prod_fiberwise Finset.univ (labelMap f) _)
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_zpow]
  have key : ∀ i ∈ Finset.univ.filter fun i => labelMap f i = j,
      unitOrOne (z'.fn i n') = unitOrOne
        ((functionsFunctor.map (nodeLift f φ hp n')).hom (z.fn j (n'.lift f))) := by
    intro i hi
    obtain rfl := (Finset.mem_filter.1 hi).2
    rw [hz]
  refine Eq.trans ?_ (Finset.prod_congr rfl fun i hi => congrArg (· ^ _) (key i hi)).symm
  refine Eq.trans ?_ (map_prod (zpowersHom _ (unitOrOne ((functionsFunctor.map
    (nodeLift f φ hp n')).hom (z.fn j (n'.lift f))))) (fun i => Multiplicative.ofAdd
      (setMultiplicity e' n'.inputs i - setMultiplicity e' n.inputs i)) _)
  rw [← ofAdd_sum, ← hm n n' h, zpowersHom_apply, toAdd_ofAdd]
  by_cases hj : setMultiplicity e (n'.lift f).inputs j - setMultiplicity e (n.lift f).inputs j = 0
  · rw [hj, zpow_zero, zpow_zero]
  · exact congrArg (· ^ _) (map_unitOrOne _
      (z.isUnit_of_multiplicity_ne e he (ChainNode.lift_monotone f h) hj))

end LabelFunctions

end SatakeTheory
