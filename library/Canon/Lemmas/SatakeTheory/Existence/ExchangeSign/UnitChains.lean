import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.TransitionChains

/-!
# Chains of trivial bundles glued by a cocharacter at units

Units of the functions on the discs of the nodes that form a cocycle for restriction have values
under a cocharacter of the group, which glue trivial bundles to a chain of modifications.  Units at
the nodes of a part that carry one cocycle to another give a morphism.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main definitions

* `SatakeTheory.NodeUnits hx`: cocycles of units on the discs of the nodes.
* `SatakeTheory.NodeUnits.chain`: the chain that a cocharacter glues.
* `SatakeTheory.NodeUnits.hom`: a morphism by units at the nodes.

## Main results

* `SatakeTheory.NodeUnits.hom_comp`: composites of such morphisms.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)

open scoped MonObj

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The functions on the disc of a node. -/
abbrev NodeFunctions {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Label ρ → (testScheme R ⟶ X)) (n : ChainNode ρ) : Type u :=
  functionsFunctor.obj (n.disc x)

/-- The image of a unit function under a map of punctured discs. -/
abbrev mapUnit {D D' : PuncturedDiscData X} (f : D ⟶ D') :
    (functionsFunctor.obj D : Type u)ˣ →* (functionsFunctor.obj D' : Type u)ˣ :=
  Units.map (functionsFunctor.map f).hom.toRingHom.toMonoidHom

/-- Units on the discs of the nodes, for each two nodes, which form a cocycle for restriction. -/
structure NodeUnits {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Label ρ → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X (colour ρ) x) where
  /-- The unit on the disc of the second node. -/
  unit (n n' : ChainNode ρ) : (NodeFunctions x n')ˣ
  unit_self (n : ChainNode ρ) : unit n n = 1
  unit_mul {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    mapUnit (ChainNode.discHom hx h') (unit n n') * unit n' n'' = unit n n''

namespace NodeUnits

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
  {ρ ρ' ρ'' : FactorisationOperation.{w}} {R R' R'' : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {x' : Label ρ' → (testScheme R' ⟶ X)}
  {x'' : Label ρ'' → (testScheme R'' ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}
  {hx' : IsClusterDisjoint X (colour ρ') x'} {hx'' : IsClusterDisjoint X (colour ρ'') x''}

omit [IsProper X.hom] in
/-- A cocharacter takes the unit to the unit. -/
theorem cocharacterPoint_one : cocharacterPoint T l (1 : (R : Type u)ˣ) = 1 := by
  have h := LanglandsTheory.cocharacterPoint_mul (P := T) l (1 : (R : Type u)ˣ) 1
  rw [mul_one] at h
  exact left_eq_mul.1 h

variable (v : NodeUnits hx) (v' : NodeUnits hx') (v'' : NodeUnits hx'')

/-- The values of the units under a cocharacter. -/
def transitions : Transitions hx (hopfGroup k H) where
  elt n n' := cocharacterPoint T l (v.unit n n')
  elt_self n := by rw [v.unit_self, cocharacterPoint_one]
  elt_mul h h' := by
    rw [LanglandsTheory.cocharacterPoint_comp, ← LanglandsTheory.cocharacterPoint_mul, v.unit_mul h h']

section Hom

variable {v v' v''} (f : ρ ⟶ ρ') (φ : R ⟶ R') (hp : ∀ i, x' i = testHom φ ≫ x (labelMap f i))

variable (v v') in
/-- Units at the nodes of a part carry one cocycle to another. -/
def Carries (a : ∀ n : ChainNode ρ', (NodeFunctions x' n)ˣ) : Prop :=
  ∀ ⦃n n' : ChainNode ρ'⦄ (h : n ≤ n'),
    mapUnit (nodeLift f φ hp n') (v.unit (n.lift f) (n'.lift f)) * a n' =
      mapUnit (ChainNode.discHom hx' h) (a n) * v'.unit n n'

variable {f φ hp} {a a' : ∀ n : ChainNode ρ', (NodeFunctions x' n)ˣ}

omit [IsAlgClosed k] in
/-- Units that carry one cocycle to another are determined at a node by those at a node that
restricts to it. -/
theorem Carries.apply_eq (ha : Carries v v' f φ hp a) {n n' : ChainNode ρ'} (h : n ≤ n') :
    a n' = mapUnit (ChainNode.discHom hx' h) (a n) * v'.unit n n' *
      (mapUnit (nodeLift f φ hp n') (v.unit (n.lift f) (n'.lift f)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, mul_comm]
  exact ha h

theorem Carries.transitions (ha : Carries v v' f φ hp a) :
    Transitions.Carries (v.transitions T l) (v'.transitions T l) f φ hp
      fun n => cocharacterPoint T l (a n) := by
  intro n n' h
  have e := congrArg (cocharacterPoint T l) (ha h)
  rw [LanglandsTheory.cocharacterPoint_mul, LanglandsTheory.cocharacterPoint_mul,
    ← LanglandsTheory.cocharacterPoint_comp, ← LanglandsTheory.cocharacterPoint_comp] at e
  exact e

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

variable (v) in
/-- **The chain that a cocharacter glues at the units.** -/
def chain : ChainPoint.{u, w} X (hopfGroup k H) :=
  (v.transitions T l).chain

/-- **The morphism by values at units of the nodes.** -/
def hom (ha : Carries v v' f φ hp a) : ChainPoint.Hom (v.chain T l) (v'.chain T l) :=
  Transitions.hom (ha.transitions T l)

theorem hom_congr (ha : Carries v v' f φ hp a) (ha' : Carries v v' f φ hp a')
    (e : ∀ n, a n = a' n) : hom T l ha = hom T l ha' := by
  obtain rfl : a = a' := funext e
  rfl

variable {g : ρ' ⟶ ρ''} {ψ : R' ⟶ R''} {hq : ∀ i, x'' i = testHom ψ ≫ x' (labelMap g i)}
  {hr : ∀ i, x'' i = testHom (φ ≫ ψ) ≫ x (labelMap (f ≫ g) i)}
  {b c : ∀ n : ChainNode ρ'', (NodeFunctions x'' n)ˣ}

/-- **Composites of morphisms by values at units.**  The lifts of a node along a composite differ by
a unit of the first cocycle. -/
theorem hom_comp (ha : Carries v v' f φ hp a) (hb : Carries v' v'' g ψ hq b)
    (hc : Carries v v'' (f ≫ g) (φ ≫ ψ) hr c)
    (e : ∀ n : ChainNode ρ'', c n = mapUnit (nodeLift g ψ hq n)
      (mapUnit (nodeLift f φ hp (n.lift g)) (v.unit (n.lift (f ≫ g)) ((n.lift g).lift f)) *
        a (n.lift g)) * b n) :
    ChainPoint.Hom.comp (hom T l ha) (hom T l hb) = hom T l hc := by
  refine Transitions.hom_comp (ha.transitions T l) (hb.transitions T l) (hc.transitions T l)
    fun n => ?_
  have h := congrArg (cocharacterPoint T l) (e n)
  rw [map_mul, mul_assoc, LanglandsTheory.cocharacterPoint_mul, LanglandsTheory.cocharacterPoint_mul,
    ← LanglandsTheory.cocharacterPoint_comp, ← LanglandsTheory.cocharacterPoint_comp,
    ← LanglandsTheory.cocharacterPoint_comp] at h
  exact h

end Hom

end NodeUnits

end SatakeTheory
