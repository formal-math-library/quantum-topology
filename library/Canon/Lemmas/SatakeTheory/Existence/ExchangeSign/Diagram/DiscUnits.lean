import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.CocharacterDet
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.PlacedChains

/-!
# Automorphisms of chains of spaced steps

Units on the discs of all nodes of a chain that restrict to each other act on the bundles by their
values under a cocharacter.  A coordinate less its value at a place that does not meet the steps is
such a family of units, and a composite of maps of chains is the direct map followed by such an
automorphism when the lifts of the nodes differ.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `SatakeTheory.DiscUnits hx`: units on all discs that restrict to each other.
* `SatakeTheory.SpacedSteps.turn`: the automorphism of a chain.
* `SatakeTheory.SpacedSteps.awayUnits`: the coordinate less its value at one more place.

## Main results

* `SatakeTheory.SpacedSteps.Hom.comp_chain_eq`: composites of maps of chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The identity of a chain of trivial bundles is a morphism by translations. -/
theorem Transitions.hom_eq_id [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] {ρ : FactorisationOperation.{w}}
    {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
    {hx : IsClusterDisjoint X (colour ρ) x} {t : Transitions hx G}
    {hp : ∀ i, x i = testHom (𝟙 R) ≫ x (labelMap (𝟙 ρ) i)}
    {a : ∀ n : ChainNode ρ, nodeScheme x n ⟶ G} (ha : Carries t t (𝟙 ρ) (𝟙 R) hp a)
    (e : ∀ n, a n = t.elt (n.lift (𝟙 ρ)) n) : hom ha = ChainPoint.Hom.id t.chain := by
  refine ChainPoint.Hom.ext' rfl rfl fun (n : ChainNode ρ) => ?_
  refine (ChainPoint.comp_restrict_self (A := t.chain) (n := n.lift (𝟙 ρ)) _ _).trans ?_
  obtain rfl : a = fun n => t.elt (n.lift (𝟙 ρ)) n := funext e
  rfl

section DiscUnits

variable [IsProper X.hom] {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)}

/-- Units on the discs of all nodes that restrict to each other. -/
@[ext]
structure DiscUnits (hx : IsClusterDisjoint X (colour ρ) x) where
  /-- The unit of a node. -/
  unit (n : ChainNode ρ) : (NodeFunctions x n)ˣ
  map_unit {n n' : ChainNode ρ} (h : n ≤ n') :
    mapUnit (ChainNode.discHom hx h) (unit n) = unit n'

namespace DiscUnits

variable {hx : IsClusterDisjoint X (colour ρ) x}

instance : One (DiscUnits hx) :=
  ⟨fun _ => 1, fun _ => map_one _⟩

instance : Mul (DiscUnits hx) :=
  ⟨fun w w' => ⟨fun n => w.unit n * w'.unit n, fun h => by
    rw [map_mul, w.map_unit h, w'.map_unit h]⟩⟩

instance : Inv (DiscUnits hx) :=
  ⟨fun w => ⟨fun n => (w.unit n)⁻¹, fun h => by rw [map_inv, w.map_unit h]⟩⟩

theorem mul_inv_eq_one (w : DiscUnits hx) : w * w⁻¹ = 1 :=
  DiscUnits.ext (funext fun n => mul_inv_cancel (w.unit n))

/-- The units of equal nodes are equal. -/
theorem mapUnit_of_eq (w : DiscUnits hx) {m n : ChainNode ρ} (e : m = n) (g : m.disc x ⟶ n.disc x)
    (hg : g.map = 𝟙 R) : mapUnit g (w.unit m) = w.unit n := by
  subst e
  obtain rfl : g = ChainNode.discHom hx le_rfl := PuncturedDiscData.Hom.ext hg
  exact w.map_unit le_rfl

/-- Units that restrict to each other carry every cocycle to itself. -/
theorem carries (w : DiscUnits hx) (v : NodeUnits hx)
    {hp : ∀ i, x i = testHom (𝟙 R) ≫ x (labelMap (𝟙 ρ) i)} :
    NodeUnits.Carries v v (𝟙 ρ) (𝟙 R) hp w.unit := fun n n' h => by
  rw [v.mapUnit_unit_of_eq (ChainNode.lift_id n) (ChainNode.lift_id n') _ rfl, w.map_unit h,
    mul_comm]

end DiscUnits

end DiscUnits

namespace NodeUnits

variable [IsProper X.hom] {ρ ρ' ρ'' : FactorisationOperation.{w}} {R R' R'' : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {x' : Label ρ' → (testScheme R' ⟶ X)}
  {x'' : Label ρ'' → (testScheme R'' ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}
  {hx' : IsClusterDisjoint X (colour ρ') x'} {hx'' : IsClusterDisjoint X (colour ρ'') x''}
  {v : NodeUnits hx} {v' : NodeUnits hx'} {v'' : NodeUnits hx''} {f : ρ ⟶ ρ'} {φ : R ⟶ R'}
  {hp : ∀ i, x' i = testHom φ ≫ x (labelMap f i)} {a : ∀ n : ChainNode ρ', (NodeFunctions x' n)ˣ}

/-- Units that carry one cocycle to another do so after units that restrict to each other. -/
theorem Carries.mul_unit (ha : Carries v v' f φ hp a) (w : DiscUnits hx') :
    Carries v v' f φ hp fun n => a n * w.unit n := fun n n' h => by
  rw [← mul_assoc, ha h, map_mul, w.map_unit h, mul_right_comm]

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- Composites of morphisms by values at units, over given composites. -/
theorem hom_comp_of_eq {g : ρ' ⟶ ρ''} {ψ : R' ⟶ R''}
    {hq : ∀ i, x'' i = testHom ψ ≫ x' (labelMap g i)} {h : ρ ⟶ ρ''} {χ : R ⟶ R''}
    {hr : ∀ i, x'' i = testHom χ ≫ x (labelMap h i)}
    {b c : ∀ n : ChainNode ρ'', (NodeFunctions x'' n)ˣ} (ho : f ≫ g = h) (hm : φ ≫ ψ = χ)
    (ha : Carries v v' f φ hp a) (hb : Carries v' v'' g ψ hq b) (hc : Carries v v'' h χ hr c)
    (e : ∀ n : ChainNode ρ'', c n = mapUnit (nodeLift g ψ hq n)
      (mapUnit (nodeLift f φ hp (n.lift g)) (v.unit (n.lift h) ((n.lift g).lift f)) *
        a (n.lift g)) * b n) :
    ChainPoint.Hom.comp (hom T l ha) (hom T l hb) = hom T l hc := by
  subst ho hm
  exact hom_comp T l ha hb hc e

end NodeUnits

/-- Functions less constants restrict to smaller discs. -/
theorem map_curveValue_sub_baseHom [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {V : X.left.Opens} {D D' : PuncturedDiscData X} (f : D ⟶ D')
    (hV : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V) (hV' : ∀ q ∈ D'.points, ⊤ ≤ q.left ⁻¹ᵁ V)
    (t : Γ(X.left, V)) {r : D.algebra} {r' : D'.algebra} (e : f.map.hom r = r') :
    (functionsFunctor.map f).hom
      (curveValue (discCurvePoint D) (le_preimage_discCurvePoint hV) t - D.baseHom r) =
      curveValue (discCurvePoint D') (le_preimage_discCurvePoint hV') t - D'.baseHom r' := by
  rw [map_sub, PuncturedDiscData.functionsFunctor_baseHom, e,
    map_curveValue (testHom_discCurvePoint f) _ (le_preimage_discCurvePoint hV')]

namespace SpacedSteps

variable {K : CommAlgCat.{u} k} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  (p : ChartedPoint K X)

section Turn

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
  {A B C : SpacedSteps.{u, w} p.value}

/-- **The automorphism of a chain by units on the discs.** -/
def turn (w : DiscUnits (A.disjoint_points p)) : ChainPoint.Hom (A.chain p T l) (A.chain p T l) :=
  NodeUnits.hom T l (w.carries (A.units p) (hp := (Hom.id A).points_eq p))

variable (A) in
/-- The automorphism by one is the identity. -/
theorem turn_one : turn p T l (1 : DiscUnits (A.disjoint_points p)) =
    ChainPoint.Hom.id (A.chain p T l) :=
  Transitions.hom_eq_id
    (((1 : DiscUnits (A.disjoint_points p)).carries (A.units p)).transitions T l) fun n =>
      (congrArg (cocharacterPoint T l)
        (A.unit_eq_one p (congrArg ChainNode.inputs (ChainNode.lift_id n)))).symm

/-- Automorphisms compose as their units. -/
theorem turn_comp_turn (w w' : DiscUnits (A.disjoint_points p)) :
    ChainPoint.Hom.comp (turn p T l w) (turn p T l w') = turn p T l (w * w') := by
  refine NodeUnits.hom_comp_of_eq T l (Category.id_comp _) (Category.id_comp _) _ _ _ fun n => ?_
  refine congrArg (· * w'.unit n) (Eq.symm ?_)
  refine (congrArg _ ((congrArg (· * w.unit (n.lift (𝟙 _))) ((congrArg _ (A.unit_eq_one p
    (congrArg ChainNode.inputs (ChainNode.lift_id _).symm))).trans (map_one _))).trans
      (one_mul _))).trans ?_
  exact w.mapUnit_of_eq (ChainNode.lift_id n) _ rfl

variable (A) in
/-- The chain map of the identity. -/
theorem Hom.id_chain : (Hom.id A).chain p T l = ChainPoint.Hom.id (A.chain p T l) :=
  turn_one p T l A

/-- **A composite through a part differs from the direct map** by the units between the lifts of the
nodes. -/
theorem Hom.comp_chain_eq (f : A.Hom B) (g : B.Hom C) (h : A.Hom C)
    (ho : f.operation ≫ g.operation = h.operation) (hm : f.map ≫ g.map = h.map)
    (w : DiscUnits (C.disjoint_points p))
    (hw : ∀ n, w.unit n = mapUnit (nodeLift g.operation g.map (g.points_eq p) n)
      (mapUnit (nodeLift f.operation f.map (f.points_eq p) (n.lift g.operation))
        ((A.units p).unit (n.lift h.operation) ((n.lift g.operation).lift f.operation)))) :
    ChainPoint.Hom.comp (f.chain p T l) (g.chain p T l) =
      ChainPoint.Hom.comp (h.chain p T l) (turn p T l w) := by
  refine (NodeUnits.hom_comp_of_eq T l ho hm (f.carries_one p) (g.carries_one p)
    ((h.carries_one p).mul_unit w) fun n => ?_).trans
    (NodeUnits.hom_comp_of_eq T l (Category.comp_id _) (Category.comp_id _) (h.carries_one p)
      (w.carries (C.units p)) ((h.carries_one p).mul_unit w) fun n => ?_).symm
  · refine (one_mul _).trans ((hw n).trans ?_)
    exact ((mul_one _).trans (congrArg _ (mul_one _))).symm
  · refine congrArg (· * w.unit n) (Eq.symm ?_)
    refine (congrArg _ ((mul_one _).trans ((congrArg _ (A.unit_eq_one p ?_)).trans
      (map_one _)))).trans (map_one _)
    rw [ChainNode.lift_id]

end Turn

variable (A : SpacedSteps.{u, w} p.value) (σ : K ⟶ A.algebra)

/-- The coordinate less its value at one more place. -/
def awayFunction (n : ChainNode A.operation) : NodeFunctions (A.points p) n :=
  curveValue (discCurvePoint (n.disc (A.points p)))
      (le_preimage_discCurvePoint (le_preimage_of_mem_disc (A.top_le_points p) n)) p.coordinate -
    (n.disc (A.points p)).baseHom (σ.hom p.value)

variable (h : ∀ j, IsUnit ((A.place j).hom p.value - σ.hom p.value))

include h in
theorem isUnit_awayFunction (n : ChainNode A.operation) : IsUnit (A.awayFunction p σ n) := by
  have hq : ⊤ ≤ (testHom σ ≫ p.point).left ⁻¹ᵁ p.opens :=
    (testHom σ).left.preimage_mono p.top_le
  have e : σ.hom p.value = curveValue (testHom σ ≫ p.point) hq p.coordinate :=
    map_curveValue rfl p.top_le hq _
  rw [awayFunction, e]
  refine isUnit_curveValue_sub _ p.isAffineOpen (le_preimage_of_mem_disc (A.top_le_points p) n)
    p.isCoordinate hq fun q hq' m hm hmem => ?_
  obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq'
  rw [A.curveValue_points p, ← e] at hmem
  exact (hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (h j))).elim

/-- **The coordinate less its value at a place away from the steps**, as units on all discs. -/
def awayUnits : DiscUnits (A.disjoint_points p) where
  unit n := (A.isUnit_awayFunction p σ h n).unit
  map_unit {n n'} hn := Units.ext (map_curveValue_sub_baseHom
    (ChainNode.discHom (A.disjoint_points p) hn) (le_preimage_of_mem_disc (A.top_le_points p) n)
    (le_preimage_of_mem_disc (A.top_le_points p) n') p.coordinate rfl)

end SpacedSteps

end SatakeTheory
