import Canon.LanglandsStatement.SatakeFunctor.ChainSections
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.UnitChains
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.WeightSections

/-!
# Adjoint sections of chains that a cocharacter glues

A basis of weight vectors of the Lie algebra gives a basis of the adjoint sections at each node of a
chain that a cocharacter glues at units.  In it agreeing sections have coordinates that differ by
powers of the units, and morphisms by values at units multiply them by powers of these.

## Main definitions

* `SatakeTheory.NodeUnits.frame`: the basis of the sections at a node.

## Main results

* `SatakeTheory.NodeUnits.mem_agreeing_iff`: agreeing sections.
* `SatakeTheory.NodeUnits.repr_pushSections`: morphisms over the identity.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.ChainPoint (pushSections pushTorsor)

namespace SatakeTheory

/-- The map of sections of a morphism is restriction to the lifted node, then the bundle map. -/
theorem pushSections_eq_pullback {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {L : Set (Label A.operation)} {L' : Set (Label B.operation)} {n : ChainNode A.operation}
    {n' : ChainNode B.operation} (h : n.around L ≤ (n'.around L').lift f.operation)
    (s : A.SectionsOn L n) :
    pushSections f h s =
      DiscSections.pullback (ChainPoint.liftDiscHom f.operation f.map f.points_eq (n'.around L'))
        (f.torsor (n'.around L'))
        (DiscSections.pullback (ChainNode.discHom A.disjoint h) (A.restrict h) s) :=
  (DiscSections.pullback_pullback (A.restrict h) (f.torsor (n'.around L')) (pushTorsor f h) rfl
    s).symm

namespace NodeUnits

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : BorelTorus k H Λ) (l : Λ →+ ℤ) {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x} (v : NodeUnits hx)
  {I : Type*} [Fintype I] (b : Module.Basis I k (adjointComodule k H))

/-- The basis of the sections at a node from a basis of the Lie algebra. -/
abbrev frame (L : Set (Label ρ)) (n : ChainNode ρ) :
    Module.Basis I (functionsFunctor.obj ((v.chain T l).discOn L)) ((v.chain T l).SectionsOn L n) :=
  discFrame b ((v.chain T l).discOn L)

variable {χ : I → Λ} (hb : ∀ i, b i ∈ FDComod.weightSpace T.torus (adjointComodule k H) (χ i))
include hb

/-- **Agreeing sections of two nodes** have coordinates that differ by powers of the units. -/
theorem mem_agreeing_iff {L : Set (Label ρ)} {n n' : ChainNode ρ} (h : ChainNode.AgreesOff n n' L)
    (p : (v.chain T l).SectionsOn L n × (v.chain T l).SectionsOn L n') :
    p ∈ (v.chain T l).agreeing h ↔ ∀ i,
      (functionsFunctor.map (ChainNode.discHom hx (n'.around_le_offPoints L))).hom
          ((v.frame T l b L n).repr p.1 i) *
        (v.unit (n.around L) (n'.offPoints L) ^ (-l (χ i)) :
          (NodeFunctions x (n'.offPoints L))ˣ).val =
      (functionsFunctor.map (ChainNode.discHom hx (n'.around_le_offPoints L))).hom
          ((v.frame T l b L n').repr p.2 i) *
        (v.unit (n'.around L) (n'.offPoints L) ^ (-l (χ i)) :
          (NodeFunctions x (n'.offPoints L))ˣ).val := by
  let f : (v.chain T l).discOn L ⟶ (n'.offPoints L).disc x :=
    ChainNode.discHom hx (n'.around_le_offPoints L)
  have k₀ := repr_pullback_discFrame l hb (f := f) (v.unit (n.around L) (n'.offPoints L))
    ((v.chain T l).restrict h.around_le) rfl p.1
  have k₁ := repr_pullback_discFrame l hb (f := f) (v.unit (n'.around L) (n'.offPoints L))
    ((v.chain T l).restrict (n'.around_le_offPoints L)) rfl p.2
  refine (discFrame b ((n'.offPoints L).disc x)).repr.injective.eq_iff.symm.trans
    (Finsupp.ext_iff.trans (forall_congr' fun i => ?_))
  exact iff_of_eq (congrArg₂ (· = ·) (k₀ i) (k₁ i))

/-- **A morphism over the identity** by values at units multiplies the coordinates by their
powers. -/
theorem repr_pushSections {hp : ∀ i, x i = testHom (𝟙 R) ≫ x (labelMap (𝟙 ρ) i)}
    {a : ∀ n : ChainNode ρ, (NodeFunctions x n)ˣ} (ha : Carries v v (𝟙 ρ) (𝟙 R) hp a)
    {L : Set (Label ρ)} {n : ChainNode ρ} (h : n.around L ≤ (n.around L).lift (𝟙 ρ))
    {u : (functionsFunctor.obj ((v.chain T l).discOn L) : Type u)ˣ} (hu : a (n.around L) = u)
    (s : (v.chain T l).SectionsOn L n) (i : I) :
    (v.frame T l b L n).repr (pushSections (NodeUnits.hom T l ha) h s) i =
      (u ^ (-l (χ i)) : (functionsFunctor.obj ((v.chain T l).discOn L) : Type u)ˣ).val *
        (v.frame T l b L n).repr s i := by
  let f := ChainNode.discHom hx h
  let g := nodeLift (𝟙 ρ) (𝟙 R) hp (n.around L)
  have k₀ := repr_pullback_discFrame l hb (f := f)
    (v.unit (n.around L) ((n.around L).lift (𝟙 ρ))) ((v.chain T l).restrict h) rfl s i
  have k₁ := repr_pullback_discFrame l hb (f := g) (a (n.around L))
    ((NodeUnits.hom T l ha).torsor (n.around L)) rfl
    (DiscSections.pullback f ((v.chain T l).restrict h) s) i
  have hfg : ∀ r, (functionsFunctor.map g).hom ((functionsFunctor.map f).hom r) = r := fun r => by
    have e : f ≫ g = 𝟙 _ := PuncturedDiscData.Hom.ext (Category.id_comp _)
    have h := congrArg (fun φ => (functionsFunctor.map φ).hom r) e
    rw [functionsFunctor.map_comp, functionsFunctor.map_id] at h
    exact h
  have hv : v.unit (n.around L) ((n.around L).lift (𝟙 ρ)) = 1 := by
    rw [ChainNode.lift_id]
    exact v.unit_self _
  rw [hv, one_zpow, Units.val_one, mul_one] at k₀
  refine (congrArg (fun z => (v.frame T l b L n).repr z i)
    (pushSections_eq_pullback (NodeUnits.hom T l ha) h s)).trans (k₁.trans ?_)
  refine (congrArg₂ (· * ·) ((congrArg (functionsFunctor.map g).hom k₀).trans (hfg _))
    (congrArg (fun z => (z ^ (-l (χ i)) : (NodeFunctions x (n.around L))ˣ).val) hu)).trans ?_
  exact mul_comm _ _

end NodeUnits

end SatakeTheory
