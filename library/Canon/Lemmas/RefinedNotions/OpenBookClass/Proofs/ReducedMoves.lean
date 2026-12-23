/-
Isomorphisms of Floer groups over the integers that reduce to those of moves modulo two.
-/
import Canon.Lemmas.FloerTheory.ContactClass.Proofs.SubordinateReduction
import Canon.Lemmas.FloerAnalysis.Naturality.InducedReduction
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.AnyMoves
import Canon.StatementNotions.SignedStepMap

/-!
# Isomorphisms that reduce to moves

An isomorphism of Floer groups over the integers reduces to moves when some composite of the maps of
moves over the field with two elements carries the reductions of classes to those of their images.
Changes of signs reduce to the identity, and diffeomorphisms to their tautological maps.

## Main definition

* `RefinedNotions.OpenBookClass.ReducesToMoves e`: the isomorphism `e` reduces to moves.

## Main results

* `RefinedNotions.OpenBookClass.reducesToMoves_of_signs`: equivalent systems of orientations.
* `RefinedNotions.OpenBookClass.reducesToMoves_of_diffeomorphism`: diffeomorphisms.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set StatementNotions
open FurtherProofs.ContactClass
open FloerTheory.ContactClass (existsUnique_reducesModTwo_vertex)
open scoped Manifold Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' n'' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} {o'' : n''.diagram.Orientations}

/-- The isomorphism `e` of Floer groups over the integers *reduces to moves*: some composite of the
maps of moves over the field with two elements carries the reductions of classes to those of their
images. -/
def ReducesToMoves (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') : Prop :=
  ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, IsMovesMap n n' m ∧
    ∀ h g, IsModTwoReduction h g → IsModTwoReduction (e h) (m g)

namespace ReducesToMoves

variable {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
  {e' : integralGroup n' o' ≃ₗ[ℤ[X]] integralGroup n'' o''}

theorem refl (o : n.diagram.Orientations) :
    ReducesToMoves (.refl ℤ[X] (integralGroup n o)) :=
  ⟨_, .refl, fun _ _ h => h⟩

theorem trans (h : ReducesToMoves e) (h' : ReducesToMoves e') : ReducesToMoves (e.trans e') := by
  obtain ⟨m, hm, hr⟩ := h
  obtain ⟨m', hm', hr'⟩ := h'
  exact ⟨_, hm.trans hm', fun a g ha => hr' _ _ (hr a g ha)⟩

theorem symm (h : ReducesToMoves e) : ReducesToMoves e.symm := by
  obtain ⟨m, hm, hr⟩ := h
  refine ⟨m.symm, hm.symm, fun a g ha => ?_⟩
  obtain ⟨b, hb, -⟩ := existsUnique_reducesModTwo_vertex n o (e.symm a)
  have h1 : AnalyticDiagram.ReducesModTwo a (m b) := (e.apply_symm_apply a) ▸ hr _ _ hb
  exact (m.symm_apply_eq.2 ((existsUnique_reducesModTwo_vertex n' o' a).unique ha h1)) ▸ hb

/-- A move whose map carries reductions to reductions. -/
theorem of_isStepMap {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : IsStepMap n n' m)
    (hb : Function.Bijective m)
    (hr : ∀ h g, IsModTwoReduction h g → IsModTwoReduction (e h) (m g)) : ReducesToMoves e :=
  ⟨_, .tail .refl (e := .ofBijective m hb) hm, hr⟩

end ReducesToMoves

/-- A map over the integers and one modulo two that match the same generators. -/
theorem isModTwoReduction_of_isInducedBySignedRelation {D D' : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {J' : D'.StructurePath} {o : D.Orientations} {o' : D'.Orientations}
    {r : D.SymProduct → D'.SymProduct → Prop} {ε : D.Generator → ℤˣ}
    {e : D.integralHomology o J Flavour.hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' Flavour.hat (D'.spinGenerators s)}
    (he : IsInducedBySignedRelation r ε o o' .hat J J' (D.spinGenerators s) (D'.spinGenerators s) e)
    {m : D.homology J Flavour.hat (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' Flavour.hat (D'.spinGenerators s)}
    (hm : InducesOnHomology (levelMap (pointCoefficient fun (x : D.spinGenerators s)
      (y : D'.spinGenerators s) => r x.1.1 y.1.1) Flavour.hat.levels) m) {h g}
    (hg : IsModTwoReduction h g) : IsModTwoReduction (e h) (m g) := by
  have := AnalyticBridge.finite_generator D'
  refine isModTwoReduction_of_inducesOnHomology (fun x y => ?_) he hm hg
  unfold signedPointCoefficient pointCoefficient
  split_ifs
  · change (((ε x.1 : ℤˣ) : ℤ) : ZMod 2) = 1
    rcases Int.units_eq_one_or (ε x.1) with h | h <;> rw [h] <;> decide
  · exact Int.cast_zero

/-- A change to an equivalent system of orientations reduces to the identity. -/
theorem reducesToMoves_of_signs {o o' : n.diagram.Orientations} {ε : n.diagram.Generator → ℤˣ}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o'}
    (he : IsInducedBySignedRelation (fun x y => x = y) ε o o' .hat n.path n.path
      (n.diagram.spinGenerators s) (n.diagram.spinGenerators s) e.toLinearMap) :
    ReducesToMoves e := by
  refine ⟨_, .refl, fun h g hg => ?_⟩
  have h1 : levelMap (pointCoefficient fun x y : n.diagram.spinGenerators s => x.1.1 = y.1.1)
      Flavour.hat.levels = LinearMap.id := by
    rw [levelMap_pointCoefficient_equiv (Equiv.refl _) fun x y =>
      ⟨fun h => Subtype.ext (Subtype.ext h.symm), fun h => h ▸ rfl⟩, Equiv.coe_refl, Prod.map_id,
      Finsupp.lmapDomain_id]
  exact isModTwoReduction_of_isInducedBySignedRelation he (m := .id) (h1 ▸ .id) hg

/-- The isomorphism of a diffeomorphism isotopic to the identity reduces to its tautological map. -/
theorem reducesToMoves_of_diffeomorphism {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hh : IsTransport d.toDiffeomorph n.diagram n.path n'.diagram n'.path h)
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsInducedBySignedRelation (Carries h) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap) :
    ReducesToMoves e := by
  obtain ⟨m, hm, hb⟩ :=
    exists_isTautologicalMap (FurtherTheory.Naturality.pushesForward_self hd s) ⟨h, hh⟩
  refine .of_isStepMap (.diffeomorphism d hd m hm) hb fun a g hg => ?_
  obtain ⟨-, k, hk, hm⟩ := hm
  obtain rfl : k = h := Homeomorph.ext fun p =>
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hk.1.2.2.2.1 p).trans (congrFun hh.1.2.2.2.1 p).symm)
  exact isModTwoReduction_of_isInducedBySignedRelation he hm hg

end RefinedNotions.OpenBookClass
