import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingCuts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StratumDetect
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleFrames
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialFibres

/-!
# The chains over an operation whose bundles all agree

The chains with roots over an operation whose bundles agree at all cuts form a prestack in
groupoids.  The trivial chains map to it, their tuples of points are a retraction, and every chain
over a reduced algebra is trivial smooth locally.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions and results

* `SatakeTheory.chainTuples`: the tuples of the chains over an operation;
* `SatakeTheory.idleFibre`: the chains whose bundles all agree;
* `SatakeTheory.trivialIdle`: the trivial chains among them;
* `SatakeTheory.exists_hom_trivialIdle`: they are all chains, smooth locally.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra SSet
  LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
open DerivedGeometry.ClassicalPrestack (ofFunctor restrictPoints restrictPointsι restrictPointsLift)
open LanglandsStatement.FactorisationOperation (colour Label labelMap)
open LanglandsTheory.LoopFamilies (nodeAt)
open SatakeTheory.LocalHecke

namespace SatakeTheory

section Tuples

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (ρ : FactorisationOperation.{u + 1})

/-- The tuples of points of the chains over an operation. -/
def chainTuples : (localFibre hL ρ).toBasedCategory ⥤ᵇ
    (ofFunctor (colourTuples X (colour ρ))).toBasedCategory where
  toFunctor :=
    { obj := fun a => ⟨(localFibre hL ρ).p.obj a, ⟨fun i => labelPoint hL i a, fun i j h =>
        a.1.chain.disjoint _ _ fun h' => h ((eqToHom a.2).post.reflects _ _ _ i j h')⟩⟩
      map := fun φ => CategoryOfElements.homMk _ _ ((localFibre hL ρ).p.map φ)
        (Subtype.ext (funext fun i => labelPoint_map hL i φ))
      map_id := fun _ => CategoryOfElements.ext _ _ _ ((localFibre hL ρ).p.map_id _)
      map_comp := fun _ _ => CategoryOfElements.ext _ _ _ ((localFibre hL ρ).p.map_comp _ _) }
  w := rfl

end Tuples

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}}

/-- Morphisms keep the agreement of bundles. -/
theorem mem_agreeing_of_hom {R : Set (ChainNode ρ × ChainNode ρ)} {a b : (localFibre hL ρ).obj}
    (φ : a ⟶ b) (ha : a ∈ agreeing hL R) : b ∈ agreeing hL R := fun p hp => by
  obtain ⟨hl, hn⟩ := surjective_and_le_lift_nodeAt a.2.symm b.2.symm
    (LanglandsSpectral.fiber_map_fst (RootedChainPoint.toBase k H X) φ)
  exact UnitLocus.CutsExtend.map φ.1.chain hl (hn p.1) (hn p.2) (ha p hp)

variable (ρ) in
/-- **The chains with roots over an operation whose bundles all agree.** -/
def idleFibre : ClassicalPrestack k :=
  restrictPoints (localFibre hL ρ) (agreeing hL Set.univ) fun φ => mem_agreeing_of_hom hL φ

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] [CharZero k]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

omit [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The bundles of a trivial chain agree. -/
theorem cutsExtend_trivialChain {R : CommAlgCat.{u} k} (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) (n n' : ChainNode ρ) :
    UnitLocus.CutsExtend (UnitSection.trivialChain H ρ x hx) n n' := by
  obtain ⟨d, hd⟩ := UnitLocus.exists_discHom x (n₀ := aroundAll n ∅) (n₁ := aroundAll n' ∅) rfl rfl
  exact ⟨d, hd, ChainPoint.Sanity.trivialMap _, ChainPoint.Sanity.trivialMap_comp
    (ChainPoint.functionsTestHom_comp _ _ _ ((Category.comp_id _).trans hd))⟩

variable (ρ) in
/-- **The trivial chains** among those whose bundles all agree. -/
def trivialIdle :
    (ofFunctor (colourTuples X (colour ρ))).toBasedCategory ⥤ᵇ (idleFibre hL ρ).toBasedCategory :=
  restrictPointsLift (hP := fun φ => mem_agreeing_of_hom hL φ) (trivialFibre hL hH ρ)
    fun z p _ => cutsExtend_trivialChain z.2.1 z.2.2 p.1 p.2

/-- The tuples of the trivial chains. -/
theorem trivialIdle_comp_chainTuples : (trivialIdle hL ρ hH).toFunctor ⋙
    ((restrictPointsι _ _ fun φ => mem_agreeing_of_hom hL φ).comp (chainTuples hL ρ)).toFunctor =
      CategoryTheory.Functor.id _ := by
  refine CategoryTheory.Functor.hext (fun z => ?_) fun z w f => ?_
  · rfl
  · rfl

/-- **Every chain whose bundles all agree is trivial smooth locally.** -/
theorem exists_hom_trivialIdle (b : (idleFibre hL ρ).obj)
    (p : PrimeSpectrum ((idleFibre hL ρ).p.obj b)) :
    ∃ (y : (ofFunctor (colourTuples X (colour ρ))).obj) (m : b ⟶ (trivialIdle hL ρ hH).obj y),
      ((idleFibre hL ρ).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((idleFibre hL ρ).p.map m).hom.toRingHom) := by
  obtain ⟨⟨A, hA⟩, hb⟩ := b
  subst hA
  obtain ⟨S, x, hx, m, ho, hm, hp⟩ :=
    exists_hom_trivialRoots hH A (fun n n' => hb (n, n') trivial) p
  exact ⟨⟨S, ⟨x, hx⟩⟩, ⟨m, IsHomLift.of_fac' _ _ _ rfl rfl (ho.trans
    ((Category.id_comp _).trans (Category.id_comp _)).symm)⟩, hm, hp⟩

end SatakeTheory

end
