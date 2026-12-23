import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepCuts
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSigns

/-!
# Chains with agreeing bundles are cut out

In the prestack of chains with roots over an operation those whose bundles agree at given pairs of
cuts are cut out by finitely many functions at every point.  So they and the chains that avoid
them are a cut-out locus, to which Kashiwara's theorem applies.

## Main definitions

* `SatakeTheory.LocalHecke.agreeing hL R`: the chains whose bundles agree at the pairs of cuts in `R`.

## Main results

* `SatakeTheory.LocalHecke.cutOut_agreeing`: they are cut out.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.LoopFamilies LanglandsStatement.FactorisationOperation

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The chains with roots over an operation whose bundles at the given pairs of cuts agree. -/
def agreeing [IsProper X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {ρ : FactorisationOperation.{u + 1}} (R : Set (ChainNode ρ × ChainNode ρ)) :
    Set (localFibre hL ρ).obj :=
  {w | ∀ p ∈ R, UnitLocus.CutsExtend w.1.chain (nodeAt w.2.symm p.1) (nodeAt w.2.symm p.2)}

/-- Along an equality of operations a map reaches all labels, and its cuts lift to those of the same
name. -/
theorem surjective_and_le_lift_nodeAt {ρ ρ₁ ρ₂ : FactorisationOperation.{u + 1}} (e₁ : ρ = ρ₁)
    (e₂ : ρ = ρ₂) {o : ρ₁ ⟶ ρ₂} (ho : o = eqToHom (e₁.symm.trans e₂)) :
    Function.Surjective (labelMap o) ∧ ∀ n : ChainNode ρ,
      aroundAll (nodeAt e₁ n) ∅ ≤ (aroundAll (nodeAt e₂ n) ∅).lift o := by
  subst e₁ e₂ ho
  exact ⟨fun j => ⟨j, labelMap_id j⟩, fun n => (ChainNode.lift_id _).ge⟩

/-- An operation has finitely many nodes. -/
theorem finite_chainNode (ρ : FactorisationOperation.{w}) : Finite (ChainNode ρ) :=
  Finite.of_injective (fun n : ChainNode ρ => (n.support, n.punctured, n.inputs)) fun _ _ e =>
    ChainNode.ext (congrArg Prod.fst e) (congrArg (fun t => t.2.1) e) (congrArg (fun t => t.2.2) e)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- Finitely many functions decide at the parts of a chain on all labels whether the bundles at two
cuts agree. -/
theorem exists_finset_cutsExtend (A : ChainPoint.{u, w} X (hopfGroup k H))
    (n n' : ChainNode A.operation) :
    ∃ T : Finset A.algebra, ∀ (B : ChainPoint.{u, w} X (hopfGroup k H)) (f : ChainPoint.Hom A B)
      (m m' : ChainNode B.operation), Function.Surjective (labelMap f.operation) →
      aroundAll n ∅ ≤ (aroundAll m ∅).lift f.operation →
      aroundAll n' ∅ ≤ (aroundAll m' ∅).lift f.operation →
        (UnitLocus.CutsExtend B m m' ↔ ∀ r ∈ T, f.map.hom r = 0) := by
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_nodesAgree A (Hecke.le_topNode n.isHecke n ∅)
    (Hecke.le_topNode n.isHecke n' ∅) rfl rfl rfl
  refine ⟨T, fun B f m m' hl e e' => ?_⟩
  obtain ⟨d, hd⟩ := UnitLocus.exists_discHom B.points (n₀ := aroundAll m ∅) (n₁ := aroundAll m' ∅)
    rfl rfl
  have htop : Hecke.topNode n.isHecke ≤ (Hecke.topNode m.isHecke).lift f.operation :=
    ⟨Set.subset_univ _, fun j _ _ => (hl j).imp fun _ hi => ⟨trivial, hi⟩,
      fun _ _ j _ _ => (hl j).imp fun _ hi => ⟨trivial, hi⟩⟩
  have h := hT B f (Hecke.le_topNode m.isHecke m ∅) (Hecke.le_topNode m.isHecke m' ∅) d hd e e' htop
    rfl rfl rfl fun j _ => (hl j).imp fun _ hi => ⟨trivial, hi⟩
  exact ⟨fun ⟨d', hd', h'⟩ => h.1 (PuncturedDiscData.Hom.ext (hd'.trans hd.symm) ▸ h'),
    fun hr => ⟨d, hd, h.2 hr⟩⟩

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **The chains with agreeing bundles at given cuts are cut out.** -/
theorem cutOut_agreeing {ρ : FactorisationOperation.{u + 1}} (R : Set (ChainNode ρ × ChainNode ρ)) :
    Kashiwara.CutOut (localFibre hL ρ) (agreeing hL R) (Kashiwara.avoiding _ (agreeing hL R)) := by
  classical
  refine Kashiwara.cutOut_avoiding fun a => ?_
  have := finite_chainNode ρ
  let _ := Fintype.ofFinite (ChainNode ρ × ChainNode ρ)
  choose T hT using fun p : ChainNode ρ × ChainNode ρ =>
    exists_finset_cutsExtend a.1.chain (nodeAt a.2.symm p.1) (nodeAt a.2.symm p.2)
  refine ⟨(Finset.univ.filter (· ∈ R)).biUnion T, fun b φ => ?_⟩
  obtain ⟨hl, hn⟩ := surjective_and_le_lift_nodeAt a.2.symm b.2.symm
    (LanglandsSpectral.fiber_map_fst (RootedChainPoint.toBase k H X) φ)
  have key := fun p => hT p b.1.chain φ.1.chain _ _ hl (hn p.1) (hn p.2)
  constructor
  · intro hb r hr
    obtain ⟨p, hp, hr⟩ := Finset.mem_biUnion.1 hr
    exact (key p).1 (hb p (Finset.mem_filter.1 hp).2) r hr
  · exact fun h p hp => (key p).2 fun r hr =>
      h r (Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩, hr⟩)

end SatakeTheory.LocalHecke

end
