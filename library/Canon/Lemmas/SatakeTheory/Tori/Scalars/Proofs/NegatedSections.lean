import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Preimage
import Canon.Lemmas.LanglandsTheory.Family.RetractedPosition
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.VertexRestriction
import Canon.Lemmas.SatakeTheory.TupleFibre.Positions
import Canon.Lemmas.SatakeTheory.TupleFibre.SpaceSections

/-!
# Modules negated at the loops of a position are closed under colimits

Let the modules at a position of a tuple be the crystals on a prestack, and let a set of loops of
the points there be those of an involution of the prestack.  Then the modules over the tuple that
are negated at these loops are closed under small colimits.

## Main results

* `SatakeTheory.isClosedUnderSmallColimits_of_isEquivalence`: closure under colimits along
  equivalences.
* `SatakeTheory.isClosedUnderSmallColimits_negatedAt`
-/

universe w u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory
open LanglandsTheory.Sections (positionPoints positionBase toParts)

namespace SatakeTheory

/-- **Closure under colimits along an equivalence**, for sets that are closed under equivalences. -/
theorem isClosedUnderSmallColimits_of_isEquivalence {C D : SSet.{u}} {G : C ⟶ D}
    (hG : InfinityCat.IsEquivalence G) {P : Set (D _⦋0⦌)}
    (hP : ∀ {y z : D _⦋0⦌} (e : Edge y z), InfinityCat.IsInvertibleEdge e → z ∈ P → y ∈ P)
    (h : IsClosedUnderSmallColimits.{w} C (G.app (op ⦋0⦌) ⁻¹' P)) :
    IsClosedUnderSmallColimits.{w} D P := by
  obtain ⟨hC, hD, J, hGJ, hJG⟩ := id hG
  have hJ : InfinityCat.IsEquivalence J := ⟨hD, hC, G, hJG.symm, hGJ.symm⟩
  refine (congrArg (IsClosedUnderSmallColimits.{w} D) (Set.ext fun y => ?_)).mp
    (h.preimage hJ.preservesSmallColimits)
  obtain ⟨e, he⟩ := hJG.exists_edge y
  obtain ⟨e', he'⟩ := hJG.symm.exists_edge y
  exact ⟨hP e' he', hP e he⟩

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {σ₀ : ComposableArrows O 0} {r : Fin (π.obj (σ₀.obj 0)).card} {Z : ClassicalPrestack k}

/-- **Modules negated at the loops of an involution** at a position are closed under small
colimits. -/
theorem isClosedUnderSmallColimits_negatedAt
    (j : positionPoints ω σ₀ r ⟶ (Prestack.dgPoints Z.deRham : SSet.{u + 1}))
    (hj : j ≫ Prestack.dgPoints.algebra Z.deRham = pullback.snd _ _ ≫ β)
    (hG : InfinityCat.IsEquivalence (positionSections (moduleFamilyProj k) j hj))
    {L : Set ((positionPoints ω σ₀ r) _⦋1⦌)}
    (hL : ∀ e ∈ L, (positionPoints ω σ₀ r).δ 0 e = (positionPoints ω σ₀ r).δ 1 e)
    {γ : Z.baseCenter} (hγ : γ * γ = 1)
    (h : ∀ N, (∀ e ∈ L, Prestack.IsNegatedBy Z.deRham N (j.app _ e)) ↔
      ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy Z.deRham N e) :
    IsClosedUnderSmallColimits.{u} (vertexSections ω β (moduleFamilyProj k) σ₀)
      {y | ∀ e ∈ L, Prestack.IsNegationEdge
        ((operationPoints.base ω β _).app _ ((positionPoints ω σ₀ r).δ 1 e))
        ((toParts ω σ₀ r ≫ sectionValue y).app _ ((positionPoints ω σ₀ r).δ 1 e))
        ((toParts ω σ₀ r ≫ sectionValue y).app _ e)} := by
  have := quasicategory_moduleBase k
  have := quasicategory_sectionsOver (innerFibration_moduleFamilyProj k) (positionBase ω β σ₀ r)
  have hb : positionBase ω β σ₀ r ≫ fst _ _ = operationPoints.base ω β _ :=
    ((comp_lift_eq_positionBase j hj).symm =≫ _).trans
      ((Category.assoc _ _ _).trans ((j ≫= lift_fst _ _).trans hj))
  have hone : ∀ c, (positionBase ω β σ₀ r ≫ snd _ _).app _ c = NFin.pt.{u + 1} 1 := fun c => by
    rw [← comp_lift_eq_positionBase j hj, Category.assoc, lift_snd, SSet.comp_const,
      SSet.const_app_vertex]
  have hS : IsClosedUnderSmallColimits.{u} (sectionsOver (moduleFamilyProj k)
      (positionBase ω β σ₀ r)) {y | ∀ e ∈ L, Prestack.IsNegationEdge
        ((positionBase ω β σ₀ r ≫ fst _ _).app _ ((positionPoints ω σ₀ r).δ 1 e))
        ((sectionValue y).app _ ((positionPoints ω σ₀ r).δ 1 e)) ((sectionValue y).app _ e)} := by
    refine isClosedUnderSmallColimits_of_isEquivalence hG (fun g hg hz e he => ?_) ?_
    · obtain ⟨I⟩ := hg.nonempty_invStruct
      refine isNegationEdge_sectionValue_of_edge (innerFibration_moduleFamilyProj k) hone I.inv ?_
        (hL e he) (hz e he)
      exact ⟨g, g, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
    · refine (congrArg (IsClosedUnderSmallColimits.{u} _) (Set.ext fun N => ?_)).mp
        (isClosedUnderSmallColimits_negatedSheaves γ hγ)
      refine (h N).symm.trans (forall₂_congr fun e _ => ?_)
      have hs : sectionValue ((positionSections (moduleFamilyProj k) j hj).app _ N) =
          j ≫ Prestack.sectionMap _ N := (sectionValue_positionSections j hj N).trans
        (j ≫= (Prestack.sectionMap_eq_qcohFamily N).symm)
      refine (ModuleFibre.isNegationEdge_comp_iff j (hj.trans hb.symm) N e).symm.trans
        (Iff.of_eq (congrArg (fun s : positionPoints ω σ₀ r ⟶ moduleFamily k =>
          Prestack.IsNegationEdge _ (s.app _ _) (s.app _ e)) hs.symm))
  refine (congrArg (IsClosedUnderSmallColimits.{u} _) (Set.ext fun y => ?_)).mp
    (hS.preimage (preservesSmallColimits_restriction_vertexBase ω β σ₀ (toParts ω σ₀ r) rfl))
  refine forall₂_congr fun e _ => ?_
  rw [sectionValue_restriction, hb]

end SatakeTheory
