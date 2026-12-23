/-
Discs show the dual core of a triple placed at a side of a surgered manifold.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Placed.Proofs.SolidTorus

/-!
# Discs show the dual core of a placed triple

A triple of families of circles that is placed at a side of a surgered manifold holds diagrams of
both manifolds on one surface.  When the second and the third family are in subordinate position and
the circles of the third one bound discs, of which one meets the knot once and the others miss it,
then the knot is the core dual to a circle of the third family.

## Main result

* `FurtherProofs.ContactClass.IsTurnedTriple.isDualCore_of_discs`
-/

open Set Function HeegaardFloer FloerAnalysis RefinedNotions.OpenBookClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherProofs.FloerNaturality (markedMulti)
open scoped Manifold

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}

/-- **Discs show the dual core** of a placed triple. -/
theorem IsTurnedTriple.isDualCore_of_discs (hD : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
    (hs : ∀ m, HasSubordinatePosition (D.curve 2) (D.curve 1) (D.w m) 1)
    (hF : ∃ F : Fin D.d → Metric.closedBall (0 : ℂ) 1 → X.carrier,
      (∀ i, Topology.IsEmbedding (F i) ∧ range (F i) ⊆ (E.toBase '' U)ᶜ ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z =
          (E.toBase ∘ e) (D.curve 2 i u)) ∧
      ∃ i₀, (∀ i, i ≠ i₀ → Disjoint (range (F i)) (range (K 0))) ∧
        (range (F i₀) ∩ range (K 0)).ncard = 1) :
    TurnedTwoHandleTriple.IsDualCore (E.toBase '' U)ᶜ (fun i => E.toBase ∘ e ∘ D.curve 2 i)
      (range (K 0)) := by
  obtain ⟨F, hF, i₀, hoff, hone⟩ := hF
  obtain ⟨Y, hY⟩ := exists_isGeneric hD.one
  obtain ⟨Δ⟩ := (markedMulti D Y).nonempty_multiAnalyticData
  let N := markedMulti D Y
  let m : Fin D.k := Fin.cast hD.one.symm 0
  have hcl : closure (E.toBase '' U) = E.toBase '' closure U := closure_image_toBase hD.disjoint
  let σ : DualCore.PlacedPair T (surgeredDiagram hD hU hY Δ) (baseDiagram hD hX hY Δ) :=
    { surface := Homeomorph.refl Y.Carrier
      tube_subset := fun x hx => by
        have hx' : x ∉ E.toBase '' closure U := by
          rintro ⟨y, hy, rfl⟩
          exact disjoint_left.1 hD.disjoint ((E.toBase_mem_closedTube_iff y).1 hx) hy
        exact ⟨fun h => hx' (image_mono subset_closure h), fun h => hx' (hcl.subset h)⟩
      exists_dualTube := ⟨E, fun _ => rfl, fun y => by
        change y ∈ closure U ↔ E.toBase y ∈ closure (E.toBase '' U)
        rw [hcl, E.toBase.injective.mem_set_image], fun y => by
        change y ∉ U ↔ E.toBase y ∉ E.toBase '' U
        rw [E.toBase.injective.mem_set_image]⟩ }
  have hfam : ∀ l, Isotopy.IsDiagramFamily (N.pair 0 1 (by decide)) (N.curve l) := fun l =>
    ⟨N.curve_isSmoothEmbedding l, N.curve_disjoint l, fun k => N.w_notMem k l, N.component l⟩
  have h := DualCore.Placed.isDualCore_of_discs σ (third := N.curve 2) (F := F) (i₀ := i₀)
    ⟨FloerTheory.AbsoluteGrading.isPointedTriple_of_isDiagramFamily (D := N.pair 0 1 (by decide))
      hD.one m (hfam 0) (hfam 2) (hfam 1) (N.transverse 0 2 (by decide))
      (N.transverse 0 1 (by decide)) (N.transverse 2 1 (by decide))
      (N.no_triple_point 0 2 1 (by decide) (by decide) (by decide)),
      hasSubordinatePosition_comp (hs m) Y.map.continuous Y.map.injective⟩
    (N.transverse 1 2 (by decide)) rfl (fun i => ⟨(hF i).1, (hF i).2.1, fun z u hz =>
      ((hF i).2.2 z u hz).trans (congrArg (E.toBase ∘ e) (Y.map.symm_apply_apply _).symm)⟩)
    hoff hone
  have h2 : (fun i => E.toBase ∘ e ∘ D.curve 2 i) =
      fun i => DualCore.Placed.surfaceMap σ ∘ N.curve 2 i :=
    funext fun i => funext fun u => congrArg (E.toBase ∘ e) (Y.map.symm_apply_apply _).symm
  exact h2 ▸ h

end FurtherProofs.ContactClass
