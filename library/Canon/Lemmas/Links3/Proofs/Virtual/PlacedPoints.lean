/-
Paired points placed on the projection of a link and its Gauss diagram.
-/
import Canon.Bridge.Proofs.Virtual.GaussMovesBack
import Canon.Lemmas.Links3.Proofs.Virtual.SurfaceLinks
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Placing

/-!
# Paired points placed on the projection of a link

`Canon.SurfaceLink.IsPlacing` says that paired points lie in order on the projection of a link to a
surface, with their crossings at double points of the right signs.  It says nothing about the
heights, and the points may run round the link several times.  When they run round once and the
upper visits are the higher ones, the link has the Gauss diagram that the points realise, and only
then.

## Main results

* `Published3.Links.PlacedPoints.isGaussDiagramOf_iff`: for the Gauss diagrams of the proofs.
* `Published3.Links.PlacedPoints.exists_hasGaussDiagram_iff`: for the official ones.
-/

noncomputable section

open Set Function Canon
open GaussDiagramB

namespace Published3.Links.PlacedPoints

variable {S : ClosedOrientedManifold 2} {L : Canon.SurfaceLink S} {P : Type} [Finite P]
  {τ : Equiv.Perm P} {A : PairedPoints P} {v : P → Fin L.numComponents × ℝ}

/-- The double points are places of visits. -/
private theorem exists_of_isDoublePoint (hv : FollowsCircles τ v) (hA : L.IsPlacing A τ v)
    {p : Fin L.numComponents × ℝ} (hp : L.IsDoublePoint p) :
    ∃ q, A.mate q ≠ q ∧ SameParam (v q) p := by
  obtain ⟨q₀, hq₀⟩ := hv.exists_mem p.1
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image {q | (v q).1 = p.1} (fun q => circleGap (v q).2 p.2)
    (toFinite _) ⟨q₀, hq₀⟩
  rw [mem_ofPred_eq] at hq
  have hn : (v (τ q)).1 = p.1 := (hv.component_next q).trans hq
  have hle : circleGap (v q).2 p.2 ≤ circleGap (v q).2 (v (τ q)).2 := by
    by_contra! hlt
    have h1 := hmin (τ q) hn
    rw [circleGap_sub hlt] at h1
    linarith [circleGap_pos (v q).2 (v (τ q)).2]
  obtain ⟨k, hk⟩ := exists_add_circleGap (v q).2 p.2
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨-, δ, h0, hδ, hno⟩ := hA.next q
    have hδ' : circleGap (v q).2 (v (τ q)).2 ≤ δ := by
      rcases le_total δ 1 with h1 | h1
      · exact (circleGap_eq h0 h1 hδ).le
      · exact (circleGap_le_one _ _).trans h1
    refine absurd (L.isDoublePoint_congr (p' := ((v q).1, (v q).2 + circleGap (v q).2 p.2))
      ⟨hq.symm, k, hk⟩ hp) (hno _ ⟨?_, ?_⟩)
    · linarith [circleGap_pos (v q).2 p.2]
    · linarith
  · obtain ⟨l, hl⟩ := exists_eq_add_of_circleGap_eq heq
    have hs : SameParam (v (τ q)) p := ⟨hn, l, hl⟩
    exact ⟨τ q, fun h => hA.not_isDoublePoint _ h (L.isDoublePoint_congr hs.symm hp), hs⟩

/-- Let paired points realise a Gauss diagram.  It is one of a link exactly when the projection of
the link is regular and the points can be placed on it, each once, the upper visits higher. -/
theorem isGaussDiagramOf_iff {H : Canon.GaussDiagram} {f : Fin H.numArrows × Bool → P}
    (hA : A.Realises τ H f) :
    H.IsGaussDiagramOf L ↔ L.IsGeneric ∧ ∃ v : P → Fin L.numComponents × ℝ,
      FollowsCircles τ v ∧ L.IsPlacing A τ v ∧ ∀ q, A.mate q ≠ q → A.over q = true →
        L.height (v (A.mate q)).1 (v (A.mate q)).2 < L.height (v q).1 (v q).2 := by
  constructor
  · intro hH
    refine ⟨(GaussDiagram.isGaussDiagramOf_iff_followsParameters.1 hH).1, ?_⟩
    obtain ⟨v, hv, hp, -, hh⟩ := SurfaceLink.exists_isPlacing hH hA
    refine ⟨v, hv, hp, fun q hq ho => ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range q hq
    obtain rfl : b = true := (hA.over_apply a b).symm.trans ho
    rw [hA.mate_apply]
    exact hh a
  · rintro ⟨hL, v, hv, hp, hh⟩
    refine GaussDiagram.isGaussDiagramOf_iff_followsParameters.2 ⟨hL, v ∘ f,
      hv.followsParameters hA.follows hA.numCircles_eq, fun p => ⟨fun hd => ?_, ?_⟩, fun a => ?_⟩
    · obtain ⟨q, hq, hqp⟩ := exists_of_isDoublePoint hv hp hd
      obtain ⟨x, rfl⟩ := hA.mem_range q hq
      exact ⟨x, hqp⟩
    · rintro ⟨x, hx⟩
      refine L.isDoublePoint_congr hx ⟨((v (A.mate (f x))).1, Int.fract (v (A.mate (f x))).2),
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun h => hA.mate_apply_ne x ?_,
        (L.shadow_eq_of_sameParam (L.sameParam_fract _)).trans (hp.shadow_mate _
          (hA.mate_apply_ne x))⟩
      exact hv.eq_of_sameParam _ _ ((L.sameParam_fract (v (A.mate (f x)))).symm.trans h)
    · have hm : A.mate (f (a, true)) = f (a, false) := hA.mate_apply a true
      have hne := hA.mate_apply_ne (a, true)
      have h1 := hp.shadow_mate _ hne
      have h2 := hh _ hne (hA.over_apply a true)
      have h3 := hp.positive_iff _ hne
      rw [hm] at h1 h2 h3
      refine ⟨h1.symm, h2, ?_⟩
      rw [comp_apply, comp_apply, h3, PairedPoints.flips, hA.positive_apply, hA.over_apply]
      simp

/-- **Placed points and official Gauss diagrams.**  Let paired points realise a Gauss diagram `G` on
numbered circles.  Up to the numbering of the circles and the arrows, `G` is an official Gauss
diagram of a link exactly when the projection of the link is regular and the points can be placed on
it, each once, with the upper visits higher than the lower ones. -/
theorem exists_hasGaussDiagram_iff (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x)
    {G : GaussDiagramB L.numComponents} {f : Fin G.arrows × Bool → P}
    (hA : A.Realises τ G.toSuccessor f) :
    (∃ G', (SurfaceLink.official L h).HasGaussDiagram G' ∧ G'.Iso G) ↔
      L.IsGeneric ∧ ∃ v : P → Fin L.numComponents × ℝ,
        FollowsCircles τ v ∧ L.IsPlacing A τ v ∧ ∀ q, A.mate q ≠ q → A.over q = true →
          L.height (v (A.mate q)).1 (v (A.mate q)).2 < L.height (v q).1 (v q).2 := by
  rw [← isGaussDiagramOf_iff hA, SurfaceLink.isGaussDiagramOf_iff L h]
  exact exists_congr fun G' => and_congr_right fun _ => ⟨fun i => (isIso_toSuccessor i).symm,
    fun i => iso_of_isIso_toSuccessor i.symm⟩

end Published3.Links.PlacedPoints

end
