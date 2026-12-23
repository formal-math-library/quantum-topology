import Canon.Other.Proofs.Lemmas.Knot.Virtual.CirclePlacing
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FaceSides
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussPlaces
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowExtension

/-!
# Paired points on a regular projection

Paired points that realise the Gauss diagram of a regular projection have places on it.

## Main result

* `Canon.SurfaceLink.exists_isPlacing`.
-/

noncomputable section

open Set Function

namespace Canon.SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- Paired points that realise the Gauss diagram of a regular projection are placed on it, the
double points being the places of the visits, and the upper visits above the lower ones. -/
theorem exists_isPlacing {G : GaussDiagram} {P : Type} [Finite P] {A : PairedPoints P}
    {τ : Equiv.Perm P} {f : Fin G.numArrows × Bool → P} (hG : G.IsGaussDiagramOf L)
    (hA : A.Realises τ G f) :
    ∃ v : P → Fin L.numComponents × ℝ, FollowsCircles τ v ∧ L.IsPlacing A τ v ∧
      (∀ p, L.IsDoublePoint p ↔ ∃ x, SameParam (v (f x)) p) ∧
      ∀ a, L.height (v (f (a, false))).1 (v (f (a, false))).2 <
        L.height (v (f (a, true))).1 (v (f (a, true))).2 := by
  obtain ⟨hL, w, hw, hdouble, harr⟩ := GaussDiagram.isGaussDiagramOf_iff_followsParameters.1 hG
  obtain ⟨v, hv, hvf⟩ := hA.exists_followsCircles hw
  refine ⟨v, hv, ⟨fun q => ⟨hv.component_next q, circleGap (v q).2 (v (τ q)).2, circleGap_pos _ _,
    exists_add_circleGap _ _, fun u hu hd => ?_⟩, fun q hq hd => ?_, fun q hq => ?_,
    fun q hq => ?_⟩, fun p => by simp only [hvf, hdouble], fun a => by
      simp only [hvf]; exact (harr a).2.1⟩
  · obtain ⟨x, hc, k, hk⟩ := (hdouble _).1 hd
    rw [← hvf] at hc hk
    refine (hv.next_le q (f x) hc).not_gt ?_
    rw [circleGap_eq (a := (v q).2) (b := (v (f x)).2) (d := u - (v q).2) (by linarith [hu.1])
      (by linarith [hu.2, circleGap_le_one (v q).2 (v (τ q)).2]) ⟨k, by linarith⟩]
    linarith [hu.2]
  · obtain ⟨x, hx⟩ := (hdouble _).1 hd
    rw [← hvf] at hx
    exact hA.mate_apply_ne x (by rwa [hv.eq_of_sameParam _ _ hx])
  · obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range q hq
    rw [hA.mate_apply, hvf, hvf]
    cases b
    exacts [(harr a).1, (harr a).1.symm]
  · obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range q hq
    obtain ⟨hsh, -, hpos⟩ := harr a
    rw [hA.mate_apply, hvf, hvf, PairedPoints.flips, hA.positive_apply, hA.over_apply]
    cases b <;> simp only [Bool.not_false, Bool.not_true]
    · rw [← hsh]
      have hli := hL.transverse ((w (a, true)).1, Int.fract (w (a, true)).2)
        ((w (a, false)).1, Int.fract (w (a, false)).2)
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        (fun e => absurd (hw.eq_of_sameParam (a, true) (a, false)
          ((L.sameParam_fract _).symm.trans (e ▸ L.sameParam_fract _))) (by simp))
        (by rw [L.shadow_eq_of_sameParam (L.sameParam_fract _), hsh,
          L.shadow_eq_of_sameParam (L.sameParam_fract _)])
      rw [L.shadowVelocity_eq_of_sameParam (L.sameParam_fract _),
        L.shadowVelocity_eq_of_sameParam (L.sameParam_fract _)] at hli
      rw [show ((G.isPositive a != false) = false) ↔ ¬G.isPositive a = true by
        cases G.isPositive a <;> simp, hpos]
      exact ⟨fun h h' => not_isPositiveFrame_swap h h',
        (isPositiveFrame_or_swap _ hli).resolve_left⟩
    · rw [← hpos]
      cases G.isPositive a <;> simp

end Canon.SurfaceLink
