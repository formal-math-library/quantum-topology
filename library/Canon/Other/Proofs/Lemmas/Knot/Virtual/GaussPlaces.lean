import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussOrder
import Canon.Other.Proofs.Lemmas.Knot.Virtual.RegularProjection

/-!
# Gauss diagrams from the places of the visits

A Gauss diagram is that of a regular projection exactly when its ends sit at the double points,
each arrow at one crossing with its tail higher and with its sign, and follow the order of the
parameters. The places of an erasure are the places that are left, and the places after a third
move are those of the swapped visits.

## Main results

* `Canon.GaussDiagram.isGaussDiagramOf_iff_followsParameters`;
* `Canon.GaussDiagram.IsErasure.exists_followsParameters`;
* `Canon.GaussDiagram.FollowsParameters.conj`.
-/

noncomputable section

open Set Function

namespace Canon.GaussDiagram

variable {G H : GaussDiagram} {n : ℕ} {v : Fin G.numArrows × Bool → Fin n × ℝ}

/-- A Gauss diagram of a link is one whose places are the double points, in the order of the
parameters, and which has the heights and signs of the crossings. -/
theorem isGaussDiagramOf_iff_followsParameters {S : ClosedOrientedManifold 2} {L : SurfaceLink S} :
    G.IsGaussDiagramOf L ↔ L.IsGeneric ∧
      ∃ v : Fin G.numArrows × Bool → Fin L.numComponents × ℝ, G.FollowsParameters v ∧
        (∀ p, L.IsDoublePoint p ↔ ∃ x, SameParam (v x) p) ∧
        ∀ a, L.shadow (v (a, true)).1 (v (a, true)).2 =
            L.shadow (v (a, false)).1 (v (a, false)).2 ∧
          L.height (v (a, false)).1 (v (a, false)).2 < L.height (v (a, true)).1 (v (a, true)).2 ∧
          (G.isPositive a = true ↔ IsPositiveFrame
            (S.orientation.orient (L.shadow (v (a, true)).1 (v (a, true)).2))
            (planeFrame (L.shadowVelocity (v (a, true)).1 (v (a, true)).2)
              (L.shadowVelocity (v (a, false)).1 (v (a, false)).2))) := by
  constructor
  · rintro ⟨hgen, v, hinj, hrange, harr, hnext, hempty⟩
    have hmem : ∀ x, (v x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((hrange _).1 ⟨x, rfl⟩).1
    refine ⟨hgen, v, ⟨fun x y e => hinj (L.eq_of_sameParam_of_mem (hmem x) (hmem y) e),
      fun x => (hnext x).1, fun x z hz => ?_, hempty⟩, fun p => ⟨fun hp => ?_, ?_⟩, harr⟩
    · obtain ⟨-, δ, h0, h1, hk, hno⟩ := hnext x
      rw [circleGap_eq h0 h1 hk]
      by_contra! hlt
      refine hno ((v x).2 + circleGap (v x).2 (v z).2)
        ⟨by linarith [circleGap_pos (v x).2 (v z).2], by linarith⟩ ?_
      obtain ⟨k, hk'⟩ := exists_add_circleGap (v x).2 (v z).2
      exact L.isDoublePoint_congr ⟨hz, k, by linarith⟩ ((hrange _).1 ⟨z, rfl⟩).2
    · obtain ⟨x, hx⟩ := (hrange (p.1, Int.fract p.2)).2
        ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          L.isDoublePoint_congr (L.sameParam_fract p).symm hp⟩
      exact ⟨x, hx ▸ L.sameParam_fract p⟩
    · rintro ⟨x, hx⟩
      exact L.isDoublePoint_congr hx ((hrange _).1 ⟨x, rfl⟩).2
  · rintro ⟨hgen, w, hF, hdouble, harr⟩
    set v : Fin G.numArrows × Bool → Fin L.numComponents × ℝ := fun x =>
      ((w x).1, Int.fract (w x).2)
    have hv : ∀ x, SameParam (v x) (w x) := fun x => L.sameParam_fract (w x)
    have hmem : ∀ x, (v x).2 ∈ Ico (0 : ℝ) 1 := fun x =>
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hgap : ∀ x y, circleGap (v x).2 (v y).2 = circleGap (w x).2 (w y).2 := fun x y => by
      obtain ⟨-, l, hl⟩ := hv x
      obtain ⟨-, m, hm⟩ := hv y
      rw [hl, hm, circleGap_add_int_left, circleGap_add_int_right]
    refine ⟨hgen, v, fun x y e => hF.eq_of_sameParam _ _ ((hv x).symm.trans (e ▸ hv y)),
      fun p => ⟨?_, fun ⟨hp, hd⟩ => ?_⟩, fun a => ?_, fun x => ⟨hF.next_component x, ?_⟩,
      hF.numEmptyCircles_eq⟩
    · rintro ⟨x, rfl⟩
      exact ⟨hmem x, (hdouble _).2 ⟨x, (hv x).symm⟩⟩
    · obtain ⟨x, hx⟩ := (hdouble p).1 hd
      exact ⟨x, L.eq_of_sameParam_of_mem (hmem x) hp ((hv x).trans hx)⟩
    · rw [L.shadow_eq_of_sameParam (hv _), L.shadow_eq_of_sameParam (hv _),
        L.shadowVelocity_eq_of_sameParam (hv _), L.shadowVelocity_eq_of_sameParam (hv _)]
      have hh : ∀ x, L.height (v x).1 (v x).2 = L.height (w x).1 (w x).2 := fun x => by
        obtain ⟨h₁, k, hk⟩ := hv x
        rw [hk, ← h₁, L.height_add_int]
      rw [hh, hh]
      exact harr a
    · refine ⟨circleGap (v x).2 (v (G.next x)).2, circleGap_pos _ _, circleGap_le_one _ _,
        exists_add_circleGap _ _, fun u hu hd => ?_⟩
      obtain ⟨z, hz⟩ := (hdouble _).1 hd
      obtain ⟨hc, k, hk⟩ := hz
      obtain ⟨-, l, hl⟩ := hv z
      have hle := hF.next_le x z hc
      rw [← hgap, ← hgap, circleGap_eq (a := (v x).2) (b := (v z).2) (d := u - (v x).2)
        (by linarith [hu.1]) (by linarith [hu.2, circleGap_le_one (v x).2 (v (G.next x)).2])
        ⟨k + l, by push_cast; linarith⟩] at hle
      linarith [hu.2]

/-- The places of an erasure are the places that are left. -/
theorem IsErasure.exists_followsParameters {S : Finset (Fin G.numArrows)} (hE : G.IsErasure H S)
    (hv : G.FollowsParameters v) :
    ∃ e : Fin H.numArrows ↪ Fin G.numArrows, (∀ a, a ∈ range e ↔ a ∉ S) ∧
      (∀ a, H.isPositive a = G.isPositive (e a)) ∧
      H.FollowsParameters (v ∘ Prod.map e id) := by
  obtain ⟨hnum, e, he, hsign, hfirst⟩ := hE
  refine ⟨e, he, hsign, ?_⟩
  have hsep : ∀ x y, SameParam ((v ∘ Prod.map e id) x) ((v ∘ Prod.map e id) y) → x = y :=
    fun x y h => (e.injective.prodMap injective_id) (hv.eq_of_sameParam _ _ h)
  have hcomp : ∀ x, ((v ∘ Prod.map e id) (H.next x)).1 = ((v ∘ Prod.map e id) x).1 := fun x => by
    obtain ⟨k, -, hk, -⟩ := hfirst x
    simp only [comp_apply, ← hk, hv.component_iterate]
  have hle : ∀ x z, ((v ∘ Prod.map e id) z).1 = ((v ∘ Prod.map e id) x).1 →
      circleGap ((v ∘ Prod.map e id) x).2 ((v ∘ Prod.map e id) (H.next x)).2 ≤
        circleGap ((v ∘ Prod.map e id) x).2 ((v ∘ Prod.map e id) z).2 := fun x z hz => by
    obtain ⟨k, hk, hky, hbefore⟩ := hfirst x
    obtain ⟨j, hj, hjz, hnear⟩ := hv.exists_iterate hz
    rcases lt_trichotomy j k with hlt | rfl | hlt
    · have hS := hbefore j hj hlt
      rw [hjz] at hS
      exact absurd hS ((he _).1 ⟨z.1, rfl⟩)
    · simp only [comp_apply, ← hky, hjz, le_refl]
    · simp only [comp_apply, ← hky]
      exact (hnear k hk hlt).le
  refine ⟨hsep, hcomp, hle, ?_⟩
  -- both diagrams have one circle for each component
  set H₀ : GaussDiagram := { H with
    numEmptyCircles := Nat.card {i : Fin n // ∀ x, ((v ∘ Prod.map e id) x).1 ≠ i} }
  have h₀ : H₀.numCircles = H.numCircles :=
    (FollowsParameters.numCircles_eq (G := H₀) ⟨hsep, hcomp, hle, rfl⟩).trans
      (hnum.trans hv.numCircles_eq).symm
  simp only [numCircles, H₀] at h₀
  omega

/-- Changing the successor by a permutation of the ends moves the places along with it. -/
theorem FollowsParameters.conj (hv : G.FollowsParameters v)
    (f : Fin H.numArrows × Bool ≃ Fin G.numArrows × Bool)
    (hf : ∀ x, G.next (f x) = f (H.next x)) (he : H.numEmptyCircles = G.numEmptyCircles) :
    H.FollowsParameters (v ∘ f) := by
  refine ⟨fun x y h => f.injective (hv.eq_of_sameParam _ _ h), fun x => ?_, fun x z hz => ?_, ?_⟩
  · simp only [comp_apply, ← hf, hv.next_component]
  · simp only [comp_apply, ← hf] at hz ⊢
    exact hv.next_le _ _ hz
  · rw [he, hv.numEmptyCircles_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun h x => h (f x), fun h x => by simpa using h (f.symm x)⟩)

/-- Places in the same order and on the same circles are followed as well. -/
theorem FollowsParameters.congr_floor (hv : G.FollowsParameters v)
    {w : Fin G.numArrows × Bool → Fin n × ℝ} (hsep : ∀ x y, SameParam (w x) (w y) → x = y)
    (hcomp : ∀ x, (w x).1 = (v x).1)
    (hfloor : ∀ x y, (v x).1 = (v y).1 → x ≠ y →
      ⌊(v y).2 - (v x).2⌋ = ⌊(w y).2 - (w x).2⌋) : G.FollowsParameters w := by
  refine ⟨hsep, fun x => by rw [hcomp, hcomp, hv.next_component], fun x z hz => ?_, ?_⟩
  · rw [hcomp, hcomp] at hz
    rcases eq_or_ne z (G.next x) with rfl | hne
    · exact le_rfl
    · exact (FollowsParameters.gap_lt_of_floor hv.eq_of_sameParam hsep hcomp hfloor
        (hv.next_component x) hz (hv.next_lt hz hne)).le
  · rw [hv.numEmptyCircles_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => by simp only [hcomp])

end Canon.GaussDiagram
