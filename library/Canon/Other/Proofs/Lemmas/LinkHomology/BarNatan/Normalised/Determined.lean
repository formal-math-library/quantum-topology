import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.SpotColour

/-!
# Colourings determined outside pieces of cuts

A coloured state of a diagram is determined by its colours outside a piece of a cut and at the
crossings and free circles inside the piece. So two coloured states are equal when they agree
outside two pieces of two cuts that share no crossing and no free circle.

## Main results

* `Canon.BarNatan.Cut.eq_of_agree_of_inner`;
* `Canon.BarNatan.Cut.eq_of_agree_outside_pair`.
-/

noncomputable section

namespace Canon.BarNatan.Cut

open Sum UnorientedVirtualTangleDiagram LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : LinkDiagram}

/-- The point of the filling at the diagram's circle of a free circle in a piece. -/
theorem closedPoint_circle_free (c : Cut A T (ofLinkDiagram D)) (i : Fin d)
    (f : Fin (T i).numFreeCircles) :
    c.closedPoint (inr (c.circle (inl (inr ⟨i, f⟩)))) = inl (inl ⟨i, inr f⟩) := by
  simp [closedPoint, closedSpot, spot, ArcCode.fillSpot, freeEquiv]

variable {c : Cut A T (ofLinkDiagram D)} {hT : ∀ i, (T i).IsPlanar} {i₀ : Fin d}
  {S S' : Finset (Fin D.numCrossings)} {κ μ : PointColouring D}

/-- **A coloured state is determined** by its colours outside a piece and at the crossings and free
circles in it. -/
theorem eq_of_agree_of_inner (hD : (ofLinkDiagram D).IsPlanar) (hκ : IsColoured D S κ)
    (hμ : IsColoured D S' μ)
    (h : ∀ s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀},
      κ (c.spotPoint hT (c.outsideSpot s)) = μ (c.spotPoint hT (c.outsideSpot s)))
    (hslot : ∀ a t, κ (inl (c.crossing ⟨i₀, a⟩, t)) = μ (inl (c.crossing ⟨i₀, a⟩, t)))
    (hfree : ∀ f, κ (inr (c.circle (inl (inr ⟨i₀, f⟩)))) = μ (inr (c.circle (inl (inr ⟨i₀, f⟩))))) :
    κ = μ := by
  obtain ⟨B, rfl⟩ := c.exists_state_eq S
  obtain ⟨B', rfl⟩ := c.exists_state_eq S'
  have hG := IsSpotColour.of_isColoured (c := c) hT hD hκ
  have hG' := IsSpotColour.of_isColoured (c := c) hT hD hμ
  have read : ∀ q w, c.closedPoint q = w → κ q = μ q →
      κ (c.spotPoint hT w) = μ (c.spotPoint hT w) := by
    rintro q _ rfl hq
    rwa [hG.point, hG'.point]
  have all : ∀ w, κ (c.spotPoint hT w) = μ (c.spotPoint hT w) := by
    rintro ((⟨i, w⟩ | z) | q)
    · rcases eq_or_ne i i₀ with rfl | hi
      · rcases w with (⟨a, t⟩ | o) | f
        · exact read (inl (c.crossing ⟨i, a⟩, t)) _ (c.spot_crossing i a t) (hslot a t)
        · exact (hG.rim i o).trans ((h (inl (inr (inl ⟨i, o⟩)))).trans (hG'.rim i o).symm)
        · exact read _ _ (c.closedPoint_circle_free i f) (hfree f)
      · exact h (inl (inl ⟨i, w, hi⟩))
    exacts [h (inl (inr z)), h (inr q)]
  funext q
  rw [← hG.point q, ← hG'.point q]
  exact all _

/-- **Coloured states agreeing outside two pieces are equal**, if no crossing and no free circle
of the diagram is in both pieces. -/
theorem eq_of_agree_outside_pair {d' : ℕ} {k' : Fin d' → ℕ} {A' : ArcCode k' 0}
    {T' : ∀ i, VirtualTangleDiagram (k' i)} {c' : Cut A' T' (ofLinkDiagram D)}
    {hT' : ∀ i, (T' i).IsPlanar} {j₀ : Fin d'} (hD : (ofLinkDiagram D).IsPlanar)
    (hκ : IsColoured D S κ) (hμ : IsColoured D S' μ)
    (h : ∀ s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀},
      κ (c.spotPoint hT (c.outsideSpot s)) = μ (c.spotPoint hT (c.outsideSpot s)))
    (h' : ∀ s : A'.FillSpot fun i => {_w : (T' i).Spot // i ≠ j₀},
      κ (c'.spotPoint hT' (c'.outsideSpot s)) = μ (c'.spotPoint hT' (c'.outsideSpot s)))
    (hcross : ∀ a b, c.crossing ⟨i₀, a⟩ ≠ c'.crossing ⟨j₀, b⟩)
    (hcircle : ∀ f g, c.circle (inl (inr ⟨i₀, f⟩)) ≠ c'.circle (inl (inr ⟨j₀, g⟩))) : κ = μ := by
  obtain ⟨B, hB⟩ := c.exists_state_eq S
  obtain ⟨B₁, hB₁⟩ := c'.exists_state_eq S
  obtain ⟨B', hB'⟩ := c.exists_state_eq S'
  obtain ⟨B₁', hB₁'⟩ := c'.exists_state_eq S'
  have hG := IsSpotColour.of_isColoured (c := c) (B := B) hT hD (hB ▸ hκ)
  have hG' := IsSpotColour.of_isColoured (c := c) (B := B') hT hD (hB' ▸ hμ)
  have hH := IsSpotColour.of_isColoured (c := c') (B := B₁) hT' hD (hB₁ ▸ hκ)
  have hH' := IsSpotColour.of_isColoured (c := c') (B := B₁') hT' hD (hB₁' ▸ hμ)
  have slot : ∀ a t, κ (inl (c.crossing ⟨i₀, a⟩, t)) = μ (inl (c.crossing ⟨i₀, a⟩, t)) := by
    intro a t
    obtain ⟨⟨j, b⟩, hb⟩ := c'.crossing.surjective (c.crossing ⟨i₀, a⟩)
    have hj : j ≠ j₀ := by rintro rfl; exact hcross a b hb.symm
    have := h' (inl (inl ⟨j, inl (inl (b, t)), hj⟩))
    rw [← hb]
    refine (hH.point _).symm.trans (Eq.trans ?_ (hH'.point _))
    exact (congrArg (κ <| c'.spotPoint hT' ·) (c'.spot_crossing j b t)).trans
      (this.trans (congrArg (μ <| c'.spotPoint hT' ·) (c'.spot_crossing j b t)).symm)
  refine eq_of_agree_of_inner (hT := hT) hD hκ hμ h slot fun f => ?_
  set F := c.circle (inl (inr ⟨i₀, f⟩)) with hF
  refine (hH.point _).symm.trans (Eq.trans ?_ (hH'.point _))
  obtain ⟨z, hz⟩ := c'.circle.surjective F
  have place : ∀ w, c'.closedPoint (inr (c'.circle z)) = w →
      κ (c'.spotPoint hT' w) = μ (c'.spotPoint hT' w) →
        κ (c'.spotPoint hT' (c'.closedPoint (inr F))) =
          μ (c'.spotPoint hT' (c'.closedPoint (inr F))) := by
    rintro _ rfl e
    rw [← hz]
    exact e
  rcases z with (q | ⟨j, g⟩) | L
  · exact place (inr q) (by simp [closedPoint, closedSpot, spot, ArcCode.fillSpot, freeEquiv])
      (h' (inr q))
  · have hj : j ≠ j₀ := by rintro rfl; exact hcircle f g hz.symm
    exact place _ (c'.closedPoint_circle_free j g) (h' (inl (inl ⟨j, inr g, hj⟩)))
  · refine place (A'.pieceSpot c'.pieces L.point)
      (by simp [closedPoint, closedSpot, spot, ArcCode.fillSpot, freeEquiv]) ?_
    generalize L.point = x
    rcases x with ⟨j, w⟩ | z'
    · rcases eq_or_ne j j₀ with rfl | hj
      · rcases w with ⟨b, t⟩ | o
        · obtain ⟨⟨i, a⟩, ha⟩ := c.crossing.surjective (c'.crossing ⟨j, b⟩)
          have hi : i ≠ i₀ := by rintro rfl; exact hcross a b ha
          have hi' := h (inl (inl ⟨i, inl (inl (a, t)), hi⟩))
          show κ (c'.spotPoint hT' (inl (inl ⟨j, inl (inl (b, t))⟩))) =
            μ (c'.spotPoint hT' (inl (inl ⟨j, inl (inl (b, t))⟩)))
          rw [← c'.spot_crossing j b t]
          refine (hH.point (inl (c'.crossing ⟨j, b⟩, t))).trans
            (Eq.trans ?_ (hH'.point (inl (c'.crossing ⟨j, b⟩, t))).symm)
          show κ (inl (c'.crossing ⟨j, b⟩, t)) = μ (inl (c'.crossing ⟨j, b⟩, t))
          rw [← ha]
          refine (hG.point _).symm.trans (Eq.trans ?_ (hG'.point _))
          exact (congrArg (κ <| c.spotPoint hT ·) (c.spot_crossing i a t)).trans
            (hi'.trans (congrArg (μ <| c.spotPoint hT ·) (c.spot_crossing i a t)).symm)
        · exact (hH.rim j o).trans ((h' (inl (inr (inl ⟨j, o⟩)))).trans (hH'.rim j o).symm)
      · exact h' (inl (inl ⟨j, inl w, hj⟩))
    · exact h' (inl (inr z'))

end Canon.BarNatan.Cut

end
