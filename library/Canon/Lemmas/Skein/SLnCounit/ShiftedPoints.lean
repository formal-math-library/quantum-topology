/-
The figure of a resolved diagram with the end points led to other places.
-/
import Canon.Lemmas.Skein.SLnCounit.AgreesFigure
import Canon.Lemmas.Skein.SLnCounit.ShiftedTop

/-!
# The points of a shifted diagram

The shift that leads the end points of a resolved diagram to other places rests up to the level
`1/2` and carries collars to collars.  So the shifted diagram consists of the points of the
resolved drawing up to the level `1/2`, of the collars to the new places, and of the coupons of the
resolved diagram.

## Main definitions

* `Skein.SLnCounit.endCollarSet`: the oriented framed points of a collar.

## Main results

* `Skein.SLnCounit.Fits.shifted_figure`: the figure of the shifted diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} {N : Net n}

/-- The oriented framed points of the collar of the end `i` that leads to the place `q i`. -/
def endCollarSet (D : Drawing N) (η : ℝ) (q : Fin N.ends → ℝ) (i : Fin N.ends) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  framedSet (Icc (collarTime (D.away (N.freeEnd i))) 0) (endCollar D η q i)
    (fun u => (-outward (N.freeEnd i).2) • deriv (endCollar D η q i) u)
    (collarFraming (D.reading.frame (N.freeEnd i)).1 (D.away (N.freeEnd i)))

/-- A collar is smooth. -/
theorem contDiff_endCollar {η : ℝ} (hη : η ≠ 0) (D : Drawing N) (q : Fin N.ends → ℝ)
    (i : Fin N.ends) : ContDiff ℝ ∞ (endCollar D η q i) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_collarPoint contDiffAt_const contDiffAt_const
    contDiffAt_const contDiffAt_const contDiffAt_id hη

/-- Linear maps carry frames to frames. -/
theorem SameFrame.map {v ν v' ν' : ℝ × ℝ × ℝ} (h : SameFrame v ν v' ν')
    (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) : SameFrame (L v) (L ν) (L v') (L ν') := by
  obtain ⟨a, b, c, ha, hb, rfl, rfl⟩ := h
  exact ⟨a, b, c, ha, hb, map_smul L a v, by rw [map_add, map_smul, map_smul]⟩

variable [NeZero n] {D : Drawing N} {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ}

namespace Fits

variable (h : Fits D C η δ r)
include h

/-- A point of a resolved drawing is up to the level `1/2` or on a collar to a slot. -/
theorem resolvedPoints_cases {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hz : z ∈ resolvedPoints D C η) :
    z.1.2.2 ≤ 1 / 2 ∨ ∃ i, z ∈ endCollarSet D η (slot N.ends) i := by
  have hη := h.pos
  have hm := h.margin
  have hm' := h.margin_le
  have hbelow : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, (D.edge j s).2.2 < 1 / 2 := fun j s hs =>
    h.good.placed.edge_below j s (Ioo_subset_Icc_self hs) fun e i he _ => by
      cases e <;> simp only [endTime] at he <;>
        linarith [hs.1, hs.2]
  rcases (h.mem_resolvedPoints_iff z).1 hz with ⟨i, s, hs, hp, -⟩ | ⟨j, s, hs, hp, -⟩ |
    ⟨x, u, hu, hp, hsf⟩
  · exact .inl (hp ▸ (h.good.placed.loop_below i s hs).le)
  · exact .inl (hp ▸ (hbelow j s ⟨by linarith [hs.1], by linarith [hs.2]⟩).le)
  cases hx : N.attach x with
  | inr c =>
    have h0 : 0 ≤ u := by simpa [startTime, hx] using hu.1
    refine .inl ?_
    rcases le_or_gt u η with hle | hlt
    · exact hp ▸ (h.ball_subset c _ (h.piece_mem x c hx u ⟨h0, hle⟩)).2.le
    · rw [hp, h.endPiece_eq_edge hlt.le (by linarith [hu.2])]
      refine (hbelow x.1 _ ?_).le
      cases x.2 <;> simp [intoTime, endTime, outward] <;> constructor <;> linarith [hu.2]
  | inl i =>
    obtain rfl := (N.attach_eq_inl x i).1 hx
    rcases le_or_gt u 0 with hu0 | hu0
    · refine .inr ⟨i, u, ⟨?_, hu0⟩, ?_, ?_⟩
      · simpa [startTime, hx] using hu.1
      · simpa [endCollar, endPiece_of_inl D C η hx] using hp
      · rw [endPieceFraming_of_inl D hx, show endPiece D C η (N.freeEnd i) =
          endCollar D η (slot N.ends) i from funext fun t => endPiece_of_inl D C η hx t] at hsf
        exact hsf
    · refine .inl ?_
      rw [hp, endPiece_of_inl D C η hx]
      simp only [collarPoint]
      nlinarith [h.away_neg hx]

/-- The collars to the slots consist of points of the resolved drawing. -/
theorem endCollarSet_subset (i : Fin N.ends) :
    endCollarSet D η (slot N.ends) i ⊆ resolvedPoints D C η := by
  rintro z ⟨u, hu, hp, hsf⟩
  have hx : N.attach (N.freeEnd i) = .inl i := (N.attach_eq_inl _ i).2 rfl
  have e : endPiece D C η (N.freeEnd i) = endCollar D η (slot N.ends) i :=
    funext fun t => endPiece_of_inl D C η hx t
  refine (h.mem_resolvedPoints_iff z).2 (.inr (.inr ⟨N.freeEnd i, u,
    ⟨by simpa [startTime, hx] using hu.1, by linarith [hu.2, h.pos]⟩, by rw [e]; exact hp, ?_⟩))
  rw [e, endPieceFraming_of_inl D hx]
  exact hsf

omit [NeZero n] h in
/-- **A shift at rest up to the level `6/10` that carries collars to collars carries their
velocities along.** -/
theorem shiftMap_endCollar_eventuallyEq {Δ : ℝ × ℝ × ℝ → ℝ} {q : Fin N.ends → ℝ}
    (hlow : ∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ 6 / 10 → Δ p = 0)
    (hcol : ∀ i, ∀ u ≤ (0 : ℝ),
      shiftMap Δ (endCollar D η (slot N.ends) i u) = endCollar D η q i u)
    (i : Fin N.ends) {u : ℝ} (hu : u ≤ 0) :
    (shiftMap Δ ∘ endCollar D η (slot N.ends) i) =ᶠ[𝓝 u] endCollar D η q i := by
  rcases lt_or_eq_of_le hu with hlt | rfl
  · exact (eventually_lt_nhds hlt).mono fun t ht => hcol i t ht.le
  · have hc : Continuous fun t : ℝ => 1 / 2 + t * (D.away (N.freeEnd i)).2.2 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds
      (show 1 / 2 + (0 : ℝ) * (D.away (N.freeEnd i)).2.2 < 6 / 10 by norm_num))] with t ht
    have e : endCollar D η q i t = endCollar D η (slot N.ends) i t :=
      collarPoint_slot_eq _ _ ht.le
    rw [e, Function.comp_apply, shiftMap, hlow _ ht.le, add_zero]

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **The figure of the shifted diagram**: the points up to the level `1/2`, the collars to the
places, and the coupons unchanged. -/
theorem shifted_figure {q : Fin N.ends → ℝ}
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) {Δ : ℝ × ℝ × ℝ → ℝ} (hΔ : ContDiff ℝ ∞ Δ)
    (hlow : ∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ 6 / 10 → Δ p = 0)
    (hcol : ∀ i, ∀ u ≤ (0 : ℝ),
      shiftMap Δ (endCollar D η (slot N.ends) i u) = endCollar D η q i u ∧
        ∀ a : ℝ, fderiv ℝ (shiftMap Δ) (endCollar D η (slot N.ends) i u) (a, 0, 0) = (a, 0, 0)) :
    T.figure.map (shiftMap Δ) = ((fun z => (z.1, z.2.1, z.2.2, colour v)) ''
      ({z ∈ resolvedPoints D C η | z.1.2.2 ≤ 1 / 2} ∪ ⋃ i, endCollarSet D η q i),
      T.figure.2) := by
  set L : ∀ p : ℝ × ℝ × ℝ, ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun p => fderiv ℝ (shiftMap Δ) p
  have hrest : ∀ {p : ℝ × ℝ × ℝ}, p.2.2 ≤ 1 / 2 →
      shiftMap Δ p = p ∧ L p = ContinuousLinearMap.id ℝ _ := by
    intro p hp
    have hev : shiftMap Δ =ᶠ[𝓝 p] id := by
      filter_upwards [continuous_snd.snd.continuousAt.eventually
        (eventually_lt_nhds (show p.2.2 < 6 / 10 by linarith))] with p' hp'
      simp [shiftMap, hlow p' hp'.le]
    exact ⟨hev.eq_of_nhds, by simp only [L, hev.fderiv_eq, fderiv_id]⟩
  have hpush : ∀ i, ∀ u ≤ (0 : ℝ),
      L (endCollar D η (slot N.ends) i u)
          ((-outward (N.freeEnd i).2) • deriv (endCollar D η (slot N.ends) i) u) =
        (-outward (N.freeEnd i).2) • deriv (endCollar D η q i) u := by
    intro i u hu
    have hd := ((contDiff_endCollar h.pos.ne' D (slot N.ends) i).differentiable (by simp) u)
    rw [map_smul, ← (shiftMap_endCollar_eventuallyEq hlow (fun i u hu => (hcol i u hu).1) i
      hu).deriv_eq]
    exact congrArg _
      (deriv_comp_space (((contDiff_shiftMap hΔ).differentiable (by simp)) _) hd).symm
  have hfr : ∀ i u, collarFraming (D.reading.frame (N.freeEnd i)).1 (D.away (N.freeEnd i)) u =
      ((collarFraming (D.reading.frame (N.freeEnd i)).1 (D.away (N.freeEnd i)) u).1, 0, 0) :=
    fun i u => rfl
  refine Prod.ext ?_ ?_
  · show _ '' T.figure.1 = _
    rw [strandFigure_eq_resolvedPoints v hT, image_image]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rcases h.resolvedPoints_cases hz with hl | ⟨i, u, hu, hp, hsf⟩
      · refine ⟨z, .inl ⟨hz, hl⟩, ?_⟩
        simp only [(hrest hl).1, show fderiv ℝ (shiftMap Δ) z.1 = _ from (hrest hl).2,
          ContinuousLinearMap.id_apply]
      · refine ⟨(shiftMap Δ z.1, L z.1 z.2.1, L z.1 z.2.2),
          .inr (mem_iUnion.2 ⟨i, u, hu, ?_, ?_⟩), rfl⟩
        · simp only [hp, (hcol i u hu.2).1]
        · simp only [hp]
          have hs := hsf.map (L (endCollar D η (slot N.ends) i u))
          rw [hpush i u hu.2, hfr, (hcol i u hu.2).2, ← hfr] at hs
          exact hs
    · rintro ⟨z, hz | hz, rfl⟩
      · refine ⟨z, hz.1, ?_⟩
        simp only [(hrest hz.2).1, show fderiv ℝ (shiftMap Δ) z.1 = _ from (hrest hz.2).2,
          ContinuousLinearMap.id_apply]
      · obtain ⟨i, u, hu, hp, a, b, c, ha, hb, e1, e2⟩ := mem_iUnion.1 hz
        set w₀ := (-outward (N.freeEnd i).2) • deriv (endCollar D η (slot N.ends) i) u with hw₀
        set f := collarFraming (D.reading.frame (N.freeEnd i)).1 (D.away (N.freeEnd i)) u with hf
        refine ⟨(endCollar D η (slot N.ends) i u, a • w₀, b • f + c • w₀),
          h.endCollarSet_subset i ⟨u, hu, rfl, a, b, c, ha, hb, rfl, rfl⟩, ?_⟩
        have e3 : L (endCollar D η (slot N.ends) i u) f = f := by
          rw [hf, hfr, (hcol i u hu.2).2]
        set P := endCollar D η (slot N.ends) i u
        change (shiftMap Δ P, L P (a • w₀), L P (b • f + c • w₀), colour v) = _
        have e4 : L P w₀ =
            (-outward (N.freeEnd i).2) • deriv (endCollar D η q i) u := hpush i u hu.2
        rw [(L P).map_smul a, (L P).map_add, (L P).map_smul b, (L P).map_smul c, e3, e4,
          (hcol i u hu.2).1, ← hp, ← e2, ← e1]
  · show (fun w => (shiftMap Δ ∘ w.1, w.2)) '' T.figure.2 = T.figure.2
    refine (image_congr fun w hw => ?_).trans (image_id _)
    exact Prod.ext (funext fun x => (hrest (h.resolved_plaque_lt v hT hw x).le).1) rfl

end Fits

end Skein.SLnCounit

end
