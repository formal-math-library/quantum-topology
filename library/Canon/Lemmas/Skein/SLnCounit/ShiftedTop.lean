/-
Resolved drawings with the end points led to any increasing places on the top.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Shift
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.Skein.SLnCounit.EndRow
import Canon.Lemmas.Skein.SLnCounit.ResolvedDiagram
import Canon.Lemmas.Skein.SLnCounit.Value

/-!
# Shifted tops

The collars of a resolved drawing lead the end points to their slots.  A shift along the second
coordinate, which is constant on every collar where the slot has been reached, leads them to any
other increasing places instead, and the resulting diagram has the same entries: stacked with
straight slides back to the slots it is a shift, at rest at the top, of the resolved drawing
stacked with vertical ribbons.

## Main definitions

* `Skein.SLnCounit.endCollar`: the collar of an end to a place.
* `Skein.SLnCounit.slotShift`: the shift.

## Main results

* `Skein.SLnCounit.Fits.exists_shifted`: the diagram with the same entries.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} {N : Net n}

/-- The collar of the end `i` that leads to the place `q i`. -/
def endCollar (D : Drawing N) (η : ℝ) (q : Fin N.ends → ℝ) (i : Fin N.ends) (u : ℝ) :
    ℝ × ℝ × ℝ :=
  collarPoint η (D.reading.pos (N.freeEnd i)) (D.away (N.freeEnd i)) (q i) u

/-- The shift that leads the collars to other places: `f` gives the amount by the first
coordinate, `g` by the second, which takes over while both apply. -/
def slotShift (f g : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  smoothStep (6 / 10) (7 / 10) p.2.2 *
    ((1 - smoothStep (72 / 100) (78 / 100) p.2.2) * f p.1 +
      smoothStep (72 / 100) (78 / 100) p.2.2 * g p.2.1)

/-- The shift is smooth. -/
theorem contDiff_slotShift {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (slotShift f g) :=
  ((contDiff_smoothStep _ _).comp contDiff_snd.snd).mul
    (((contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_snd.snd)).mul
      (hf.comp contDiff_fst)).add (((contDiff_smoothStep _ _).comp contDiff_snd.snd).mul
        (hg.comp contDiff_snd.fst)))

/-- Up to the level `6/10` nothing is shifted. -/
theorem slotShift_of_le (f g : ℝ → ℝ) {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 6 / 10) :
    slotShift f g p = 0 := by
  rw [slotShift, smoothStep_of_le (by norm_num) h, zero_mul]

/-- From the level `78/100` on the shift is given by the second coordinate. -/
theorem slotShift_of_ge (f g : ℝ → ℝ) {p : ℝ × ℝ × ℝ} (h : 78 / 100 ≤ p.2.2) :
    slotShift f g p = g p.2.1 := by
  rw [slotShift, smoothStep_of_ge (by norm_num) (by linarith : (7 / 10 : ℝ) ≤ p.2.2),
    smoothStep_of_ge (by norm_num) h]
  ring

/-- A function of the level is stationary along the first coordinate. -/
theorem fderiv_levelFun_fst {F : ℝ → ℝ} (hF : Differentiable ℝ F) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => F p.2.2) p (1, 0, 0) = 0 := by
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => F p.2.2) _ p :=
    (hF p.2.2).hasDerivAt.comp_hasFDerivAt p ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [h.fderiv]
  simp

/-- A shift by a function which is stationary along the first coordinate keeps that direction. -/
theorem fderiv_shiftMap_horizontal {Δ : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hΔ : DifferentiableAt ℝ Δ p) (h : fderiv ℝ Δ p (1, 0, 0) = 0) (r : ℝ) :
    fderiv ℝ (shiftMap Δ) p (r, 0, 0) = (r, 0, 0) := by
  rw [fderiv_shiftMap hΔ, show ((r, 0, 0) : ℝ × ℝ × ℝ) = r • (1, 0, 0) by simp, map_smul, h]
  simp

variable [NeZero n] {D : Drawing N} {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ}

omit [NeZero n] in
/-- A collar at the top stands over its place. -/
theorem endCollar_collarTime (hD : D.IsShaped) (η : ℝ) (q : Fin N.ends → ℝ) (i : Fin N.ends) :
    endCollar D η q i (collarTime (D.away (N.freeEnd i))) = (1 / 2, q i, 1) := by
  have hw := away_level_neg hD ((N.attach_eq_inl (N.freeEnd i) i).2 rfl)
  rw [endCollar, ((collarPoint_eventually (η := η) (p := D.reading.pos (N.freeEnd i)) (q := q i)
    (r := 1) hw).self_of_nhds).1, collarPoint_level_time hw]

omit [NeZero n] in
/-- The level of a collar is between the middle and the top. -/
theorem endCollar_level_mem (hD : D.IsShaped) (η : ℝ) (q : Fin N.ends → ℝ) (i : Fin N.ends)
    {u : ℝ} (hu : u ∈ Icc (collarTime (D.away (N.freeEnd i))) 0) :
    (endCollar D η q i u).2.2 ∈ Icc (1 / 2 : ℝ) 1 := by
  have hw := away_level_neg hD ((N.attach_eq_inl (N.freeEnd i) i).2 rfl)
  have h1 := mul_le_mul_of_nonpos_right hu.1 hw.le
  have h2 := collarPoint_level_time hw
  have h3 := mul_nonneg_of_nonpos_of_nonpos hu.2 hw.le
  constructor <;> simp only [endCollar, collarPoint] <;> linarith

omit [NeZero n] in
/-- Moving the place of a collar shifts it by the step of the second coordinate. -/
theorem shiftMap_endCollar {Δ : ℝ × ℝ × ℝ → ℝ} {q q' : Fin N.ends → ℝ} {i : Fin N.ends} {u : ℝ}
    (h : Δ (endCollar D η q i u) =
      smoothStep (6 / 10) (7 / 10) (endCollar D η q i u).2.2 * (q' i - q i)) :
    shiftMap Δ (endCollar D η q i u) = endCollar D η q' i u := by
  simp only [shiftMap, h]
  simp only [endCollar, collarPoint]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ring

namespace Fits

variable (h : Fits D C η δ r)
include h

/-- Collars to distinct places are apart. -/
theorem endCollar_injective {q : Fin N.ends → ℝ} (hq : Function.Injective q) {i k : Fin N.ends}
    {u w : ℝ} (hu : u ≤ 0) (hw : w ≤ 0) (he : endCollar D η q i u = endCollar D η q k w) :
    i = k ∧ u = w := by
  have hik : i = k := by
    by_contra hne
    exact collarPoint_ne h.pos hu hw (hq.ne hne) (h.collar_gap i k hne) he
  subst hik
  have h3 : _ = _ := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) he
  simp only [endCollar, collarPoint, add_right_inj] at h3
  exact ⟨rfl, mul_right_cancel₀ (h.away_neg ((N.attach_eq_inl (N.freeEnd i) i).2 rfl)).ne h3⟩

/-- The second coordinate of a collar lies in `(0, 1)`. -/
theorem endCollar_snd_mem {q : Fin N.ends → ℝ} {i : Fin N.ends} (hq : q i ∈ Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : u ≤ 0) : (endCollar D η q i u).2.1 ∈ Ioo (0 : ℝ) 1 := by
  refine mean_mem_Ioo (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _) ?_ hq
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (h.collar_snd i)
  have hd := abs_le.1 (abs_drift_le h.pos hu (D.away (N.freeEnd i)).2.1)
  constructor <;> linarith [hd.1, hd.2]

/-- **About a collar the shift is the step of the level times the amount of its end.** -/
theorem slotShift_eventually {f g : ℝ → ℝ} {c : Fin N.ends → ℝ}
    (hf : ∀ i t, |t - (D.reading.pos (N.freeEnd i)).1| ≤ η * |(D.away (N.freeEnd i)).1| →
      ∀ᶠ s in 𝓝 t, f s = c i)
    (hg : ∀ i, ∀ᶠ s in 𝓝 (slot N.ends i), g s = c i) (i : Fin N.ends) {u : ℝ} (hu : u ≤ 0) :
    ∀ᶠ p in 𝓝 (endCollar D η (slot N.ends) i u),
      slotShift f g p = smoothStep (6 / 10) (7 / 10) p.2.2 * c i := by
  set P := endCollar D η (slot N.ends) i u with hP
  have hz : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.snd
  have hL : P.2.2 = 1 / 2 + u * (D.away (N.freeEnd i)).2.2 := rfl
  have hx : P.2.2 ≤ 8 / 10 → ∀ᶠ p in 𝓝 P, f p.1 = c i := fun hl => by
    refine (continuous_fst (X := ℝ) (Y := ℝ × ℝ)).continuousAt.eventually (hf i P.1 ?_)
    rw [hP, endCollar, collarPoint]
    simp only [smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num) (hL ▸ hl)]
    simpa using abs_drift_le h.pos hu (D.away (N.freeEnd i)).1
  have hy : 7 / 10 ≤ P.2.2 → ∀ᶠ p in 𝓝 P, g p.2.1 = c i := fun hl => by
    have e : P.2.1 = slot N.ends i := by
      rw [hP, endCollar, collarPoint]
      simp only [smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (hL ▸ hl)]
      ring
    exact (continuous_snd.fst).continuousAt.eventually (e ▸ hg i)
  rcases lt_or_ge P.2.2 (72 / 100) with h1 | h1
  · filter_upwards [hx (by linarith), hz.continuousAt.eventually (eventually_lt_nhds h1)]
      with p hp hp'
    rw [slotShift, hp, smoothStep_of_le (show (72 / 100 : ℝ) < 78 / 100 by norm_num) hp'.le]
    ring
  · rcases lt_or_ge (78 / 100) P.2.2 with h2 | h2
    · filter_upwards [hy (by linarith), hz.continuousAt.eventually (eventually_gt_nhds h2)]
        with p hp hp'
      rw [slotShift, hp, smoothStep_of_ge (show (72 / 100 : ℝ) < 78 / 100 by norm_num) hp'.le]
      ring
    · filter_upwards [hx (by linarith), hy (by linarith)] with p hp hp'
      rw [slotShift, hp, hp']
      ring

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **Shifts of diagrams over the collars.**  A diagram whose points above a level lie over the
collars can be shifted by a fraction, depending on the height, of the steps of the amounts of the
ends. -/
theorem isShiftable_of_collars {A B : Boundary (VectorCat R n v)} {T : Diagram A B}
    {Φ : ℝ × ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (φ κ : ℝ → ℝ) (ζ : ℝ)
    (hκ : ∀ z, κ z ∈ Icc (0 : ℝ) 1) {q : Fin N.ends → ℝ} (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono q)
    (hsupp : ∀ p ∈ T.support, p.2.2 < ζ ∧ Φ p = 0 ∨ ζ ≤ p.2.2 ∧ ∃ i, ∃ u ≤ (0 : ℝ),
      p.1 = (endCollar D η (slot N.ends) i u).1 ∧
      p.2.1 = (endCollar D η (slot N.ends) i u).2.1 ∧
      φ p.2.2 = (endCollar D η (slot N.ends) i u).2.2 ∧
      Φ p = smoothStep (6 / 10) (7 / 10) (endCollar D η (slot N.ends) i u).2.2 *
        (κ p.2.2 * (q i - slot N.ends i)))
    (hstrand : ∀ z ∈ T.figure.1, fderiv ℝ Φ z.1 = 0 ∨
      z.2.1.1 * z.2.2.1.2.2 - z.2.1.2.2 * z.2.2.1.1 ≠ 0)
    (hplaque : ∀ c, ∀ x ∈ unitSquare, fderiv ℝ Φ (T.plaque c x) = 0)
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ p in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), Φ p = Φ (a.1.1, a.1.2, level top)) :
    T.IsShiftable Φ := by
  let Q : ℝ → Fin N.ends → ℝ := fun t i => slot N.ends i + t * (q i - slot N.ends i)
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, Q t i ∈ Ioo (0 : ℝ) 1) ∧ StrictMono (Q t) := by
    intro t ht
    refine ⟨fun i => ?_, fun i k hik => ?_⟩
    · simpa [Q, smul_eq_mul] using
        (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (slot_mem _ i) (hq i) ht
    · have h1 := strictMono_slot N.ends hik
      have h2 := hmono hik
      simp only [Q]
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · simpa using h1
      · nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 ht.2),
          mul_lt_mul_of_pos_left h2 h0]
  have himage : ∀ {p i u t}, p.2.1 = (endCollar D η (slot N.ends) i u).2.1 →
      Φ p = smoothStep (6 / 10) (7 / 10) (endCollar D η (slot N.ends) i u).2.2 *
        (κ p.2.2 * (q i - slot N.ends i)) →
      p.2.1 + t * Φ p = (endCollar D η (Q (t * κ p.2.2)) i u).2.1 := by
    intro p i u t e1 e2
    rw [e1, e2]
    simp only [endCollar, collarPoint, Q]
    ring
  refine ⟨hΦ, fun p hp => ?_, fun t ht p hp p' hp' he => ?_, hstrand, hplaque, hface⟩
  · rcases hsupp p hp with ⟨-, e⟩ | ⟨-, i, u, hu, -, e1, -, e2⟩
    · rw [e, add_zero]
      exact (T.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2
    · rw [← one_mul (Φ p), himage e1 e2]
      exact h.endCollar_snd_mem ((hQ _ (by simpa using hκ p.2.2)).1 i) hu
  · simp only [shiftMap, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    rcases hsupp p hp with ⟨hz, hv⟩ | ⟨hz, i, u, hu, hx, hy, hl, hv⟩ <;>
      rcases hsupp p' hp' with ⟨hz', hv'⟩ | ⟨hz', i', u', hu', hx', hy', hl', hv'⟩
    · rw [hv, hv', mul_zero, add_zero, add_zero] at e2
      exact Prod.ext e1 (Prod.ext e2 e3)
    · linarith
    · linarith
    · have hQt := hQ (t * κ p.2.2) ⟨mul_nonneg ht.1 (hκ _).1, mul_le_one₀ ht.2 (hκ _).1 (hκ _).2⟩
      rw [himage hy hv, himage hy' hv', ← e3] at e2
      obtain ⟨rfl, rfl⟩ := h.endCollar_injective hQt.2.injective hu hu'
        (Prod.ext (hx.symm.trans (e1.trans hx')) (Prod.ext e2 (hl.symm.trans (e3 ▸ hl'))))
      exact Prod.ext e1 (Prod.ext (hy.trans hy'.symm) e3)

/-- The ribbons of the resolved diagram above the middle level are collars, climbing across
their framings. -/
theorem resolved_figure_cases {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v} (hz : z ∈ T.figure.1) :
    z.1.2.2 < 1 / 2 ∨ ∃ i, ∃ u ∈ Icc (collarTime (D.away (N.freeEnd i))) 0,
      z.1 = endCollar D η (slot N.ends) i u ∧
      z.2.1.1 * z.2.2.1.2.2 - z.2.1.2.2 * z.2.2.1.1 ≠ 0 := by
  rw [← T.ofShape_eq _ hT] at hz
  obtain ⟨r', σ, hσ, a, ha, b, hb, c, rfl⟩ := hz
  change Fin (N.loops + N.edges) at r'
  induction r' using Fin.addCases with
  | left i =>
    left
    simpa [Diagram.ofShape, resolvedShape, Shape.mk, Shape.graph, Shape.strand, Shape.framing,
      Drawing.reading] using h.good.placed.loop_below i σ hσ
  | right j =>
    rcases h.edge_cases j (edgeTime_mem h.good.toIsShaped j hσ) with
      ⟨e, i, hx, hu, hpt, -⟩ | ⟨e, w, -, -, -, hm⟩ | ⟨-, -, -, hlow⟩
    · right
      obtain ⟨rfl, rfl⟩ : (N.freeEnd i).1 = j ∧ (N.freeEnd i).2 = e := by
        rw [(N.attach_eq_inl _ i).1 hx]
        exact ⟨rfl, rfl⟩
      refine ⟨i, _, hu, ?_, ?_⟩
      · simpa [Diagram.ofShape, resolvedShape, Shape.mk, Shape.graph, Shape.strand, Shape.framing,
          endCollar, endPiece_of_inl D C η hx] using hpt
      · set s := edgeTime D (N.freeEnd i).1 σ
        set e := (N.freeEnd i).2
        have hlt : intoTime e s < 2 * η := by linarith [hu.2, h.pos]
        have hc : Continuous (intoTime e) := by unfold intoTime; fun_prop
        have hev : ∀ᶠ t in 𝓝 s,
            resolvedEdge D C η (N.freeEnd i).1 t = endPiece D C η (N.freeEnd i) (intoTime e t) :=
          (hc.continuousAt.eventually (eventually_lt_nhds hlt)).mono fun t ht => by
            have := (h.resolvedEdge_intoTime (N.freeEnd i) ht).1
            rwa [intoTime_intoTime] at this
        have hd := ((h.contDiff_endPiece (N.freeEnd i)).1.differentiable (by simp)
          (intoTime e s)).hasDerivAt
        have hd' : HasDerivAt (fun t => endPiece D C η (N.freeEnd i) (intoTime e t))
            ((-outward e) • deriv (endPiece D C η (N.freeEnd i)) (intoTime e s)) s := by
          exact hd.scomp s (hasDerivAt_intoTime e s)
        have hlev : (deriv (endPiece D C η (N.freeEnd i)) (intoTime e s)).2.2 =
            (D.away (N.freeEnd i)).2.2 :=
          collarPoint_deriv_level (hd.congr_of_eventuallyEq (Eventually.of_forall fun t =>
            (endPiece_of_inl D C η hx t).symm))
        have hfr : resolvedFraming D η (N.freeEnd i).1 s = collarFraming
            (D.reading.frame (N.freeEnd i)).1 (D.away (N.freeEnd i)) (intoTime e s) := by
          have := (h.resolvedEdge_intoTime (N.freeEnd i) hlt).2
          rw [intoTime_intoTime] at this
          rw [this, endPieceFraming_of_inl D hx]
        obtain ⟨r', hr', er⟩ := h.good.placed.end_framing i
        have hpos := collarFraming_pos (r := (D.reading.frame (N.freeEnd i)).1)
          (w := D.away (N.freeEnd i)) (by rw [er]; exact hr') (intoTime e s)
        have hz3 : (resolvedFraming D η (N.freeEnd i).1 s).2.2 = 0 := by rw [hfr]; rfl
        have hspeed := (edgeSpeed_pos h.good.toIsShaped (N.freeEnd i).1).ne'
        simp only [Diagram.ofShape, resolvedShape, Shape.mk, Shape.graph, Shape.strand,
          Shape.framing, Fin.addCases_right,
          (h.hasDerivAt_ribbon (N.freeEnd i).1 σ hev).deriv]
        simp only [show edgeTime D (N.freeEnd i).1 σ = s from rfl, hd'.deriv, Prod.fst_add,
          Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hz3, hlev, mul_zero, zero_add]
        rw [← hfr] at hpos
        have hne : a * outward ((resolvedGraph C).dir (Fin.natAdd N.loops (N.freeEnd i).1)) * b *
            ((1 - startTime D ((N.freeEnd i).1, true) - startTime D ((N.freeEnd i).1, false)) *
              (-outward e * (D.away (N.freeEnd i)).2.2)) *
            (resolvedFraming D η (N.freeEnd i).1 s).1 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne' (outward_ne_zero _)) hb.ne')
            (mul_ne_zero hspeed (mul_ne_zero (neg_ne_zero.2 (outward_ne_zero _))
              (h.away_neg hx).ne))) hpos.ne'
        refine fun h0 => hne ?_
        linear_combination -h0
    · left
      simpa [Diagram.ofShape, resolvedShape, Shape.mk, Shape.graph, Shape.strand, Shape.framing]
        using (h.ball_subset w _ hm).2
    · left
      simpa [Diagram.ofShape, resolvedShape, Shape.mk, Shape.graph, Shape.strand, Shape.framing]
        using hlow

/-- The coupons of the resolved diagram are below the middle level. -/
theorem resolved_plaque_lt {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow (VectorCat R n v)}
    (hw : w ∈ T.figure.2) (x : unitSquare) : (w.1 x).2.2 < 1 / 2 := by
  rw [← T.ofShape_eq _ hT] at hw
  obtain ⟨c, rfl⟩ := hw
  exact (h.ball_subset c _ (h.plaque_mem c x x.2)).2

/-- **The resolved diagram with the end points led to the increasing places `q`** has the entries
of the resolved diagram. -/
theorem exists_shifted {q : Fin N.ends → ℝ} (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (hmono : StrictMono q)
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) :
    ∃ (Δ : ℝ × ℝ × ℝ → ℝ)
      (T' : Diagram (∅ : Boundary (VectorCat R n v))
        (endRow v (fun i => (N.freeEnd i).2) q hq hmono)),
      ContDiff ℝ ∞ Δ ∧ (∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ 6 / 10 → Δ p = 0) ∧
      (∀ i, ∀ u ≤ (0 : ℝ), shiftMap Δ (endCollar D η (slot N.ends) i u) = endCollar D η q i u ∧
        ∀ a : ℝ, fderiv ℝ (shiftMap Δ) (endCollar D η (slot N.ends) i u) (a, 0, 0) = (a, 0, 0)) ∧
      T'.figure = T.figure.map (shiftMap Δ) ∧
      ∀ a b, entry (T'.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
        isCentred_endRow) a b = entry (shapeVal v D C η) a b := by
  set δ' : Fin N.ends → ℝ := fun i => q i - slot N.ends i with hδ'
  obtain ⟨f, hf, hfc⟩ := exists_locally_const (fun i => (D.reading.pos (N.freeEnd i)).1)
    (fun i => η * |(D.away (N.freeEnd i)).1|) δ'
    (fun i => mul_nonneg h.pos.le (abs_nonneg _))
    fun i k hik => by rw [← mul_add]; exact h.collar_gap i k hik
  obtain ⟨g, hg, hgc⟩ := exists_locally_const (slot N.ends) (fun _ => 0) δ' (fun _ => le_rfl)
    fun i k hik => by simpa [sub_eq_zero] using (strictMono_slot N.ends).injective.ne hik
  have hgs : ∀ i, ∀ᶠ s in 𝓝 (slot N.ends i), g s = δ' i := fun i => hgc i _ (by simp)
  set Δ := slotShift f g with hΔdef
  have hΔ : ContDiff ℝ ∞ Δ := contDiff_slotShift hf hg
  have hcol : ∀ i, ∀ u ≤ (0 : ℝ), ∀ᶠ p in 𝓝 (endCollar D η (slot N.ends) i u),
      Δ p = smoothStep (6 / 10) (7 / 10) p.2.2 * δ' i := fun i u hu =>
    h.slotShift_eventually hfc hgs i hu
  have hlow : ∀ p : ℝ × ℝ × ℝ, p.2.2 < 6 / 10 → ∀ᶠ p' in 𝓝 p, Δ p' = 0 := fun p hp =>
    (continuous_snd.snd.continuousAt.eventually (eventually_lt_nhds hp)).mono fun p' hp' =>
      slotShift_of_le f g hp'.le
  have hstat : ∀ {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}, (∀ᶠ p' in 𝓝 p, F p' = 0) →
      fderiv ℝ F p = 0 := fun {F p} hp => by
    rw [EventuallyEq.fderiv_eq (show F =ᶠ[𝓝 p] fun _ => (0 : ℝ) from hp)]
    exact fderiv_const_apply 0
  -- the support of the resolved diagram
  have hTsupp : ∀ p ∈ T.support, p.2.2 < 1 / 2 ∨
      ∃ i, ∃ u ∈ Icc (collarTime (D.away (N.freeEnd i))) 0,
        p = endCollar D η (slot N.ends) i u := by
    intro p hp
    rcases T.mem_support_iff_figure.1 hp with ⟨z, hz, rfl⟩ | ⟨w, hw, x, rfl⟩
    · exact (h.resolved_figure_cases v hT hz).imp_right
        fun ⟨i, u, hu, e, _⟩ => ⟨i, u, hu, e⟩
    · exact .inl (h.resolved_plaque_lt v hT hw x)
  have htop : ∀ (φ : ℝ) (i : Fin N.ends), ∀ᶠ p in 𝓝 ((1 / 2, slot N.ends i, φ) : ℝ × ℝ × ℝ),
      g p.2.1 = δ' i := fun φ i =>
    ((continuous_snd.fst : Continuous fun p : ℝ × ℝ × ℝ => p.2.1).tendsto
      (1 / 2, slot N.ends i, φ)).eventually (p := fun s => g s = δ' i) (hgs i)
  -- the shifted diagram
  have hΔT : T.IsShiftable Δ := by
    refine h.isShiftable_of_collars v hΔ id (fun _ => 1) (1 / 2) (fun _ => ⟨zero_le_one, le_rfl⟩)
      hq hmono (fun p hp => ?_) (fun z hz => ?_) (fun c x hx => ?_) fun top a ha => ?_
    · rcases hTsupp p hp with hl | ⟨i, u, hu, rfl⟩
      · exact .inl ⟨hl, slotShift_of_le f g (by linarith)⟩
      · refine .inr ⟨(endCollar_level_mem h.good.toIsShaped η _ i hu).1, i, u, hu.2, rfl, rfl,
          rfl, ?_⟩
        rw [(hcol i u hu.2).self_of_nhds, one_mul]
    · rcases h.resolved_figure_cases v hT hz with hl | ⟨i, u, -, -, hne⟩
      · exact .inl (hstat (hlow _ (by linarith)))
      · exact .inr hne
    · exact hstat (hlow _ (by
        have := h.resolved_plaque_lt v hT (mem_range_self c) ⟨x, hx⟩
        simp only [Set.domRestrict_apply] at this
        linarith))
    · cases top
      · exact absurd ha (Set.notMem_empty a)
      · obtain ⟨i, rfl⟩ := ha
        simp only [level, if_true]
        filter_upwards [htop 1 i, continuous_snd.snd.continuousAt.eventually
          (eventually_gt_nhds (show (78 / 100 : ℝ) < 1 by norm_num))] with p hp hp'
        rw [hΔdef, slotShift_of_ge f g hp'.le, hp, slotShift_of_ge f g (by norm_num),
          (hgs i).self_of_nhds]
  have hbot : (∅ : Boundary (VectorCat R n v)).pts =
      shiftPt Δ false '' (∅ : Boundary (VectorCat R n v)).pts := (image_empty _).symm
  have hrow : (endRow (R := R) v (fun i => (N.freeEnd i).2) q hq hmono).pts =
      shiftPt Δ true '' (topBoundary v N).pts := by
    show range _ = _ '' range _
    rw [← range_comp]
    refine congrArg range (funext fun i => ?_)
    simp only [Function.comp, shiftPt, level, if_true, hΔdef,
      slotShift_of_ge f g (show (78 / 100 : ℝ) ≤ ((1 / 2, slot N.ends i, 1) : ℝ × ℝ × ℝ).2.2 by
        norm_num), (hgs i).self_of_nhds, hδ']
    ring_nf
  refine ⟨Δ, T.shift hΔT hbot hrow, hΔ, fun p hp => slotShift_of_le f g hp, fun i u hu => ?_,
    T.figure_shift hΔT hbot hrow, fun a b => ?_⟩
  · have hev := hcol i u hu
    refine ⟨shiftMap_endCollar hev.self_of_nhds, fun a =>
      fderiv_shiftMap_horizontal (hΔ.differentiable (by simp) _) ?_ a⟩
    rw [EventuallyEq.fderiv_eq (show Δ =ᶠ[𝓝 _] _ from hev)]
    exact fderiv_levelFun_fst
      (((contDiff_smoothStep _ _).mul contDiff_const).differentiable (by simp)) _
  -- the slides back to the slots
  obtain ⟨V, hV⟩ := (topBoundary (R := R) v N).exists_isVertical
  set G : ℝ × ℝ × ℝ → ℝ := fun p =>
    (1 - smoothStep (2 / 10) (6 / 10) p.2.2) * g p.2.1 with hGdef
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_snd.snd)).mul
      (hg.comp contDiff_snd.fst)
  have hVsupp : ∀ p ∈ V.support, ∃ i, p.1 = 1 / 2 ∧ p.2.1 = slot N.ends i := by
    intro p hp
    rcases V.mem_support_iff_figure.1 hp with ⟨z, hz, rfl⟩ | ⟨w, hw, x, rfl⟩
    · rw [hV] at hz
      obtain ⟨_, ⟨i, rfl⟩, t, -, x, -, y, -, w, rfl⟩ := hz
      exact ⟨i, rfl, rfl⟩
    · rw [hV] at hw
      exact absurd hw (Set.notMem_empty w)
  have hGface : ∀ (b : Bool) i, ∀ᶠ p in 𝓝 ((1 / 2, slot N.ends i, level b) : ℝ × ℝ × ℝ),
      G p = if b then 0 else δ' i := by
    intro b i
    cases b
    · filter_upwards [htop (level false) i, continuous_snd.snd.continuousAt.eventually
        (eventually_lt_nhds (show level false < (2 / 10 : ℝ) by norm_num [level]))]
        with p hp hp'
      simp [hGdef, hp, smoothStep_of_le (show (2 / 10 : ℝ) < 6 / 10 by norm_num) hp'.le]
    · filter_upwards [continuous_snd.snd.continuousAt.eventually
        (eventually_gt_nhds (show (6 / 10 : ℝ) < level true by norm_num [level]))]
        with p hp'
      simp [hGdef, smoothStep_of_ge (show (2 / 10 : ℝ) < 6 / 10 by norm_num) hp'.le]
  have hGV : V.IsShiftable G := by
    refine h.isShiftable_of_collars v hG (fun _ => 1)
      (fun z => 1 - smoothStep (2 / 10) (6 / 10) z) (-1)
      (fun z => ⟨sub_nonneg.2 (smoothStep_le_one _ _ _),
        sub_le_self _ (smoothStep_nonneg _ _ _)⟩) hq hmono (fun p hp => ?_) (fun z hz => ?_)
      (fun c => absurd c.2 (Nat.not_lt.2
        ((V.coupons_eq_zero_of_figure (by rw [hV]; rfl)).le.trans (Nat.zero_le _))))
      fun top a ha => ?_
    · obtain ⟨i, hx, hy⟩ := hVsupp p hp
      have hw := h.away_neg ((N.attach_eq_inl (N.freeEnd i) i).2 rfl)
      refine .inr ⟨by linarith [(V.mem_openSquare_and_mem_Icc_of_mem_support hp).2.1], i, _,
        (collarTime_neg hw).le, ?_, ?_, ?_, ?_⟩ <;>
        rw [endCollar_collarTime h.good.toIsShaped]
      · exact hx
      · exact hy
      · rw [hGdef]
        simp only [smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num)
          (show (7 / 10 : ℝ) ≤ 1 by norm_num), hy, (hgs i).self_of_nhds, one_mul, hδ']
    · rw [hV] at hz
      obtain ⟨b, ⟨i, rfl⟩, t, -, x, hx, y, hy, w, rfl⟩ := hz
      refine .inr ?_
      simp only [zero_mul, mul_one, zero_sub, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero hx.ne' (outward_ne_zero _)) hy.ne'
    · have ha' : a ∈ (topBoundary (R := R) v N).pts := by cases top <;> exact ha
      obtain ⟨i, rfl⟩ := ha'
      exact (hGface top i).mono fun p hp => hp.trans (hGface top i).self_of_nhds.symm
  have hGbot : (endRow (R := R) v (fun i => (N.freeEnd i).2) q hq hmono).pts =
      shiftPt G false '' (topBoundary v N).pts := by
    show range _ = _ '' range _
    rw [← range_comp]
    refine congrArg range (funext fun i => ?_)
    simp only [Function.comp, shiftPt, (hGface false i).self_of_nhds, Bool.false_eq_true,
      if_false, hδ']
    ring_nf
  have hGtop : (topBoundary (R := R) v N).pts = shiftPt G true '' (topBoundary v N).pts := by
    show range _ = _ '' range _
    rw [← range_comp]
    refine congrArg range (funext fun i => ?_)
    simp only [Function.comp, shiftPt, (hGface true i).self_of_nhds, if_true, add_zero]
  set S := V.shift hGV hGbot hGtop
  -- the stack with vertical ribbons and its shift
  obtain ⟨H, hH⟩ := Diagram.exists_isStack T V
  set Ψ : ℝ × ℝ × ℝ → ℝ := fun p =>
    Δ (p.1, p.2.1, 2 * p.2.2) - smoothStep (6 / 10) (8 / 10) p.2.2 * g p.2.1 with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ :=
    (hΔ.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      (contDiff_const.mul contDiff_snd.snd)))).sub
      (((contDiff_smoothStep _ _).comp contDiff_snd.snd).mul (hg.comp contDiff_snd.fst))
  have hΨlow : ∀ p : ℝ × ℝ × ℝ, p.2.2 < 3 / 10 → ∀ᶠ p' in 𝓝 p, Ψ p' = 0 := fun p hp =>
    (continuous_snd.snd.continuousAt.eventually (eventually_lt_nhds hp)).mono fun p' hp' => by
      rw [hΨdef, hΔdef]
      simp only [slotShift_of_le f g (show ((p'.1, p'.2.1, 2 * p'.2.2) : ℝ × ℝ × ℝ).2.2 ≤ 6 / 10 by
        show 2 * p'.2.2 ≤ _; linarith),
        smoothStep_of_le (show (6 / 10 : ℝ) < 8 / 10 by norm_num) (by linarith : p'.2.2 ≤ 6 / 10)]
      ring
  have hHsupp : ∀ p ∈ H.support, p.2.2 < 1 / 4 ∨ 1 / 4 ≤ p.2.2 ∧ ∃ i,
      ∃ u ∈ Icc (collarTime (D.away (N.freeEnd i))) 0,
        p.1 = (endCollar D η (slot N.ends) i u).1 ∧
        p.2.1 = (endCollar D η (slot N.ends) i u).2.1 ∧
        min (2 * p.2.2) 1 = (endCollar D η (slot N.ends) i u).2.2 := by
    rw [hH.support_eq]
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hz := (T.mem_openSquare_and_mem_Icc_of_mem_support hp).2
      rcases hTsupp p hp with hl | ⟨i, u, hu, rfl⟩
      · left
        simp only [squeeze, level, Bool.false_eq_true, if_false]
        linarith
      · refine .inr ⟨?_, i, u, hu, rfl, rfl, ?_⟩
        · simp only [squeeze, level, Bool.false_eq_true, if_false]
          linarith [(endCollar_level_mem h.good.toIsShaped η (slot N.ends) i hu).1]
        · simp only [squeeze, level, Bool.false_eq_true, if_false]
          rw [min_eq_left (by linarith [hz.2])]
          ring
    · have hz := (V.mem_openSquare_and_mem_Icc_of_mem_support hp).2
      obtain ⟨i, hx, hy⟩ := hVsupp p hp
      have hw := h.away_neg ((N.attach_eq_inl (N.freeEnd i) i).2 rfl)
      refine .inr ⟨?_, i, _, left_mem_Icc.2 (collarTime_neg hw).le, ?_⟩
      · simp only [squeeze, level, if_true]
        linarith [hz.1]
      · rw [endCollar_collarTime h.good.toIsShaped]
        refine ⟨hx, hy, ?_⟩
        simp only [squeeze, level, if_true]
        rw [min_eq_right (by linarith [hz.1])]
  have hΨcol : ∀ (p : ℝ × ℝ × ℝ) (i : Fin N.ends) (u : ℝ), u ≤ 0 →
      p.1 = (endCollar D η (slot N.ends) i u).1 →
      p.2.1 = (endCollar D η (slot N.ends) i u).2.1 →
      min (2 * p.2.2) 1 = (endCollar D η (slot N.ends) i u).2.2 →
      Ψ p = smoothStep (6 / 10) (7 / 10) (endCollar D η (slot N.ends) i u).2.2 *
        ((1 - smoothStep (6 / 10) (8 / 10) p.2.2) * δ' i) := by
    intro p i u hu hx hy hl
    rw [hΨdef]
    rcases le_total (2 * p.2.2) 1 with h2 | h2
    · rw [min_eq_left h2] at hl
      simp only [smoothStep_of_le (show (6 / 10 : ℝ) < 8 / 10 by norm_num)
        (by linarith : p.2.2 ≤ 6 / 10), hl, hx, hy, Prod.mk.eta, (hcol i u hu).self_of_nhds]
      ring
    · rw [min_eq_right h2] at hl
      have hys : p.2.1 = slot N.ends i := by
        rw [hy]
        simp only [endCollar, collarPoint] at hl ⊢
        rw [← hl, smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num)
          (show (7 / 10 : ℝ) ≤ 1 by norm_num)]
        ring
      beta_reduce
      rw [hΔdef, slotShift_of_ge f g (show (78 / 100 : ℝ) ≤
        ((p.1, p.2.1, 2 * p.2.2) : ℝ × ℝ × ℝ).2.2 by show _ ≤ 2 * p.2.2; linarith)]
      simp only [← hl, hys, (hgs i).self_of_nhds,
          smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num)
          (show (7 / 10 : ℝ) ≤ 1 by norm_num)]
      ring
  have hΨH : H.IsShiftable Ψ := by
    refine h.isShiftable_of_collars v hΨ (fun z => min (2 * z) 1)
      (fun z => 1 - smoothStep (6 / 10) (8 / 10) z) (1 / 4)
      (fun z => ⟨sub_nonneg.2 (smoothStep_le_one _ _ _),
        sub_le_self _ (smoothStep_nonneg _ _ _)⟩) hq hmono (fun p hp => ?_) (fun z hz => ?_)
      (fun c x hx => ?_) fun top a ha => ?_
    · rcases hHsupp p hp with hl | ⟨hl, i, u, hu, e1, e2, e3⟩
      · exact .inl ⟨hl, (hΨlow p (by linarith)).self_of_nhds⟩
      · exact .inr ⟨hl, i, u, hu.2, e1, e2, e3, hΨcol p i u hu.2 e1 e2 e3⟩
    · rw [hH.1] at hz
      rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · rcases h.resolved_figure_cases v hT hz with hl | ⟨i, u, -, -, hne⟩
        · refine .inl (hstat (hΨlow _ ?_))
          simp only [squeeze, level, Bool.false_eq_true, if_false]
          linarith
        · refine .inr fun h0 => hne ?_
          simp only [fderiv_squeeze, squeezeL_apply] at h0
          linarith
      · rw [hV] at hz
        obtain ⟨b, ⟨i, rfl⟩, t, -, x, hx, y, hy, w, rfl⟩ := hz
        refine .inr ?_
        simp only [fderiv_squeeze, squeezeL_apply, zero_mul, mul_one, zero_sub, neg_ne_zero]
        exact mul_ne_zero (div_ne_zero (mul_ne_zero hx.ne' (outward_ne_zero _)) two_ne_zero)
          hy.ne'
    · refine hstat (hΨlow _ ?_)
      have hw : (unitSquare.domRestrict (H.plaque c), Arrow.mk (H.colouring.coupon c)) ∈
          H.figure.2 := mem_range_self c
      rw [hH.2] at hw
      rcases hw with ⟨w, hw, e⟩ | ⟨w, hw, -⟩
      · have h1 := congrFun (congrArg Prod.fst e) ⟨x, hx⟩
        simp only [Function.comp_apply, Set.domRestrict_apply] at h1
        rw [← h1]
        simp only [squeeze, level, Bool.false_eq_true, if_false]
        linarith [h.resolved_plaque_lt v hT hw ⟨x, hx⟩]
      · rw [hV] at hw
        exact absurd hw (Set.notMem_empty w)
    · cases top
      · exact absurd ha (Set.notMem_empty a)
      · obtain ⟨i, rfl⟩ := ha
        have hz : ∀ p : ℝ × ℝ × ℝ, 85 / 100 < p.2.2 → Ψ p = 0 := fun p hp' => by
          simp only [hΨdef, hΔdef, slotShift_of_ge f g (show (78 / 100 : ℝ) ≤
            ((p.1, p.2.1, 2 * p.2.2) : ℝ × ℝ × ℝ).2.2 by show _ ≤ 2 * p.2.2; linarith),
            smoothStep_of_ge (show (6 / 10 : ℝ) < 8 / 10 by norm_num) (by linarith : _ ≤ p.2.2)]
          ring
        filter_upwards [continuous_snd.snd.continuousAt.eventually
          (eventually_gt_nhds (show (85 / 100 : ℝ) < level true by norm_num [level]))]
          with p hp'
        rw [hz p hp', hz _ (by norm_num [level])]
  obtain ⟨H', hH'⟩ := Diagram.exists_isStack (T.shift hΔT hbot hrow) S
  have hsq : ∀ b : Bool, Differentiable ℝ (squeeze b) := fun b =>
    (contDiff_squeeze b).differentiable (by simp)
  have hfig : H'.figure = H.figure.map (shiftMap Ψ) := by
    have hu := Figure.map_union (f := shiftMap Ψ) hH.1 hH.2
    have hΨd := (contDiff_shiftMap hΨ).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have e1 : (T.shift hΔT hbot hrow).figure.map (squeeze false) =
        (T.figure.map (squeeze false)).map (shiftMap Ψ) := by
      rw [T.figure_shift, Figure.map_map ((contDiff_shiftMap hΔ).differentiable (by simp)) (hsq _),
        Figure.map_map (hsq _) hΨd]
      have key : ∀ p ∈ T.support, (squeeze false ∘ shiftMap Δ) =ᶠ[𝓝 p]
          (shiftMap Ψ ∘ squeeze false) := fun p hp => by
        have hp2 := (T.mem_openSquare_and_mem_Icc_of_mem_support hp).2.2
        filter_upwards [continuous_snd.snd.continuousAt.eventually
          (eventually_lt_nhds (show p.2.2 < 12 / 10 by linarith))] with p' hp'
        simp only [Function.comp, shiftMap, squeeze, level, Bool.false_eq_true, if_false, hΨdef,
          zero_add, smoothStep_of_le (show (6 / 10 : ℝ) < 8 / 10 by norm_num)
            (by linarith : p'.2.2 / 2 ≤ 6 / 10), zero_mul, sub_zero]
        ring_nf
      exact Figure.map_congr (fun z hz => key _ (T.fst_mem_support_of_mem_figure hz))
        fun w hw x => (key _ (T.apply_mem_support_of_mem_figure hw x)).self_of_nhds
    have e2 : S.figure.map (squeeze true) =
        (V.figure.map (squeeze true)).map (shiftMap Ψ) := by
      rw [V.figure_shift, Figure.map_map ((contDiff_shiftMap hG).differentiable (by simp)) (hsq _),
        Figure.map_map (hsq _) hΨd]
      have key : ∀ p ∈ V.support, (squeeze true ∘ shiftMap G) =ᶠ[𝓝 p]
          (shiftMap Ψ ∘ squeeze true) := fun p hp => by
        have hp2 := (V.mem_openSquare_and_mem_Icc_of_mem_support hp).2.1
        filter_upwards [continuous_snd.snd.continuousAt.eventually
          (eventually_gt_nhds (show -(2 / 10 : ℝ) < p.2.2 by linarith))] with p' hp'
        have hss : smoothStep (6 / 10) (8 / 10) ((1 + p'.2.2) / 2) =
            smoothStep (2 / 10) (6 / 10) p'.2.2 := by
          unfold smoothStep
          congr 1
          ring
        simp only [Function.comp, shiftMap, squeeze, level, if_true, hΨdef, hGdef, hss, hΔdef]
        rw [slotShift_of_ge f g (by show _ ≤ 2 * ((1 + p'.2.2) / 2); linarith)]
        ring_nf
      exact Figure.map_congr (fun z hz => key _ (V.fst_mem_support_of_mem_figure hz))
        fun w hw x => (key _ (V.apply_mem_support_of_mem_figure hw x)).self_of_nhds
    exact Prod.ext (by rw [hH'.1, hu.1, e1, e2]) (by rw [hH'.2, hu.2, e1, e2])
  -- the values
  have hθ := VectorCat.isRibbon_twist (R := R) (n := n) v
  have hev := isCentredEvaluation_presentedVal hθ
  have htb := isCentred_topBoundary (R := R) v N
  have h1 := hΨH.presentedVal_eq hθ Boundary.isCentred_empty htb (fun top a ha => ?_) hfig
  swap
  · cases top
    · exact absurd ha (Set.notMem_empty a)
    · obtain ⟨i, rfl⟩ := ha
      simp only [hΨdef, hΔdef, level, if_true, mul_one,
        slotShift_of_ge f g (show (78 / 100 : ℝ) ≤ ((1 / 2, slot N.ends i, 2) : ℝ × ℝ × ℝ).2.2 by
          norm_num), smoothStep_of_ge (show (6 / 10 : ℝ) < 8 / 10 by norm_num)
          (show (8 / 10 : ℝ) ≤ 1 by norm_num)]
      ring
  have hS : S.presentedVal hθ isCentred_endRow htb =
      eqToHom (congrArg tensorList (evalObj_endRow (q' := slot N.ends) (hq' := slot_mem _)
        (hmono' := strictMono_slot _))) := by
    refine hev.upright isCentred_endRow htb S _ (evalObj_endRow (q' := slot N.ends)
      (hq' := slot_mem _) (hmono' := strictMono_slot _)) ?_ fun z hz => ?_
    · rw [V.figure_shift, hV]
      exact image_empty _
    · rw [V.figure_shift] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      rw [hV] at hz'
      obtain ⟨e1, e2, e3⟩ := htb.upright_cylinder z' hz'
      simp only [fderiv_shiftMap (hG.differentiable (by simp) _), shiftMap]
      exact ⟨e1, e2, e3⟩
  rw [hH.presentedVal_eq hθ Boundary.isCentred_empty htb htb, hev.vertical htb hV,
    Category.comp_id, hH'.presentedVal_eq hθ Boundary.isCentred_empty isCentred_endRow htb,
    hS] at h1
  rw [shapeVal_eq v hT, ← h1]
  exact ((Preserves.eqToHom _).entry_comp_right _ a b).symm

end Fits

end Skein.SLnCounit

end
