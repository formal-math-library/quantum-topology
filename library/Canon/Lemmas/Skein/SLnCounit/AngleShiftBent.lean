/-
Resolved drawings with a picture at one vertex.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftPicture
import Canon.Lemmas.Skein.SLnCounit.ResolvedDiagram

/-!
# Bending the legs of one vertex

In a resolved drawing the coupon and the legs of one vertex may be replaced by those of any good
picture for the angles of the legs; the result is again a ribbon diagram.

## Main definitions

* `Skein.SLnCounit.bentShape`: the data.
* `Skein.SLnCounit.BentFits`: the size is small enough for pictures.

## Main results

* `Skein.SLnCounit.BentFits.exists_diagram`: the diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Metric
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n} (D : Drawing N)
  (C : Choice N) (η : ℝ) (c : Fin N.vertices) (P : LegPicture n) (μ : ℝ)

/-- A leg of the picture `P` at the vertex `c`. -/
def bentPiece (x : Fin N.edges × Bool) (u : ℝ) : ℝ × ℝ × ℝ :=
  if h : N.attach x = .inr c then
    chartPoint (vertexPos D c) (C.up c) (vertexFrame D c)
      (P.leg η (legSpeed D C c x) (legLift D C c x) μ ((C.legOrder c).symm ⟨x, h⟩) u)
  else 0

/-- An edge of the resolved drawing with the legs at the vertex `c` from the picture. -/
def bentEdge (j : Fin N.edges) (s : ℝ) : ℝ × ℝ × ℝ :=
  if N.attach (j, false) = .inr c ∧ s < 2 * η then bentPiece D C η c P μ (j, false) s
  else if N.attach (j, true) = .inr c ∧ 1 - 2 * η < s then bentPiece D C η c P μ (j, true) (1 - s)
  else resolvedEdge D C η j s

/-- The squares of the coupons with the rectangle of the picture at the vertex `c`. -/
def bentPlaque (c' : Fin N.vertices) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if c' = c then chartPoint (vertexPos D c) (C.up c) (vertexFrame D c)
    (η ^ 2 * (P.box q).1, η ^ 2 * (P.box q).2, 0)
  else resolvedPlaque D C η c' q

/-- **The data of the resolved drawing with the picture `P` at the vertex `c`.** -/
def bentShape : Shape (VectorCat R n v) :=
  Shape.mk (resolvedGraph C) (resolvedColouring v C)
    (Fin.addCases (fun i => D.loop i) (fun j σ => bentEdge D C η c P μ j (edgeTime D j σ)))
    (Fin.addCases (fun i => D.loopFraming i)
      (fun j σ => resolvedFraming D η j (edgeTime D j σ)))
    (bentPlaque D C η c P)

/-- **The size leaves room for pictures at the vertex `c`.** -/
structure BentFits (δ : ℝ) (r : Fin N.vertices → ℝ) : Prop where
  fits : Fits D C η δ r
  scale : ∀ x, N.attach x = .inr c → PictureScale η (legSpeed D C c x)
  room : ∀ x, N.attach x = .inr c →
    (‖cross (C.up c) (vertexFrame D c)‖ + ‖C.up c‖ + ‖vertexFrame D c‖) *
      ((5 + legSpeed D C c x + 2 * |legLift D C c x|) * η) ≤ r c

/-- The directions of the legs at the vertex in their order. -/
def Choice.legDirection (k : Fin n) : ℝ :=
  C.angle (C.legOrder c k).1

variable {D C η c P μ} {δ : ℝ} {r : Fin N.vertices → ℝ}

omit [NeZero n] in
/-- A point with coordinates of bounded size lies near the vertex. -/
theorem chartPoint_mem_closedBall {p a ν y : ℝ × ℝ × ℝ} {B e : ℝ} (hy : ‖y‖ ≤ B)
    (h : (‖cross a ν‖ + ‖a‖ + ‖ν‖) * B ≤ e) : chartPoint p a ν y ∈ closedBall p e := by
  have e' : chartPoint p a ν y - p = y.1 • cross a ν + y.2.1 • a + y.2.2 • ν := by
    simp only [chartPoint]
    abel
  have h1 : ‖y.1‖ ≤ B := (norm_fst_le y).trans hy
  have h2 : ‖y.2.1‖ ≤ B := ((norm_fst_le y.2).trans (norm_snd_le y)).trans hy
  have h3 : ‖y.2.2‖ ≤ B := ((norm_snd_le y.2).trans (norm_snd_le y)).trans hy
  rw [mem_closedBall, dist_eq_norm, e']
  refine (norm_add₃_le.trans ?_).trans h
  rw [norm_smul, norm_smul, norm_smul]
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (cross a ν)),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg a), mul_le_mul_of_nonneg_right h3 (norm_nonneg ν)]

/-- A leg of the picture in the frame of the vertex. -/
theorem bentPiece_of_attach {x : Fin N.edges × Bool} (hx : N.attach x = .inr c) (u : ℝ) :
    bentPiece D C η c P μ x u = chartPoint (vertexPos D c) (C.up c) (vertexFrame D c)
      (P.leg η (legSpeed D C c x) (legLift D C c x) μ ((C.legOrder c).symm ⟨x, hx⟩) u) :=
  dif_pos hx

namespace BentFits

variable (h : BentFits D C η c δ r) (hP : P.IsGood (C.legDirection c)) (hμ : μ ∈ Icc (0 : ℝ) 1)
include h

/-- Near an end at the vertex the edge is the leg. -/
theorem bentEdge_intoTime {x : Fin N.edges × Bool} (hx : N.attach x = .inr c) {u : ℝ}
    (hu : u < 2 * η) : bentEdge D C η c P μ x.1 (intoTime x.2 u) = bentPiece D C η c P μ x u := by
  obtain ⟨j, b⟩ := x
  have := h.fits.margin
  have := h.fits.margin_le
  cases b
  · rw [bentEdge, intoTime_false, if_pos ⟨hx, hu⟩]
  · rw [bentEdge, intoTime_true, if_neg (fun e => absurd e.2 (by linarith)),
      if_pos ⟨hx, by linarith⟩, sub_sub_cancel]

include hP

/-- From the time `η` on a leg of the picture is the piece of the resolved drawing. -/
theorem bentPiece_eq_endPiece {x : Fin N.edges × Bool} (hx : N.attach x = .inr c) {u : ℝ}
    (hu : η ≤ u) : bentPiece D C η c P μ x u = endPiece D C η x u := by
  rw [bentPiece_of_attach hx, h.fits.endPiece_vertex hx, hP.leg_of_le (h.scale x hx) hu,
    spiderPoint_of_le (h.fits.scale.2 x c hx) hu]
  simp [Choice.legDirection]

/-- Away from the first parts of the legs the edge is the resolved one. -/
theorem bentEdge_of_le {j : Fin N.edges} {s : ℝ}
    (hs : ∀ b, N.attach (j, b) = .inr c → η ≤ intoTime b s) :
    bentEdge D C η c P μ j s = resolvedEdge D C η j s := by
  have e : ∀ b, N.attach (j, b) = .inr c → intoTime b s < 2 * η →
      bentPiece D C η c P μ (j, b) (intoTime b s) = resolvedEdge D C η j s := by
    intro b hb hlt
    rw [h.bentPiece_eq_endPiece hP hb (hs b hb), ← (h.fits.resolvedEdge_intoTime (j, b) hlt).1,
      intoTime_intoTime]
  unfold bentEdge
  split_ifs with h1 h2
  · simpa [intoTime_false] using e false h1.1 (by rw [intoTime_false]; exact h1.2)
  · simpa [intoTime_true] using e true h2.1 (by rw [intoTime_true]; linarith [h2.2])
  · rfl

/-- Near each time the edge is a leg at the vertex or the resolved edge. -/
theorem bentEdge_eventually (j : Fin N.edges) (s : ℝ) :
    (∃ b, N.attach (j, b) = .inr c ∧ intoTime b s < 2 * η ∧ ∀ᶠ t in 𝓝 s,
        bentEdge D C η c P μ j t = bentPiece D C η c P μ (j, b) (intoTime b t)) ∨
      ((∀ b, N.attach (j, b) = .inr c → 2 * η ≤ intoTime b s) ∧ ∀ᶠ t in 𝓝 s,
        bentEdge D C η c P μ j t = resolvedEdge D C η j t) := by
  have hcont : ∀ b, Continuous (intoTime b) := fun b => by unfold intoTime; fun_prop
  by_cases h1 : ∃ b, N.attach (j, b) = .inr c ∧ intoTime b s < 2 * η
  · obtain ⟨b, hb, hlt⟩ := h1
    refine .inl ⟨b, hb, hlt,
      ((hcont b).continuousAt.eventually (eventually_lt_nhds hlt)).mono fun t ht => ?_⟩
    have e := h.bentEdge_intoTime (P := P) (μ := μ) hb ht
    rwa [intoTime_intoTime] at e
  · have h1 : ∀ b, N.attach (j, b) = .inr c → 2 * η ≤ intoTime b s := fun b hb =>
      not_lt.1 fun hlt => h1 ⟨b, hb, hlt⟩
    refine .inr ⟨h1, ?_⟩
    have hev : ∀ᶠ t in 𝓝 s, ∀ b, N.attach (j, b) = .inr c → η < intoTime b t := by
      simp only [Filter.eventually_all]
      intro b hb
      exact (hcont b).continuousAt.eventually (eventually_gt_nhds
        (by linarith [h1 b hb, h.fits.pos]))
    filter_upwards [hev] with t ht using h.bentEdge_of_le hP fun b hb => (ht b hb).le

/-- The edges are smooth. -/
theorem contDiff_bentEdge (j : Fin N.edges) : ContDiff ℝ ∞ (bentEdge D C η c P μ j) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases h.bentEdge_eventually hP (μ := μ) j s with ⟨b, hb, -, hev⟩ | ⟨-, hev⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    simp only [bentPiece_of_attach hb, chartPoint]
    have hi : ContDiff ℝ ∞ (intoTime b) := by unfold intoTime; fun_prop
    have hl := (hP.contDiff_leg (η := η) (ρ := legSpeed D C c (j, b))
      (z := legLift D C c (j, b)) (μ := μ) (k := (C.legOrder c).symm ⟨(j, b), hb⟩)).comp hi
    exact (((contDiff_const.add (hl.fst.smul contDiff_const)).add
      (hl.snd.fst.smul contDiff_const)).add (hl.snd.snd.smul contDiff_const)).contDiffAt
  · exact (h.fits.contDiff_resolvedEdge j).1.contDiffAt.congr_of_eventuallyEq hev

/-- The plane of a picture at the vertex is injective. -/
theorem eq_of_bentPiece_eq {x y : Fin N.edges × Bool} (hx : N.attach x = .inr c)
    (hy : N.attach y = .inr c) {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (he : bentPiece D C η c P μ x u = bentPiece D C η c P μ y u') : x = y ∧ u = u' := by
  rw [bentPiece_of_attach hx, bentPiece_of_attach hy] at he
  have he := chartPoint_injective (h.fits.cross_vertex_ne_zero c) _ he
  obtain ⟨hk, hu⟩ := hP.leg_disjoint (h.scale x hx) (h.scale y hy) hu hu'
    (congrArg Prod.fst he) (congrArg (fun p => p.2.1) he)
  have hxy : x = y := congrArg Subtype.val ((C.legOrder c).symm.injective hk)
  exact ⟨hxy, hu (by rw [hxy])⟩

include hμ

/-- The first part of a leg lies near the vertex. -/
theorem bentPiece_mem {x : Fin N.edges × Bool} (hx : N.attach x = .inr c) {u : ℝ}
    (hu : u ∈ Icc 0 η) : bentPiece D C η c P μ x u ∈ closedBall (vertexPos D c) (r c) := by
  rw [bentPiece_of_attach hx]
  exact chartPoint_mem_closedBall (hP.norm_leg_le (h.scale x hx) hμ hu) (h.room x hx)

omit hμ in
/-- The rectangle lies near the vertex. -/
theorem bentPlaque_mem (c' : Fin N.vertices) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    bentPlaque D C η c P c' q ∈ closedBall (vertexPos D c') (r c') := by
  unfold bentPlaque
  split_ifs with hc
  · subst hc
    have hx : N.attach (N.legEquiv c' 0).1 = .inr c' := (N.legEquiv c' 0).2
    refine chartPoint_mem_closedBall ?_ (h.room _ hx)
    have hη := h.fits.pos
    have h1 := (h.scale _ hx).le_one
    have h2 := hP.box_bound q hq
    have h3 := (h.scale _ hx).speed_pos
    have habs : ∀ y, |y| ≤ ‖P.box q‖ → |η ^ 2 * y| ≤
        (5 + legSpeed D C c' (N.legEquiv c' 0).1 + 2 * |legLift D C c' (N.legEquiv c' 0).1|) * η := by
      intro y hy
      rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
      calc η ^ 2 * |y| ≤ η ^ 2 * 5 := mul_le_mul_of_nonneg_left (hy.trans h2) (sq_nonneg η)
        _ = (5 * η) * η := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          nlinarith [abs_nonneg (legLift D C c' (N.legEquiv c' 0).1)]
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero]
    exact max_le (habs _ (norm_fst_le (P.box q))) (max_le (habs _ (norm_snd_le (P.box q)))
      (mul_nonneg (by positivity) hη.le))
  · exact h.fits.plaque_mem c' q hq

omit hμ in
/-- **The two kinds of points of an edge**: the first part of a leg at the vertex, or a point of
the resolved edge, which is on a leg of the picture if it is near the vertex. -/
theorem bentEdge_cases (j : Fin N.edges) {s : ℝ}
    (hs : s ∈ Icc (startTime D (j, false)) (1 - startTime D (j, true))) :
    (∃ b, N.attach (j, b) = .inr c ∧ intoTime b s ∈ Icc 0 η ∧
      bentEdge D C η c P μ j s = bentPiece D C η c P μ (j, b) (intoTime b s)) ∨
    (bentEdge D C η c P μ j s = resolvedEdge D C η j s ∧
      (resolvedEdge D C η j s ∈ closedBall (vertexPos D c) (r c) →
        ∃ b, N.attach (j, b) = .inr c ∧ η ≤ intoTime b s ∧
          bentEdge D C η c P μ j s = bentPiece D C η c P μ (j, b) (intoTime b s))) := by
  by_cases hend : ∃ b, N.attach (j, b) = .inr c ∧ intoTime b s ≤ η
  · obtain ⟨b, hb, hu⟩ := hend
    have hst : startTime D (j, b) = 0 := by unfold startTime; rw [hb]
    have h0 : 0 ≤ intoTime b s := by
      cases b
      · rw [intoTime_false]; linarith [hs.1]
      · rw [intoTime_true]; linarith [hs.2]
    have e := h.bentEdge_intoTime (P := P) (μ := μ) hb (u := intoTime b s)
      (by linarith [h.fits.pos])
    rw [intoTime_intoTime] at e
    exact .inl ⟨b, hb, ⟨h0, hu⟩, e⟩
  · have hall : ∀ b, N.attach (j, b) = .inr c → η < intoTime b s := fun b hb =>
      not_le.1 fun hle => hend ⟨b, hb, hle⟩
    have e := h.bentEdge_of_le hP (μ := μ) fun b hb => (hall b hb).le
    refine .inr ⟨e, fun hball => ?_⟩
    rcases h.fits.edge_cases j hs with ⟨b, i, -, -, -, l⟩ | ⟨b, w, hw, hu, -, hm⟩ |
      ⟨h01, hf, he, -⟩
    · linarith [(h.fits.ball_subset c _ hball).2]
    · by_cases hwc : w = c
      · subst hwc
        exact absurd hu.2 (not_le.2 (hall b hw))
      · exact absurd hball (disjoint_left.1 (h.fits.ball_disjoint w c hwc) hm)
    · obtain ⟨b, hb, hu, ee⟩ := h.fits.edge_in_ball h01 hf (he ▸ hball)
      exact ⟨b, hb, hu, by rw [e, he, ee, h.bentPiece_eq_endPiece hP hb hu]⟩

/-- **The edges are embedded and disjoint.** -/
theorem bentEdge_injective {j j' : Fin N.edges} {s s' : ℝ}
    (hs : s ∈ Icc (startTime D (j, false)) (1 - startTime D (j, true)))
    (hs' : s' ∈ Icc (startTime D (j', false)) (1 - startTime D (j', true)))
    (he : bentEdge D C η c P μ j s = bentEdge D C η c P μ j' s') : j = j' ∧ s = s' := by
  have fin : ∀ {b b' : Bool}, N.attach (j, b) = .inr c → N.attach (j', b') = .inr c →
      0 ≤ intoTime b s → 0 ≤ intoTime b' s' →
      bentPiece D C η c P μ (j, b) (intoTime b s) =
        bentPiece D C η c P μ (j', b') (intoTime b' s') → j = j' ∧ s = s' := by
    intro b b' hb hb' hu hu' e
    obtain ⟨hxx, huu⟩ := h.eq_of_bentPiece_eq hP hb hb' hu hu' e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxx
    exact ⟨rfl, by simpa using congrArg (intoTime b) huu⟩
  have h0 := h.fits.pos.le
  rcases h.bentEdge_cases hP (μ := μ) j hs with ⟨b, hb, hu, e⟩ | ⟨e, hin⟩ <;>
    rcases h.bentEdge_cases hP (μ := μ) j' hs' with ⟨b', hb', hu', e'⟩ | ⟨e', hin'⟩
  · exact fin hb hb' hu.1 hu'.1 (e.symm.trans (he.trans e'))
  · obtain ⟨b', hb', hu', e''⟩ := hin' (by
      rw [← e', ← he, e]; exact h.bentPiece_mem hP hμ hb hu)
    exact fin hb hb' hu.1 (h0.trans hu') (e.symm.trans (he.trans e''))
  · obtain ⟨b, hb, hu, e''⟩ := hin (by
      rw [← e, he, e']; exact h.bentPiece_mem hP hμ hb' hu')
    exact fin hb hb' (h0.trans hu) hu'.1 (e''.symm.trans (he.trans e'))
  · exact h.fits.resolvedEdge_injective hs hs' (e.symm.trans (he.trans e'))

/-- **The edges meet the coupons only at their legs.** -/
theorem bentEdge_ne_plaque {j : Fin N.edges} {s : ℝ}
    (hs : s ∈ Icc (startTime D (j, false)) (1 - startTime D (j, true))) {c' : Fin N.vertices}
    {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : bentEdge D C η c P μ j s = bentPlaque D C η c P c' q) :
    ∃ b, N.attach (j, b) = .inr c' ∧ s = endTime b ∧ q.2 = 0 := by
  have hball := h.bentPlaque_mem hP c' hq
  rw [← he] at hball
  have hleg : ∀ b, N.attach (j, b) = .inr c → 0 ≤ intoTime b s → c' = c →
      bentEdge D C η c P μ j s = bentPiece D C η c P μ (j, b) (intoTime b s) →
      ∃ b, N.attach (j, b) = .inr c' ∧ s = endTime b ∧ q.2 = 0 ∧ intoTime b s = 0 := by
    intro b hb hu hc e
    subst hc
    rw [e, bentPiece_of_attach hb, bentPlaque, if_pos rfl] at he
    obtain ⟨h0, hq2⟩ := hP.leg_box (h.scale _ hb) hu hq
      (chartPoint_injective (h.fits.cross_vertex_ne_zero c') _ he)
    refine ⟨b, hb, ?_, hq2, h0⟩
    have := congrArg (intoTime b) h0
    rw [intoTime_intoTime] at this
    cases b <;> simpa [intoTime, endTime, outward] using this
  rcases h.bentEdge_cases hP (μ := μ) j hs with ⟨b, hb, hu, e⟩ | ⟨e, hin⟩
  · have hc : c' = c := by
      by_contra hne
      exact disjoint_left.1 (h.fits.ball_disjoint c' c hne) hball
        (e ▸ h.bentPiece_mem hP hμ hb hu)
    obtain ⟨b', hb', h1, h2, -⟩ := hleg b hb hu.1 hc e
    exact ⟨b', hb', h1, h2⟩
  · by_cases hc : c' = c
    · obtain ⟨b, hb, hu, e'⟩ := hin (e ▸ hc ▸ hball)
      obtain ⟨b', hb', h1, h2, h3⟩ := hleg b hb (h.fits.pos.le.trans hu) hc e'
      exact ⟨b', hb', h1, h2⟩
    · rw [e, bentPlaque, if_neg hc] at he
      exact h.fits.resolvedEdge_ne_plaque hs hq he

omit h hP hμ in
/-- The derivative of the rectangle of the picture. -/
theorem fderiv_bentPlaque (q : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ (bentPlaque D C η c P c) q (a, b) =
      (η ^ 2 * P.width * a) • cross (C.up c) (vertexFrame D c) +
        (η ^ 2 * P.height * b) • C.up c := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => η ^ 2 * (P.corner.1 + P.width * q.1))
      (η ^ 2 • P.width • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hasFDerivAt_fst.const_mul _).const_add _).const_mul _
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => η ^ 2 * (P.corner.2 + P.height * q.2))
      (η ^ 2 • P.height • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hasFDerivAt_snd.const_mul _).const_add _).const_mul _
  have e : bentPlaque D C η c P c = fun q : ℝ × ℝ => vertexPos D c +
      (η ^ 2 * (P.corner.1 + P.width * q.1)) • cross (C.up c) (vertexFrame D c) +
      (η ^ 2 * (P.corner.2 + P.height * q.2)) • C.up c := funext fun q => by
    simp [bentPlaque, chartPoint, LegPicture.box]
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => vertexPos D c +
      (η ^ 2 * (P.corner.1 + P.width * q.1)) • cross (C.up c) (vertexFrame D c) +
      (η ^ 2 * (P.corner.2 + P.height * q.2)) • C.up c) _ q :=
    ((h1.smul_const _).const_add _).add (h2.smul_const _)
  rw [e, h3.fderiv]
  simp [mul_assoc]

omit hμ in
/-- A leg of the picture is attached to its rectangle. -/
theorem isLegAt_bent (k : Fin n) :
    IsLegAt (fun σ => bentEdge D C η c P μ (C.legOrder c k).1.1
        (edgeTime D (C.legOrder c k).1.1 σ))
      (fun σ => resolvedFraming D η (C.legOrder c k).1.1 (edgeTime D (C.legOrder c k).1.1 σ))
      (bentPlaque D C η c P c) (C.legOrder c k).1.2 false (P.place k) := by
  set j := (C.legOrder c k).1.1
  set b := (C.legOrder c k).1.2
  have hx : N.attach (j, b) = .inr c := (C.legOrder c k).2
  have hk : (C.legOrder c).symm ⟨(j, b), hx⟩ = k :=
    (C.legOrder c).symm_apply_eq.2 (Subtype.ext (Prod.ext rfl rfl))
  have hst : startTime D (j, b) = 0 := by unfold startTime; rw [hx]
  have hη := h.fits.pos
  have h2η : (0 : ℝ) < 2 * η := by linarith
  have hlev : edgeTime D j (level b) = intoTime b 0 := by rw [Fits.edgeTime_level, hst]
  have hsc := h.scale (j, b) hx
  have hν := h.fits.cross_vertex_ne_zero c
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [hlev, h.bentEdge_intoTime hx h2η, bentPiece_of_attach hx, hk, hP.leg_zero hη]
    simp [bentPlaque, level]
  · set L := 1 - startTime D (j, true) - startTime D (j, false)
    have hev : ∀ᶠ t in 𝓝 (edgeTime D j (level b)),
        bentEdge D C η c P μ j t = bentPiece D C η c P μ (j, b) (intoTime b t) := by
      have hc : Continuous (intoTime b) := by unfold intoTime; fun_prop
      rw [hlev]
      filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds
        (show intoTime b (intoTime b 0) < 2 * η by rw [intoTime_intoTime]; linarith))] with t ht
      have := h.bentEdge_intoTime (P := P) (μ := μ) hx ht
      rwa [intoTime_intoTime] at this
    obtain ⟨x, y, hy, hd0⟩ := hP.hasDerivAt_leg_zero (k := k) (z := legLift D C c (j, b))
      (μ := μ) hsc
    have h0 : HasDerivAt (bentPiece D C η c P μ (j, b))
        (chartPoint 0 (C.up c) (vertexFrame D c) (x, y, 0)) 0 :=
      (hasDerivAt_chartPoint hd0 (vertexPos D c) (C.up c)
        (vertexFrame D c)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        rw [bentPiece_of_attach hx, hk])
    have hd : HasDerivAt (fun t => bentPiece D C η c P μ (j, b) (intoTime b t))
        ((-outward b) • chartPoint 0 (C.up c) (vertexFrame D c) (x, y, 0))
        (edgeTime D j (level b)) := by
      have h0' : HasDerivAt (bentPiece D C η c P μ (j, b))
          (chartPoint 0 (C.up c) (vertexFrame D c) (x, y, 0))
          (intoTime b (edgeTime D j (level b))) := by
        rwa [hlev, intoTime_intoTime]
      exact h0'.scomp (edgeTime D j (level b)) (hasDerivAt_intoTime b _)
    have ht : HasDerivAt (edgeTime D j) L (level b) := by
      show HasDerivAt (fun σ => startTime D (j, false) +
        σ * (1 - startTime D (j, true) - startTime D (j, false))) L (level b)
      simpa [L] using
        (((hasDerivAt_id (level b)).mul_const L).const_add (startTime D (j, false)))
    have hall : HasDerivAt (fun σ => bentEdge D C η c P μ j (edgeTime D j σ))
        (L • (-outward b) • chartPoint 0 (C.up c) (vertexFrame D c) (x, y, 0)) (level b) :=
      (hd.congr_of_eventuallyEq hev).scomp (level b) ht
    have hη2 : (0 : ℝ) < η ^ 2 := pow_pos hη 2
    have hL : 0 < L := Fits.edgeSpeed_pos h.fits.good.toIsShaped j
    refine ⟨L * x / (η ^ 2 * P.width), -(L * y) / (η ^ 2 * P.height), ?_, ?_⟩
    · exact div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hL hy)) (mul_pos hη2 hP.height_pos)
    · rw [hall.deriv]
      simp only [fderiv_bentPlaque, chartPoint, zero_add, zero_smul, add_zero, mul_one, mul_zero,
        smul_add, smul_smul]
      have hob : outward b * outward b = 1 := by cases b <;> simp [outward]
      have hof : outward false = -1 := rfl
      have := hP.width_pos.ne'
      have := hP.height_pos.ne'
      congr 2
      · simp only [L]
        field_simp
        linear_combination L * x * hob
      · rw [hof]
        simp only [L]
        field_simp
        linear_combination L * y * hob
  · simp only [hlev, (h.fits.resolvedEdge_intoTime (j, b) h2η).2, endPieceFraming_of_inr D hx,
      fderiv_bentPlaque, (pos_eq_vertexPos h.fits.good.placed hx).2]
    have hdet := mul_pos (mul_pos (pow_pos hη 4) (mul_pos hP.width_pos hP.height_pos))
      (det3_cross_pos hν)
    simp only [det3, cross, mul_one, mul_zero, zero_smul, add_zero, zero_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hdet ⊢
    linarith

omit hμ in
/-- The edges are regular. -/
theorem bent_independent (j : Fin N.edges) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (fun σ => bentEdge D C η c P μ j (edgeTime D j σ)) σ,
      resolvedFraming D η j (edgeTime D j σ)] := by
  have hs := Fits.edgeTime_mem h.fits.good.toIsShaped j hσ
  have hcont : Continuous (edgeTime D j) := by unfold edgeTime; fun_prop
  rcases h.bentEdge_eventually hP (μ := μ) j (edgeTime D j σ) with ⟨b, hb, hlt, hev⟩ | ⟨-, hev⟩
  · have hst : startTime D (j, b) = 0 := by unfold startTime; rw [hb]
    have hu : 0 ≤ intoTime b (edgeTime D j σ) := by
      cases b
      · rw [intoTime_false]; linarith [hs.1]
      · rw [intoTime_true]; linarith [hs.2]
    set u := intoTime b (edgeTime D j σ)
    set k := (C.legOrder c).symm ⟨(j, b), hb⟩
    set d := deriv (P.leg η (legSpeed D C c (j, b)) (legLift D C c (j, b)) μ k) u
    have hd : HasDerivAt (bentPiece D C η c P μ (j, b))
        (chartPoint 0 (C.up c) (vertexFrame D c) d) u :=
      (hasDerivAt_chartPoint ((hP.contDiff_leg.differentiable (by simp) u).hasDerivAt)
        (vertexPos D c) (C.up c) (vertexFrame D c)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => bentPiece_of_attach hb t)
    have ht : HasDerivAt (edgeTime D j) (1 - startTime D (j, true) - startTime D (j, false)) σ := by
      show HasDerivAt (fun σ => startTime D (j, false) +
        σ * (1 - startTime D (j, true) - startTime D (j, false))) _ σ
      simpa using (((hasDerivAt_id σ).mul_const
        (1 - startTime D (j, true) - startTime D (j, false))).const_add (startTime D (j, false)))
    have hall := ((hd.scomp (h := intoTime b) (edgeTime D j σ) (hasDerivAt_intoTime b (edgeTime D j σ))).congr_of_eventuallyEq
      hev).scomp σ ht
    have hfr : resolvedFraming D η j (edgeTime D j σ) =
        chartPoint 0 (C.up c) (vertexFrame D c) (0, 0, 1) := by
      have e := (h.fits.resolvedEdge_intoTime (j, b) hlt).2
      rw [intoTime_intoTime] at e
      rw [e, endPieceFraming_of_inr D hb, (pos_eq_vertexPos h.fits.good.placed hb).2]
      simp [chartPoint]
    refine LinearIndependent.pair_iff.2 fun a a' hab => ?_
    rw [show deriv (fun σ => bentEdge D C η c P μ j (edgeTime D j σ)) σ = _ from hall.deriv,
      hfr, smul_smul, smul_smul, ← chartPoint_linear] at hab
    have e0 : chartPoint 0 (C.up c) (vertexFrame D c) 0 = 0 := by simp [chartPoint]
    have h0 := chartPoint_injective (h.fits.cross_vertex_ne_zero c) 0 (hab.trans e0.symm)
    set l := a * (1 - startTime D (j, true) - startTime D (j, false)) * -outward b
    have h1 : l * d.1 = 0 := by simpa [l] using congrArg Prod.fst h0
    have h2 : l * d.2.1 = 0 := by simpa [l] using congrArg (fun z => z.2.1) h0
    have h3 : l * d.2.2 + a' = 0 := by simpa [l] using congrArg (fun z => z.2.2) h0
    have hl : l = 0 := (hP.deriv_leg_ne_zero (z := legLift D C c (j, b)) (μ := μ) (k := k)
      (h.scale (j, b) hb) hu).elim (fun hn => (mul_eq_zero.1 h1).resolve_right hn)
        fun hn => (mul_eq_zero.1 h2).resolve_right hn
    refine ⟨?_, by simpa [hl] using h3⟩
    have hne := (Fits.edgeSpeed_pos h.fits.good.toIsShaped j).ne'
    rcases mul_eq_zero.1 hl with hl | hl
    · exact (mul_eq_zero.1 hl).resolve_right hne
    · cases b <;> simp [outward] at hl
  · have hev' : (fun σ => bentEdge D C η c P μ j (edgeTime D j σ)) =ᶠ[𝓝 σ]
        fun σ => resolvedEdge D C η j (edgeTime D j σ) := hcont.continuousAt.eventually hev
    rw [hev'.deriv_eq]
    exact h.fits.ribbon_independent j hσ

omit hμ in
/-- Near an end point the edge is the resolved one. -/
theorem eventually_eq_resolved {j : Fin N.edges} {b : Bool} {i : Fin N.ends}
    (hx : N.attach (j, b) = .inl i) :
    ∀ᶠ σ in 𝓝 (level b), bentEdge D C η c P μ j (edgeTime D j σ) =
      resolvedEdge D C η j (edgeTime D j σ) := by
  have hc : ∀ b', Continuous fun σ => intoTime b' (edgeTime D j σ) := fun b' => by
    unfold intoTime edgeTime
    fun_prop
  have hev : ∀ᶠ σ in 𝓝 (level b), ∀ b', N.attach (j, b') = .inr c →
      η < intoTime b' (edgeTime D j σ) := by
    simp only [Filter.eventually_all]
    intro b' hb'
    refine (hc b').continuousAt.eventually (eventually_gt_nhds ?_)
    simp only [Fits.edgeTime_level]
    have hne : b' ≠ b := by
      rintro rfl
      rw [hx] at hb'
      cases hb'
    have h0 := Fits.startTime_nonpos h.fits.good.toIsShaped (j, b)
    have h2 := h.fits.margin
    have h3 := h.fits.margin_le
    cases b <;> cases b' <;> first | exact absurd rfl hne |
      (simp only [intoTime_false, intoTime_true]; linarith [h.fits.pos])
  filter_upwards [hev] with σ hσ using h.bentEdge_of_le hP fun b' hb' => (hσ b' hb').le

/-- **A resolved drawing with a picture at one vertex is a ribbon diagram.** -/
theorem exists_diagram : ∃ T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
    T.shape = bentShape v D C η c P μ := by
  have hD := h.fits.good.toIsShaped
  obtain ⟨T₀, hT₀⟩ := h.fits.exists_diagram v
  refine ⟨{
    graph := resolvedGraph C
    colouring := resolvedColouring v C
    strand := Fin.addCases (fun i => D.loop i)
      (fun j σ => bentEdge D C η c P μ j (edgeTime D j σ))
    framing := Fin.addCases (fun i => D.loopFraming i)
      (fun j σ => resolvedFraming D η j (edgeTime D j σ))
    plaque := bentPlaque D C η c P
    boundary_covered := ?_
    plaque_upward := ?_
    strand_contDiff := ?_
    framing_contDiff := ?_
    plaque_contDiff := ?_
    framing_independent := ?_
    plaque_immersion := ?_
    annular_periodic := ?_
    strand_injective := ?_
    plaque_injective := ?_
    strand_plaque := ?_
    legs_attached := ?_
    strand_mem_openCube := ?_
    plaque_mem_openCube := ?_
    free_end := ?_ }, rfl⟩
  · intro top a ha
    cases top
    · exact ha.elim
    · obtain ⟨i, rfl⟩ := ha
      have hx : N.attach ((N.freeEnd i).1, (N.freeEnd i).2) = .inl i :=
        (N.attach_eq_inl _ i).2 rfl
      refine ⟨(Fin.natAdd N.loops (N.freeEnd i).1, (N.freeEnd i).2),
        (isFree_resolvedGraph C _ _).2 ⟨i, hx⟩, ?_⟩
      simp only [Fin.addCases_right]
      rw [(h.eventually_eq_resolved hP (μ := μ) hx).self_of_nhds]
      exact (h.fits.ribbon_vertical hx).1
  · intro (c' : Fin N.vertices) q _
    by_cases hc : c' = c
    · subst hc
      rw [fderiv_bentPlaque]
      simpa using mul_pos (mul_pos (pow_pos h.fits.pos 2) hP.height_pos) (h.fits.adapted.up_pos c')
    · rw [show bentPlaque D C η c P c' = resolvedPlaque D C η c' from
        funext fun q => if_neg hc, Fits.fderiv_plaque]
      simpa using mul_pos (pow_pos h.fits.pos 2) (h.fits.adapted.up_pos c')
  · intro (r' : Fin (N.loops + N.edges))
    induction r' using Fin.addCases with
    | left i => simpa using h.fits.good.loop_contDiff i
    | right j =>
      simp only [Fin.addCases_right]
      exact (h.contDiff_bentEdge hP j).comp (by unfold edgeTime; fun_prop)
  · intro (r' : Fin (N.loops + N.edges))
    induction r' using Fin.addCases with
    | left i => simpa using h.fits.good.loopFraming_contDiff i
    | right j =>
      simp only [Fin.addCases_right]
      exact (h.fits.contDiff_resolvedEdge j).2.comp (by unfold edgeTime; fun_prop)
  · intro (c' : Fin N.vertices)
    unfold bentPlaque resolvedPlaque chartPoint LegPicture.box
    split_ifs <;> fun_prop
  · intro (r' : Fin (N.loops + N.edges)) s hs
    induction r' using Fin.addCases with
    | left i => simpa [Drawing.reading] using h.fits.good.embedded.loop_independent i s hs
    | right j => simpa using h.bent_independent hP (μ := μ) j hs
  · intro (c' : Fin N.vertices) q _ d d' hdd
    by_cases hc : c' = c
    · subst hc
      rw [show d = (d.1, d.2) from rfl, show d' = (d'.1, d'.2) from rfl, fderiv_bentPlaque,
        fderiv_bentPlaque] at hdd
      have := chartPoint_injective (h.fits.cross_vertex_ne_zero c') 0
        (a₁ := (η ^ 2 * P.width * d.1, η ^ 2 * P.height * d.2, 0))
        (a₂ := (η ^ 2 * P.width * d'.1, η ^ 2 * P.height * d'.2, 0))
        (by simpa [chartPoint] using hdd)
      simpa [h.fits.pos.ne', hP.width_pos.ne', hP.height_pos.ne', Prod.ext_iff] using this
    · rw [show bentPlaque D C η c P c' = resolvedPlaque D C η c' from funext fun q => if_neg hc]
        at hdd
      have hinj := T₀.ofShape _ hT₀ |>.plaque_immersion c' q ‹_›
      exact hinj hdd
  · intro (r' : Fin (N.loops + N.edges)) hr
    induction r' using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact ⟨h.fits.good.placed.loop_periodic i, h.fits.good.placed.loopFraming_periodic i⟩
    | right j => simp [resolvedGraph] at hr
  · intro (r' : Fin (N.loops + N.edges)) (r'' : Fin (N.loops + N.edges)) s s' hs hs' he
    have hloop : ∀ i j {s σ : ℝ}, s ∈ Icc (0 : ℝ) 1 → σ ∈ Icc (0 : ℝ) 1 →
        D.loop i s ≠ bentEdge D C η c P μ j (edgeTime D j σ) := by
      intro i j s σ hs hσ he
      rcases h.bentEdge_cases hP (μ := μ) j (Fits.edgeTime_mem hD j hσ) with ⟨b, hb, hu, e⟩ | ⟨e, -⟩
      · exact h.fits.ball_loop c i s hs (he ▸ e ▸ h.bentPiece_mem hP hμ hb hu)
      · exact h.fits.loop_ne_resolvedEdge i j hs hσ (he.trans e)
    induction r' using Fin.addCases with
    | left i =>
      induction r'' using Fin.addCases with
      | left i' =>
        simp only [Fin.addCases_left] at he
        obtain ⟨rfl, hss⟩ := h.fits.good.embedded.loop_injective i i' s hs s' hs' he
        exact ⟨rfl, hss.imp_right fun hss => ⟨by simp [resolvedGraph], hss⟩⟩
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        exact absurd he (hloop i j hs hs')
    | right j =>
      induction r'' using Fin.addCases with
      | left i =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        exact absurd he.symm (hloop i j hs' hs)
      | right j' =>
        simp only [Fin.addCases_right] at he
        obtain ⟨rfl, hss⟩ := h.bentEdge_injective hP hμ (Fits.edgeTime_mem hD j hs)
          (Fits.edgeTime_mem hD j' hs') he
        exact ⟨rfl, .inl (Fits.edgeTime_injective hD j hss)⟩
  · intro (c₁ : Fin N.vertices) (c₂ : Fin N.vertices) q q' hq hq' he
    have hc : c₁ = c₂ := by
      by_contra hne
      exact disjoint_left.1 (h.fits.ball_disjoint c₁ c₂ hne) (h.bentPlaque_mem hP c₁ hq)
        (he ▸ h.bentPlaque_mem hP c₂ hq')
    subst hc
    refine ⟨rfl, ?_⟩
    have hcross := h.fits.cross_vertex_ne_zero c₁
    unfold bentPlaque at he
    split_ifs at he with hc
    · subst hc
      simpa [LegPicture.box, h.fits.pos.ne', hP.width_pos.ne', hP.height_pos.ne', Prod.ext_iff]
        using chartPoint_injective hcross _ he
    · simpa [h.fits.pos.ne', Prod.ext_iff] using chartPoint_injective hcross _ he
  · intro (r' : Fin (N.loops + N.edges)) (c' : Fin N.vertices) s q hs hq he
    induction r' using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left] at he
      exact absurd (he ▸ h.bentPlaque_mem hP c' hq) (h.fits.ball_loop c' i s hs)
    | right j =>
      simp only [Fin.addCases_right] at he
      obtain ⟨b, hx, hsb, hq2⟩ := h.bentEdge_ne_plaque hP hμ (Fits.edgeTime_mem hD j hs) hq he
      refine ⟨b, false, ?_, Fits.edgeTime_injective hD j ?_, hq2⟩
      · exact (List.mem_ofFn' _ _).2 ⟨(C.legOrder c').symm ⟨(j, b), hx⟩, by simp; rfl⟩
      · rw [Fits.edgeTime_level, hsb]
        simp [intoTime, startTime, hx]
  · intro (c' : Fin N.vertices) top
    cases top
    · by_cases hc : c' = c
      · subst hc
        refine ⟨List.ofFn P.place, List.sortedLT_ofFn_iff.2 hP.place_strictMono,
          fun x hx => ?_, ?_⟩
        · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
          exact hP.place_mem k
        · refine List.forall₂_iff_get.2 ⟨by simp [resolvedGraph], fun k hk hk' => ?_⟩
          have hk₀ : k < n := by simpa using hk'
          have e := h.isLegAt_bent hP (μ := μ) ⟨k, hk₀⟩
          rw [List.get_eq_getElem, List.get_eq_getElem]
          simp [resolvedGraph] at *
          exact e
      · refine ⟨List.ofFn fun k => spiderSlope n k + 1 / 2,
          List.sortedLT_ofFn_iff.2 ((strictMono_spiderSlope n).add_const _), fun x hx => ?_, ?_⟩
        · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
          have := spiderSlope_mem n k
          constructor <;> linarith [this.1, this.2]
        · refine List.forall₂_iff_get.2 ⟨by simp [resolvedGraph], fun k hk hk' => ?_⟩
          have hk₀ : k < n := by simpa using hk'
          have e := h.fits.isLegAt_ribbon c' ⟨k, hk₀⟩
          set x := (C.legOrder c' ⟨k, hk₀⟩).1
          have hxat : N.attach x = .inr c' := (C.legOrder c' ⟨k, hk₀⟩).2
          have hev : ∀ᶠ σ in 𝓝 (level x.2), bentEdge D C η c P μ x.1 (edgeTime D x.1 σ) =
              resolvedEdge D C η x.1 (edgeTime D x.1 σ) := by
            have hcont : ∀ b', Continuous fun σ => intoTime b' (edgeTime D x.1 σ) := fun b' => by
              unfold intoTime edgeTime
              fun_prop
            have : ∀ᶠ σ in 𝓝 (level x.2), ∀ b', N.attach (x.1, b') = .inr c →
                η < intoTime b' (edgeTime D x.1 σ) := by
              simp only [Filter.eventually_all]
              intro b' hb'
              refine (hcont b').continuousAt.eventually (eventually_gt_nhds ?_)
              have hne : b' ≠ x.2 := by
                rintro rfl
                exact hc (Sum.inr.inj ((hxat.symm.trans hb')))
              have hst : startTime D (x.1, x.2) = 0 := by unfold startTime; rw [hxat]
              simp only [Fits.edgeTime_level, hst]
              have h2 := h.fits.margin
              have h3 := h.fits.margin_le
              revert hne
              cases x.2 <;> cases b' <;> simp [intoTime, endTime, outward] <;>
                linarith [h.fits.pos]
            filter_upwards [this] with σ hσ using h.bentEdge_of_le hP fun b' hb' => (hσ b' hb').le
          have hpl : bentPlaque D C η c P c' = resolvedPlaque D C η c' :=
            funext fun q => if_neg hc
          rw [List.get_eq_getElem, List.get_eq_getElem]
          simp [resolvedGraph, hpl] at *
          obtain ⟨e1, e2, e3⟩ := e
          refine ⟨?_, ?_, e3⟩
          · dsimp only
            rw [hev.self_of_nhds]
            exact e1
          · have hev' : (fun σ => bentEdge D C η c P μ x.1 (edgeTime D x.1 σ)) =ᶠ[𝓝 (level x.2)]
                fun σ => resolvedEdge D C η x.1 (edgeTime D x.1 σ) := hev
            rw [hev'.deriv_eq]
            exact e2
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, by simp [resolvedGraph]⟩
  · intro (r' : Fin (N.loops + N.edges)) s hs hfree
    induction r' using Fin.addCases with
    | left i => simpa [Drawing.reading] using h.fits.good.embedded.loop_mem i s hs
    | right j =>
      simp only [Fin.addCases_right]
      rcases h.bentEdge_cases hP (μ := μ) j (Fits.edgeTime_mem hD j hs) with ⟨b, hb, hu, e⟩ | ⟨e, -⟩
      · rw [e]
        exact (h.fits.ball_subset c _ (h.bentPiece_mem hP hμ hb hu)).1
      · rw [e]
        exact h.fits.ribbon_mem_openCube j hs fun b i hb =>
          hfree b ((isFree_resolvedGraph C j b).2 ⟨i, hb⟩)
  · exact fun c' q hq => (h.fits.ball_subset c' _ (h.bentPlaque_mem hP c' hq)).1
  · rintro ⟨(r' : Fin (N.loops + N.edges)), b⟩ hb
    induction r' using Fin.addCases with
    | left i => exact absurd hb (not_isFree_loop C i b)
    | right j =>
      obtain ⟨i, hi⟩ := (isFree_resolvedGraph C j b).1 hb
      have hfe := (N.attach_eq_inl _ i).1 hi
      refine ⟨true, _, mem_range_self i, rfl, ?_, ?_⟩
      · simp [upward, resolvedGraph, hfe]
      · simp only [Fin.addCases_right]
        obtain ⟨e1, e2, e3⟩ := h.fits.ribbon_vertical hi
        have hev := h.eventually_eq_resolved hP (μ := μ) hi
        refine ⟨?_, e2, ?_⟩
        · dsimp only
          rw [hev.self_of_nhds]
          exact e1
        · filter_upwards [e3, hev.filter_mono nhdsWithin_le_nhds] with σ hσ he
          rw [he]
          exact hσ

end BentFits

end Skein.SLnCounit

end
