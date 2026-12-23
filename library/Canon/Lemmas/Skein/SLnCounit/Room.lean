/-
Small sizes leave room for resolving a drawing.
-/
import Canon.Lemmas.Skein.SLnCounit.Fits
import Canon.Lemmas.Skein.SLnCounit.Openness

/-!
# Small sizes leave room

Along a smooth family of drawings of webs with adapted choices and a common margin of
straightness all sufficiently small sizes fit, uniformly near each parameter.

## Main results

* `Skein.SLnCounit.IsSmoothFamilyAt.eventually_fits`: the statement.
-/

open Set RibbonGraphB Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-- The part of the open cube below the middle level is open. -/
theorem isOpen_lowerCube : IsOpen {p : ℝ × ℝ × ℝ | p ∈ openCube ∧ p.2.2 < 1 / 2} :=
  (((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))).inter
        (isOpen_Iio.preimage (continuous_snd.comp continuous_snd))

/-- A point in a frame is as near the origin of the frame as its coordinates allow. -/
theorem dist_chartPoint_le (p a ν y : ℝ × ℝ × ℝ) :
    dist (chartPoint p a ν y) p ≤ (‖cross a ν‖ + ‖a‖ + ‖ν‖) * ‖y‖ := by
  have h1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have h2 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
  have h3 : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le y.2).trans (norm_snd_le y)
  have e : chartPoint p a ν y - p = y.1 • cross a ν + y.2.1 • a + y.2.2 • ν := by
    simp only [chartPoint]
    abel
  rw [dist_eq_norm, e]
  refine (norm_add₃_le.trans_eq ?_).trans (le_of_eq_of_le rfl (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg (cross a ν)))
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg a)))
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg ν))) |>.trans_eq (by ring))
  simp only [norm_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}

omit [NormedSpace ℝ E] in
/-- A small multiple of a bounded quantity is below a positive one. -/
theorem eventually_mul_lt {F G : E → ℝ} (hF : ContinuousAt F a) (hG : ContinuousAt G a)
    (h : 0 < G a) : ∀ᶠ p : E × ℝ in 𝓝 (a, 0), p.2 * F p.1 < G p.1 :=
  (continuousAt_snd.mul (hF.comp (x := (a, (0 : ℝ))) continuousAt_fst)).eventually_lt
    (hG.comp (x := (a, (0 : ℝ))) continuousAt_fst) (by simpa using h)

variable [NeZero n] {D : E → Drawing N} {C : E → Choice N} {δ : ℝ}

/-- Balls of small radius about the vertices avoid each other and everything else. -/
theorem IsSmoothFamilyAt.exists_radius (h : IsSmoothFamilyAt D C a) (hgood : (D a).IsGood)
    (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ᶠ e in 𝓝 a,
      (∀ v, ∀ p ∈ closedBall (vertexPos (D e) v) ρ, p ∈ openCube ∧ p.2.2 < 1 / 2) ∧
      (∀ v w, v ≠ w →
        Disjoint (closedBall (vertexPos (D e) v) ρ) (closedBall (vertexPos (D e) w) ρ)) ∧
      (∀ v i, ∀ s ∈ Icc (0 : ℝ) 1, (D e).loop i s ∉ closedBall (vertexPos (D e) v) ρ) ∧
      ∀ v j, ∀ s ∈ Icc (0 : ℝ) 1, (D e).edge j s ∈ closedBall (vertexPos (D e) v) ρ →
        ∃ b, N.attach (j, b) = .inr v ∧ |s - endTime b| ≤ δ := by
  have hvp : ∀ v, ContinuousAt (fun p : ℝ × E => vertexPos (D p.2) v) (0, a) := fun v =>
    ContinuousAt.comp' (f := Prod.snd) (g := fun e => vertexPos (D e) v)
      (h.pos (N.legEquiv v 0).1).continuousAt continuousAt_snd
  have hvtx : ∀ v, ∀ b j, N.attach (j, b) = .inr v →
      vertexPos (D a) v = (D a).edge j (endTime b) := fun v b j hx =>
    (hgood.placed.joined _ (j, b) v (N.legEquiv v 0).2 hx).1
  have hin : ∀ v, vertexPos (D a) v ∈ {p : ℝ × ℝ × ℝ | p ∈ openCube ∧ p.2.2 < 1 / 2} := by
    intro v
    set x := (N.legEquiv v 0).1
    have hx : N.attach x = .inr v := (N.legEquiv v 0).2
    refine ⟨hgood.embedded.edge_mem x.1 _ (endTime_mem_unit x.2),
      hgood.placed.edge_below x.1 _ (endTime_mem_unit x.2) fun e i he => ?_⟩
    have hex : e = x.2 := by
      revert he
      cases e <;> cases x.2 <;> simp [endTime]
    subst hex
    rw [hx]
    exact Sum.inr_ne_inl
  have h1 : ∀ᶠ p : ℝ × E in 𝓝 (0, a), ∀ v, ∀ q ∈ closedBall (vertexPos (D p.2) v) p.1,
      q ∈ openCube ∧ q.2.2 < 1 / 2 := by
    refine eventually_all.2 fun v => ?_
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_lowerCube _ (hin v)
    filter_upwards [continuousAt_fst.eventually_lt_const (half_pos hε),
      (hvp v).eventually (ball_mem_nhds _ (half_pos hε))] with p hp hp' q hq
    exact hb (mem_ball.2 ((dist_triangle q (vertexPos (D p.2) v) _).trans_lt
      (by linarith [mem_closedBall.1 hq, mem_ball.1 hp'])))
  have h2 : ∀ᶠ p : ℝ × E in 𝓝 (0, a), ∀ v w, v ≠ w →
      p.1 + p.1 < dist (vertexPos (D p.2) v) (vertexPos (D p.2) w) := by
    refine eventually_all.2 fun v => eventually_all.2 fun w => ?_
    by_cases hvw : v = w
    · exact .of_forall fun _ hne => absurd hvw hne
    refine ((continuousAt_fst.add continuousAt_fst).eventually_lt ((hvp v).dist (hvp w)) ?_).mono
      fun _ hp _ => hp
    simp only [Pi.add_apply, zero_add, dist_pos]
    intro he
    rw [hvtx v (N.legEquiv v 0).1.2 (N.legEquiv v 0).1.1 (N.legEquiv v 0).2,
      hvtx w (N.legEquiv w 0).1.2 (N.legEquiv w 0).1.1 (N.legEquiv w 0).2] at he
    have hv : N.attach (N.legEquiv v 0).1 = .inr v := (N.legEquiv v 0).2
    have hw : N.attach (N.legEquiv w 0).1 = .inr w := (N.legEquiv w 0).2
    rcases hgood.embedded.edge_injective _ _ _ (endTime_mem_unit _) _ (endTime_mem_unit _) he with
      ⟨e1, e2⟩ | ⟨b, b', u, hb, hb', hu, hu'⟩
    · have e3 : (N.legEquiv v 0).1 = (N.legEquiv w 0).1 := by
        refine Prod.ext e1 ?_
        revert e2
        cases (N.legEquiv v 0).1.2 <;> cases (N.legEquiv w 0).1.2 <;> simp [endTime]
      rw [e3, hw] at hv
      exact hvw (Sum.inr.inj hv).symm
    · have f : ∀ {c c' : Bool}, endTime c = endTime c' → c = c' := by
        intro c c'
        cases c <;> cases c' <;> simp [endTime]
      rw [← f hb, Prod.mk.eta, hv] at hu
      rw [← f hb', Prod.mk.eta, hw] at hu'
      exact hvw ((Sum.inr.inj hu).trans (Sum.inr.inj hu').symm)
  have hcpt : ∀ (f : E → ℝ → ℝ × ℝ × ℝ) (K : Set ℝ) (v : Fin N.vertices), IsCompact K →
      (∀ s, ContinuousAt (fun p : E × ℝ => f p.1 p.2) (a, s)) →
      (∀ s ∈ K, f a s ≠ vertexPos (D a) v) →
      ∀ᶠ p : ℝ × E in 𝓝 (0, a), ∀ s ∈ K, p.1 < dist (f p.2 s) (vertexPos (D p.2) v) := by
    intro f K v hK hf hne
    refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
    refine (continuousAt_fst.comp continuousAt_fst).eventually_lt
      (((hf s).comp (f := fun z : (ℝ × E) × ℝ => (z.1.2, z.2)) (x := (((0 : ℝ), a), s))
        ((continuousAt_snd.comp continuousAt_fst).prodMk continuousAt_snd)).dist
          (ContinuousAt.comp' (f := Prod.fst) (g := fun p : ℝ × E => vertexPos (D p.2) v)
            (x := (((0 : ℝ), a), s)) (hvp v) continuousAt_fst)) ?_
    simpa [dist_pos] using hne s hs
  have h3 : ∀ᶠ p : ℝ × E in 𝓝 (0, a), ∀ v i, ∀ s ∈ Icc (0 : ℝ) 1,
      p.1 < dist ((D p.2).loop i s) (vertexPos (D p.2) v) := by
    refine eventually_all.2 fun v => eventually_all.2 fun i => hcpt (fun e => (D e).loop i) _ v
      isCompact_Icc (fun s => (h.loop_contDiffAt i s).continuousAt) fun s hs he => ?_
    rw [hvtx v (N.legEquiv v 0).1.2 (N.legEquiv v 0).1.1 (N.legEquiv v 0).2] at he
    exact hgood.embedded.loop_edge i _ s hs _ (endTime_mem_unit _) he
  have h4 : ∀ᶠ p : ℝ × E in 𝓝 (0, a), ∀ v j,
      ∀ s ∈ Icc (0 : ℝ) 1 ∩ {s | ∀ b, N.attach (j, b) = .inr v → δ ≤ |s - endTime b|},
      p.1 < dist ((D p.2).edge j s) (vertexPos (D p.2) v) := by
    refine eventually_all.2 fun v => eventually_all.2 fun j => hcpt (fun e => (D e).edge j) _ v
      (isCompact_Icc.inter_right ?_) (fun s => (h.edge_contDiffAt j s).continuousAt)
      fun s hs he => ?_
    · rw [ofPred_forall]
      refine isClosed_iInter fun b => ?_
      by_cases hb : N.attach (j, b) = .inr v
      · simpa [hb] using isClosed_le continuous_const
          ((continuous_id.sub (continuous_const (y := endTime b))).abs)
      · simp [hb]
    · have hv : N.attach (N.legEquiv v 0).1 = .inr v := (N.legEquiv v 0).2
      rw [hvtx v (N.legEquiv v 0).1.2 (N.legEquiv v 0).1.1 hv] at he
      rcases hgood.embedded.edge_injective j _ s hs.1 _ (endTime_mem_unit _) he with
        ⟨rfl, rfl⟩ | ⟨b, b', u, rfl, hb', hu, hu'⟩
      · simpa [hδ.not_ge] using hs.2 _ hv
      · have f : (N.legEquiv v 0).1.2 = b' := by
          revert hb'
          cases (N.legEquiv v 0).1.2 <;> cases b' <;> simp [endTime]
        rw [← f, Prod.mk.eta, hv] at hu'
        cases Sum.inr.inj hu'
        simpa [hδ.not_ge] using hs.2 b hu
  have hall := ((h1.and h2).and (h3.and h4))
  rw [nhds_prod_eq] at hall
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hall
  obtain ⟨ρ, hρ, hρ0⟩ := ((hpa.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨ρ, hρ0, hpb.mono fun e he => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hp hρ he
  refine ⟨e1, fun v w hvw => closedBall_disjoint_closedBall (e2 v w hvw),
    fun v i s hs hm => (e3 v i s hs).not_ge (mem_closedBall.1 hm), fun v j s hs hm => ?_⟩
  by_contra hcon
  have hfar : ∀ b, N.attach (j, b) = .inr v → δ ≤ |s - endTime b| := fun b hb =>
    le_of_lt (not_le.1 fun hle => hcon ⟨b, hb, hle⟩)
  exact (e4 v j s ⟨hs, hfar⟩).not_ge (mem_closedBall.1 hm)

/-- **Small sizes fit**, uniformly near a parameter of a smooth family. -/
theorem IsSmoothFamilyAt.eventually_fits (h : IsSmoothFamilyAt D C a) (hδ : 0 < δ)
    (hD : ∀ᶠ e in 𝓝 a, (D e).IsGood ∧ (C e).IsAdapted (D e) ∧
      ∀ x : Fin N.edges × Bool, ∀ s, |s - endTime x.2| ≤ δ →
        (D e).edge x.1 s = (D e).reading.pos x + (s - endTime x.2) • (D e).reading.vel x ∧
          (D e).edgeFraming x.1 s = (D e).reading.frame x) :
    ∃ δ' r, ∀ᶠ p : E × ℝ in 𝓝 (a, 0), 0 < p.2 → Fits (D p.1) (C p.1) p.2 δ' r := by
  obtain ⟨hgood, hC, -⟩ := hD.self_of_nhds
  set δ' := min δ (1 / 3)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨ρ, hρ, hball⟩ := h.exists_radius hgood hδ'
  refine ⟨δ', fun _ => ρ, ?_⟩
  have hfst : Tendsto Prod.fst (𝓝 (a, (0 : ℝ))) (𝓝 a) := continuousAt_fst
  have hscale : ∀ᶠ p : E × ℝ in 𝓝 (a, 0), ∀ x v, N.attach x = .inr v →
      p.2 * (3 * stepBound) < SLnCounit.legSpeed (D p.1) (C p.1) v x ∧
        p.2 * 5 < SLnCounit.legSpeed (D p.1) (C p.1) v x := by
    simp only [eventually_all]
    exact fun x v hx =>
      (eventually_mul_lt continuousAt_const (h.legSpeed hC hx).continuousAt
        (hC.speed_pos x v hx)).and
      (eventually_mul_lt continuousAt_const (h.legSpeed hC hx).continuousAt (hC.speed_pos x v hx))
  have hpiece : ∀ᶠ p : E × ℝ in 𝓝 (a, 0), ∀ x v, N.attach x = .inr v →
      p.2 * ((‖cross ((C p.1).up v) ((D p.1).reading.frame x)‖ + ‖(C p.1).up v‖ +
          ‖(D p.1).reading.frame x‖) *
        (3 + SLnCounit.legSpeed (D p.1) (C p.1) v x + |SLnCounit.legLift (D p.1) (C p.1) v x|)) < ρ := by
    simp only [eventually_all]
    exact fun x v hx => eventually_mul_lt
      (((((contDiffAt_cross (h.up_contDiffAt v) (h.frame x)).continuousAt.norm).add
        (h.up_contDiffAt v).continuousAt.norm).add (h.frame x).continuousAt.norm).mul
        ((continuousAt_const.add (h.legSpeed hC hx).continuousAt).add
          (h.legLift hC hx).continuousAt.abs)) continuousAt_const hρ
  have hplaque : ∀ᶠ p : E × ℝ in 𝓝 (a, 0), ∀ v,
      p.2 * (2 * (‖cross ((C p.1).up v) (vertexFrame (D p.1) v)‖ + ‖(C p.1).up v‖ +
          ‖vertexFrame (D p.1) v‖)) < ρ := by
    simp only [eventually_all]
    exact fun v => eventually_mul_lt (continuousAt_const.mul
      ((((contDiffAt_cross (h.up_contDiffAt v) (h.frame _)).continuousAt.norm).add
        (h.up_contDiffAt v).continuousAt.norm).add (h.frame _).continuousAt.norm))
      continuousAt_const hρ
  have hcollar : ∀ᶠ p : E × ℝ in 𝓝 (a, 0), ∀ i,
      p.2 * |((D p.1).away (N.freeEnd i)).1| < min ((D p.1).reading.pos (N.freeEnd i)).1
          (1 - ((D p.1).reading.pos (N.freeEnd i)).1) ∧
        p.2 * |((D p.1).away (N.freeEnd i)).2.1| < min ((D p.1).reading.pos (N.freeEnd i)).2.1
          (1 - ((D p.1).reading.pos (N.freeEnd i)).2.1) ∧
        ∀ k, i ≠ k → p.2 * (|((D p.1).away (N.freeEnd i)).1| +
            |((D p.1).away (N.freeEnd k)).1|) <
          |((D p.1).reading.pos (N.freeEnd i)).1 - ((D p.1).reading.pos (N.freeEnd k)).1| := by
    refine eventually_all.2 fun i => ?_
    have hp := (h.pos (N.freeEnd i)).continuousAt
    have hw := (h.away (N.freeEnd i)).continuousAt
    obtain ⟨⟨hpx, hpy⟩, -⟩ : ((D a).reading.pos (N.freeEnd i)) ∈ openCube :=
      hgood.embedded.edge_mem _ _ (endTime_mem_unit _)
    refine (eventually_mul_lt hw.fst.abs (hp.fst.min (continuousAt_const.sub hp.fst))
        (lt_min hpx.1 (show (0 : ℝ) < 1 - _ by linarith [hpx.2]))).and
      ((eventually_mul_lt hw.snd.fst.abs (hp.snd.fst.min (continuousAt_const.sub hp.snd.fst))
        (lt_min hpy.1 (show (0 : ℝ) < 1 - _ by linarith [hpy.2]))).and (eventually_all.2 fun k => ?_))
    by_cases hik : i = k
    · exact .of_forall fun _ hne => absurd hik hne
    exact (eventually_mul_lt (hw.fst.abs.add (h.away (N.freeEnd k)).continuousAt.fst.abs)
      (hp.fst.sub (h.pos (N.freeEnd k)).continuousAt.fst).abs (abs_pos.2 (sub_ne_zero.2
        (hgood.embedded.end_order.injective.ne hik)))).mono fun _ hlt _ => hlt
  filter_upwards [hfst.eventually hD, hfst.eventually hball, hscale, hpiece, hplaque, hcollar,
    continuousAt_snd.eventually_lt_const (show (0 : ℝ) < δ' / 2 by positivity),
    continuousAt_snd.eventually_lt_const (zero_lt_one' ℝ)] with p hDp hb hs hpc hpq hcol hm hη1 hη
  obtain ⟨hgp, hCp, hst⟩ := hDp
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hsc : (C p.1).IsScale (D p.1) p.2 := ⟨hη, fun x v hx =>
    ⟨hη, by linarith [(hs x v hx).1], by linarith [(hs x v hx).2]⟩⟩
  refine
    { good := hgp
      adapted := hCp
      scale := hsc
      margin := by linarith
      margin_le := min_le_right _ _
      straight := fun x s hxs => hst x s (hxs.trans (min_le_left _ _))
      ball_subset := b1
      ball_disjoint := b2
      ball_loop := b3
      ball_edge := b4
      piece_mem := fun x v hx u hu => ?_
      plaque_mem := fun v q hq => ?_
      collar_fst := fun i => (hcol i).1
      collar_snd := fun i => (hcol i).2.1
      collar_gap := fun i k hik => (hcol i).2.2 k hik }
  · rw [endPiece_of_inr _ _ _ hx, mem_closedBall, ← (pos_eq_vertexPos hgp.placed hx).1]
    refine ((dist_chartPoint_le _ _ _ _).trans ?_).trans (hpc x v hx).le
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_comm]
    exact norm_spiderPoint_le (hsc.2 x v hx) (spiderSlope_mem _ _) hη1.le hu.1 hu.2
  · rw [SLnCounit.resolvedPlaque, mem_closedBall]
    refine ((dist_chartPoint_le _ _ _ _).trans ?_).trans (hpq v).le
    have hη2 : p.2 ^ 2 ≤ p.2 := by nlinarith
    have hy : ‖((p.2 ^ 2 * (q.1 - 1 / 2), p.2 ^ 2 * (q.2 - 2), 0) : ℝ × ℝ × ℝ)‖ ≤ p.2 * 2 := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero]
      refine max_le ?_ (max_le ?_ (by positivity))
      · rw [abs_mul, abs_of_nonneg (sq_nonneg p.2)]
        exact mul_le_mul hη2 (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩) (abs_nonneg _)
          hη.le
      · rw [abs_mul, abs_of_nonneg (sq_nonneg p.2)]
        exact mul_le_mul hη2 (abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩) (abs_nonneg _)
          hη.le
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
    ring

end Skein.SLnCounit

end
