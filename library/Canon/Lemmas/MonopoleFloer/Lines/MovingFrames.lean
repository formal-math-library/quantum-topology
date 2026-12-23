/-
Monopoles on moving cylinders in temporal gauge.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineDimension
import Canon.Lemmas.MonopoleFloer.Levels.LineSlope
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines

/-!
# Temporal gauge on moving cylinders

A pair with limits on a moving cylinder is equivalent to a path of pairs on the slices.  If it
solves the monopole equations, then the path converges to monopoles of the classes of the ends, and
the dimension is the difference of their degrees.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isAsymptotic_of_tendsToField`: exponential convergence.
* `FurtherProofs.MonopoleKnot.DataPath.gauge_pathEquiv`: gauge transformations.
* `FurtherProofs.MonopoleKnot.DataPath.exists_path_of_isAsymptotic`: pairs with limits.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isLineSolution_of_isShift`: monopoles.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SpincBundle.Continuation

/-- Gauge transforms at a point see the fields of a metric there only. -/
private theorem gauge_apply_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T T' : MetricFrame I M 4} {x : M} (h : ∀ i, T.frame i x = T'.frame i x)
    (g : M → ℂ) (v : M → PairSpace) : gauge T g v x = gauge T' g v x := by
  simp only [gauge, gaugeForm, frameDeriv, h]

/-- A path of pairs on an end that solves the equations and tends to a non-degenerate monopole does
so exponentially. -/
theorem exists_isAsymptotic_of_tendsToField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {S : SpincBundle T}
    (e : S.End) {v : M → PairSpace} (hv : S.pairs.IsSmooth v) {R : ℝ} (h : ∀ t y, R < e.sign * t →
      S.equation v (e.map (t, y)) + e.term 1 v (e.map (t, y)) = 0)
    {z : ℝ → MonopoleFloer.Field e.datum.Slice} (hz : IsSmoothFamily z) {a : ℝ}
    (hvz : e.datum.pathEquiv.symm (fun p => v (e.map p)) = (0, fun t => z (t + a)))
    {x : MonopoleFloer.Field e.datum.Slice} (hx : e.datum.IsNondegenerate x) {l : Filter ℝ}
    (ha : Tendsto (fun t => e.sign * t + a) atTop l) (hzx : TendsToField e.datum.frame l z x) :
    ∃ r, ∃ δ > 0, e.IsAsymptotic v x r δ := by
  have h0 : e.time v = 0 := congrArg Prod.fst hvz
  have hs : e.slice v = fun t => z (t + a) := congrArg Prod.snd hvz
  have hz' : IsSmoothFamily (e.slice v) :=
    hs ▸ isSmoothFamily_comp hz (contDiff_id.add contDiff_const)
  have h1 (t : ℝ) (ht : max R 0 < e.sign * t) : timeDeriv 1 (e.slice v) t =
      -gradient e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (e.slice v t) := by
    have ht' : t ∈ e.times := (e.mem_times t).2 ((le_max_right _ _).trans_lt ht)
    have h2 := e.timeDeriv_add_gradient_add hv ht' (fun y =>
      e.term_one_map v ht' y ▸ h t y ((le_max_left _ _).trans_lt ht))
      (contMDiff_const.prodMk_space (hz'.1.prodMk_space hz'.2))
      (.of_forall fun s => ⟨(congrFun h0 s).symm, rfl⟩)
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h2)
    exact (add_zero _).symm.trans (congrArg (_ + ·) orbitDirection_zero.symm)
  obtain ⟨δ, hδ, h2⟩ := hx.isMorseAt.exists_pathNormNat_sub_le_of_tendsToField
    e.datum.contMDiff_field e.datum.field_ne_zero e.datum.isTame e.sign_mul_self
    (T := max R 0 + 1) (z := fun t => e.slice v (e.sign * t))
    (isSmoothFamily_comp hz' (contDiff_const.mul contDiff_id)) (by
      simp only [← mul_assoc, e.sign_mul_self, one_mul]
      exact ⟨hz', fun t ht => h1 t ((lt_add_one _).trans_le ht)⟩) (hs ▸ hzx.comp ha)
  exact ⟨0, δ, hδ, fun t _ => congrFun h0 t, fun k => (h2 k 0).imp fun C hC s hs => hC s hs.le⟩

/-- The equations on ends which begin at other times. -/
private theorem SpincBundle.Ends.IsShift.equation_add_term_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
    [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W W' : S.Ends N ε} (h : W.IsShift W')
    {v : M → PairSpace} {R : ℝ} (hv : ∀ k t y, R < ε k * t →
      S.equation v (W.map k (t, y)) + (W.toEnd k).term 1 v (W.map k (t, y)) = 0) :
    ∃ R', ∀ k t y, R' < ε k * t →
      S.equation v (W'.map k (t, y)) + (W'.toEnd k).term 1 v (W'.map k (t, y)) = 0 := by
  obtain ⟨c, R₀, h⟩ := h
  obtain ⟨C, hC⟩ := (finite_range fun k => -c k).bddAbove
  refine ⟨max (max R₀ 0) (max R 0 + C), fun k t y ht => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  have h5 := hC (mem_range_self k)
  have h6 : max R 0 < ε k * (t + ε k * c k) := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    linarith
  obtain ⟨h7, h8⟩ := max_lt_iff.1 h6
  have h9 (y : (N k).Slice) : W'.map k (t, y) = W.map k (t + ε k * c k, y) := h k (t, y) h3
  rw [SpincBundle.Ends.term_one_eq_of_map h9 v h4 h8 y, h9 y]
  exact hv k _ y h7

namespace SliceDatum

variable {D : SliceDatum}

/-- Paths with a limit converge with all derivatives. -/
private theorem HasLimit.tendsToField {σ : ℝ}
    {p : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice)} {x : MonopoleFloer.Field D.Slice}
    (h : D.HasLimit σ p x) (hp : IsSmoothFamily p.2) (hx : IsSmoothField x) :
    TendsToField D.frame (Filter.map (σ * ·) atTop) p.2 x := by
  obtain ⟨r, δ, hδ, -, h⟩ := h
  refine (tendsToField_iff D.isLocalFrameOn (isSmoothField_slice hp) hx).2 fun k =>
    tendsto_map'_iff.2 ?_
  obtain ⟨C, hC⟩ := h (k + 1)
  obtain ⟨A, hA, hA'⟩ := exists_fieldNorm_le_pathNormNat D.isLocalFrameOn k
  have h1 : Tendsto (fun s => A * (C * Real.exp (-δ * s))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C).const_mul A
  refine squeeze_zero' (.of_forall fun t => Real.sqrt_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop r] with s hs
  have h2 := isSmoothFamily_comp hp ((contDiff_const (c := σ)).mul
    ((contDiff_const (c := s)).add contDiff_id))
  have h3 := (hA' _ ⟨h2.1.sub (hx.1.comp contMDiff_snd), h2.2.sub (hx.2.comp contMDiff_snd)⟩ 0
    (by simp)).trans (mul_le_mul_of_nonneg_left (hC s hs) hA)
  simpa using h3

/-- A gauge transformation which takes a path with a limit to temporal gauge does not depend on the
time far out. -/
private theorem HasLimit.exists_eventually_eq {σ : ℝ} (hσ : σ * σ = 1)
    {p : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice)} {x : MonopoleFloer.Field D.Slice}
    (h : D.HasLimit σ p x) {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ p, ‖g p‖ = 1)
    (hgp : ∀ t y, p.1 t y = ((g (t, y))⁻¹ * deriv (fun t => g (t, y)) t).im) :
    ∃ G ∈ gaugeGroup D.Slice, ∀ᶠ t in Filter.map (σ * ·) atTop, (fun y => g (t, y)) = G := by
  obtain ⟨r, -, -, h0, -⟩ := h
  refine ⟨fun y => g (σ * (r + 1), y),
    ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), fun y => hg1 _⟩, Filter.eventually_map.2 ?_⟩
  filter_upwards [eventually_gt_atTop r] with t ht
  refine funext fun y => eq_of_im_inv_mul_deriv_eq_zero (f := fun t => g (t, y))
    (s := {t | r < σ * t}) ((hg.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
      (by simp)).differentiableOn (fun t => hg1 _)
    (isOpen_lt continuous_const (continuous_const.mul continuous_id))
    (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul σ) r).isPreconnected
    (fun t ht => (hgp t y).symm.trans (congrFun (h0 t ht) y)) ?_ ?_
  · show r < σ * (σ * t)
    rwa [← mul_assoc, hσ, one_mul]
  · show r < σ * (σ * (r + 1))
    rw [← mul_assoc, hσ]
    linarith

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **Gauge transformations on a moving cylinder** act on the slices in the frames there. -/
theorem gauge_pathEquiv (P : DataPath Y) {g : ℝ × Y → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (c : ℝ → Y → ℝ)
    (z : ℝ → MonopoleFloer.Field Y) :
    gauge ((P.datum 0).metric.cylinder.stretch P.stretch) g ((P.datum 0).pathEquiv (c, z)) =
      (P.datum 0).pathEquiv (fun t y => c t y - ((g (t, y))⁻¹ * deriv (fun t => g (t, y)) t).im,
        fun t => (gaugeField (P.isLocalFrameOn t) (P.datum t).field (fun y => g (t, y)) (z t) :
          MonopoleFloer.Field Y)) := by
  funext q
  have h1 := P.pathEquiv_datum (Q := P) rfl q.1 0
  refine (gauge_apply_eq (T' := (P.datum q.1).metric.cylinder)
    (fun i => P.frame_stretchAt 0 i q) g _).trans ?_
  rw [← h1]
  exact (congrFun ((P.datum q.1).gauge_pathEquiv hg c z) q).trans
    ((P.datum q.1).pathEquiv_congr rfl rfl)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {s s' : V}
  {L : TimeLine s s'}

section Paths

variable {c : (P.datum s).Change} {c' : (P.datum s').Change}
  {W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum}

/-- **Temporal gauge on a moving cylinder.**  Pairs with limits at both ends are equivalent to paths
with limits.  The first limit may be given. -/
theorem exists_path_of_isAsymptotic
    (hW : ((P.toLine L).change c c').cylinders.IsShift W) {v : ℝ × Y → PairSpace} {x}
    (hv : SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd W) v x)
    (hx : ∀ k, IsSmoothField (x k)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    ∃ z, IsSmoothFamily z ∧
      IsGaugeEquivalent (P.lineFrame L) v (((P.comp L.contDiff).datum 0).pathEquiv (0, z)) ∧
      TendsToField (P.frame s) atBot z
        (gaugeField (P.isLocalFrameOn s) (P.datum s).field g (x (.inl ()))) ∧
      ∃ h ∈ gaugeGroup Y, TendsToField (P.frame s') atTop z
        (gaugeField (P.isLocalFrameOn s') (P.datum s').field h (x (.inr ()))) := by
  replace hv := hW.symm.isAsymptotic hv
  let Q := P.comp L.contDiff
  have he (t : V) : (P.datum t).pathEquiv = (Q.datum 0).pathEquiv :=
    Q.pathEquiv_datum (Q := P) rfl t 0
  have hs := contMDiff_slice (P := Q) hv.1
  have hz₀ : IsSmoothFamily (Q.slice v) := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hs,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hs⟩
  have hcz : (Q.datum 0).pathEquiv (Q.height v, Q.slice v) = v :=
    (Q.datum 0).pathEquiv.apply_symm_apply v
  -- a gauge transformation to temporal gauge
  obtain ⟨z₁, -, f, hf, hf1, h1⟩ := (Q.datum 0).exists_isGaugeEquivalent_pathEquiv (v := v)
    (hcz ▸ (isSmooth_toPath (Q.datum 0).isLocalFrameOn (Q.datum 0).contMDiff_field
      (Q.datum 0).field_ne_zero).2 hs)
  have hfc (t : ℝ) (y : Y) :
      Q.height v t y = ((f (t, y))⁻¹ * deriv (fun t => f (t, y)) t).im := by
    rw [← hcz] at h1
    have h2 := congrArg Prod.fst ((Q.datum 0).pathEquiv.injective
      (((Q.datum 0).gauge_pathEquiv hf _ _).symm.trans h1))
    exact sub_eq_zero.1 (congrFun (congrFun h2 t) y)
  -- far out it does not depend on the time
  obtain ⟨G, hG, hfG, hzx⟩ : ∃ G ∈ gaugeGroup Y, (∀ᶠ t in atBot, (fun y => f (t, y)) = G) ∧
      TendsToField (P.frame s) atBot (Q.slice v) (x (.inl ())) := by
    obtain ⟨r, δ, hδ, h⟩ := hv.2 (.inl ())
    have h1 := SliceDatum.hasLimit_of_translate (D := c.datum) (σ := -1)
      (a := -1 * L.bound) (v := v) (x := x (.inl ())) (by norm_num)
        ⟨r, δ, hδ, h.time_eq_zero, h.pathNorm_le⟩
    rw [show c.datum.pathEquiv.symm v = (Q.height v, Q.slice v) from
      congrFun (congrArg DFunLike.coe (congrArg Equiv.symm (he s))) v] at h1
    have h2 : Filter.map (fun t : ℝ => -1 * t) atTop = atBot := by simp
    obtain ⟨G, hG, h3⟩ := h1.exists_eventually_eq (by norm_num) hf hf1 hfc
    exact ⟨G, hG, h2 ▸ h3, h2 ▸ h1.tendsToField hz₀ (hx _)⟩
  obtain ⟨G', hG', hfG', hzy⟩ : ∃ G ∈ gaugeGroup Y, (∀ᶠ t in atTop, (fun y => f (t, y)) = G) ∧
      TendsToField (P.frame s') atTop (Q.slice v) (x (.inr ())) := by
    obtain ⟨r, δ, hδ, h⟩ := hv.2 (.inr ())
    have h1 := SliceDatum.hasLimit_of_translate (D := c'.datum) (σ := 1)
      (a := 1 * L.bound) (v := v) (x := x (.inr ())) (by norm_num)
        ⟨r, δ, hδ, h.time_eq_zero, h.pathNorm_le⟩
    rw [show c'.datum.pathEquiv.symm v = (Q.height v, Q.slice v) from
      congrFun (congrArg DFunLike.coe (congrArg Equiv.symm (he s'))) v] at h1
    have h2 : Filter.map (fun t : ℝ => 1 * t) atTop = atTop := by simp
    obtain ⟨G, hG, h3⟩ := h1.exists_eventually_eq (by norm_num) hf hf1 hfc
    exact ⟨G, hG, h2 ▸ h3, h2 ▸ h1.tendsToField hz₀ (hx _)⟩
  -- the first limit is changed by a gauge transformation that does not depend on the time
  obtain ⟨K, hK, hGK⟩ : ∃ K ∈ gaugeGroup Y, (fun y => G y * K y) = g :=
    ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hG) hg, funext fun y =>
      mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [hG.2 y])) _⟩
  let k (q : ℝ × Y) : ℂ := f q * K q.2
  have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ k :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hf (hK.1.comp contMDiff_snd)
  let z (t : ℝ) : MonopoleFloer.Field Y := gaugeField (P.isLocalFrameOn (L.toFun t))
    (P.datum (L.toFun t)).field (fun y => k (t, y)) (Q.slice v t)
  have hvz : IsGaugeEquivalent (P.lineFrame L) v ((Q.datum 0).pathEquiv (0, z)) := by
    have h2 (t : ℝ) (y : Y) :
        Q.height v t y - ((k (t, y))⁻¹ * deriv (fun t => k (t, y)) t).im = 0 := by
      have h3 {a b : ℂ} : (a⁻¹ * b).im - ((a * K y)⁻¹ * (b * K y)).im = 0 := by
        rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hK.2 y])),
          mul_one, sub_self]
      exact (congrArg₂ (· - ·) (hfc t y) (congrArg (fun d => ((k (t, y))⁻¹ * d).im)
        (deriv_mul_const_field (K y)))).trans h3
    refine ⟨k, hk, fun q => by rw [norm_mul, hf1, hK.2, mul_one], ?_⟩
    conv_lhs => rw [← hcz]
    exact (Q.gauge_pathEquiv hk _ _).trans (congrArg (Q.datum 0).pathEquiv
      (Prod.ext (funext fun t => funext (h2 t)) rfl))
  have hend {l : Filter ℝ} {r : V} (hl : ∀ᶠ t in l, L.toFun t = r) {H : Y → ℂ}
      (hH : H ∈ gaugeGroup Y) (hfH : ∀ᶠ t in l, (fun y => f (t, y)) = H) {w}
      (hw : IsSmoothField w) (hzw : TendsToField (P.frame r) l (Q.slice v) w) :
      TendsToField (P.frame r) l z
        (gaugeField (P.isLocalFrameOn r) (P.datum r).field (fun y => H y * K y) w) := by
    have h2 := hzw.gaugeField (SeibergWitten.contMDiff_direction (P.isLocalFrameOn r)
      (P.datum r).field (P.datum r).contMDiff_field (P.datum r).field_ne_zero)
        (mul_mem_gaugeGroup hH hK) (isSmoothField_slice hz₀) hw
    have h3 : ∀ᶠ t in l, gaugeField (P.isLocalFrameOn r) (P.datum r).field (fun y => H y * K y)
        (Q.slice v t) = z t := by
      filter_upwards [hl, hfH] with t ht htH
      subst ht
      exact congrArg (fun F : Y → ℂ => gaugeField _ _ (fun y => F y * K y) (Q.slice v t)) htH.symm
    refine ⟨fun w ε hε => ?_, fun w ε hε => ?_⟩
    · filter_upwards [h2.1 w ε hε, h3] with t ht htz
      exact htz ▸ ht
    · filter_upwards [h2.2 w ε hε, h3] with t ht htz
      exact htz ▸ ht
  refine ⟨z, (isSmooth_pairs_line.1 (hvz.isSmooth hv.1)).2, hvz,
    hGK ▸ hend ((eventually_lt_atBot _).mono L.eq_left) hG hfG (hx _) hzx, _,
    mul_mem_gaugeGroup hG' hK, hend ((eventually_gt_atTop _).mono L.eq_right) hG' hfG' (hx _) hzy⟩

end Paths

variable {c : (P.datum s).Change} {c' : (P.datum s').Change}
  {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
  {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')}
  (hW : ((P.toLine L).change c c').cylinders.IsShift W) {F : (P.line L).Family Unit}
  (hF1 : F.metric () = 1) (hF : F.IsCylindrical W)
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : ∀ v, (P.line L).theory.IsField v → F.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
    (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)))
include hW hF1 hF hp

/-- **Solutions on a moving cylinder in temporal gauge.** -/
theorem exists_isLineSolution_of_isShift {a b} {v : ℝ × Y → PairSpace}
    (hv : v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits a b))
    (hz : (F.problem fun _ _ => ()).IsSolution ((), v)) {x : MonopoleFloer.Field Y}
    (hx : a.IsRepresentedBy x) :
    ∃ w y, (P.line L).theory.IsGaugeEquivalent v w ∧ (P.comp L.contDiff).IsLineSolution p w ∧
      (P.comp L.contDiff).height w = 0 ∧
      TendsToField (P.frame s) atBot ((P.comp L.contDiff).slice w) x ∧
      TendsToField (P.frame s') atTop ((P.comp L.contDiff).slice w) y ∧ b.IsRepresentedBy y ∧
      SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd ((P.toLine L).change c c').cylinders) w (fun
        | .inl _ => x
        | .inr _ => y) ∧
      ∀ {j k : ℤ}, (F.problem fun _ _ => ()).HasDimension ((), v) (-j) →
        c.datum.HasDegree x k → c'.datum.HasDegree y (k + j) := by
  obtain ⟨w, -, hvw, l, hl, hwl⟩ := W.exists_isAsymptotic_of_mem_withLimits
    isRegular_slices hF.hasEnds hz hv
  obtain ⟨g, hg, hxg⟩ := (hl (.inl ())).iff.1 hx
  obtain ⟨z, hzs, hwz, hzx, h, hh, hzy⟩ := exists_path_of_isAsymptotic hW hwl
    (fun k => (hl k).isMonopole.smooth) hg
  replace hzx := (congrArg (TendsToField (P.frame s) atBot z) hxg).mpr hzx
  have hvz := (equivalence_isGaugeEquivalent _).trans hvw hwz
  obtain ⟨y, hy, hzy⟩ : ∃ y : MonopoleFloer.Field Y, b.IsRepresentedBy y ∧
      TendsToField (P.frame s') atTop z y := ⟨_, (hl (.inr ())).gaugeField hh, hzy⟩
  have hxs := hx.isMonopole.smooth
  have hys := hy.isMonopole.smooth
  let Q := P.comp L.contDiff
  -- the path is a solution
  obtain ⟨A, hA⟩ := exists_norm_le_of_eventually hzs.1.continuous hxs.1.continuous
    hys.1.continuous (hzx.1 [] 1 one_pos) (hzy.1 [] 1 one_pos)
  obtain ⟨B, hB⟩ := exists_norm_le_of_eventually hzs.2.continuous hxs.2.continuous
    hys.2.continuous (hzx.2 [] 1 one_pos) (hzy.2 [] 1 one_pos)
  have hzf : (P.line L).theory.IsField ((Q.datum 0).pathEquiv (0, z)) :=
    ⟨hvz.isSmooth hz.isField.1, A + B, fun p =>
      ((Q.datum 0).norm_pathEquiv_le z p).trans (add_le_add (hA p.1 p.2) (hB p.1 p.2))⟩
  have hC := (P.line L).theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have hzv := (F.isGaugeInvariant_problem hC).equation_eq_zero hz hvz
  have hzl : Q.IsLineSolution p ((Q.datum 0).pathEquiv (0, z)) := by
    refine ⟨hzf, fun q => ?_⟩
    have h1 : (P.line L).theory.equation (F.metric ()) ((Q.datum 0).pathEquiv (0, z)) q +
        F.term () ((Q.datum 0).pathEquiv (0, z)) q = 0 := congrFun hzv q
    rwa [hF1, hp _ hzf] at h1
  -- it is close to its limits
  have hx' := hr.isNondegenerate hx.isMonopole
  have hy' := hr'.isNondegenerate hy.isMonopole
  have hv' : SpincBundle.IsAsymptotic
      (SpincBundle.Ends.toEnd ((P.toLine L).change c c').cylinders)
      ((Q.datum 0).pathEquiv (0, z)) (fun
        | .inl _ => x
        | .inr _ => y) := by
    obtain ⟨r, -, h⟩ := hF.hasEnds.isAdapted.exists_equation_eq W.isEndSystem
    obtain ⟨R, h2⟩ := hW.symm.equation_add_term_eq_zero (v := (Q.datum 0).pathEquiv (0, z))
      (R := r) fun k t y ht => by
        have h1 := h k () ((Q.datum 0).pathEquiv (0, z)) _ y hzf.1 ht
        rw [← mul_assoc, show (SpincBundle.Ends.toEnd W k).sign * _ = 1 from W.sign_mul_self k,
          one_mul] at h1
        exact h1.symm.trans (congrFun hzv _)
    have h3 (t : V) (a : ℝ) : (P.datum t).pathEquiv.symm (fun p => (Q.datum 0).pathEquiv (0, z)
        (p.1 + a, p.2)) = (0, fun τ => z (τ + a)) :=
      (P.datum t).pathEquiv.symm_apply_eq.2 (congrFun (congrArg DFunLike.coe
        (Q.pathEquiv_datum (Q := P) rfl t 0)) (0, fun τ => z (τ + a))).symm
    let e := SpincBundle.Ends.toEnd ((P.toLine L).change c c').cylinders
    refine ⟨hzf.1, ?_⟩
    rintro (k | k)
    · exact exists_isAsymptotic_of_tendsToField (e (.inl k)) hzf.1 (h2 _) hzs
        (h3 s (-1 * L.bound)) hx'
        (tendsto_atBot_add_const_right _ _
          (tendsto_id.const_mul_atTop_of_neg (neg_one_lt_zero (R := ℝ)))) hzx
    · exact exists_isAsymptotic_of_tendsToField (e (.inr k)) hzf.1 (h2 _) hzs
        (h3 s' (1 * L.bound)) hy'
        (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop one_pos)) hzy
  have h0 : Q.slice ((Q.datum 0).pathEquiv (0, z)) = z :=
    congrArg Prod.snd ((Q.datum 0).pathEquiv.symm_apply_apply (0, z))
  refine ⟨_, y, hvz, hzl, congrArg Prod.fst ((Q.datum 0).pathEquiv.symm_apply_apply (0, z)),
    h0.symm ▸ hzx, h0.symm ▸ hzy, hy, hv', fun {j k} hd hk => ?_⟩
  obtain ⟨k', hk'⟩ := SliceDatum.exists_hasFlow (D := c'.datum)
    (SliceDatum.zeroPart_mem_symmOps hys)
  obtain ⟨L₁, hL₁, -, h4⟩ := Q.hasDimension_of_isShift (Q := P) rfl
    L.one_le_bound (fun τ hτ => congrArg P.frame (L.eq_left τ hτ))
    (fun τ hτ => congrArg P.frame (L.eq_right τ hτ)) hW hF hC hx' hy' hk hk' (l := ())
    (hW.isAsymptotic hv')
  obtain ⟨L₂, hL₂, -, h5⟩ := (F.isGaugeInvariant_problem hC).hasDimension hz.isField hzf hvz hd
  rw [hL₁.eq hL₂, h5] at h4
  obtain rfl : k' = k + j := by linarith
  exact hk'

end DataPath

end FurtherProofs.MonopoleKnot
