import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Middle
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.ModelArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The transport across the band of the letters

For a small factor the configuration of the model on the levels between `-3/4` and `3/4` is
joined by segments to the track of the word, run through with the angle as time, without two
points meeting. So between joint solutions at the ordered real configurations at the two ends the
transport across the band is the product of the values of the letters.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.cupChamber`: the real configurations ordered as nested cups.
* `Canon.Kontsevich.ClosedBraid.modelConfig`: the points of the strands of the model on a level.
* `Canon.Kontsevich.ClosedBraid.levelConfig`: those of the circles.
* `Canon.Kontsevich.ClosedBraid.IsBandSmall`: the conditions on the factor.

## Main results

* `Canon.Kontsevich.ClosedBraid.IsSmall.modelConfig_of_le`, `IsSmall.modelConfig_of_ge`: the
  configurations outside the band.
* `Canon.Kontsevich.ClosedBraid.eventually_isBandSmall`: all small factors are admitted.
* `Canon.Kontsevich.ClosedBraid.IsBandSmall.band_apply`: the transport across the band.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.Kontsevich

variable {n : ℕ} {M : Mesh n} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The parameter on an arc depends twice differentiably on the level. -/
theorem IsCriticalMesh.contDiffAt_arcParam (h : IsCriticalMesh M γ) {b : M.Arc} {t : ℝ}
    (ht : t ∈ Ioo (M.bottom γ b) (M.top γ b)) : ContDiffAt ℝ 2 (M.arcParam γ b) t := by
  set U := Ioo (M.bottom γ b) (M.top γ b)
  have hd : ∀ u ∈ U, HasDerivAt (M.arcParam γ b)
      (deriv (height ∘ γ b.1) (M.arcParam γ b u))⁻¹ u := fun u hu => h.hasDerivAt_arcParam hu
  have hstep : ∀ k : ℕ, k ≤ 2 → ContDiffOn ℝ k (M.arcParam γ b) U := by
    intro k
    induction k with
    | zero => exact fun _ => contDiffOn_zero.2 fun u hu => (hd u hu).continuousAt.continuousWithinAt
    | succ k ih =>
      intro hk
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun u hu => (hd u hu).differentiableAt.differentiableWithinAt, fun hω => by simp at hω,
        ContDiffOn.congr ?_ fun u hu => (hd u hu).deriv⟩
      have hh : ContDiff ℝ k (deriv (height ∘ γ b.1)) :=
        ((contDiff_infty_iff_deriv.1 (h.contDiff_height b.1)).2).of_le
          (WithTop.coe_le_coe.2 le_top)
      exact (hh.comp_contDiffOn (ih (by omega))).inv fun u hu =>
        h.deriv_ne (h.arcParam_mem_Ioo hu)
  exact ((hstep 2 le_rfl).contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_rfl

namespace ClosedBraid

open NilpotentODE FiniteType.CupTree

variable {n : ℕ}

/-- The real configurations in which the left points increase to the right points, which decrease
with the position. -/
def cupChamber (n : ℕ) : Set (Fin (n + n) → ℝ) :=
  (fun y : Fin (n + n) → ℝ => y ∘ rightPerm (Fin.revPerm : Equiv.Perm (Fin n))) ⁻¹'
    orderedConfigs (n + n)

/-- The nested configurations form a convex set. -/
theorem convex_cupChamber (n : ℕ) : Convex ℝ (cupChamber n) :=
  (convex_orderedConfigs (n := n + n)).linear_preimage
    (LinearMap.funLeft ℝ ℝ (rightPerm (Fin.revPerm : Equiv.Perm (Fin n))))

/-- Increasing left points left of decreasing right points are nested. -/
theorem mem_cupChamber {y : Fin (n + n) → ℝ} (hl : StrictMono fun q => y (leftStrand q))
    (hr : StrictAnti fun q => y (rightStrand q))
    (hlr : ∀ p q, y (leftStrand p) < y (rightStrand q)) : y ∈ cupChamber n := by
  intro a b hab
  simp only [comp_apply]
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      rw [show Fin.castAdd n i = leftStrand i from rfl,
          show Fin.castAdd n j = leftStrand j from rfl,
        rightPerm_leftStrand, rightPerm_leftStrand]
      exact hl (show i < j by
        rw [Fin.lt_def] at hab ⊢
        simpa only [Fin.val_castAdd] using hab)
    | right j =>
      rw [show Fin.castAdd n i = leftStrand i from rfl,
          show Fin.natAdd n j = rightStrand j from rfl,
        rightPerm_leftStrand, rightPerm_rightStrand]
      exact hlr _ _
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hab
      omega
    | right j =>
      rw [show Fin.natAdd n i = rightStrand i from rfl,
          show Fin.natAdd n j = rightStrand j from rfl,
        rightPerm_rightStrand, rightPerm_rightStrand]
      refine hr ?_
      simp only [Fin.lt_def, Fin.val_natAdd] at hab
      rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev, Fin.lt_def]
      omega

/-- The points of the strands of the model on a level, the right strands labelled by their
positions at the bottom. -/
def modelConfig (w : BraidWord n) (ε : ℝ) (a : Fin (n + n)) (t : ℝ) : ℂ :=
  positionAt (modelCurves w ε) ((modelMesh w).arcPoint (modelCurves w ε) (strandArc w a) t)

/-- The points of the circles of the positions on a level. -/
def levelConfig (n : ℕ) (ε t : ℝ) : Fin (n + n) → ℝ :=
  Fin.addCases (fun q : Fin n => -√(radius ε q ^ 2 - t ^ 2))
    fun q => √(radius ε q ^ 2 - t ^ 2)

/-- The radii decrease with the position. -/
theorem radius_strictAnti {ε : ℝ} (hε : 0 < ε) : StrictAnti (radius ε (n := n)) := fun p q h => by
  refine Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left ?_ hε))
  simpa using h

/-- The circles cross the levels of the band in nested configurations. -/
theorem levelConfig_mem_cupChamber {ε t : ℝ} (hε : 0 < ε)
    (ht : ∀ q : Fin n, |t| < radius ε q) : levelConfig n ε t ∈ cupChamber n := by
  have hpos : ∀ q : Fin n, 0 < radius ε q ^ 2 - t ^ 2 := fun q => by
    nlinarith [ht q, abs_nonneg t, sq_abs t]
  have hlt : ∀ {p q : Fin n}, p < q →
      √(radius ε q ^ 2 - t ^ 2) < √(radius ε p ^ 2 - t ^ 2) := fun {p q} h =>
    Real.sqrt_lt_sqrt (hpos q).le (sub_lt_sub_right
      (pow_lt_pow_left₀ (radius_strictAnti hε h) (radius_pos ε q).le two_ne_zero) _)
  refine mem_cupChamber (fun p q h => ?_) (fun p q h => ?_) fun p q => ?_
  · simpa [levelConfig, leftStrand] using hlt h
  · simpa only [levelConfig, rightStrand, Fin.addCases_right] using hlt h
  · simp only [levelConfig, rightStrand, leftStrand, Fin.addCases_right, Fin.addCases_left]
    have h₁ := Real.sqrt_pos.2 (hpos p)
    have h₂ := Real.sqrt_pos.2 (hpos q)
    linarith

variable {w : BraidWord n} {ε : ℝ}

/-- A left strand of the model is the left point of its circle. -/
theorem IsSmall.modelConfig_leftStrand (h : IsSmall w ε) (q : Fin n) {t : ℝ}
    (ht : |t| ≤ radius ε q) : modelConfig w ε (leftStrand q) t =
      ((levelConfig n ε t (leftStrand q) : ℝ) : ℂ) := by
  rw [modelConfig, strandArc_leftStrand, h.position_leftArc q (abs_le.1 ht)]
  simp [levelConfig, leftStrand]

/-- Below the band the model crosses a level in the points of the circles. -/
theorem IsSmall.modelConfig_of_le (h : IsSmall w ε) {t : ℝ} (ht : t ≤ -(3 / 4))
    (ht' : ∀ q : Fin n, -radius ε q ≤ t) (a : Fin (n + n)) :
    modelConfig w ε a t = ((levelConfig n ε t a : ℝ) : ℂ) := by
  induction a using Fin.addCases with
  | left q =>
    exact h.modelConfig_leftStrand q (abs_le.2 ⟨ht' q, by linarith [h.lt_radius q]⟩)
  | right p =>
    rw [show Fin.natAdd n p = rightStrand p from rfl, modelConfig, strandArc_rightStrand,
      h.position_rightArc_of_le p (ht' p) ht]
    simp only [levelConfig, rightStrand, Fin.addCases_right]

/-- Above the band the model crosses a level in the points of the circles, the right strands
carried to their positions at the top. -/
theorem IsSmall.modelConfig_of_ge (h : IsSmall w ε) {t : ℝ} (ht : 3 / 4 ≤ t)
    (ht' : ∀ q : Fin n, t ≤ radius ε q) (a : Fin (n + n)) :
    modelConfig w ε a t =
      ((levelConfig n ε t (rightPerm (BraidWord.track w).perm a) : ℝ) : ℂ) := by
  induction a using Fin.addCases with
  | left q =>
    rw [show Fin.castAdd n q = leftStrand q from rfl, rightPerm_leftStrand]
    exact h.modelConfig_leftStrand q (abs_le.2 ⟨by linarith [radius_pos ε q], ht' q⟩)
  | right p =>
    rw [show Fin.natAdd n p = rightStrand p from rfl, rightPerm_rightStrand, modelConfig,
      strandArc_rightStrand, h.position_rightArc_of_ge p ht (ht' _)]
    simp only [levelConfig, rightStrand, Fin.addCases_right]

/-- All arcs cross the levels of the band. -/
theorem IsSmall.mem_arc_levels (h : IsSmall w ε) {t : ℝ} (ht : t ∈ Icc (-(3 / 4)) (3 / 4))
    (b : (modelMesh w).Arc) :
    t ∈ Ioo ((modelMesh w).bottom (modelCurves w ε) b) ((modelMesh w).top (modelCurves w ε) b) := by
  obtain ⟨a, rfl⟩ := (strandArc w).surjective b
  induction a using Fin.addCases with
  | left q =>
    rw [show Fin.castAdd n q = leftStrand q from rfl, strandArc_leftStrand,
      (levels_leftArc q).1, (levels_leftArc q).2]
    exact ⟨by linarith [ht.1, h.lt_radius q], by linarith [ht.2, h.lt_radius q]⟩
  | right p =>
    rw [show Fin.natAdd n p = rightStrand p from rfl, strandArc_rightStrand,
      (levels_rightArc p).1, (levels_rightArc p).2]
    exact ⟨by linarith [ht.1, h.lt_radius p],
      by linarith [ht.2, h.lt_radius ((BraidWord.track w).perm p)]⟩

/-- The strands of the model are twice differentiable across the band. -/
theorem IsSmall.contDiffAt_modelConfig (h : IsSmall w ε) (a : Fin (n + n)) {t : ℝ}
    (ht : |t| ≤ 3 / 4) : ContDiffAt ℝ 2 (modelConfig w ε a) t := by
  have hlev := h.mem_arc_levels (abs_le.1 ht) (strandArc w a)
  have hp := h.isCriticalMesh.contDiffAt_arcParam hlev
  have hx : ∀ i : Fin 3, ContDiff ℝ 2 fun s => modelCurves w ε (strandArc w a).1 s i := fun i =>
    (contDiff_euclidean.1 (h.isCriticalMesh.smooth _) i).of_le (WithTop.coe_le_coe.2 le_top)
  have hz : ContDiff ℝ 2 fun s => horizontal (modelCurves w ε (strandArc w a).1 s) :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((hx 0).prodMk (hx 1))
  exact hz.contDiffAt.comp t hp

/-- The points of a track keep a least distance. -/
theorem exists_track_sep (w : BraidWord n) : ∃ d > 0, ∀ t : ℝ, ∀ p q : Fin n, p ≠ q →
    d ≤ |((BraidWord.track w).point p t).1 - ((BraidWord.track w).point q t).1| ∨
      d ≤ |((BraidWord.track w).point p t).2 - ((BraidWord.track w).point q t).2| := by
  set T := BraidWord.track w
  have hpair : ∀ r : {r : Fin n × Fin n // r.1 ≠ r.2}, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T.len,
      d ≤ ‖T.point r.1.1 t - T.point r.1.2 t‖ := by
    intro r
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 T.len_nonneg)
      (((T.contDiff r.1.1).continuous.sub (T.contDiff r.1.2).continuous).norm.continuousOn)
    have hpos : 0 < ‖T.point r.1.1 u - T.point r.1.2 u‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun e => r.2 (T.injective u e))
    filter_upwards [Ioo_mem_nhdsGT hpos] with d hd t ht using hd.2.le.trans (hmin ht)
  obtain ⟨d, hd, hd0⟩ := ((eventually_all.2 hpair).and self_mem_nhdsWithin).exists
  refine ⟨d, hd0, fun t p q hpq => ?_⟩
  have hclamp : ∀ p, T.point p (max 0 (min T.len t)) = T.point p t := fun p => by
    rcases le_total t 0 with h | h
    · rw [min_eq_right (h.trans T.len_nonneg), max_eq_left h, T.before p t h, T.before p 0 le_rfl]
    rcases le_total t T.len with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right T.len_nonneg, T.after p t h', T.after p _ le_rfl]
  have := hd ⟨(p, q), hpq⟩ (max 0 (min T.len t))
    ⟨le_max_left _ _, max_le T.len_nonneg (min_le_left _ _)⟩
  rw [hclamp, hclamp, Prod.norm_def] at this
  simpa [le_max_iff] using this

/-- The time of the track at the angle with sine `s`. -/
def trackTime (w : BraidWord n) (s : ℝ) : ℝ :=
  period w * (Real.arcsin s / (2 * Real.pi) + 1 / 8)

/-- The time grows with the sine. -/
theorem monotone_trackTime (w : BraidWord n) : Monotone (trackTime w) := fun a b hab => by
  have := four_le_period w
  have := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
    (Real.monotone_arcsin hab) (by positivity)) le_rfl) (by linarith)

/-- Below the band the track has not started. -/
theorem trackTime_le_zero (w : BraidWord n) : trackTime w (-(3 / 4)) ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (by linarith [four_le_period w]) ?_
  have h : Real.pi / 4 ≤ Real.arcsin (3 / 4) := by
    refine (Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by norm_num, by norm_num⟩).2 ?_
    rw [Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [Real.arcsin_neg]
  have : Real.arcsin (3 / 4) / (2 * Real.pi) ≥ 1 / 8 := by
    rw [ge_iff_le, le_div_iff₀ (by linarith [Real.pi_pos])]
    linarith
  rw [neg_div]
  linarith

/-- Above the band the track has ended. -/
theorem length_le_trackTime (w : BraidWord n) : (w.length : ℝ) ≤ trackTime w (3 / 4) := by
  have h := trackTime_le_zero w
  have hlen := track_len_le w
  change (w.length : ℝ) ≤ period w / 4 at hlen
  unfold trackTime at h ⊢
  rw [Real.arcsin_neg, neg_div] at h
  nlinarith

/-- A right strand of the model in the band, by the point of its track. -/
theorem IsSmall.exists_modelConfig_rightStrand (h : IsSmall w ε) (p : Fin n) {t : ℝ}
    (ht : |t| ≤ 3 / 4) : ∃ a b s : ℝ, (BraidWord.track w).point p (trackTime w s) = (a, b) ∧
      s = t * Real.exp (ε * a) ∧ t ^ 2 < Real.exp (-(ε * a)) ^ 2 ∧
      modelConfig w ε (rightStrand p) t =
        ⟨√(Real.exp (-(ε * a)) ^ 2 - t ^ 2), -(ε * b)⟩ := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
  obtain ⟨θ, hθ, hh, hpos⟩ := h.exists_angle_rightArc p (t := t)
    ⟨by linarith [h.lt_radius p], by linarith [h.lt_radius ((BraidWord.track w).perm p)]⟩
  have hv := modelSystem_point w (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ p
  set v := (modelSystem w).point p θ with hv_def
  rw [modelHeight, height_modelPoint, ← hv_def] at hh
  have he := Real.exp_pos (-(ε * v.1))
  have hs : Real.sin (2 * Real.pi * θ) = t * Real.exp (ε * v.1) := by
    rw [← hh, Real.exp_neg]
    field_simp
  have harc : Real.arcsin (t * Real.exp (ε * v.1)) = 2 * Real.pi * θ := by
    rw [← hs, Real.arcsin_sin] <;> nlinarith [Real.pi_pos, hθ.1, hθ.2]
  have hcos : 0 ≤ Real.cos (2 * Real.pi * θ) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
  have hsq : Real.exp (-(ε * v.1)) ^ 2 - t ^ 2 =
      (Real.exp (-(ε * v.1)) * Real.cos (2 * Real.pi * θ)) ^ 2 := by
    rw [← hh]
    linear_combination (-(Real.exp (-(ε * v.1)) ^ 2)) * Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  have hcne : Real.cos (2 * Real.pi * θ) ≠ 0 := fun h0 => by
    have hst := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    rw [h0] at hst
    have hr : 3 / 4 < Real.exp (-(ε * v.1)) := by
      have hb := (BraidWord.Layer.bounds (BraidWord.Layer.ofWord w) (fun l hl => by
        simp only [BraidWord.Layer.ofWord, List.mem_map] at hl
        obtain ⟨x, -, rfl⟩ := hl
        simp only [BraidWord.Layer.coeff]
        split_ifs <;> simp) p (period w * (θ + 1 / 8))).1.2
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.isLt; omega⟩
      refine (h.lt_radius (Fin.last m)).trans_le (Real.exp_le_exp.2 ?_)
      rw [hv]
      simp only [Fin.val_last, BraidWord.track, ← BraidWord.Layer.x_ofWord]
      push_cast at hb ⊢
      nlinarith [h.pos]
    have : t ^ 2 = Real.exp (-(ε * v.1)) ^ 2 := by
      rw [h0, mul_zero] at hsq
      linarith
    nlinarith [sq_abs t, abs_nonneg t]
  refine ⟨v.1, v.2, _, ?_, rfl, ?_, ?_⟩
  · show (BraidWord.track w).point p (trackTime w _) = v
    rw [trackTime, harc, mul_div_cancel_left₀ θ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    exact hv.symm
  · have : 0 < (Real.exp (-(ε * v.1)) * Real.cos (2 * Real.pi * θ)) ^ 2 := by positivity
    linarith
  · rw [modelConfig, strandArc_rightStrand, hpos, horizontal_modelPoint, ← hv_def, hsq,
      Real.sqrt_sq (mul_nonneg he.le hcos)]

/-- For small factors the two coordinates of two points of the track, taken at the times of their
levels, stay close to those at the time of the level. -/
theorem eventually_close_trackTime (w : BraidWord n) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : Fin n, ∀ t : ℝ, |t| ≤ 3 / 4 → ∀ a ∈ Icc (1 : ℝ) n,
      dist ((BraidWord.track w).point p (trackTime w (t * Real.exp (ε * a))))
        ((BraidWord.track w).point p (trackTime w t)) < d := by
  refine eventually_all.2 fun p => ?_
  have hc : Continuous fun x : ℝ × ℝ × ℝ =>
      dist ((BraidWord.track w).point p (trackTime w (x.2.1 * Real.exp (x.1 * x.2.2))))
        ((BraidWord.track w).point p (trackTime w x.2.1)) := by
    have hp := ((BraidWord.track w).contDiff p).continuous
    have ht : Continuous (trackTime w) :=
      continuous_const.mul ((Real.continuous_arcsin.div_const _).add continuous_const)
    exact (hp.comp (ht.comp (by fun_prop))).dist (hp.comp (ht.comp (by fun_prop)))
  have h := IsCompact.eventually_forall_of_forall_eventually
    ((isCompact_Icc (a := -(3 / 4 : ℝ)) (b := 3 / 4)).prod (isCompact_Icc (a := (1 : ℝ)) (b := n)))
    (x₀ := (0 : ℝ)) (P := fun ε x => dist
      ((BraidWord.track w).point p (trackTime w (x.1 * Real.exp (ε * x.2))))
      ((BraidWord.track w).point p (trackTime w x.1)) < d)
    fun x _ => (hc.continuousAt (x := ((0 : ℝ), x))).eventually_lt continuousAt_const (by simpa)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with ε hε t ht a ha using
    hε (t, a) ⟨abs_le.1 ht, ha⟩

/-- Two segments between numbers of the same strict sign avoid zero. -/
theorem segment_ne_zero {u x y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : 0 < x ∧ 0 < y ∨ x < 0 ∧ y < 0) : (1 - u) * x + u * y ≠ 0 := by
  rcases hu.1.eq_or_lt with rfl | hu'
  · rcases h with h | h <;> simp [h.1.ne, h.1.ne']
  rcases h with h | h
  · nlinarith [mul_pos hu' h.2, mul_nonneg (sub_nonneg.2 hu.2) h.1.le]
  · nlinarith [mul_neg_of_pos_of_neg hu' h.2,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) h.1.le]

/-- A small factor for which the segments from the track, run through with the angle as time, to
the model keep all points apart. -/
structure IsBandSmall (w : BraidWord n) (ε : ℝ) : Prop where
  isSmall : IsSmall w ε
  mul_lt : ε * (2 * n : ℝ) < 1
  segment_ne : ∀ t : ℝ, |t| ≤ 3 / 4 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b, a ≠ b →
    (1 - u : ℂ) * (trackConfig (fun q => -1 + ε * ((q : ℝ) + 1)) 1 ε w a (trackTime w t) -
        trackConfig (fun q => -1 + ε * ((q : ℝ) + 1)) 1 ε w b (trackTime w t)) +
      (u : ℂ) * (modelConfig w ε a t - modelConfig w ε b t) ≠ 0

/-- All small factors are admitted. -/
theorem eventually_isBandSmall (w : BraidWord n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBandSmall w ε := by
  obtain ⟨d, hd, hsep⟩ := exists_track_sep w
  have hn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (2 * n : ℝ) < 1 :=
    ((continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_isSmall w, eventually_close_trackTime w (half_pos hd), hn] with
    ε hs hclose hεn
  refine ⟨hs, hεn, fun t ht u hu a b hab => ?_⟩
  have hε := hs.pos
  set T := BraidWord.track w
  set τ := trackTime w t
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
  have hX : ∀ p, (T.point p τ).1 ∈ Icc (1 : ℝ) n := fun p => track_fst_mem w p τ
  have hR : ∀ p, ∃ x y : ℝ, |x - (T.point p τ).1| < d / 2 ∧ |y - (T.point p τ).2| < d / 2 ∧
      t ^ 2 < Real.exp (-(ε * x)) ^ 2 ∧
      modelConfig w ε (rightStrand p) t = ⟨√(Real.exp (-(ε * x)) ^ 2 - t ^ 2), -(ε * y)⟩ := by
    intro p
    obtain ⟨x, y, s, hxy, rfl, hpos, hz⟩ := hs.exists_modelConfig_rightStrand p ht
    have hx : x ∈ Icc (1 : ℝ) n := by
      simpa [hxy] using track_fst_mem w p (trackTime w (t * Real.exp (ε * x)))
    have := hclose p t ht x hx
    rw [hxy, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
    exact ⟨x, y, this.1, this.2, hpos, hz⟩
  have hlq : ∀ q : Fin n, modelConfig w ε (leftStrand q) t =
      ((-√(radius ε q ^ 2 - t ^ 2) : ℝ) : ℂ) := fun q => by
    rw [hs.modelConfig_leftStrand q (ht.trans (hs.lt_radius q).le)]
    simp [levelConfig, leftStrand]
  have hradius : ∀ q : Fin n, 0 < radius ε q ^ 2 - t ^ 2 := fun q => by
    nlinarith [hs.lt_radius q, sq_abs t, abs_nonneg t]
  set z₀ := fun a => trackConfig (fun q : Fin n => -1 + ε * ((q : ℝ) + 1)) 1 ε w a τ
  have hne_of : ∀ z₁ z₂ : ℂ, ((0 < z₁.re ∧ 0 < z₂.re ∨ z₁.re < 0 ∧ z₂.re < 0) ∨
      (0 < z₁.im ∧ 0 < z₂.im ∨ z₁.im < 0 ∧ z₂.im < 0)) →
      (1 - u : ℂ) * z₁ + (u : ℂ) * z₂ ≠ 0 := fun z₁ z₂ h e => by
    rcases h with h | h
    · exact segment_ne_zero hu h (by simpa using congrArg Complex.re e)
    · exact segment_ne_zero hu h (by simpa using congrArg Complex.im e)
  apply hne_of
  have hlr : ∀ i j : Fin n, (z₀ (leftStrand i)).re < (z₀ (rightStrand j)).re ∧
      (modelConfig w ε (leftStrand i) t).re < (modelConfig w ε (rightStrand j) t).re :=
          fun i j => by
    obtain ⟨x, y, -, -, -, hz⟩ := hR j
    refine ⟨?_, ?_⟩
    · simp only [z₀, trackConfig, leftStrand, rightStrand, Fin.addCases_left, Fin.addCases_right]
      have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      simp
      nlinarith [(hX j).2]
    · rw [hlq, hz, Complex.ofReal_re]
      simp only
      linarith [Real.sqrt_pos.2 (hradius i), Real.sqrt_nonneg (Real.exp (-(ε * x)) ^ 2 - t ^ 2)]
  have hleft : ∀ i j : Fin n, i < j → (z₀ (leftStrand i)).re < (z₀ (leftStrand j)).re ∧
      (modelConfig w ε (leftStrand i) t).re < (modelConfig w ε (leftStrand j) t).re :=
          fun i j hij => by
    refine ⟨?_, ?_⟩
    · simp only [z₀, trackConfig, leftStrand, Fin.addCases_left, Complex.ofReal_re]
      have : (i : ℝ) < j := by exact_mod_cast hij
      nlinarith
    · rw [hlq, hlq, Complex.ofReal_re, Complex.ofReal_re]
      exact neg_lt_neg (Real.sqrt_lt_sqrt (hradius j).le (sub_lt_sub_right
        (pow_lt_pow_left₀ (radius_strictAnti hε hij) (radius_pos ε j).le two_ne_zero) _))
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      rw [show Fin.castAdd n i = leftStrand i from rfl,
          show Fin.castAdd n j = leftStrand j from rfl,
        Complex.sub_re, Complex.sub_re]
      rcases lt_trichotomy i j with h | h | h
      · obtain ⟨h₁, h₂⟩ := hleft i j h
        exact Or.inl (Or.inr ⟨sub_neg.2 h₁, sub_neg.2 h₂⟩)
      · exact absurd (by rw [h]) hab
      · obtain ⟨h₁, h₂⟩ := hleft j i h
        exact Or.inl (Or.inl ⟨sub_pos.2 h₁, sub_pos.2 h₂⟩)
    | right j =>
      obtain ⟨h₁, h₂⟩ := hlr i j
      rw [show Fin.castAdd n i = leftStrand i from rfl,
        show Fin.natAdd n j = rightStrand j from rfl, Complex.sub_re, Complex.sub_re]
      exact Or.inl (Or.inr ⟨sub_neg.2 h₁, sub_neg.2 h₂⟩)
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      obtain ⟨h₁, h₂⟩ := hlr j i
      rw [show Fin.natAdd n i = rightStrand i from rfl,
        show Fin.castAdd n j = leftStrand j from rfl, Complex.sub_re, Complex.sub_re]
      exact Or.inl (Or.inl ⟨sub_pos.2 h₁, sub_pos.2 h₂⟩)
    | right j =>
      have hij : i ≠ j := fun h => hab (by rw [h])
      obtain ⟨x, y, hx, hy, hpx, hzi⟩ := hR i
      obtain ⟨x', y', hx', hy', hpx', hzj⟩ := hR j
      rw [abs_lt] at hx hy hx' hy'
      rw [show Fin.natAdd n i = rightStrand i from rfl,
          show Fin.natAdd n j = rightStrand j from rfl,
        hzi, hzj]
      simp only [trackConfig, rightStrand, Fin.addCases_right, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
        add_zero, zero_add, zero_sub, sub_self, τ]
      rcases hsep τ i j hij with hsep' | hsep' <;> rcases le_abs.1 hsep' with h | h
      · refine Or.inl (Or.inr ⟨by nlinarith, sub_neg.2 (Real.sqrt_lt_sqrt (sub_pos.2 hpx).le
          (sub_lt_sub_right (pow_lt_pow_left₀ (Real.exp_lt_exp.2 ?_) (Real.exp_pos _).le
            two_ne_zero) _))⟩)
        nlinarith
      · refine Or.inl (Or.inl ⟨by nlinarith, sub_pos.2 (Real.sqrt_lt_sqrt (sub_pos.2 hpx').le
          (sub_lt_sub_right (pow_lt_pow_left₀ (Real.exp_lt_exp.2 ?_) (Real.exp_pos _).le
            two_ne_zero) _))⟩)
        nlinarith
      · exact Or.inr (Or.inr ⟨by nlinarith, by nlinarith⟩)
      · exact Or.inr (Or.inl ⟨by nlinarith, by nlinarith⟩)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {k : ℕ}

/-- The transport across the band carries the value of the solution at the
bottom to that of the solution at the top times the values of the letters. -/
theorem IsBandSmall.band_apply (hb : IsBandSmall w ε)
    (hI : I ^ k = ⊥) {T : Fin (n + n) → Fin (n + n) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I)
    {G : Equiv.Perm (Fin n) → (Fin (n + n) → ℝ) → 𝔸}
    (hG : ∀ σ, IsJointSolutionOn (configForm (permFamily σ T)) (G σ) (cupChamber n))
    {V : Equiv.Perm (Fin n) → Fin (n - 1) × Bool → 𝔸}
    (hV : ∀ σ l, ∀ y ∈ cupChamber n, ∀ W, IsPathTransport (permFamily σ T) Finset.univ
      (exchangePath y (rightStrand (BraidGroup.left l.1)) (rightStrand (BraidGroup.right l.1)) l.2)
        0 1 W → W * G σ y = G (σ * letterPerm l) y * V σ l)
    {val : Equiv.Perm (Fin n) → BraidWord n → 𝔸} (hnil : ∀ σ, val σ [] = 1)
    (hcons : ∀ σ l w, val σ (l :: w) = val (σ * letterPerm l) w * V σ l) :
    ∃ W, IsPathTransport T Finset.univ (modelConfig w ε) (-(3 / 4)) (3 / 4) W ∧
      W * G 1 (levelConfig n ε (-(3 / 4))) =
        G (BraidGroup.toPerm (BraidGroup.ofWord w)) (levelConfig n ε (3 / 4)) * val 1 w := by
  obtain ⟨hs, hεn, hseg⟩ := hb
  have hε := hs.pos
  set x : Fin n → ℝ := fun q => -1 + ε * ((q : ℝ) + 1) with hx_def
  have hx : StrictMono x := fun p q h => by
    have : (p : ℝ) < q := by exact_mod_cast h
    simp only [hx_def]
    nlinarith
  have hxc : ∀ q, x q < 1 - ε * n := fun q => by
    have : (q : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
    simp only [hx_def]
    nlinarith
  have hy : restConfig x 1 ε ∈ cupChamber n := by
    refine mem_cupChamber (fun p q h => ?_) (fun p q h => ?_) fun p q => ?_
    · simpa [restConfig, leftStrand] using hx h
    · simp only [restConfig, rightStrand, Fin.addCases_right]
      have : (p : ℝ) < q := by exact_mod_cast h
      nlinarith
    · simp only [restConfig, rightStrand, leftStrand, Fin.addCases_left, Fin.addCases_right]
      have : (q : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
      nlinarith [hxc p]
  set π := BraidGroup.toPerm (BraidGroup.ofWord w)
  have habs : ∀ t ∈ Icc (-(3 / 4) : ℝ) (3 / 4), |t| ≤ 3 / 4 := fun t ht => abs_le.2 ht
  have h34 : (-(3 / 4) : ℝ) ≤ 3 / 4 := by norm_num
  set τ := trackTime w
  set z₀ : Fin (n + n) → ℝ → ℂ := fun a t => trackConfig x 1 ε w a (τ t)
  have hτ : ∀ t ∈ Icc (-(3 / 4) : ℝ) (3 / 4), ContDiffAt ℝ 2 τ t := fun t ht =>
    contDiffAt_const.mul
        (((Real.contDiffAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])).div_const
      _).add contDiffAt_const)
  have hsmooth : ∀ t ∈ Icc (-(3 / 4) : ℝ) (3 / 4), ∀ a,
      ContDiffAt ℝ 2 (z₀ a) t ∧ ContDiffAt ℝ 2 (modelConfig w ε a) t := fun t ht a =>
    ⟨((contDiff_trackConfig w a).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp t (hτ t ht),
      hs.contDiffAt_modelConfig a (habs t ht)⟩
  obtain ⟨W, hW⟩ := exists_isPathTransport hI hT hmem (z := modelConfig w ε) (S := Finset.univ)
    (fun t ht => ⟨fun a _ => (hsmooth t ht a).2, fun a _ b _ e => by_contra fun hab =>
      hseg t (habs t ht) 1 ⟨zero_le_one, le_rfl⟩ a b hab (by simp at e; simp [e])⟩) h34
  refine ⟨W, hW, ?_⟩
  -- the track, with the angle as time
  have hperm : permFamily (1 : Equiv.Perm (Fin n)) T = T := by
    funext a b
    simp [permFamily, rightPerm]
  have hle := monotone_trackTime w h34
  obtain ⟨W', hW'⟩ := exists_isPathTransport hI hT hmem
    (isDistinctPath_trackConfig hε hx.injective hxc w (τ (-(3 / 4))) (τ (3 / 4))) hle
  have hword := trackConfig_apply hI hT hmem hε hx.injective hxc
    (G := fun σ => G σ (restConfig x 1 ε)) (V := V) (fun σ l W h => hV σ l _ hy W h) hnil hcons w 1
    (trackTime_le_zero w) (length_le_trackTime w) (W := W') (by rwa [hperm])
  rw [one_mul] at hword
  have hW₀ := hW'.comp hI hT hmem
    (isDistinctPath_trackConfig hε hx.injective hxc w (τ (-(3 / 4))) (τ (3 / 4))) hle
    (φ := τ) (φ' := deriv τ) (fun t ht => ((hτ t ht).differentiableAt (by simp)).hasDerivAt)
    (fun t ht => ⟨monotone_trackTime w ht.1, monotone_trackTime w ht.2⟩) rfl rfl
  have hperm' : (BraidWord.track w).perm = π⁻¹ := rfl
  have htop : ∀ a, trackConfig x 1 ε w a (τ (3 / 4)) =
      ((restConfig x 1 ε (rightPerm π⁻¹ a) : ℝ) : ℂ) := fun a => by
    induction a using Fin.addCases with
    | left i =>
      rw [show Fin.castAdd n i = leftStrand i from rfl, rightPerm_leftStrand]
      simp [trackConfig, restConfig, leftStrand]
    | right i =>
      rw [show Fin.natAdd n i = rightStrand i from rfl, rightPerm_rightStrand]
      simp only [trackConfig, restConfig, rightStrand, Fin.addCases_right, τ]
      rw [(BraidWord.track w).after i _ (length_le_trackTime w), hperm']
      simp [StrandSystem.base]
  have hGπ := relabel_jointSolution (T := T) (σ := rightPerm π) (hG π)
  have hG₁ : IsJointSolutionOn (configForm T) (G 1) (cupChamber n) := by
    simpa [hperm] using hG 1
  have hcomp : ∀ f : Fin (n + n) → ℝ,
      (fun a => f (rightPerm π⁻¹ a)) ∘ rightPerm π = f := fun f => by
    funext a
    simp only [comp_apply]
    rw [← Equiv.Perm.mul_apply, ← rightPerm_mul, inv_mul_cancel]
    simp [rightPerm]
  have hrad : ∀ q : Fin n, (3 / 4 : ℝ) ≤ radius ε q := fun q => (hs.lt_radius q).le
  have hlev : ∀ t : ℝ, |t| = 3 / 4 → levelConfig n ε t ∈ cupChamber n := fun t ht =>
    levelConfig_mem_cupChamber hε fun q => ht ▸ hs.lt_radius q
  have key := IsPathTransport.straight hI hT hmem h34 hsmooth
    (fun t ht u hu a b hab => hseg t (habs t ht) u hu a b hab)
    (convex_cupChamber n)
    ((convex_cupChamber n).linear_preimage (LinearMap.funLeft ℝ ℝ (rightPerm π)))
    hG₁ hGπ (x₀ := restConfig x 1 ε) (x₁ := levelConfig n ε (-(3 / 4)))
    (y₀ := fun a => restConfig x 1 ε (rightPerm π⁻¹ a))
    (y₁ := fun a => levelConfig n ε (3 / 4) (rightPerm π⁻¹ a)) (V := val 1 w) hy
    (hlev _ (by norm_num))
    (show (fun a => restConfig x 1 ε (rightPerm π⁻¹ a)) ∘ rightPerm π ∈ cupChamber n by rwa [hcomp])
    (show (fun a => levelConfig n ε (3 / 4) (rightPerm π⁻¹ a)) ∘ rightPerm π ∈ cupChamber n by
      rw [hcomp]; exact hlev _ (by norm_num))
    (fun a => trackConfig_of_nonpos w (trackTime_le_zero w) a)
    (fun a => hs.modelConfig_of_le le_rfl (fun q => by linarith [hrad q]) a)
    htop (fun a => by rw [hs.modelConfig_of_ge le_rfl hrad a, hperm'])
    hW₀ hW (by rw [hword, hcomp])
  simpa [hcomp] using key

end ClosedBraid

end Canon.Kontsevich
