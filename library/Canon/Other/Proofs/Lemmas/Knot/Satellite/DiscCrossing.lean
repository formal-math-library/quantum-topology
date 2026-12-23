import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# A disc across a cylinder meets the paths along it

A singular disc in the open solid cylinder whose rim is outside a smaller cylinder and is not
null-homotopic round the axis meets every path in the smaller cylinder from below the disc to
above it. Otherwise the path, closed up outside the cylinder, would have linking number zero with
the rim, which contracts in the disc, and the number of turns of the rim as well.

## Main results

* `Canon.loopLinking_const_right`, `Canon.gaussLinkingIntegral_comp_intMul_right`;
* `Canon.exists_eq_of_rim_essential`.
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped unitInterval

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A loop has linking number zero with a constant loop. -/
theorem loopLinking_const_right (γ : ℝ → Space) (p : Space) :
    loopLinking γ (fun _ => p) = 0 := by
  refine loopLinking_eq_of_eventually (Eventually.of_forall fun N => ?_)
  have h : runningMean N (fun _ => p) = fun _ => p := funext fun s => by simp [runningMean]
  rw [h, gaussLinkingIntegral]
  simp [Matrix.det_fin_three]

/-- Running the second loop `l` times multiplies the Gauss integral by `l`. -/
theorem gaussLinkingIntegral_comp_intMul_right {γ δ : ℝ → Space} (h : AreDisjointLoops γ δ)
    (l : ℤ) :
    gaussLinkingIntegral γ (fun t => δ (l * t)) = l * gaussLinkingIntegral γ δ := by
  set J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, GaussIntegral.density γ δ s t
  have hJ : Continuous J :=
    GaussIntegral.continuous_inner_integral h.contDiff_left h.contDiff_right h.apply_ne
  have hJp : Periodic J 1 := fun t => by
    simp only [J, GaussIntegral.density, h.periodic_right t,
      GaussIntegral.periodic_deriv h.periodic_right t]
  have hd : ∀ s t, GaussIntegral.density γ (fun t => δ (l * t)) s t =
      l * GaussIntegral.density γ δ s (l * t) := fun s t => by
    have hder : deriv (fun t => δ (l * t)) t = (l : ℝ) • deriv δ (l * t) :=
      deriv_comp_mul_left _ _ _
    simp only [GaussIntegral.density, hder, ← mul_div_assoc]
    congr 1
    simp [Matrix.det_fin_three]
    ring
  rw [gaussLinkingIntegral_eq_density, gaussLinkingIntegral_eq_density]
  simp only [hd, intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.mul_integral_comp_mul_left (f := J) (c := (l : ℝ)) (a := 0) (b := 1)
  simp only [J, mul_zero, mul_one] at h2
  rw [h2]
  have hz := hJp.intervalIntegral_add_zsmul_eq l 0
  simp only [zero_add, zsmul_eq_mul, mul_one, J] at hz
  rw [hz fun a b => hJ.intervalIntegrable a b]
  ring

/-- The unit circle through the axis, in coordinates of the plane and the line. -/
private def axisLoop (t : ℝ) : ℂ × ℝ :=
  (((1 - cos (2 * π * t) : ℝ) : ℂ), sin (2 * π * t))

/-- The coordinates of space. -/
private def toSpace (q : ℂ × ℝ) : Space := !₂[q.1.re, q.1.im, q.2]

private theorem continuous_toSpace : Continuous toSpace := by
  unfold toSpace
  fun_prop

private theorem toSpace_injective : Injective toSpace := fun p q h => by
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  have h2 := congrArg (fun v : Space => v 2) h
  simp [toSpace] at h0 h1 h2
  exact Prod.ext (Complex.ext h0 h1) h2

private theorem toSpace_axisLoop (t : ℝ) :
    toSpace (axisLoop t) = HopfPair.verticalCircle t := by
  simp only [toSpace, axisLoop, HopfPair.verticalCircle, Complex.ofReal_re, Complex.ofReal_im]

private theorem toSpace_horizontal (t : ℝ) :
    toSpace (Complex.exp ((2 * π * t : ℝ) * Complex.I), 0) = HopfPair.horizontalCircle t := by
  simp [toSpace, HopfPair.horizontalCircle, Complex.exp_re, Complex.exp_im]

private theorem loopLinking_axis_horizontal (l : ℤ) :
    loopLinking HopfPair.verticalCircle (fun t => HopfPair.horizontalCircle (l * t)) = l := by
  have hd : AreDisjointLoops HopfPair.horizontalCircle HopfPair.verticalCircle :=
    ⟨HopfPair.contDiff_horizontalCircle, HopfPair.contDiff_verticalCircle,
      HopfPair.periodic_horizontalCircle, HopfPair.periodic_verticalCircle,
      HopfPair.horizontalCircle_ne_verticalCircle⟩
  have hl : AreDisjointLoops HopfPair.verticalCircle
      (fun t => HopfPair.horizontalCircle (l * t)) :=
    ⟨hd.contDiff_right, hd.contDiff_left.comp (contDiff_const.mul contDiff_id),
      hd.periodic_right, fun t => by
        show HopfPair.horizontalCircle (l * (t + 1)) = _
        rw [mul_add, mul_one]
        simpa using hd.periodic_left.int_mul l ((l : ℝ) * t),
      fun s t e => hd.apply_ne _ _ e.symm⟩
  rw [loopLinking_eq_linkingNumber hl]
  refine linkingNumber_eq_of_eq_intCast hl ?_
  rw [gaussLinkingIntegral_comp_intMul_right hd.symm, gaussLinkingIntegral_comm hd,
    gaussLinkingIntegral_eq_density, HopfPair.integral_density]
  field_simp

/-- Near the axis the axis loop is in the small cylinder, elsewhere above, below or outside. -/
private theorem axisLoop_bounds {φ : ℝ} :
    (|φ| ≤ π / 6 → ‖(((1 - cos φ : ℝ) : ℂ))‖ ≤ 1 / 2) ∧
    (π / 6 ≤ φ → φ ≤ 2 * π - π / 6 → 1 / 2 ≤ |sin φ| ∨ 3 / 2 ≤ ‖(((1 - cos φ : ℝ) : ℂ))‖) := by
  have hc : cos (π / 6) = √3 / 2 := cos_pi_div_six
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := sqrt_nonneg 3
  have hn : ‖(((1 - cos φ : ℝ) : ℂ))‖ = 1 - cos φ := by
    rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (by linarith [cos_le_one φ])]
  rw [hn]
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [pi_pos]) h
    rw [cos_abs, hc] at this
    nlinarith
  · by_contra! hcon
    have hle : cos φ ≤ √3 / 2 := by
      rcases le_total φ π with h | h
      · exact hc ▸ cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) h h1
      · rw [← cos_two_pi_sub φ, ← hc]
        exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) (by linarith)
    have hs : sin φ ^ 2 < 1 / 4 := by
      nlinarith [sq_abs (sin φ), hcon.1, abs_nonneg (sin φ)]
    have hcs : 3 / 4 < cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
    rcases le_total (cos φ) 0 with h | h <;> nlinarith [hcon.2]

private theorem turnPolar_add_one (t ρ : ℝ) : turnPolar (t + 1, ρ) = turnPolar (t, ρ) := by
  have h : ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by
    push_cast; ring
  simp only [turnPolar, h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A map of the circle to the circle with equal lifts at the two ends of the loop round the
circle is null-homotopic. -/
private theorem nullhomotopic_of_periodic_lift {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Circle)} {θ : ℝ → ℝ} (hθ : Continuous θ) (h01 : θ 1 = θ 0)
    (h : ∀ t : I, Circle.exp (2 * π * θ t) = R (rimLoop t)) : R.Nullhomotopic := by
  refine nullhomotopic_of_rim_homotopic_refl ⟨{
    toFun := fun q => Circle.exp (2 * π * ((1 - (q.1 : ℝ)) * θ q.2 + q.1 * θ 0))
    continuous_toFun := by fun_prop
    map_zero_left := fun t => by simp [h t]
    map_one_left := fun t => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      exact (h 0).trans rfl
    prop' := fun u t ht => ?_ }⟩
  show Circle.exp (2 * π * ((1 - (u : ℝ)) * θ t + u * θ 0)) = R (rimLoop t)
  rcases ht with rfl | rfl
  · rw [← h 0]
    congr 1
    simp only [Set.Icc.coe_zero]
    ring
  · rw [← h 1]
    congr 1
    simp only [Set.Icc.coe_one, h01]
    ring

/-- An essential map of the circle to the circle makes some turns. -/
private theorem exists_turns {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)}
    (hess : ¬ R.Nullhomotopic) :
    ∃ (θ : ℝ → ℝ) (l : ℤ), Continuous θ ∧ (∀ t, θ (t + 1) = θ t + l) ∧ l ≠ 0 ∧
      ∀ t, Circle.exp (2 * π * θ t) = R ⟨turnPolar (t, 1), turnPolar_one_mem_sphere t⟩ := by
  let f : ℝ → Circle := fun t => R ⟨turnPolar (t, 1), turnPolar_one_mem_sphere t⟩
  have hf : Continuous f := R.continuous.comp
    ((contDiff_turnPolar.continuous.comp (by fun_prop)).subtype_mk _)
  obtain ⟨θ, hθ, hθf⟩ := exists_circleExp_lift hf 0
  have hθint : ∀ t, ∃ k : ℤ, θ (t + 1) - θ t = k := fun t => by
    have h : Circle.exp (2 * π * (θ (t + 1) - θ t)) = 1 := by
      rw [mul_sub, Circle.exp_sub, hθf, hθf,
        show f (t + 1) = f t from congrArg R (Subtype.ext (turnPolar_add_one t 1)), div_self']
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)⟩
  choose k hk using hθint
  have hkc : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    (((hθ.comp (continuous_add_const 1)).sub hθ).congr hk)
  have hl : ∀ t, θ (t + 1) = θ t + k 0 := fun t => by
    rw [show k 0 = k t from PreconnectedSpace.constant inferInstance hkc]
    linarith [hk t]
  exact ⟨θ, k 0, hθ, hl, fun h => hess <| nullhomotopic_of_periodic_lift hθ
    (by simpa [h] using hl 0) fun t => hθf t, hθf⟩

private theorem periodic_axisLoop : Periodic axisLoop 1 := fun t => by
  simp only [axisLoop, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

private theorem continuous_axisLoop : Continuous axisLoop := by
  unfold axisLoop
  fun_prop

/-- A path in the small cylinder, closed up along the axis loop and moved onto it. -/
private theorem exists_closedPath {a lam : ℝ} (ha : 1 / 2 < a) (hlam : lam ≤ 3 / 2)
    {γ : ℝ → ℂ × ℝ} (hγ : Continuous γ) (hγa : ∀ s ∈ Icc (0 : ℝ) 1, ‖(γ s).1‖ < a) :
    ∃ Γ : ℝ → ℝ → ℂ × ℝ, Continuous (uncurry Γ) ∧ (∀ u, Periodic (Γ u) 1) ∧
      (∀ t, Γ 1 t = axisLoop (t - 1 / 12)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ‖(Γ u t).1‖ < a ∨ 1 / 2 ≤ |(Γ u t).2| ∨ lam ≤ ‖(Γ u t).1‖) ∧
      ∀ t, (∃ s ∈ Icc (0 : ℝ) 1, Γ 0 t = γ s) ∨ (Γ 0 t).2 ≤ max (γ 0).2 (-(1 / 2)) ∨
        min (γ 1).2 (1 / 2) ≤ (Γ 0 t).2 ∨ lam ≤ ‖(Γ 0 t).1‖ := by
  let A : ℝ → ℂ × ℝ := fun t => axisLoop (t - 1 / 12)
  have hAc : Continuous A := continuous_axisLoop.comp (by fun_prop)
  have hAp : Periodic A 1 := fun t => by
    simp only [A, add_sub_right_comm t 1]
    exact periodic_axisLoop _
  have hAin : ∀ t ∈ Icc (0 : ℝ) (1 / 6), ‖(A t).1‖ ≤ 1 / 2 := fun t ht => axisLoop_bounds.1 <| by
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2, pi_pos]
  have hAout : ∀ t ∈ Icc (1 / 6 : ℝ) 1, 1 / 2 ≤ |(A t).2| ∨ lam ≤ ‖(A t).1‖ := fun t ht =>
    (axisLoop_bounds.2 (by nlinarith [ht.1, pi_pos]) (by nlinarith [ht.2, pi_pos])).imp_right
      hlam.trans
  have hA0 : (A 0).2 = -(1 / 2) ∧ (A (1 / 6)).2 = 1 / 2 := by
    constructor
    · show sin (2 * π * (0 - 1 / 12)) = _
      rw [show 2 * π * (0 - 1 / 12) = -(π / 6) by ring, sin_neg, sin_pi_div_six]
    · show sin (2 * π * (1 / 6 - 1 / 12)) = _
      rw [show 2 * π * (1 / 6 - 1 / 12) = π / 6 by ring, sin_pi_div_six]
  let Q : ℝ → ℂ × ℝ := fun s =>
    if s ≤ 1 / 3 then (1 - 3 * s) • A 0 + (3 * s) • γ 0
    else if s ≤ 2 / 3 then γ (3 * s - 1)
    else (3 - 3 * s) • γ 1 + (3 * s - 2) • A (1 / 6)
  have hQc : Continuous Q := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun s hs => ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun s hs => ?_
      obtain rfl : s = 2 / 3 := hs
      norm_num
    · obtain rfl : s = 1 / 3 := hs
      norm_num
  have hQ01 : Q 0 = A 0 ∧ Q 1 = A (1 / 6) := by norm_num [Q]
  have hA6 : ∀ t ∈ Icc (0 : ℝ) (1 / 6), (A t).1 ∈ ball (0 : ℂ) a := fun t ht =>
    mem_ball_zero_iff.2 ((hAin t ht).trans_lt ha)
  have hQin : ∀ s ∈ Icc (0 : ℝ) 1, (Q s).1 ∈ ball (0 : ℂ) a ∧
      ((∃ v ∈ Icc (0 : ℝ) 1, Q s = γ v) ∨ (Q s).2 ≤ max (γ 0).2 (-(1 / 2)) ∨
        min (γ 1).2 (1 / 2) ≤ (Q s).2) := fun s hs => by
    have hg : ∀ v ∈ Icc (0 : ℝ) 1, (γ v).1 ∈ ball (0 : ℂ) a := fun v hv =>
      mem_ball_zero_iff.2 (hγa v hv)
    simp only [Q]
    split_ifs with h h'
    · have h1 : 0 ≤ 1 - 3 * s := by linarith
      have h2 : 0 ≤ 3 * s := by linarith [hs.1]
      refine ⟨convex_ball _ _ (hA6 0 ⟨le_rfl, by norm_num⟩) (hg 0 ⟨le_rfl, zero_le_one⟩) h1 h2
        (by ring), Or.inr (Or.inl ?_)⟩
      show (1 - 3 * s) * (A 0).2 + 3 * s * (γ 0).2 ≤ _
      rw [hA0.1]
      nlinarith [le_max_left (γ 0).2 (-(1 / 2)), le_max_right (γ 0).2 (-(1 / 2))]
    · exact ⟨hg _ ⟨by linarith, by linarith⟩, Or.inl ⟨_, ⟨by linarith, by linarith⟩, rfl⟩⟩
    · have h1 : 0 ≤ 3 - 3 * s := by linarith [hs.2]
      have h2 : 0 ≤ 3 * s - 2 := by linarith
      refine ⟨convex_ball _ _ (hg 1 ⟨zero_le_one, le_rfl⟩) (hA6 (1 / 6) ⟨by norm_num, le_rfl⟩)
        h1 h2 (by ring), Or.inr (Or.inr ?_)⟩
      show _ ≤ (3 - 3 * s) * (γ 1).2 + (3 * s - 2) * (A (1 / 6)).2
      rw [hA0.2]
      nlinarith [min_le_left (γ 1).2 (1 / 2), min_le_right (γ 1).2 (1 / 2)]
  let g : ℝ → ℝ → ℂ × ℝ := fun u t =>
    if t ≤ 1 / 6 then (1 - u) • Q (6 * t) + u • A t else A t
  have hg01 : ∀ u, g u 0 = g u 1 := fun u => by
    simp only [g]
    rw [if_pos (by norm_num), if_neg (by norm_num), mul_zero, hQ01.1, ← add_smul, sub_add_cancel,
      one_smul]
    simpa using (hAp 0).symm
  have hgc : Continuous (uncurry g) := by
    refine Continuous.if_le (((continuous_const.sub continuous_fst).smul
      (hQc.comp (continuous_const.mul continuous_snd))).add
        (continuous_fst.smul (hAc.comp continuous_snd))) (hAc.comp continuous_snd)
      continuous_snd continuous_const fun p hp => ?_
    rw [hp, show (6 : ℝ) * (1 / 6) = 1 by norm_num, hQ01.2, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨fun u t => g u (Int.fract t), ContinuousOn.comp_fract (s := fun p : ℝ × ℝ => p.2)
    (f := fun p t => g p.1 t)
    (hgc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn
    continuous_snd fun p => hg01 p.1, fun u t => by simp only [Int.fract_add_one], fun t => ?_,
    fun u hu t => ?_, fun t => ?_⟩
  · have : A (Int.fract t) = A t := by simpa using hAp.sub_int_mul_eq ⌊t⌋ (x := t)
    simp only [g]
    split_ifs <;> simpa [A] using this
  · have h01 := Int.fract_nonneg t
    have h11 := Int.fract_lt_one t
    simp only [g]
    split_ifs with h
    · refine Or.inl (mem_ball_zero_iff.1 ?_)
      exact convex_ball _ _ (hQin _ ⟨by linarith, by linarith⟩).1 (hA6 _ ⟨h01, h⟩)
        (by linarith [hu.2]) hu.1 (by ring)
    · rcases hAout _ ⟨by linarith, h11.le⟩ with h' | h'
      exacts [Or.inr (Or.inl h'), Or.inr (Or.inr h')]
  · simp only [g]
    split_ifs with h
    · rw [sub_zero, one_smul, zero_smul, add_zero]
      rcases (hQin (6 * Int.fract t) ⟨by linarith [Int.fract_nonneg t], by linarith⟩).2 with
        h' | h' | h'
      exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr (Or.inl h'))]
    · rcases hAout _ ⟨by linarith, (Int.fract_lt_one t).le⟩ with h' | h'
      · rcases le_abs.1 h' with h'' | h''
        · exact Or.inr (Or.inr (Or.inl ((min_le_right _ _).trans h'')))
        · exact Or.inr (Or.inl ((by linarith : (A (Int.fract t)).2 ≤ -(1 / 2)).trans
            (le_max_right _ _)))
      · exact Or.inr (Or.inr (Or.inr h'))

/-- A loop in the shell, moved onto the multiple of the round circle with as many turns. -/
private theorem exists_rimHomotopy {a lam : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hlam : 1 < lam)
    {w : ℝ → ℂ × ℝ} (hw : Continuous w) (hwp : Periodic w 1)
    (hwR : ∀ t, a < ‖(w t).1‖ ∧ ‖(w t).1‖ < lam ∧ |(w t).2| < 1 / 2) {θ : ℝ → ℝ}
    (hθ : Continuous θ) {l : ℤ} (hl : ∀ t, θ (t + 1) = θ t + l)
    (hwθ : ∀ t, (w t).1 = ‖(w t).1‖ * Complex.exp ((2 * π * θ t : ℝ) * Complex.I)) :
    ∃ Δ : ℝ → ℝ → ℂ × ℝ, Continuous (uncurry Δ) ∧ (∀ u, Periodic (Δ u) 1) ∧ Δ 0 = w ∧
      (∀ t, Δ 1 t = (Complex.exp ((2 * π * (l * t) : ℝ) * Complex.I), 0)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, a < ‖(Δ u t).1‖ ∧ ‖(Δ u t).1‖ < lam ∧ |(Δ u t).2| < 1 / 2 := by
  refine ⟨fun u t => ((((1 - u) * ‖(w t).1‖ + u : ℝ) : ℂ) *
      Complex.exp ((2 * π * ((1 - u) * θ t + u * (l * t)) : ℝ) * Complex.I), (1 - u) * (w t).2),
    by fun_prop, fun u t => ?_, funext fun t => Prod.ext ?_ (by simp), fun t => by simp,
    fun u hu t => ?_⟩
  · simp only [hwp t, hl t]
    rw [show ((2 * π * ((1 - u) * (θ t + l) + u * (l * (t + 1))) : ℝ) : ℂ) * Complex.I =
      ((2 * π * ((1 - u) * θ t + u * (l * t)) : ℝ) : ℂ) * Complex.I +
        (l : ℂ) * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simpa using (hwθ t).symm
  · obtain ⟨h1, h2, h3⟩ := hwR t
    have h := (convex_Ioo a lam) (show ‖(w t).1‖ ∈ Ioo a lam from ⟨h1, h2⟩)
      (show (1 : ℝ) ∈ Ioo a lam from ⟨ha, hlam⟩) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
    simp only [smul_eq_mul, mul_one, mem_Ioo] at h
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs,
      abs_of_pos (ha0.trans_lt h.1), abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact ⟨h.1, h.2, (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])).trans_lt h3⟩

/-- A disc and a loop that misses it have linking number zero. -/
private theorem loopLinking_disc_rim_eq_zero {F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Space)} {g : ℝ → Space} (hg : Continuous g) (hgp : Periodic g 1) (h : ∀ s z, g s ≠ F z) :
    loopLinking g
      (fun t => F ⟨turnPolar (t, 1), sphere_subset_closedBall (turnPolar_one_mem_sphere t)⟩) =
        0 := by
  let P : ℝ → ℝ → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun u t =>
    ⟨turnPolar (t, 1 - max 0 (min 1 u)), by
      rw [mem_closedBall_zero_iff, norm_turnPolar, abs_of_nonneg (by simp)]
      simp⟩
  have hPc : Continuous (uncurry P) :=
    (contDiff_turnPolar.continuous.comp (by fun_prop)).subtype_mk _
  have h0 : ∀ t, P 0 t = ⟨turnPolar (t, 1), sphere_subset_closedBall
      (turnPolar_one_mem_sphere t)⟩ := fun t => Subtype.ext (by simp [P])
  have h1 : ∀ t, P 1 t = ⟨0, mem_closedBall_self zero_le_one⟩ := fun t =>
    Subtype.ext (by simp [P, turnPolar])
  have hc := loopLinking_eq_of_homotopy (Γ := fun _ => g) (Δ := fun u t => F (P u t))
    (hg.comp continuous_snd) (F.continuous.comp hPc) (fun _ => hgp)
    (fun u t => congrArg F (Subtype.ext (turnPolar_add_one t _))) fun u _ s t => h s _
  simpa only [h0, h1, loopLinking_const_right] using hc

/-- The shifted axis loop and a multiple of the round circle link that many times. -/
private theorem loopLinking_shifted (l : ℤ) :
    loopLinking (fun t => toSpace (axisLoop (t - 1 / 12)))
      (fun t => HopfPair.horizontalCircle (l * t)) = l := by
  have hc := loopLinking_eq_of_homotopy
    (Γ := fun u t => HopfPair.verticalCircle (t - (1 - u) / 12))
    (Δ := fun _ t => HopfPair.horizontalCircle (l * t))
    (HopfPair.contDiff_verticalCircle.continuous.comp (by fun_prop))
    (HopfPair.contDiff_horizontalCircle.continuous.comp (by fun_prop))
    (fun u t => by
      show HopfPair.verticalCircle (t + 1 - (1 - u) / 12) = _
      rw [add_sub_right_comm]
      exact HopfPair.periodic_verticalCircle _)
    (fun _ t => by
      show HopfPair.horizontalCircle (l * (t + 1)) = _
      rw [mul_add, mul_one]
      simpa using HopfPair.periodic_horizontalCircle.int_mul l ((l : ℝ) * t))
    fun u _ s t e => HopfPair.horizontalCircle_ne_verticalCircle _ _ e.symm
  simp only [toSpace_axisLoop, sub_zero, sub_self, zero_div] at hc ⊢
  exact hc.trans (loopLinking_axis_horizontal l)

/-- A path in a cylinder from below a disc to above it meets the disc, if the rim of the disc is
outside the cylinder and goes round it essentially. -/
theorem exists_eq_of_rim_essential {c δ : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c < 1)
    (D : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ℂ × ℝ))
    (hD : ∀ z, ‖(D z).1‖ < 1 ∧ (D z).2 ∈ Ioo δ (1 - δ)) (hδ : 0 ≤ δ)
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle))
    (hR : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      c < ‖(D ⟨z, sphere_subset_closedBall z.2⟩).1‖ ∧ (D ⟨z, sphere_subset_closedBall z.2⟩).1 =
        ‖(D ⟨z, sphere_subset_closedBall z.2⟩).1‖ * (R z : ℂ))
    (hess : ¬ R.Nullhomotopic) {γ : ℝ → ℂ × ℝ} (hγ : Continuous γ)
    (hγc : ∀ s ∈ Icc (0 : ℝ) 1, ‖(γ s).1‖ < c) (h0 : (γ 0).2 ≤ δ) (h1 : 1 - δ ≤ (γ 1).2) :
    ∃ z, ∃ s ∈ Icc (0 : ℝ) 1, D z = γ s := by
  by_contra! hne
  obtain ⟨θ, l, hθ, hl, hl0, hθR⟩ := exists_turns hess
  set lam : ℝ := 2 / (1 + c) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : 1 < lam := by rw [hlam, lt_div_iff₀ (by linarith)]; linarith
  have hlam2 : lam ≤ 3 / 2 := by rw [hlam, div_le_iff₀ (by linarith)]; linarith
  have hlc : 1 / 2 < lam * c ∧ lam * c < 1 := by
    rw [hlam, div_mul_eq_mul_div, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith
  let sc : ℂ × ℝ → ℂ × ℝ := fun q => ((lam : ℂ) * q.1, q.2 - 1 / 2)
  have hsc : Continuous sc := by fun_prop
  have hscn : ∀ q, ‖(sc q).1‖ = lam * ‖q.1‖ := fun q => by
    simp [sc, Complex.norm_real, abs_of_pos hlam0]
  have hinj : Injective sc := fun a b hab => by
    simp only [sc, Prod.mk.injEq, mul_eq_mul_left_iff, sub_left_inj, Complex.ofReal_eq_zero,
      hlam0.ne', or_false] at hab
    exact Prod.ext hab.1 hab.2
  obtain ⟨Γ, hΓc, hΓp, hΓ1, hΓu, hΓ0⟩ := exists_closedPath (a := lam * c) (lam := lam) hlc.1
    hlam2 (hsc.comp hγ) fun s hs => by
      rw [comp_apply, hscn]
      exact mul_lt_mul_of_pos_left (hγc s hs) hlam0
  have hDsc : ∀ z, ‖(sc (D z)).1‖ < lam ∧ |(sc (D z)).2| < 1 / 2 := fun z => by
    obtain ⟨h, h', h''⟩ := hD z
    exact ⟨by rw [hscn]; nlinarith, abs_lt.2 ⟨by simp only [sc]; linarith,
      by simp only [sc]; linarith⟩⟩
  have hzero := loopLinking_disc_rim_eq_zero
    (F := ⟨fun z => toSpace (sc (D z)), continuous_toSpace.comp (hsc.comp D.continuous)⟩)
    (g := fun t => toSpace (Γ 0 t))
    (continuous_toSpace.comp (hΓc.comp (continuous_const.prodMk continuous_id)))
    (fun t => congrArg toSpace (hΓp 0 t)) fun s z e => by
      have e' : Γ 0 s = sc (D z) := toSpace_injective e
      obtain ⟨-, hz1, hz2⟩ := hD z
      rcases hΓ0 s with ⟨v, hv, hv'⟩ | h | h | h
      · exact hne z v hv (hinj (hv'.symm.trans e')).symm
      · have : max (sc (γ 0)).2 (-(1 / 2)) < (sc (D z)).2 :=
          max_lt (by simp only [sc]; linarith) (by linarith [(abs_lt.1 (hDsc z).2).1])
        rw [e'] at h
        exact (h.trans_lt this).false
      · have : (sc (D z)).2 < min (sc (γ 1)).2 (1 / 2) :=
          lt_min (by simp only [sc]; linarith) (abs_lt.1 (hDsc z).2).2
        rw [e'] at h
        exact (h.trans_lt this).false
      · rw [e'] at h
        exact (h.trans_lt (hDsc z).1).false
  let w : ℝ → ℂ × ℝ := fun t =>
    sc (D ⟨turnPolar (t, 1), sphere_subset_closedBall (turnPolar_one_mem_sphere t)⟩)
  obtain ⟨Δ, hΔc, hΔp, hΔ0, hΔ1, hΔu⟩ := exists_rimHomotopy (w := w) (a := lam * c) (by linarith)
    hlc.2 hlam1
    (hsc.comp (D.continuous.comp
      ((contDiff_turnPolar.continuous.comp (by fun_prop)).subtype_mk _)))
    (fun t => congrArg (fun z => sc (D z)) (Subtype.ext (turnPolar_add_one t 1)))
    (fun t => by
      obtain ⟨h, h'⟩ := hDsc ⟨turnPolar (t, 1), sphere_subset_closedBall
        (turnPolar_one_mem_sphere t)⟩
      refine ⟨?_, h, h'⟩
      rw [hscn]
      exact mul_lt_mul_of_pos_left (hR ⟨_, turnPolar_one_mem_sphere t⟩).1 hlam0)
    hθ hl fun t => by
      have h := (hR ⟨turnPolar (t, 1), turnPolar_one_mem_sphere t⟩).2
      rw [← hθR t, Circle.coe_exp] at h
      rw [hscn]
      show (lam : ℂ) * _ = _
      conv_lhs => rw [h]
      push_cast
      ring
  have hmove := loopLinking_eq_of_homotopy (Γ := fun u t => toSpace (Γ u t))
    (Δ := fun u t => toSpace (Δ u t)) (continuous_toSpace.comp hΓc) (continuous_toSpace.comp hΔc)
    (fun u t => congrArg toSpace (hΓp u t)) (fun u t => congrArg toSpace (hΔp u t))
    fun u hu s t e => by
      obtain ⟨h1, h2, h3⟩ := hΔu u hu t
      rw [← toSpace_injective e] at h1 h2 h3
      rcases hΓu u hu s with h | h | h <;> linarith
  simp only [hΔ0, hΓ1, hΔ1, toSpace_horizontal] at hmove
  refine hl0 ((loopLinking_shifted l).symm.trans (hmove.symm.trans ?_))
  exact hzero

end Canon

end
