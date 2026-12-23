/-
The derivative of the growth rate of a hyperbolic 6j-symbol along a ray of angles.
-/
import Canon.Lemmas.VolumeConjecture.SixjPhaseEdge

/-!
# The derivative of the growth rate along a ray of angles

The critical point moves continuously, so the greatest value has the derivative of the exponent at
fixed `y`.  Together with the terms of the triangle coefficients this is minus half the sum of
the lengths of the edges times the absolute values of the directions of their angles.

## Main results

* `VolumeConjecture.hasDerivAt_sixjTotal`.
* `VolumeConjecture.continuousOn_sixjTotal`.
-/

noncomputable section

open Real Set Filter Topology Asymptotics
open UpperHalfSpace.TruncatedTetrahedron

namespace VolumeConjecture

/-- The half sums of triads scale with the angles. -/
theorem triadHalfSum_smul (s : ℝ) (a : Fin 6 → ℝ) (j : Fin 4) :
    triadHalfSum (s • a) j = s * triadHalfSum a j := by
  fin_cases j <;> simp [triadHalfSum] <;> ring

/-- The half sums of quads scale with the angles. -/
theorem quadHalfSum_smul (s : ℝ) (a : Fin 6 → ℝ) (i : Fin 3) :
    quadHalfSum (s • a) i = s * quadHalfSum a i := by
  fin_cases i <;> simp [quadHalfSum] <;> ring

/-- The hyperideal angles form an open part of each line through zero. -/
theorem eventually_isHyperidealAngles_smul {a : Fin 6 → ℝ} {t : ℝ}
    (ht : IsHyperidealAngles (t • a)) : ∀ᶠ s in 𝓝 t, IsHyperidealAngles (s • a) := by
  simp only [isHyperidealAngles_iff, Pi.smul_apply, smul_eq_mul] at ht ⊢
  have key : ∀ i j l, |t * a i| + |t * a j| + |t * a l| < π →
      ∀ᶠ s in 𝓝 t, |s * a i| + |s * a j| + |s * a l| < π := fun i j l h =>
    ((by fun_prop : Continuous fun s : ℝ => |s * a i| + |s * a j| + |s * a l|).tendsto t
      ).eventually_lt_const h
  exact (key _ _ _ ht.1).and ((key _ _ _ ht.2.1).and ((key _ _ _ ht.2.2.1).and
    (key _ _ _ ht.2.2.2)))

/-- A point of the open interval stays in it. -/
theorem eventually_mem_phaseIoo {a : Fin 6 → ℝ} {t y : ℝ}
    (hy : y ∈ Ioo (phaseLower (t • a)) (phaseUpper (t • a))) :
    ∀ᶠ s in 𝓝 t, y ∈ Ioo (phaseLower (s • a)) (phaseUpper (s • a)) := by
  simp only [mem_phaseIoo, triadHalfSum_smul, quadHalfSum_smul] at hy ⊢
  obtain ⟨⟨h0, h1⟩, h2⟩ := hy
  refine ((eventually_const.2 h0).and ?_).and ?_
  · exact eventually_all.2 fun i =>
      ((by fun_prop : Continuous fun s : ℝ => y + s * quadHalfSum a i).tendsto t
        ).eventually_const_lt (h1 i)
  · exact eventually_all.2 fun j =>
      ((by fun_prop : Continuous fun s : ℝ => y + s * triadHalfSum a j).tendsto t
        ).eventually_lt_const (h2 j)

/-- The critical point depends continuously on the angles. -/
theorem tendsto_critical {a : Fin 6 → ℝ} {t c : ℝ} (ht : IsHyperidealAngles (t • a))
    (hc : c ∈ Ioo (phaseLower (t • a)) (phaseUpper (t • a))) (hc0 : phaseCrit (t • a) c = 0)
    {η : ℝ → ℝ} (hη : ∀ᶠ s in 𝓝 t,
      η s ∈ Ioo (phaseLower (s • a)) (phaseUpper (s • a)) ∧ phaseCrit (s • a) (η s) = 0) :
    Tendsto η (𝓝 t) (𝓝 c) := by
  have hcont : ∀ y, Continuous fun s : ℝ => phaseCrit (s • a) y := fun y => by
    unfold phaseCrit critFun
    simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hl hc.1)
    have hy : y ∈ Ioo (phaseLower (t • a)) (phaseUpper (t • a)) :=
      ⟨(le_max_right _ _).trans_lt hy1, hy2.trans hc.2⟩
    filter_upwards [hη, eventually_isHyperidealAngles_smul ht, eventually_mem_phaseIoo hy,
      ((hcont y).tendsto t).eventually_const_lt ((phaseCrit_pos_iff ht hc hc0 hy).2 hy2)]
      with s ⟨h1, h2⟩ hs hys hpos
    exact ((le_max_left _ _).trans hy1.le).trans_lt ((phaseCrit_pos_iff hs h1 h2 hys).1 hpos)
  · obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hu hc.2)
    have hy : y ∈ Ioo (phaseLower (t • a)) (phaseUpper (t • a)) :=
      ⟨hc.1.trans hy1, hy2.trans_le (min_le_right _ _)⟩
    have hneg : phaseCrit (t • a) y < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun hp => ?_) fun he => ?_
      · exact lt_asymm hy1 ((phaseCrit_pos_iff ht hc hc0 hy).1 hp)
      · exact hy1.ne' (phaseCrit_zero_unique ht hy hc he hc0)
    filter_upwards [hη, eventually_isHyperidealAngles_smul ht, eventually_mem_phaseIoo hy,
      ((hcont y).tendsto t).eventually_lt_const hneg] with s ⟨h1, h2⟩ hs hys hlt
    have hle : η s ≤ y := not_lt.1 fun h => lt_asymm hlt ((phaseCrit_pos_iff hs h1 h2 hys).2 h)
    exact (hle.trans_lt hy2).trans_le (min_le_left _ _)

/-- The increment of `Λ` in a direction `k` from a moving base point. -/
theorem isLittleO_lobachevsky_increment {g : ℝ → ℝ} {t u : ℝ} (hg : Tendsto g (𝓝 t) (𝓝 u))
    (hu : sin u ≠ 0) (k : ℝ) :
    (fun s => Hyperbolic.lobachevsky (g s + k * (s - t)) - Hyperbolic.lobachevsky (g s) +
      k * log (2 * sin u) * (s - t)) =o[𝓝 t] fun s => s - t := by
  have hd : HasStrictDerivAt Hyperbolic.lobachevsky (-log (2 * sin u)) u := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun v => -log (2 * sin v)) ?_ ?_
    · exact ((Real.continuous_sin.tendsto u).eventually_ne hu).mono fun v hv =>
        Hyperbolic.hasDerivAt_lobachevsky_log hv
    · exact ((continuous_const.mul Real.continuous_sin).continuousAt.log
        (mul_ne_zero two_ne_zero hu)).neg
  have h1 : Tendsto (fun s => g s + k * (s - t)) (𝓝 t) (𝓝 u) := by
    have := hg.add (((continuous_id.sub continuous_const).const_mul k).tendsto t
      : Tendsto (fun s => k * (s - t)) (𝓝 t) (𝓝 (k * (t - t))))
    simpa using this
  have h := (hasStrictDerivAt_iff_hasStrictFDerivAt.1 hd).isLittleO.comp_tendsto (h1.prodMk_nhds hg)
  refine (h.congr_left fun s => ?_).trans_isBigO ?_
  · simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      add_sub_cancel_left]
    ring
  · exact ((isBigO_refl (fun s => s - t) (𝓝 t)).const_mul_left k).congr_left fun s => by
      simp only [Function.comp_apply, add_sub_cancel_left]

/-- The coefficient of the increment of `sixjPhase` in the direction `a`. -/
def phaseSlope (a : Fin 6 → ℝ) (t c : ℝ) : ℝ :=
  ∑ j, triadHalfSum a j * log (cos (c + t * triadHalfSum a j)) -
    ∑ i, quadHalfSum a i * log (sin (c + t * quadHalfSum a i))

/-- The increment of `sixjPhase` at a moving point. -/
theorem isLittleO_sixjPhase_increment {a : Fin 6 → ℝ} {t c : ℝ} (ht : IsHyperidealAngles (t • a))
    (hc : c ∈ Ioo (phaseLower (t • a)) (phaseUpper (t • a))) {η : ℝ → ℝ}
    (hη : Tendsto η (𝓝 t) (𝓝 c)) :
    (fun s => sixjPhase (s • a) (η s) - sixjPhase (t • a) (η s) - phaseSlope a t c * (s - t))
      =o[𝓝 t] fun s => s - t := by
  obtain ⟨hcos, hsin, -⟩ := phase_pos ht hc
  simp only [triadHalfSum_smul, quadHalfSum_smul] at hcos hsin
  have hc1 : ∀ j, sin (π / 2 - c - t * triadHalfSum a j) = cos (c + t * triadHalfSum a j) :=
    fun j => by rw [sub_sub, Real.sin_pi_div_two_sub]
  have h := (IsLittleO.fun_sum (s := (Finset.univ : Finset (Fin 4))) fun j _ =>
      isLittleO_lobachevsky_increment (g := fun s => π / 2 - η s - t * triadHalfSum a j)
        ((tendsto_const_nhds.sub hη).sub tendsto_const_nhds)
        ((hc1 j).symm ▸ (hcos j).ne') (-triadHalfSum a j)).add
    (IsLittleO.fun_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ =>
      isLittleO_lobachevsky_increment (g := fun s => η s + t * quadHalfSum a i)
        (hη.add tendsto_const_nhds) (hsin i).ne' (quadHalfSum a i))
  refine h.congr_left fun s => ?_
  have hpq : ∑ j, triadHalfSum a j = ∑ i, quadHalfSum a i := by
    simp [triadHalfSum, quadHalfSum, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  rw [Fin.sum_univ_four, Fin.sum_univ_three] at hpq
  simp only [sixjPhase, triadHalfSum_smul, quadHalfSum_smul, hc1, phaseSlope,
    Fin.sum_univ_four, Fin.sum_univ_three]
  rw [Real.log_mul two_ne_zero (hcos 0).ne', Real.log_mul two_ne_zero (hcos 1).ne',
    Real.log_mul two_ne_zero (hcos 2).ne', Real.log_mul two_ne_zero (hcos 3).ne',
    Real.log_mul two_ne_zero (hsin 0).ne', Real.log_mul two_ne_zero (hsin 1).ne',
    Real.log_mul two_ne_zero (hsin 2).ne']
  linear_combination (norm := ring_nf) -(log 2 * (s - t)) * hpq

/-- The derivative of the greatest value along a ray. -/
theorem hasDerivAt_sixjMax {a : Fin 6 → ℝ} {t c : ℝ} (ht : IsHyperidealAngles (t • a))
    (hc : c ∈ Ioo (phaseLower (t • a)) (phaseUpper (t • a))) (hc0 : phaseCrit (t • a) c = 0) :
    HasDerivAt (fun s => sixjMax (s • a)) (phaseSlope a t c) t := by
  classical
  have hex : ∀ s : ℝ, ∃ y, IsHyperidealAngles (s • a) →
      y ∈ Ioo (phaseLower (s • a)) (phaseUpper (s • a)) ∧ phaseCrit (s • a) y = 0 := fun s => by
    by_cases hs : IsHyperidealAngles (s • a)
    · obtain ⟨y, h1, h2⟩ := exists_phaseCrit_eq_zero hs
      exact ⟨y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose η hη using hex
  have hev := eventually_isHyperidealAngles_smul ht
  have htend : Tendsto η (𝓝 t) (𝓝 c) := tendsto_critical ht hc hc0 (hev.mono fun s => hη s)
  have hlo := isLittleO_sixjPhase_increment ht hc (η := fun _ => c) tendsto_const_nhds
  have hup := isLittleO_sixjPhase_increment ht hc htend
  rw [hasDerivAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) (hlo.norm_left.add hup.norm_left)
  filter_upwards [hev, eventually_mem_phaseIoo hc,
    htend.eventually (Ioo_mem_nhds hc.1 hc.2)] with s hs hcs hηt
  obtain ⟨h1, h2⟩ := hη s hs
  have hmax1 : sixjPhase (s • a) c ≤ sixjMax (s • a) := by
    rw [sixjMax_eq hs h1 h2]
    exact (isGreatest_sixjPhase hs h1 h2).2 ⟨c, Ioo_subset_Icc_self hcs, rfl⟩
  have hmax2 : sixjPhase (t • a) (η s) ≤ sixjMax (t • a) := by
    rw [sixjMax_eq ht hc hc0]
    exact (isGreatest_sixjPhase ht hc hc0).2 ⟨η s, Ioo_subset_Icc_self hηt, rfl⟩
  rw [sixjMax_eq hs h1 h2] at hmax1 ⊢
  rw [sixjMax_eq ht hc hc0] at hmax2 ⊢
  simp only [smul_eq_mul, Real.norm_eq_abs, one_mul]
  rw [mul_comm (s - t), abs_of_nonneg (add_nonneg
    (abs_nonneg (sixjPhase (s • a) c - sixjPhase (t • a) c - phaseSlope a t c * (s - t)))
    (abs_nonneg (sixjPhase (s • a) (η s) - sixjPhase (t • a) (η s) -
      phaseSlope a t c * (s - t))))]
  have e1 := neg_abs_le (sixjPhase (s • a) c - sixjPhase (t • a) c - phaseSlope a t c * (s - t))
  have e2 := le_abs_self
    (sixjPhase (s • a) (η s) - sixjPhase (t • a) (η s) - phaseSlope a t c * (s - t))
  rw [abs_le]
  constructor <;>
    linarith [abs_nonneg (sixjPhase (s • a) c - sixjPhase (t • a) c - phaseSlope a t c * (s - t)),
      abs_nonneg (sixjPhase (s • a) (η s) - sixjPhase (t • a) (η s) -
        phaseSlope a t c * (s - t))]

/-- The slope of one term of a triangle coefficient. -/
def volumeSlope (t p q₁ q₂ q₃ : ℝ) : ℝ :=
  (-(p * log (cos (t * p))) + q₁ * log (cos (t * q₁)) + q₂ * log (cos (t * q₂)) +
    q₃ * log (cos (t * q₃))) / 2

/-- The derivative of a volume term along a ray. -/
theorem hasDerivAt_quantumSixjVolumeTerm {x y z t : ℝ}
    (h : |t * x| + |t * y| + |t * z| < π) :
    HasDerivAt (fun s => quantumSixjVolumeTerm (π / 2 + s * x / 2) (π / 2 + s * y / 2)
      (π / 2 + s * z / 2))
      (volumeSlope t ((x + y + z) / 2) ((y + z - x) / 2) ((x + z - y) / 2) ((x + y - z) / 2))
      t := by
  obtain ⟨hp, hq1, hq3, hq2⟩ := cos_excess_pos (a := t * x / 2) (b := t * y / 2) (z := t * z / 2)
    (by rw [abs_div, abs_div, abs_div, abs_two]; linarith)
  have hl : ∀ q, cos (t * q) ≠ 0 → HasDerivAt
      (fun s => Hyperbolic.lobachevsky (π / 2 + s * q)) (-(q * log (2 * cos (t * q)))) t := by
    intro q hq
    have e : sin (π / 2 + t * q) = cos (t * q) := by rw [add_comm, Real.sin_add_pi_div_two]
    have := Hyperbolic.hasDerivAt_lobachevsky_line (p := π / 2) (d := q) (t := t)
      (by rw [e]; exact hq)
    rwa [e] at this
  have hper : ∀ s, Hyperbolic.lobachevsky (π / 2 + s * x / 2 + (π / 2 + s * y / 2) +
      (π / 2 + s * z / 2)) = Hyperbolic.lobachevsky (π / 2 + s * ((x + y + z) / 2)) := fun s => by
    rw [show π / 2 + s * x / 2 + (π / 2 + s * y / 2) + (π / 2 + s * z / 2) =
      π / 2 + s * ((x + y + z) / 2) + π by ring, Hyperbolic.lobachevsky_add_pi]
  refine (((((hl ((x + y + z) / 2) ?_).sub (hl ((y + z - x) / 2) ?_)).sub
    (hl ((x + z - y) / 2) ?_)).sub (hl ((x + y - z) / 2) ?_)).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
  · rw [show t * ((x + y + z) / 2) = t * x / 2 + t * y / 2 + t * z / 2 by ring]; exact hp.ne'
  · rw [show t * ((y + z - x) / 2) = t * y / 2 + t * z / 2 - t * x / 2 by ring]; exact hq1.ne'
  · rw [show t * ((x + z - y) / 2) = t * x / 2 - t * y / 2 + t * z / 2 by ring]; exact hq2.ne'
  · rw [show t * ((x + y - z) / 2) = t * x / 2 + t * y / 2 - t * z / 2 by ring]; exact hq3.ne'
  · show (Real.lobachevsky _ - Real.lobachevsky _ - Real.lobachevsky _ - Real.lobachevsky _) / 2 =
      (Hyperbolic.lobachevsky _ - Hyperbolic.lobachevsky _ - Hyperbolic.lobachevsky _ -
        Hyperbolic.lobachevsky _) / 2
    rw [← hper]
    have e : ∀ u, Real.lobachevsky u = Hyperbolic.lobachevsky u := fun u => rfl
    simp only [e]
    ring_nf
  · rw [volumeSlope, Real.log_mul two_ne_zero, Real.log_mul two_ne_zero,
      Real.log_mul two_ne_zero, Real.log_mul two_ne_zero]
    · ring
    · rw [show t * ((x + y - z) / 2) = t * x / 2 + t * y / 2 - t * z / 2 by ring]; exact hq3.ne'
    · rw [show t * ((x + z - y) / 2) = t * x / 2 - t * y / 2 + t * z / 2 by ring]; exact hq2.ne'
    · rw [show t * ((y + z - x) / 2) = t * y / 2 + t * z / 2 - t * x / 2 by ring]; exact hq1.ne'
    · rw [show t * ((x + y + z) / 2) = t * x / 2 + t * y / 2 + t * z / 2 by ring]; exact hp.ne'

/-- The sum of the signed lengths weighted by the direction of the angles. -/
theorem phaseSlope_add_volumeSlope {a : Fin 6 → ℝ} {t c : ℝ} (ht : IsHyperidealAngles (t • a))
    (hc : c ∈ Ioo (phaseLower (t • a)) (phaseUpper (t • a))) (hc0 : phaseCrit (t • a) c = 0) :
    phaseSlope a t c +
      (volumeSlope t ((a 0 + a 1 + a 2) / 2) ((a 1 + a 2 - a 0) / 2) ((a 0 + a 2 - a 1) / 2)
          ((a 0 + a 1 - a 2) / 2) +
        volumeSlope t ((a 0 + a 4 + a 5) / 2) ((a 4 + a 5 - a 0) / 2) ((a 0 + a 5 - a 4) / 2)
          ((a 0 + a 4 - a 5) / 2) +
        volumeSlope t ((a 3 + a 1 + a 5) / 2) ((a 1 + a 5 - a 3) / 2) ((a 3 + a 5 - a 1) / 2)
          ((a 3 + a 1 - a 5) / 2) +
        volumeSlope t ((a 3 + a 4 + a 2) / 2) ((a 4 + a 2 - a 3) / 2) ((a 3 + a 2 - a 4) / 2)
          ((a 3 + a 4 - a 2) / 2)) =
      -(1 / 2) * ∑ k, a k * signedEdgeLog (t • a) k := by
  obtain ⟨hcos, hsin, -⟩ := phase_pos ht hc
  have C0 := hcos 0; have C1 := hcos 1; have C2 := hcos 2; have C3 := hcos 3
  have D0 := hsin 0; have D1 := hsin 1; have D2 := hsin 2
  have key := signedEdgeLog_eq ht hc hc0
  have K0 := key 0; have K1 := key 1; have K2 := key 2
  have K3 := key 3; have K4 := key 4; have K5 := key 5
  clear key hcos hsin
  simp only [triadHalfSum, quadHalfSum, halfAngle, edgePerm, Equiv.ofBijective_apply, edgeFaces,
    edgeIndex, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul, Fin.isValue] at C0 C1 C2 C3 D0 D1 D2 K0 K1 K2 K3 K4 K5
  ring_nf at C0 C1 C2 C3 D0 D1 D2 K0 K1 K2 K3 K4 K5
  replace K0 := K0 (by assumption) (by assumption) (by assumption) (by assumption)
  replace K1 := K1 (by assumption) (by assumption) (by assumption) (by assumption)
  replace K2 := K2 (by assumption) (by assumption) (by assumption) (by assumption)
  replace K3 := K3 (by assumption) (by assumption) (by assumption) (by assumption)
  replace K4 := K4 (by assumption) (by assumption) (by assumption) (by assumption)
  replace K5 := K5 (by assumption) (by assumption) (by assumption) (by assumption)
  simp only [phaseSlope, volumeSlope, triadHalfSum, quadHalfSum, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_six, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  linear_combination (norm := ring_nf) a 0 / 2 * K0 + a 1 / 2 * K1 + a 2 / 2 * K2 +
    a 3 / 2 * K3 + a 4 / 2 * K4 + a 5 / 2 * K5

/-- A direction times the signed length is its absolute value times the length. -/
theorem mul_signedEdgeLog_smul {a : Fin 6 → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : IsHyperidealAngles (t • a)) (k : Fin 6) :
    a k * signedEdgeLog (t • a) k = |a k| * edgeLength (fun i => |t * a i|) k := by
  have hl : edgeLength (fun i => |t * a i|) k = edgeLength (t • a) k := by
    simp only [edgeLength, gramMatrix_congr fun i => Real.cos_abs (t * a i)]
    rfl
  rw [hl]
  rcases le_total 0 (a k) with h | h
  · rw [(signedEdgeLog_of_nonneg ht (by simpa using mul_nonneg ht0 h)).1, abs_of_nonneg h]
  · rw [(signedEdgeLog_of_nonpos ht (by simpa using mul_nonpos_of_nonneg_of_nonpos ht0 h)).1,
      abs_of_nonpos h, mul_neg, neg_mul]

/-- **The derivative of the growth rate along a ray of angles.** -/
theorem hasDerivAt_sixjTotal {a : Fin 6 → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : IsHyperidealAngles (t • a)) :
    HasDerivAt (fun s => sixjTotal (s • a))
      (-(1 / 2) * ∑ k, |a k| * edgeLength (fun i => |t * a i|) k) t := by
  obtain ⟨c, hc, hc0⟩ := exists_phaseCrit_eq_zero ht
  obtain ⟨h1, h2, h3, h4⟩ := isHyperidealAngles_iff.1 ht
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  have hvol := (((hasDerivAt_quantumSixjVolumeTerm h1).add
    (hasDerivAt_quantumSixjVolumeTerm h2)).add
    (hasDerivAt_quantumSixjVolumeTerm (x := a 3) (y := a 1) (z := a 5) (by linarith))).add
    (hasDerivAt_quantumSixjVolumeTerm (x := a 3) (y := a 4) (z := a 2) (by linarith))
  refine (((hasDerivAt_sixjMax ht hc hc0).add hvol).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [sixjTotal, sixjVolumeSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [phaseSlope_add_volumeSlope ht hc hc0]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_signedEdgeLog_smul ht0 ht k)

/-- The growth rate is continuous on the segment from zero. -/
theorem continuousOn_sixjTotal {a : Fin 6 → ℝ} (ha : IsHyperidealAngles a) :
    ContinuousOn (fun s : ℝ => sixjTotal (s • a)) (Icc 0 1) := fun t ht => by
  refine (hasDerivAt_sixjTotal ht.1 ?_).continuousAt.continuousWithinAt
  intro i j l hij hil hjl
  have hle : ∀ u, |t * u| ≤ |u| := fun u => by
    rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg u) ht.2
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith [ha i j l hij hil hjl, hle (a (edgeIndex i j)), hle (a (edgeIndex i l)),
    hle (a (edgeIndex j l))]

end VolumeConjecture
