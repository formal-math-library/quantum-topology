/-
A function that increases along all lines that leave the core of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpaceFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedFields
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A function that increases along the lines of a handle

The lines of an aligned field may be bent in the necks of its handles, and turned about the axes.
There is a bounded function on the handle that increases along the field, along that of a linear
zero, and along all these lines.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.exists_vector_eq_smul`: the field far from the core.
* `SeibergWitten.HeegaardPlug.Handle.exists_forall_abs_le`: bounds in the neck.
* `SeibergWitten.HeegaardPlug.Handle.exists_rise_shell`: the function.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- Far from the core the field of a handle has the direction of that of a linear zero. -/
theorem Handle.exists_vector_eq_smul (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : H.core < ‖p‖) :
    ∃ c : ℝ, 0 < c ∧ H.vector (H.field p) p = c • !₂[p 0, p 1, -2 * p 2] := by
  obtain ⟨c, hc, h1⟩ := H.toExactField.exists_vector_eq_smul p
  have h2 (v : EuclideanSpace ℝ (Fin 3)) : (fun q => H.form q ![v]) =ᶠ[𝓝 p]
      fun q => -(q 2 * (q 0 * v 1 - q 1 * v 0)) / 2 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
    refine (congrArg (H.form q) (funext fun i => ?_)).trans (H.form_apply q (le_of_lt hq) v)
    rw [Subsingleton.elim i 0]
    rfl
  have h3 (u v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (fun q => H.form q ![v]) p u =
      -(u 2 * (p 0 * v 1 - p 1 * v 0) + p 2 * (u 0 * v 1 - u 1 * v 0)) / 2 := by
    rw [(h2 v).fderiv_eq]
    have h3 (i : Fin 3) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)
    have h4 := (((h3 2).mul (((h3 0).mul_const (v 1)).sub ((h3 1).mul_const (v 0)))).neg).mul_const
      (2⁻¹ : ℝ)
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L u) h4.fderiv).trans ?_
    simp
    ring
  have h4 (u v : EuclideanSpace ℝ (Fin 3)) := (extDeriv_oneForm_apply
    (((isSmoothForm_self_iff H.form).1 H.isSmoothForm).differentiable (by simp) p) u v).trans
      (congrArg₂ (· - ·) (h3 u v) (h3 v u))
  have h5 : (fun k : Fin 3 => extDeriv (𝓡 3) H.form p ![EuclideanSpace.single (k + 1) (1 : ℝ),
      EuclideanSpace.single (k + 2) (1 : ℝ)]) = ![p 0 / 2, p 1 / 2, -p 2] := by
    funext k
    refine (h4 _ _).trans ?_
    fin_cases k <;> simp <;> ring
  refine ⟨c / 2, half_pos hc, h1.trans ((congrArg (fun v => c • WithLp.toLp 2 v) h5).trans ?_)⟩
  change _ = (c / 2) • (!₂[p 0, p 1, -2 * p 2] : EuclideanSpace ℝ (Fin 3))
  ext k
  fin_cases k <;> simp <;> ring

/-- The coordinates of a neck are smooth off the axis. -/
theorem contDiffAt_neckPoint (w : ℝ) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) {q : ℂ × ℝ}
    (h0 : R q.2 ≠ 0) : ContDiffAt ℝ ∞ (neckPoint w R) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => R q.2) q := (hR.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => 2 * π * q.1.re / w) q :=
    ((contDiff_const.mul (reCLM.contDiff.comp contDiff_fst)).div_const w).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => w * q.1.im) q :=
    (contDiff_const.mul (imCLM.contDiff.comp contDiff_fst)).contDiffAt
  rw [funext (neckPoint_eq w R)]
  refine contDiffAt_euclidean.2 fun k => ?_
  fin_cases k
  · exact h1.mul h2.cos
  · exact h1.mul h2.sin
  · exact h3.div (contDiffAt_const.mul (h1.pow 2)) (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 h0))

/-- The coordinates of a neck are periodic. -/
theorem neckPoint_add_period (hw : w ≠ 0) (R : ℝ → ℝ) (k : ℤ) (q : ℂ × ℝ) :
    neckPoint w R (q + (((k * w : ℝ) : ℂ), 0)) = neckPoint w R q := by
  have h1 : 2 * π * (q.1.re + k * w) / w = 2 * π * q.1.re / w + k * (2 * π) := by
    field_simp
  have h2 : (q + (((k * w : ℝ) : ℂ), (0 : ℝ))).1.re = q.1.re + k * w := by simp
  have h3 : (q + (((k * w : ℝ) : ℂ), (0 : ℝ))).1.im = q.1.im := by simp
  have h4 : (q + (((k * w : ℝ) : ℂ), (0 : ℝ))).2 = q.2 := add_zero _
  rw [neckPoint_eq, neckPoint_eq, h2, h3, h4, h1, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- Continuous functions of the directions in the neck of a handle are bounded. -/
theorem Handle.exists_forall_abs_le (H : Handle w d) (hw : 0 < w)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} :
    let x (q : ℂ × ℝ) (a : ℂ) := (neckPoint w H.radius q, fderiv ℝ (neckPoint w H.radius) q (a, 1),
      q.2)
    (∀ (q : ℂ × ℝ) (a : ℂ), q.2 ∈ Icc 1 d → |q.1.im| ≤ 1 → |a.re| ≤ 1 → |a.im| ≤ 1 →
      ContinuousAt f (x q a)) →
    ∃ C, ∀ (q : ℂ × ℝ) (a : ℂ), q.2 ∈ Icc 1 d → |q.1.im| ≤ 1 → |a.re| ≤ 1 → |a.im| ≤ 1 →
      |f (x q a)| ≤ C := by
  intro x hf
  have hRs := H.contDiff_radius
  have hUo : IsOpen {q : ℂ × ℝ | 0 < H.radius q.2} :=
    isOpen_lt continuous_const (hRs.continuous.comp continuous_snd)
  have hn : ContDiffOn ℝ ∞ (neckPoint w H.radius) {q : ℂ × ℝ | 0 < H.radius q.2} := fun q hq =>
    (contDiffAt_neckPoint w hRs (ne_of_gt hq)).contDiffWithinAt
  set S : Set ((ℂ × ℝ) × ℂ) :=
    ((Icc 0 w ×ℂ Icc (-1) 1) ×ˢ Icc 1 d) ×ˢ (Icc (-1) 1 ×ℂ Icc (-1) 1)
  have hS : IsCompact S := ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc).prod
    (isCompact_Icc.reProdIm isCompact_Icc)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (f := fun y => f (x y.1 y.2)) fun y hy => by
    have h1 : MapsTo Prod.fst S {q : ℂ × ℝ | 0 < H.radius q.2} := fun y hy =>
      H.radius_pos (zero_le_one.trans hy.1.2.1)
    have h2 : ContinuousOn (fun y : (ℂ × ℝ) × ℂ => x y.1 y.2) S :=
      (hn.continuousOn.comp continuousOn_fst h1).prodMk
        ((((hn.continuousOn_fderiv_of_isOpen hUo (by simp)).comp continuousOn_fst h1).clm_apply
          (by fun_prop)).prodMk (by fun_prop))
    exact (hf _ _ hy.1.2 (abs_le.2 hy.1.1.2) (abs_le.2 hy.2.1)
      (abs_le.2 hy.2.2)).comp_continuousWithinAt (f := fun y : (ℂ × ℝ) × ℂ => x y.1 y.2) (h2 y hy)
  refine ⟨C, fun q a ht hz ha ha' => ?_⟩
  set k : ℂ × ℝ := ((((-⌊q.1.re / w⌋ : ℤ) * w : ℝ) : ℂ), 0)
  have h1 := neckPoint_add_period hw.ne' H.radius (-⌊q.1.re / w⌋)
  have h2 : x (q + k) a = x q a := by
    refine Prod.ext (h1 q) (Prod.ext ?_ (add_zero q.2))
    exact congrArg (fun L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (a, 1))
      ((fderiv_comp_add_right k).symm.trans (congrArg (fderiv ℝ · q) (funext h1)))
  refine (congrArg (|f ·|) h2).symm.trans_le
    (hC (q + k, a) ⟨⟨⟨?_, ?_⟩, ?_⟩, abs_le.1 ha, abs_le.1 ha'⟩)
  · have h3 : (q + k).1.re = q.1.re - ⌊q.1.re / w⌋ * w := by simp [k, sub_eq_add_neg]
    have h4 := Int.floor_le (q.1.re / w)
    have h5 := Int.lt_floor_add_one (q.1.re / w)
    rw [le_div_iff₀ hw] at h4
    rw [div_lt_iff₀ hw] at h5
    rw [mem_preimage, h3]
    constructor <;> linarith
  · have h3 : (q + k).1.im = q.1.im := by simp [k]
    rw [mem_preimage, h3]
    exact abs_le.1 hz
  · rwa [show (q + k).2 = q.2 from add_zero _]

/-- A function that is constant up to `a`, and grows from there on. -/
private theorem exists_growing {a : ℝ} (ha : 0 ≤ a) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧ (∀ x ≤ a, deriv φ x = 0) ∧ (∀ x, 0 ≤ deriv φ x) ∧
      ∀ b > a, ∃ c > 0, ∀ x ≥ b, c ≤ deriv φ x := by
  set g : ℝ → ℝ := fun x => expNegInvGlue (x - a) with hg
  have hgs : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hgm : Monotone g := fun x y hxy => expNegInvGlue.monotone (sub_le_sub_right hxy _)
  have hd (x : ℝ) : deriv (fun x => x * g x) x = g x + x * deriv g x := by
    have h1 := (hasDerivAt_id x).mul (hgs.differentiable (by simp) x).hasDerivAt
    exact h1.deriv.trans (by simp)
  have h1 (x : ℝ) (hx : x ≤ a) : deriv (fun x => x * g x) x = 0 := by
    have h1 : g x = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hx)
    have h2 : IsLocalMin g x := Filter.Eventually.of_forall fun y =>
      h1.trans_le (expNegInvGlue.nonneg _)
    rw [hd, h1, h2.deriv_eq_zero, mul_zero, add_zero]
  have h2 (x : ℝ) (hx : a ≤ x) : g x ≤ deriv (fun x => x * g x) x := by
    rw [hd]
    exact le_add_of_nonneg_right (mul_nonneg (ha.trans hx) hgm.deriv_nonneg)
  refine ⟨_, contDiff_id.mul hgs, zero_mul _, h1, fun x => ?_, fun b hb => ⟨g b,
    expNegInvGlue.pos_of_pos (sub_pos.2 hb), fun x hx => (hgm hx).trans (h2 x (hb.le.trans hx))⟩⟩
  rcases le_total x a with hx | hx
  exacts [(h1 x hx).ge, (expNegInvGlue.nonneg _).trans (h2 x hx)]

/-- **A function that increases in a handle** along the field, along that of a linear zero, and
along all lines that lead away from the axis, or to the plane `p 2 = 0`. -/
theorem Handle.exists_rise_shell (H : Handle w d) {l : ℝ} (hl : H.core < l) (C : ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ u ∧ u 0 = 0 ∧ (∀ p, |u p| ≤ 1) ∧
      (∀ p, p ≠ 0 → 0 < fderiv ℝ u p (H.vector (H.field p) p) ∧
        0 < fderiv ℝ u p !₂[p 0, p 1, -2 * p 2]) ∧
      ∃ c > 0, ∀ p ∈ H.shell l C, ∀ y, H.IsOutward l C p y → c ≤ fderiv ℝ u p y := by
  obtain ⟨h, hh, hh0⟩ := H.exists_rise
  have hc := H.core_pos
  have hR0 := H.le_radius 0 le_rfl
  have hR1 : H.radius 0 < H.radius 1 := H.strictMono_radius one_pos
  obtain ⟨φ, hφ, hφ0, hφ1, hφ2, hφ3⟩ := exists_growing (sq_nonneg (H.radius 0))
  obtain ⟨ψ, hψ, hψ0, hψ1, hψ2, hψ3⟩ := exists_growing (sq_nonneg l)
  obtain ⟨c₁, hc₁, hφc⟩ := hφ3 (H.radius 1 ^ 2)
    (pow_lt_pow_left₀ hR1 (hc.le.trans hR0) two_ne_zero)
  obtain ⟨c₂, hc₂, hψc⟩ := hψ3 ((2 * l) ^ 2) (pow_lt_pow_left₀ (by linarith) (by linarith)
    two_ne_zero)
  set W : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => p 0 ^ 2 + p 1 ^ 2 with hW
  -- the derivatives
  have hder (Λ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun p => Real.arctan (h p - h 0 + Λ * (φ (W p) - ψ (p 2 ^ 2))) / 2) p v =
        1 / (1 + (h p - h 0 + Λ * (φ (W p) - ψ (p 2 ^ 2))) ^ 2) * 2⁻¹ * (fderiv ℝ h p v +
          Λ * (2 * (deriv φ (W p) * (p 0 * v 0 + p 1 * v 1) +
            deriv ψ (p 2 ^ 2) * -(p 2 * v 2)))) := by
    have h0 (i : Fin 3) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)
    have h1 := (hh.differentiable (by simp) p).hasFDerivAt
    have h2 := (hφ.differentiable (by simp) (W p)).hasDerivAt.comp_hasFDerivAt p
      (((h0 0).pow 2).add ((h0 1).pow 2))
    have h3 := (hψ.differentiable (by simp) (p 2 ^ 2)).hasDerivAt.comp_hasFDerivAt p ((h0 2).pow 2)
    have h4 := ((h1.sub_const (h 0)).add ((h2.sub h3).const_mul Λ)).arctan.mul_const (2⁻¹ : ℝ)
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h4.fderiv).trans ?_
    simp [W]
    ring
  have hlin (p : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 ≤ c) :
      0 ≤ deriv φ (W p) * (p 0 * (c * p 0) + p 1 * (c * p 1)) +
        deriv ψ (p 2 ^ 2) * -(p 2 * (c * (-2 * p 2))) := by
    have h1 := mul_nonneg (hφ2 (W p))
      (mul_nonneg hc (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))))
    have h2 := mul_nonneg (hψ2 (p 2 ^ 2)) (mul_nonneg hc (sq_nonneg (p 2)))
    linarith
  have hpos (A : ℝ) : 0 < 1 / (1 + A ^ 2) * 2⁻¹ := by positivity
  -- the bounds on the shell
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) C
    ).exists_bound_of_continuousOn (hh.continuous_fderiv (by simp)).continuousOn
  have hm : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  set Λ := (1 + |K| * |C|) * |C| / (2 * min c₁ c₂) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) C
    ).exists_bound_of_continuousOn (f := fun p => h p - h 0 + Λ * (φ (W p) - ψ (p 2 ^ 2)))
      (Continuous.continuousOn (by fun_prop))
  refine ⟨fun p => Real.arctan (h p - h 0 + Λ * (φ (W p) - ψ (p 2 ^ 2))) / 2, ?_, ?_, fun p => ?_,
    fun p hp => ⟨?_, ?_⟩, 1 / (1 + B ^ 2) * 2⁻¹, hpos B, fun p hp y hy => ?_⟩
  · exact (Real.contDiff_arctan.comp (by fun_prop)).div_const 2
  · simp [hW, hφ0, hψ0]
  · rw [abs_le]
    have h1 := Real.neg_pi_div_two_lt_arctan (h p - h 0 + Λ * (φ (W p) - ψ (p 2 ^ 2)))
    have h2 := Real.arctan_lt_pi_div_two (h p - h 0 + Λ * (φ (W p) - ψ (p 2 ^ 2)))
    constructor <;> linarith [Real.pi_lt_four]
  · refine (mul_pos (hpos _) (add_pos_of_pos_of_nonneg (hh0 p hp).1
      (mul_nonneg hΛ0 (mul_nonneg zero_le_two ?_)))).trans_eq (hder _ _ _).symm
    rcases le_or_gt ‖p‖ H.core with h2 | h2
    · have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ‖p‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h3 := pow_le_pow_left₀ (norm_nonneg p) h2 2
      have h4 := pow_le_pow_left₀ hc.le hR0 2
      have h5 := pow_le_pow_left₀ hc.le hl.le 2
      rw [hφ1 _ (by simp only [W]; linarith [sq_nonneg (p 2)]),
        hψ1 _ (by linarith [sq_nonneg (p 0), sq_nonneg (p 1)]), zero_mul, zero_mul, add_zero]
    · obtain ⟨c, hc, h3⟩ := H.exists_vector_eq_smul h2
      rw [h3]
      exact (hlin p hc.le).trans_eq (by simp)
  · refine (mul_pos (hpos _) (add_pos_of_pos_of_nonneg (hh0 p hp).2
      (mul_nonneg hΛ0 (mul_nonneg zero_le_two ?_)))).trans_eq (hder _ _ _).symm
    exact (hlin p zero_le_one).trans_eq (by simp)
  · have h1 : 0 ≤ deriv φ (W p) * (p 0 * y 0 + p 1 * y 1) := mul_nonneg (hφ2 _) hy.nonneg
    have h2 : 0 ≤ deriv ψ (p 2 ^ 2) * -(p 2 * y 2) := by
      rcases le_or_gt l |p 2| with h2 | h2
      · exact mul_nonneg (hψ2 _) (neg_nonneg.2 (hy.nonpos h2))
      · rw [hψ1 _ (sq_le_sq' (abs_lt.1 h2).1.le (abs_lt.1 h2).2.le), zero_mul]
    obtain ⟨hC, h3⟩ : 0 < C ∧ min c₁ c₂ ≤ C * (deriv φ (W p) * (p 0 * y 0 + p 1 * y 1) +
        deriv ψ (p 2 ^ 2) * -(p 2 * y 2)) := by
      rcases le_or_gt (H.radius 1) √(p 0 ^ 2 + p 1 ^ 2) with h3 | h3
      · have h4 := hy.one_le h3
        have h5 := pos_of_mul_pos_left (one_pos.trans_le h4) hy.nonneg
        have h6 := hφc _ ((Real.le_sqrt' (hc.trans_le (hR0.trans hR1.le))).1 h3)
        refine ⟨h5, (min_le_left _ _).trans ?_⟩
        nlinarith [mul_le_mul h6 h4 zero_le_one (hφ2 _), mul_nonneg h5.le h2]
      · have h7 := hp.2.resolve_left h3.not_ge
        have h4 := hy.one_le_neg h3 h7
        have h8 := hy.nonpos (by linarith)
        have h5 : 0 < C := pos_of_mul_pos_left (b := -(p 2 * y 2)) (by linarith) (by linarith)
        have h6 := hψc (p 2 ^ 2) (by rw [← sq_abs (p 2)]; exact pow_le_pow_left₀ (by linarith) h7 2)
        refine ⟨h5, (min_le_right _ _).trans ?_⟩
        nlinarith [mul_le_mul h6 h4 zero_le_one (hψ2 _), mul_nonneg h5.le h1]
    have hpC : p ∈ closedBall 0 C := mem_closedBall_zero_iff.2 hp.1
    have h4 : -(|K| * |C|) ≤ fderiv ℝ h p y := by
      refine neg_le_of_abs_le (((fderiv ℝ h p).le_opNorm y).trans (mul_le_mul
        ((hK p hpC).trans (le_abs_self K)) (hy.norm_le.trans (le_abs_self C)) (norm_nonneg _)
          (abs_nonneg K)))
    have h5 : 1 + |K| * |C| ≤ Λ * (2 * (deriv φ (W p) * (p 0 * y 0 + p 1 * y 1) +
        deriv ψ (p 2 ^ 2) * -(p 2 * y 2))) := by
      rw [hΛ, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc (1 + |K| * |C|)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_of_pos hC]
      linarith
    rw [hder]
    refine (mul_le_mul_of_nonneg_right ?_ (by norm_num)).trans (le_mul_of_one_le_right (hpos _).le
      (by linarith))
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right
      (sq_le_sq' (neg_le_of_abs_le (hB p hpC)) (le_of_abs_le (hB p hpC))) _)

end SeibergWitten.HeegaardPlug
