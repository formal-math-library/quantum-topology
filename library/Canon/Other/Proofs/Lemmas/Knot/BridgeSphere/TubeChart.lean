import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A chart along an arc with one horizontal point

Along an arc on which the distance from the origin is critical at one point only, the squared
distance is, in suitable coordinates about the arc, that of the point of the arc plus a multiple
of the first coordinate, and a prescribed horizontal direction at another point of the arc is
that of the second coordinate.

## Main statements

* `Canon.BridgeSphere.exists_tubeChart`: the chart.
-/

noncomputable section

open Set Filter Function Real
open scoped ContDiff Topology RealInnerProductSpace

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The triple product. -/
private def triple (u v w : E) : ℝ := ⟪u, normalVector v w⟫

/-- The triple product in coordinates. -/
private lemma triple_eq (u v w : E) :
    triple u v w = u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by
  simp [triple, normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Three vectors with non-zero triple product are independent. -/
private lemma eq_zero_of_triple_ne_zero {u v w : E} (h : triple u v w ≠ 0) {a b c : ℝ}
    (he : a • u + b • v + c • w = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : ∀ i, a * u i + b * v i + c * w i = 0 := fun i => by
    simpa using congrArg (fun x : E => x i) he
  rw [triple_eq] at h
  refine ⟨(mul_eq_zero.1 ?_).resolve_right h, (mul_eq_zero.1 ?_).resolve_right h,
    (mul_eq_zero.1 ?_).resolve_right h⟩
  · linear_combination (v 1 * w 2 - v 2 * w 1) * e 0 + (v 2 * w 0 - v 0 * w 2) * e 1 +
      (v 0 * w 1 - v 1 * w 0) * e 2
  · linear_combination (w 1 * u 2 - w 2 * u 1) * e 0 + (w 2 * u 0 - w 0 * u 2) * e 1 +
      (w 0 * u 1 - w 1 * u 0) * e 2
  · linear_combination (u 1 * v 2 - u 2 * v 1) * e 0 + (u 2 * v 0 - u 0 * v 2) * e 1 +
      (u 0 * v 1 - u 1 * v 0) * e 2

/-- The first vector of the horizontal frame at `g`. -/
private def frameFst (g c : E) : E := normalVector g c

/-- The second vector of the horizontal frame at `g`. -/
private def frameSnd (g c : E) : E := normalVector g (frameFst g c)

/-- The frame resolves every vector. -/
private lemma frame_resolve (g c x : E) :
    (‖g‖ ^ 2 * ‖frameFst g c‖ ^ 2) • x = (‖frameFst g c‖ ^ 2 * ⟪x, g⟫) • g +
      (‖g‖ ^ 2 * ⟪x, frameFst g c⟫) • frameFst g c + ⟪x, frameSnd g c⟫ • frameSnd g c := by
  ext i
  fin_cases i <;>
    simp [frameFst, frameSnd, normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three,
      EuclideanSpace.norm_sq_eq] <;>
    ring

/-- The frame is orthogonal. -/
private lemma frame_inner (g c : E) :
    ⟪g, frameFst g c⟫ = 0 ∧ ⟪g, frameSnd g c⟫ = 0 ∧ ⟪frameFst g c, frameSnd g c⟫ = 0 ∧
      ⟪frameSnd g c, frameSnd g c⟫ = ‖g‖ ^ 2 * ⟪frameFst g c, frameFst g c⟫ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [frameFst, frameSnd, normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three,
      EuclideanSpace.norm_sq_eq] <;>
    ring

/-- The frame does not vanish where the constant is not a multiple of the point. -/
private lemma frameFst_ne_zero {g c : E} (hg : g ≠ 0) (hc : ∀ s : ℝ, c ≠ s • g) :
    frameFst g c ≠ 0 := by
  intro h
  refine hc (⟪g, c⟫ / ‖g‖ ^ 2) ?_
  have e : normalVector g (normalVector g c) = ⟪g, c⟫ • g - ‖g‖ ^ 2 • c := by
    ext i
    fin_cases i <;>
      simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three,
        EuclideanSpace.norm_sq_eq] <;>
      ring
  rw [show normalVector g c = 0 from h, show normalVector g (0 : E) = 0 by simp [normalVector],
    eq_comm, sub_eq_zero] at e
  rw [div_eq_inv_mul, ← smul_smul, e, smul_smul, inv_mul_cancel₀ (by simp [hg]), one_smul]

/-- The cross product of smooth fields is smooth. -/
private lemma contDiff_cross {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => normalVector (f x) (g x) := by
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [normalVector, cross_apply] <;> fun_prop

/-- A vector orthogonal to the point as a combination of the frame. -/
private lemma exists_frame_coeff {g c x : E} (hg : g ≠ 0) (hc : ∀ s : ℝ, c ≠ s • g)
    (hx : ⟪x, g⟫ = 0) (hx0 : x ≠ 0) :
    ∃ (r θ : ℝ), 0 < r ∧ x = r • (cos θ • frameFst g c + sin θ • frameSnd g c) := by
  set N := ‖g‖ ^ 2 * ‖frameFst g c‖ ^ 2
  have hN : N ≠ 0 := by simp [N, hg, frameFst_ne_zero hg hc]
  set P := N⁻¹ * (‖g‖ ^ 2 * ⟪x, frameFst g c⟫)
  set Q := N⁻¹ * ⟪x, frameSnd g c⟫
  have hxe : x = P • frameFst g c + Q • frameSnd g c := by
    have h := frame_resolve g c x
    rw [hx, mul_zero, zero_smul, zero_add] at h
    refine smul_right_injective E hN ?_
    show N • x = N • (P • frameFst g c + Q • frameSnd g c)
    rw [h, smul_add, smul_smul, smul_smul]
    simp only [P, Q, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  set z : ℂ := ⟨P, Q⟩
  have hz : z ≠ 0 := fun h => hx0 (by
    rw [hxe, show P = 0 from congrArg Complex.re h, show Q = 0 from congrArg Complex.im h,
      zero_smul, zero_smul, add_zero])
  refine ⟨‖z‖, z.arg, norm_pos_iff.2 hz, ?_⟩
  rw [smul_add, smul_smul, smul_smul, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact hxe

set_option maxHeartbeats 800000 in
/-- Coordinates about an arc with one critical point of the distance from the origin in which
the squared distance is that of the point of the arc plus `κ` times the first coordinate, and in
which a given horizontal vector at another point of the arc has the second direction. -/
theorem exists_tubeChart {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {l u a m : ℝ} (ha : a ∈ Icc l u)
    (ham : a ≠ m) (hm : m ∈ Icc l u) (hne : ∀ t ∈ Icc l u, γ t ≠ 0 ∧ deriv γ t ≠ 0)
    (hinj : InjOn γ (Icc l u)) (hhor : ∀ t ∈ Icc l u, (⟪γ t, deriv γ t⟫ = 0 ↔ t = m))
    {w : E} (hw : w ≠ 0) (hwa : ⟪w, γ a⟫ = 0) {κ : ℝ} (hκ : κ ≠ 0) :
    ∃ (Φ : E → E) (W : Set E), IsOpen W ∧
      (∀ t ∈ Icc l u, !₂[0, 0, t] ∈ W ∧ Φ !₂[0, 0, t] = γ t) ∧
      ContDiffOn ℝ ∞ Φ W ∧ InjOn Φ W ∧ (∀ p ∈ W, Injective (fderiv ℝ Φ p)) ∧
      (∀ p ∈ W, ‖Φ p‖ ^ 2 = ‖γ (p 2)‖ ^ 2 + κ * p 0) ∧
      ∃ c : ℝ, c ≠ 0 ∧
        fderiv ℝ Φ !₂[0, 0, a] (EuclideanSpace.single 1 1) = c • w := by
  -- a vector parallel to no point of the arc
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : E, c₀ ∉ range fun p : ℝ × ℝ => p.1 • γ p.2 :=
    (ContDiff.dense_compl_range_of_finrank_lt_finrank
      ((contDiff_fst.smul (hγ.comp contDiff_snd)).of_le (by simp)) (by simp)).nonempty
  have hpar : ∀ (t s : ℝ), c₀ ≠ s • γ t := fun t s e => hc₀ ⟨(s, t), e.symm⟩
  have hdγ : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  -- the horizontal field with given values at `a` and `m`
  obtain ⟨ρ, α, hρ, hwe⟩ := exists_frame_coeff (hne a ha).1 (hpar a) hwa hw
  set x₀ : E := κ • normalVector (deriv γ m) (γ m)
  have hm0 : ⟪γ m, deriv γ m⟫ = 0 := (hhor m hm).2 rfl
  have hcr : normalVector (deriv γ m) (γ m) ≠ 0 :=
    frameFst_ne_zero (hne m hm).2 fun s e => by
      rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at hm0
      rcases hm0 with h | h
      · exact (hne m hm).1 (by rw [e, h, zero_smul])
      · exact (hne m hm).2 (by simpa using h)
  obtain ⟨σ, β, hσ, hx₀⟩ := exists_frame_coeff (g := γ m) (x := x₀) (hne m hm).1 (hpar m) (by
    rw [real_inner_smul_left, mul_eq_zero]
    right
    simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
    ring) (smul_ne_zero hκ hcr)
  set θ : ℝ → ℝ := fun t => α + (t - a) * ((β - α) / (m - a))
  have hθm : θ m = β := by
    have : m - a ≠ 0 := sub_ne_zero.2 ham.symm
    simp only [θ]; field_simp; ring
  set B : ℝ → E := fun t => cos (θ t) • frameFst (γ t) c₀ + sin (θ t) • frameSnd (γ t) c₀
  have hFs : ContDiff ℝ ∞ fun t => frameFst (γ t) c₀ := contDiff_cross hγ contDiff_const
  have hBs : ContDiff ℝ ∞ B :=
    ((contDiff_cos.comp (by fun_prop)).smul hFs).add
      ((contDiff_sin.comp (by fun_prop)).smul (contDiff_cross hγ hFs))
  have hBγ : ∀ t, ⟪γ t, B t⟫ = 0 := fun t => by
    simp [B, inner_add_right, real_inner_smul_right, frame_inner]
  have hB0 : ∀ t ∈ Icc l u, B t ≠ 0 := fun t ht h => by
    have hF := frameFst_ne_zero (hne t ht).1 (hpar t)
    obtain ⟨-, -, h12, h22⟩ := frame_inner (γ t) c₀
    have h1 := congrArg (fun x => ⟪frameFst (γ t) c₀, x⟫) h
    have h2 := congrArg (fun x => ⟪frameSnd (γ t) c₀, x⟫) h
    simp only [B, inner_add_right, real_inner_smul_right, inner_zero_right, h12,
      real_inner_comm (frameFst (γ t) c₀) (frameSnd (γ t) c₀), h22] at h1 h2
    simp [hF, (hne t ht).1] at h1 h2
    nlinarith [sin_sq_add_cos_sq (θ t)]
  -- the transversal field
  have hq : ∀ t, triple (γ t) (B t) (deriv γ t) = ⟪deriv γ t, normalVector (γ t) (B t)⟫ :=
    fun t => by
      simp [triple, normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
      ring
  set k : ℝ → ℝ := fun t => κ / (2 * ‖γ t‖ ^ 2)
  set f₁ : ℝ → ℝ := fun t => k t * triple (γ t) (B t) (deriv γ t)
  set f₂ : ℝ → ℝ := fun t => ⟪deriv γ t, γ t⟫ ^ 2 * ‖B t‖ ^ 2
  have hpos : ∀ t ∈ Icc l u, 0 ≤ f₂ t ∧ (f₂ t = 0 → 0 < f₁ t) := fun t ht => by
    refine ⟨by positivity, fun h => ?_⟩
    simp only [f₂, mul_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero, hB0 t ht, or_false,
      real_inner_comm (γ t)] at h
    obtain rfl : t = m := (hhor t ht).1 h
    have e : ⟪deriv γ t, normalVector (γ t) (normalVector (deriv γ t) (γ t))⟫ =
        ‖γ t‖ ^ 2 * ‖deriv γ t‖ ^ 2 - ⟪γ t, deriv γ t⟫ ^ 2 := by
      simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three,
        EuclideanSpace.norm_sq_eq]
      ring
    have eB : B t = σ⁻¹ • κ • normalVector (deriv γ t) (γ t) := by
      rw [show κ • normalVector (deriv γ t) (γ t) = x₀ from rfl, hx₀, smul_smul,
        inv_mul_cancel₀ hσ.ne', one_smul]
      simp only [B, hθm]
    have es : ∀ (r : ℝ) (x : E), normalVector (γ t) (r • x) = r • normalVector (γ t) x :=
      fun r x => by simp [normalVector]
    have hgt : 0 < ‖γ t‖ := norm_pos_iff.2 (hne t ht).1
    have hdt : 0 < ‖deriv γ t‖ := norm_pos_iff.2 (hne t ht).2
    have hκ2 : 0 < κ ^ 2 := by positivity
    rw [show f₁ t = k t * triple (γ t) (B t) (deriv γ t) from rfl, hq, eB, es, es,
      real_inner_smul_right, real_inner_smul_right, e, h]
    simp only [k]
    field_simp
    nlinarith [mul_pos hκ2 (mul_pos (pow_pos hgt 2) (pow_pos hdt 2))]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ t ∈ Icc l u, 0 < f₁ t + K * f₂ t := by
    have hc₁ : ContinuousOn f₁ (Icc l u) := by
      refine ContinuousOn.mul (continuousOn_const.div
        (continuousOn_const.mul (hγ.continuous.norm.pow 2).continuousOn) fun t ht => ?_) ?_
      · simp [(hne t ht).1]
      · exact (hγ.continuous.inner
          (contDiff_cross hBs hdγ).continuous).continuousOn
    have hc₂ : ContinuousOn f₂ (Icc l u) :=
      (((hdγ.continuous.inner hγ.continuous).pow 2).mul (hBs.continuous.norm.pow 2)).continuousOn
    rcases (Icc l u).eq_empty_or_nonempty with h | hI
    · exact ⟨0, by simp [h]⟩
    set Z := {t ∈ Icc l u | f₁ t ≤ 0}
    have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le hc₁ continuousOn_const) (sep_subset _ _)
    rcases Z.eq_empty_or_nonempty with hZe | hZn
    · refine ⟨0, fun t ht => ?_⟩
      have := eq_empty_iff_forall_notMem.1 hZe t
      simp only [Z, mem_ofPred_eq, not_and, not_le] at this
      simpa using this ht
    obtain ⟨t₀, ht₀, hmin⟩ := hZ.exists_isMinOn hZn (hc₂.mono (sep_subset _ _))
    obtain ⟨t₁, ht₁, hlow⟩ := isCompact_Icc.exists_isMinOn hI hc₁
    have hf₀ : 0 < f₂ t₀ := (hpos t₀ ht₀.1).1.lt_of_ne fun e =>
      absurd ((hpos t₀ ht₀.1).2 e.symm) (not_lt.2 ht₀.2)
    have hf₁ : f₁ t₁ ≤ 0 := (hlow ht₀.1).trans ht₀.2
    refine ⟨(1 - f₁ t₁) / f₂ t₀, fun t ht => ?_⟩
    have hK0 : 0 ≤ (1 - f₁ t₁) / f₂ t₀ := div_nonneg (by linarith) hf₀.le
    by_cases htZ : f₁ t ≤ 0
    · have h2 : f₂ t₀ ≤ f₂ t := hmin ⟨ht, htZ⟩
      have h1 : f₁ t₁ ≤ f₁ t := hlow ht
      have := mul_le_mul_of_nonneg_left h2 hK0
      rw [div_mul_cancel₀ _ hf₀.ne'] at this
      linarith
    · linarith [mul_nonneg hK0 (hpos t ht).1, not_le.1 htZ]
  set V : ℝ → E := fun t => (K * ⟪deriv γ t, γ t⟫) • normalVector (B t) (γ t)
  have hVs : ContDiff ℝ ∞ V :=
    (contDiff_const.mul (hdγ.inner ℝ hγ)).smul (contDiff_cross hBs hγ)
  have hVγ : ∀ t, ⟪γ t, V t⟫ = 0 := fun t => by
    simp only [V, real_inner_smul_right, mul_eq_zero]
    right
    simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hdet : ∀ t ∈ Icc l u, triple (V t + k t • γ t) (B t) (deriv γ t) ≠ 0 := fun t ht => by
    have e : triple (V t + k t • γ t) (B t) (deriv γ t) = f₁ t + K * f₂ t := by
      have hb := hBγ t
      simp [PiLp.inner_apply, Fin.sum_univ_three] at hb
      simp [f₁, f₂, V, triple_eq, normalVector, cross_apply, PiLp.inner_apply,
        Fin.sum_univ_three, EuclideanSpace.norm_sq_eq]
      linear_combination (-(K * (deriv γ t 0 * γ t 0 + deriv γ t 1 * γ t 1 + deriv γ t 2 * γ t 2)
        * (deriv γ t 0 * B t 0 + deriv γ t 1 * B t 1 + deriv γ t 2 * B t 2))) * hb
    rw [e]
    exact (hK t ht).ne'
  -- the chart
  set pr : Fin 3 → (E →L[ℝ] ℝ) := fun j => EuclideanSpace.proj j
  set N : E → E := fun p => γ (p 2) + p 0 • V (p 2) + p 1 • B (p 2)
  set g : E → ℝ := fun p => ‖γ (p 2)‖ ^ 2 + κ * p 0
  set Φ : E → E := fun p => √(g p / ‖N p‖ ^ 2) • N p
  have hNs : ContDiff ℝ ∞ N :=
    ((hγ.comp (pr 2).contDiff).add ((pr 0).contDiff.smul (hVs.comp (pr 2).contDiff))).add
      ((pr 1).contDiff.smul (hBs.comp (pr 2).contDiff))
  have hgs : ContDiff ℝ ∞ g :=
    ((hγ.comp (pr 2).contDiff).norm_sq ℝ).add (contDiff_const.mul (pr 0).contDiff)
  set W₀ : Set E := {p | 0 < g p} ∩ {p | N p ≠ 0}
  have hW₀ : IsOpen W₀ :=
    (isOpen_lt continuous_const hgs.continuous).inter (isOpen_ne_fun hNs.continuous continuous_const)
  have hΦs : ContDiffOn ℝ ∞ Φ W₀ := fun p hp => by
    have hN : ‖N p‖ ^ 2 ≠ 0 := by simpa using hp.2
    exact (((hgs.contDiffAt.div (hNs.norm_sq ℝ).contDiffAt hN).sqrt
      (div_ne_zero hp.1.ne' hN)).smul hNs.contDiffAt).contDiffWithinAt
  have hseg : ∀ t ∈ Icc l u, !₂[0, 0, t] ∈ W₀ ∧ Φ !₂[0, 0, t] = γ t := fun t ht => by
    have hg0 : 0 < ‖γ t‖ := norm_pos_iff.2 (hne t ht).1
    refine ⟨⟨by simp [g]; positivity, by simp [N, (hne t ht).1]⟩, ?_⟩
    simp [Φ, N, g, hg0.ne']
  have hder : ∀ t ∈ Icc l u, HasFDerivAt Φ
      ((pr 0).smulRight (V t + k t • γ t) + (pr 1).smulRight (B t) +
        (pr 2).smulRight (deriv γ t)) !₂[0, 0, t] := fun t ht => by
    set p : E := !₂[0, 0, t]
    have hp : ∀ j, HasFDerivAt (fun q : E => q j) (pr j) p := fun j => (pr j).hasFDerivAt
    have hcomp : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → HasFDerivAt (fun q : E => f (q 2))
        ((pr 2).smulRight (deriv f t)) p := fun {f} hf => by
      have hd : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)) t :=
        (hf.differentiable (by simp) t).hasDerivAt
      have hpt : p 2 = t := by simp [p]
      rw [← hpt] at hd ⊢
      refine (hd.comp p (hp 2)).congr_fderiv ?_
      ext v
      simp
    have hN : HasFDerivAt N ((pr 0).smulRight (V t) + (pr 1).smulRight (B t) +
        (pr 2).smulRight (deriv γ t)) p := by
      refine (((hcomp hγ).add ((hp 0).fun_smul (hcomp hVs))).add
        ((hp 1).fun_smul (hcomp hBs))).congr_fderiv ?_
      ext v
      simp [p]
      ring
    have hNp : N p = γ t := by simp [N, p]
    have hgt : (‖γ t‖ ^ 2 : ℝ) ≠ 0 := by simp [(hne t ht).1]
    have hg' : HasFDerivAt g ((2 : ℝ) • (pr 2).smulRight ⟪γ t, deriv γ t⟫ + κ • pr 0) p := by
      refine (((hcomp hγ).norm_sq).add ((hp 0).const_mul κ)).congr_fderiv ?_
      ext v
      simp [p]
    have hq' : HasFDerivAt (fun q => g q / ‖N q‖ ^ 2) ((2 * k t) • pr 0) p := by
      refine (hg'.mul ((hasDerivAt_inv (by rw [hNp]; exact hgt)).comp_hasFDerivAt p
        hN.norm_sq)).congr_of_eventuallyEq (Eventually.of_forall fun q => div_eq_mul_inv _ _)
        |>.congr_fderiv ?_
      ext v
      have h1 := hVγ t
      have h2 := hBγ t
      simp [p, g, hNp, k, h1, h2]
      field_simp
      ring
    have h1 : g p / ‖N p‖ ^ 2 = 1 := by
      rw [hNp]; simp [g, p, (hne t ht).1]
    refine ((hq'.sqrt (by rw [h1]; exact one_ne_zero)).fun_smul hN).congr_fderiv ?_
    ext v i
    simp only [hNp]
    have hgp : √(g p) = ‖γ t‖ := by simp [g, p]
    have hgt' : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.2 (hne t ht).1
    simp [hgp]
    field_simp
    ring
  have hinjd : ∀ t ∈ Icc l u, Injective (fderiv ℝ Φ !₂[0, 0, t]) := fun t ht => by
    rw [(hder t ht).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h0, h1, h2⟩ := eq_zero_of_triple_ne_zero (hdet t ht)
      (a := v 0) (b := v 1) (c := v 2) (by simpa [pr] using hv)
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  -- injective near the segment
  set S : Set E := (fun t : ℝ => !₂[0, 0, t]) '' Icc l u
  have hSc : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hSinj : InjOn Φ S := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    rw [(hseg s hs).2, (hseg t ht).2] at e
    rw [hinj hs ht e]
  obtain ⟨U, hU, hUinj⟩ := hSinj.exists_mem_nhdsSet hSc (f := Φ) (fun p hp => by
    obtain ⟨t, ht, rfl⟩ := hp
    exact (hΦs.contDiffAt (hW₀.mem_nhds (hseg t ht).1)).continuousAt) fun p hp => by
    obtain ⟨t, ht, rfl⟩ := hp
    have hf := hΦs.contDiffAt (hW₀.mem_nhds (hseg t ht).1)
    set e : E ≃L[ℝ] E := ((fderiv ℝ Φ !₂[0, 0, t]).toLinearMap.linearEquivOfInjective
      (hinjd t ht) rfl).toContinuousLinearEquiv
    have he : HasFDerivAt Φ (e : E →L[ℝ] E) !₂[0, 0, t] :=
      (hf.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (by ext v; rfl)
    exact ⟨_, (hf.toOpenPartialHomeomorph Φ he (by simp)).open_source.mem_nhds
      (hf.mem_toOpenPartialHomeomorph_source he (by simp)),
      (hf.toOpenPartialHomeomorph Φ he (by simp)).injOn⟩
  obtain ⟨O, hO, hSO, hOU⟩ := mem_nhdsSet_iff_exists.1 hU
  set W : Set E := W₀ ∩ O ∩ {p ∈ W₀ | Injective (fderiv ℝ Φ p)}
  have hWo : IsOpen W := (hW₀.inter hO).inter
    ((hΦs.continuousOn_fderiv_of_isOpen hW₀ (by simp)).isOpen_inter_preimage hW₀
      ContinuousLinearMap.isOpen_injective)
  refine ⟨Φ, W, hWo, fun t ht => ?_, hΦs.mono fun p hp => hp.1.1,
    hUinj.mono fun p hp => hOU hp.1.2, fun p hp => hp.2.2, fun p hp => ?_, ρ⁻¹,
    inv_ne_zero hρ.ne', ?_⟩
  · have h := hseg t ht
    exact ⟨⟨⟨h.1, hSO ⟨t, ht, rfl⟩⟩, h.1, hinjd t ht⟩, h.2⟩
  · obtain ⟨⟨⟨hg, hN⟩, -⟩, -⟩ := hp
    have hN' : 0 < ‖N p‖ ^ 2 := by
      have : N p ≠ 0 := hN
      positivity
    show ‖√(g p / ‖N p‖ ^ 2) • N p‖ ^ 2 = g p
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_pos hg hN').le,
      div_mul_cancel₀ _ hN'.ne']
  · rw [(hder a ha).fderiv, hwe, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    have hθa : θ a = α := by simp [θ]
    simp [pr, B, hθa]

end Canon.BridgeSphere

end
