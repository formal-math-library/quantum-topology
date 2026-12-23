/-
The properties that characterise the Conley–Zehnder index.
-/
import Canon.Lemmas.Manifold3.ConleyZehnder.Arcs

/-!
# The characterisation of the Conley–Zehnder index

The Conley–Zehnder index is the only integer function of nondegenerate arcs that is constant
along homotopies, grows by twice the degree when a loop is multiplied in, changes its sign for the
inverse arc and is one on half a turn.

## Main definitions

* `Manifold3.IsConleyZehnder T μ`: the four properties, for arcs on `[0, T]`.

## Main results

* `Manifold3.isConleyZehnder_conleyZehnderIndex`, `Manifold3.IsConleyZehnder.eq`
* `Manifold3.IsNondegenerateArc.even_conleyZehnderIndex_iff`: the parity of the index.
-/

open Set Complex ComplexConjugate Topology Filter Real

noncomputable section

namespace Manifold3

variable {Φ L : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} {μ : (ℝ → ℂ →L[ℝ] ℂ) → ℤ}

/-- The four properties that characterise the index of nondegenerate arcs on `[0, T]`. -/
structure IsConleyZehnder (T : ℝ) (μ : (ℝ → ℂ →L[ℝ] ℂ) → ℤ) : Prop where
  /-- It is constant along homotopies of nondegenerate arcs. -/
  homotopy : ∀ Ψ : ℝ → ℝ → ℂ →L[ℝ] ℂ,
    ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerateArc (Ψ s) T) → μ (Ψ 0) = μ (Ψ 1)
  /-- A loop adds twice its degree. -/
  loop : ∀ Φ L m, IsNondegenerateArc Φ T → IsLoopOfDegree L T m →
    μ (fun t => (L t).comp (Φ t)) = μ Φ + 2 * m
  /-- The arc of the inverse maps has the opposite value. -/
  inverse : ∀ Φ Ψ, IsNondegenerateArc Φ T →
    (∀ t ∈ Icc 0 T, (Ψ t).comp (Φ t) = ContinuousLinearMap.id ℝ ℂ) → μ Ψ = -μ Φ
  /-- Half a turn at constant speed has the value one. -/
  halfTurn : μ (fun t => exp ((π * t / T : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) = 1

/-- The Conley–Zehnder index has the four properties. -/
theorem isConleyZehnder_conleyZehnderIndex (hT : 0 < T) :
    IsConleyZehnder T fun Φ => conleyZehnderIndex Φ T where
  homotopy _ hc h := conleyZehnderIndex_eq_of_homotopy hT.le hc h
  loop _ _ _ h hL := conleyZehnderIndex_loop_comp h hT.le hL
  inverse _ _ h hΨ := conleyZehnderIndex_inverse h hT.le hΨ
  halfTurn := by
    refine conleyZehnderIndex_eq_two_mul_add_one (k := 0) fun v hv => ?_
    have hv0 := ne_zero_of_norm_eq_one hv
    rw [turns_eq hT.le (φ := fun t => π * t / T + arg v) (by fun_prop) fun t _ =>
      ⟨‖v‖, norm_pos_iff.2 hv0, ?_⟩]
    · have : (π * T / T + arg v - (π * 0 / T + arg v)) / (2 * π) = 1 / 2 := by
        field_simp
        ring
      rw [this]
      norm_num
    · nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I v]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring

/-- The plane linear map `z ↦ a z + b z̄`. -/
def pairMap (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (conjCLE : ℂ →L[ℝ] ℂ)

theorem pairMap_apply (a b z : ℂ) : pairMap a b z = a * z + b * conj z := by
  simp [pairMap]

theorem pairMap_zero (a : ℂ) : pairMap a 0 = a • ContinuousLinearMap.id ℝ ℂ :=
  ContinuousLinearMap.ext fun z => by simp [pairMap_apply]

/-- Every plane linear map has this form. -/
theorem pairMap_eq (A : ℂ →L[ℝ] ℂ) :
    pairMap ((A 1 - I * A I) / 2) ((A 1 + I * A I) / 2) = A := by
  refine ContinuousLinearMap.ext fun z => ?_
  have e : A z = z.re * A 1 + z.im * A I := by
    rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [pairMap_apply, e]
  nth_rw 1 2 [← Complex.re_add_im z]
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (-(z.im : ℂ) * A I) * Complex.I_sq

theorem det_pairMap (a b : ℂ) : (pairMap a b).det = normSq a - normSq b := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, pairMap_apply, normSq_apply]
  ring

theorem continuousOn_pairMap {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X → ℂ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun x => pairMap (a x) (b x)) S :=
  (ha.smul continuousOn_const).add (hb.smul continuousOn_const)

/-- A map `z ↦ a z + b z̄` of determinant one has the eigenvalue one exactly when `a` has real
part one. -/
theorem pairMap_moves_iff {a b : ℂ} (h : normSq a - normSq b = 1) :
    (∀ v, pairMap a b v = v → v = 0) ↔ a.re ≠ 1 := by
  have e : normSq (a - 1) - normSq b = 2 - 2 * a.re := by
    rw [normSq_sub]
    simp
    linarith
  refine ⟨fun hv h1 => ?_, fun h1 v hv => ?_⟩
  · have hdet : LinearMap.det (pairMap (a - 1) b : ℂ →ₗ[ℝ] ℂ) = 0 := by
      rw [← ContinuousLinearMap.det, det_pairMap, e, h1]
      norm_num
    obtain ⟨v, hv', hv0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
    refine hv0 (hv v ?_)
    have : pairMap (a - 1) b v = 0 := hv'
    rw [pairMap_apply] at this ⊢
    linear_combination this
  · by_contra hv0
    rw [pairMap_apply] at hv
    have h2 : normSq (a - 1) * normSq v = normSq b * normSq v := by
      rw [← normSq_mul, show (a - 1) * v = -(b * conj v) by linear_combination hv, normSq_neg,
        normSq_mul, normSq_conj]
    have := mul_right_cancel₀ (fun h0 => hv0 (normSq_eq_zero.1 h0)) h2
    exact h1 (by linarith)

/-- The arc with the angles `θ t` and the conjugate parts `b t`. -/
def polarArc (θ : ℝ → ℝ) (b : ℝ → ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  pairMap (√(1 + normSq (b t)) * exp (θ t * I)) (b t)

theorem polar_re (x θ : ℝ) : ((x : ℂ) * exp (θ * I)).re = x * Real.cos θ := by
  simp [Complex.exp_re]

theorem continuousOn_polarArc {S : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ} {B : ℝ × ℝ → ℂ}
    (hΘ : ContinuousOn Θ S) (hB : ContinuousOn B S) :
    ContinuousOn (fun p : ℝ × ℝ => polarArc (fun t => Θ (p.1, t)) (fun t => B (p.1, t)) p.2) S :=
  continuousOn_pairMap (ContinuousOn.mul (continuous_ofReal.comp_continuousOn
    (continuousOn_const.add (continuous_normSq.comp_continuousOn hB)).sqrt)
    (continuous_exp.comp_continuousOn
      ((continuous_ofReal.comp_continuousOn hΘ).mul continuousOn_const))) hB

theorem isNondegenerateArc_polarArc {θ : ℝ → ℝ} {b : ℝ → ℂ} (hθ : ContinuousOn θ (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hθ0 : θ 0 = 0) (hb0 : b 0 = 0)
    (hne : √(1 + normSq (b T)) * Real.cos (θ T) ≠ 1) : IsNondegenerateArc (polarArc θ b) T := by
  have hdet : ∀ t, normSq (√(1 + normSq (b t)) * exp (θ t * I)) - normSq (b t) = 1 := fun t => by
    have h : 0 ≤ 1 + normSq (b t) := add_nonneg zero_le_one (normSq_nonneg _)
    rw [normSq_mul, normSq_ofReal, Real.mul_self_sqrt h, normSq_eq_norm_sq (Complex.exp _),
      Complex.norm_exp_ofReal_mul_I]
    ring
  refine ⟨?_, fun t _ => by rw [polarArc, det_pairMap, hdet], ?_, (pairMap_moves_iff (hdet T)).2
    (by rwa [polar_re])⟩
  · exact continuousOn_pairMap (ContinuousOn.mul (continuous_ofReal.comp_continuousOn
      (continuousOn_const.add (continuous_normSq.comp_continuousOn hb)).sqrt)
      (continuous_exp.comp_continuousOn
        ((continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const))) hb
  · simp [polarArc, hθ0, hb0, pairMap_zero]

/-- A nondegenerate arc agrees with an arc given by angles and conjugate parts. -/
theorem IsNondegenerateArc.exists_polarArc (h : IsNondegenerateArc Φ T) (hT : 0 ≤ T) :
    ∃ (θ : ℝ → ℝ) (b : ℝ → ℂ), ContinuousOn θ (Icc 0 T) ∧ ContinuousOn b (Icc 0 T) ∧ θ 0 = 0 ∧
      b 0 = 0 ∧ √(1 + normSq (b T)) * Real.cos (θ T) ≠ 1 ∧ EqOn Φ (polarArc θ b) (Icc 0 T) := by
  set a : ℝ → ℂ := fun t => (Φ t 1 - I * Φ t I) / 2 with ha
  set b : ℝ → ℂ := fun t => (Φ t 1 + I * Φ t I) / 2 with hb
  have e : ∀ t, pairMap (a t) (b t) = Φ t := fun t => pairMap_eq _
  have hc : ∀ v, ContinuousOn (fun t => Φ t v) (Icc 0 T) := fun v =>
    h.continuousOn.clm_apply continuousOn_const
  have hac : ContinuousOn a (Icc 0 T) :=
    ((hc 1).sub (continuousOn_const.mul (hc I))).div_const _
  have hbc : ContinuousOn b (Icc 0 T) :=
    ((hc 1).add (continuousOn_const.mul (hc I))).div_const _
  have hdet : ∀ t ∈ Icc 0 T, normSq (a t) - normSq (b t) = 1 := fun t ht => by
    rw [← det_pairMap, e, h.det_eq_one t ht]
  have ha0 : a 0 = 1 := by
    simp only [ha, h.apply_zero, ContinuousLinearMap.id_apply, Complex.I_mul_I]
    norm_num
  have hb0 : b 0 = 0 := by
    simp only [hb, h.apply_zero, ContinuousLinearMap.id_apply, Complex.I_mul_I]
    norm_num
  have hne : ∀ t ∈ Icc 0 T, a t ≠ 0 := fun t ht h0 => by
    have := hdet t ht
    rw [h0, map_zero] at this
    linarith [normSq_nonneg (b t)]
  obtain ⟨φ, hφ, eφ⟩ := exists_argument (Φ := fun t => pairMap (a t) 0) (v := 1) hT
    (continuousOn_pairMap hac continuousOn_const) fun t ht => by
      simpa [pairMap_apply] using hne t ht
  have eφ' : ∀ t ∈ Icc 0 T, ∃ r : ℝ, 0 < r ∧ a t = r * exp (φ t * I) := fun t ht => by
    simpa [pairMap_apply] using eφ t ht
  have hφ0 : exp (φ 0 * I) = 1 := by
    obtain ⟨r, hr, er⟩ := eφ' 0 (left_mem_Icc.2 hT)
    have := exp_eq_exp_of_mul_eq_mul (a := φ 0) (b := 0) hr one_pos (by rw [← er, ha0]; simp)
    simpa using this
  have key : ∀ t ∈ Icc 0 T, a t = √(1 + normSq (b t)) * exp ((φ t - φ 0 : ℝ) * I) := fun t ht => by
    obtain ⟨r, hr, er⟩ := eφ' t ht
    have hr' : √(1 + normSq (b t)) = r := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hr]
      have := hdet t ht
      rw [er, normSq_mul, normSq_ofReal, normSq_eq_norm_sq (Complex.exp _),
        Complex.norm_exp_ofReal_mul_I] at this
      linarith
    rw [hr', Complex.ofReal_sub, sub_mul, Complex.exp_sub, hφ0, div_one, er]
  refine ⟨fun t => φ t - φ 0, b, hφ.sub continuousOn_const, hbc, sub_self _, hb0, ?_,
    fun t ht => ?_⟩
  · have hT' : T ∈ Icc 0 T := right_mem_Icc.2 hT
    rw [← polar_re, ← key T hT']
    exact (pairMap_moves_iff (hdet T hT')).1 (by rw [e]; exact h.eq_zero)
  · rw [polarArc, ← key t ht, e]

/-- The loop of `k` full turns at constant speed. -/
def turnLoop (T : ℝ) (k : ℤ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  exp ((2 * π * k * t / T : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ

theorem isLoopOfDegree_turnLoop (hT : 0 < T) (k : ℤ) : IsLoopOfDegree (turnLoop T k) T k where
  continuousOn := by
    unfold turnLoop
    fun_prop
  det_eq_one t _ := by
    have : turnLoop T k t = pairMap (exp ((2 * π * k * t / T : ℝ) * I)) 0 := by
      rw [turnLoop, pairMap_zero]
    rw [this, det_pairMap, normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  apply_zero := by simp [turnLoop]
  apply_end := by
    have : exp ((2 * π * k * T / T : ℝ) * I) = 1 := by
      rw [mul_div_cancel_right₀ _ hT.ne', ← Complex.exp_int_mul_two_pi_mul_I k]
      congr 1
      push_cast
      ring
    rw [turnLoop, this, one_smul]
  exists_argument := ⟨fun t => 2 * π * k * t / T, by fun_prop,
    fun t _ => ⟨1, one_pos, by simp [turnLoop]⟩, by field_simp; ring⟩

/-- A product of a loop of turns with an arc given by angles. -/
theorem turnLoop_comp_polarArc (k : ℤ) (θ : ℝ → ℝ) (b : ℝ → ℂ) (t : ℝ) :
    (turnLoop T k t).comp (polarArc θ b t) = polarArc (fun t => θ t + 2 * π * k * t / T)
      (fun t => exp ((2 * π * k * t / T : ℝ) * I) * b t) t := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [ContinuousLinearMap.comp_apply, turnLoop, polarArc, polarArc, smul_apply,
    ContinuousLinearMap.id_apply, pairMap_apply, pairMap_apply, normSq_mul,
    normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I, one_pow, one_mul,
    Complex.ofReal_add, add_mul, Complex.exp_add, smul_eq_mul]
  ring

/-- Angles of at most half a turn have larger cosines after shrinking. -/
theorem cos_le_cos_shrink {x s : ℝ} (hx : |x| ≤ π) (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.cos x ≤ Real.cos ((1 - s) * x) := by
  rw [← Real.cos_abs x, ← Real.cos_abs ((1 - s) * x)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hx ?_
  rw [abs_mul, abs_of_nonneg (by linarith [hs.2])]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])

namespace IsConleyZehnder

/-- Only the maps at the times of the arc matter. -/
theorem congr (h : IsConleyZehnder T μ) (hT : 0 ≤ T) {Φ' : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ : IsNondegenerateArc Φ T) (e : EqOn Φ Φ' (Icc 0 T)) : μ Φ = μ Φ' := by
  have hΦ' : IsNondegenerateArc Φ' T :=
    ⟨hΦ.continuousOn.congr e.symm, fun t ht => by rw [← e ht, hΦ.det_eq_one t ht],
      by rw [← e (left_mem_Icc.2 hT), hΦ.apply_zero],
      fun v hv => hΦ.eq_zero v (by rw [e (right_mem_Icc.2 hT), hv])⟩
  have := h.homotopy (fun s => if s = 0 then Φ else Φ')
    ((hΦ.continuousOn.comp continuousOn_snd fun p hp => hp.2).congr fun p hp => ?_) fun s _ => ?_
  · simpa using this
  · split_ifs
    exacts [rfl, (e hp.2).symm]
  · split_ifs
    exacts [hΦ, hΦ']

/-- The homotopy property for arcs given by angles. -/
theorem polarArc_eq (h : IsConleyZehnder T μ) {Θ : ℝ × ℝ → ℝ} {B : ℝ × ℝ → ℂ}
    (hΘ : ContinuousOn Θ (Icc 0 1 ×ˢ Icc 0 T)) (hB : ContinuousOn B (Icc 0 1 ×ˢ Icc 0 T))
    (hΘ0 : ∀ s, Θ (s, 0) = 0) (hB0 : ∀ s, B (s, 0) = 0)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, √(1 + normSq (B (s, T))) * Real.cos (Θ (s, T)) ≠ 1) :
    μ (polarArc (fun t => Θ (0, t)) fun t => B (0, t)) =
      μ (polarArc (fun t => Θ (1, t)) fun t => B (1, t)) :=
  h.homotopy (fun s => polarArc (fun t => Θ (s, t)) fun t => B (s, t))
    (continuousOn_polarArc hΘ hB) fun s hs =>
      isNondegenerateArc_polarArc
        (hΘ.comp (f := fun t => (s, t)) (by fun_prop) fun t ht => ⟨hs, ht⟩)
        (hB.comp (f := fun t => (s, t)) (by fun_prop) fun t ht => ⟨hs, ht⟩) (hΘ0 s) (hB0 s)
        (hne s hs)

/-- An arc without angles has index zero: turning its conjugate part by half a turn leads to the
inverse arc. -/
theorem polarArc_zero (h : IsConleyZehnder T μ) {b : ℝ → ℂ}
    (hb : ContinuousOn b (Icc 0 T)) (hb0 : b 0 = 0) (hbT : b T ≠ 0) :
    μ (polarArc (fun _ => 0) b) = 0 := by
  have hne : √(1 + normSq (b T)) ≠ 1 := fun h1 => by
    rw [Real.sqrt_eq_one] at h1
    exact hbT (normSq_eq_zero.1 (by linarith))
  have h1 := h.polarArc_eq (Θ := fun _ => 0) (B := fun p => exp ((π * p.1 : ℝ) * I) * b p.2)
    continuousOn_const (ContinuousOn.mul (by fun_prop) (hb.comp continuousOn_snd fun p hp => hp.2))
    (fun _ => rfl) (fun s => by simp [hb0]) fun s hs => by
      rw [normSq_mul, normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
      simpa using hne
  have h2 := h.inverse (polarArc (fun _ => 0) b) (polarArc (fun _ => 0) fun t => -b t)
    (isNondegenerateArc_polarArc continuousOn_const hb rfl hb0 (by simpa using hne)) fun t _ => by
      refine ContinuousLinearMap.ext fun z => ?_
      have e : ((√(1 + normSq (b t)) : ℝ) : ℂ) * √(1 + normSq (b t)) = 1 + b t * conj (b t) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (add_nonneg zero_le_one (normSq_nonneg _)),
          Complex.mul_conj]
        push_cast
        rfl
      rw [ContinuousLinearMap.comp_apply, polarArc, polarArc, pairMap_apply, pairMap_apply,
        ContinuousLinearMap.id_apply, normSq_neg]
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_conj]
      linear_combination z * e
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one,
    Complex.exp_pi_mul_I, neg_one_mul] at h1
  have h3 : μ (polarArc (fun _ => 0) b) = -μ (polarArc (fun _ => 0) b) := h1.trans h2
  omega

/-- An arc whose last map has trace more than two has twice the nearest number of turns as its
index. -/
theorem polarArc_of_one_lt (h : IsConleyZehnder T μ) (hT : 0 < T) {θ : ℝ → ℝ} {b : ℝ → ℂ}
    (hθ : ContinuousOn θ (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) (hθ0 : θ 0 = 0) (hb0 : b 0 = 0)
    (hlt : 1 < √(1 + normSq (b T)) * Real.cos (θ T)) :
    μ (polarArc θ b) = 2 * round (θ T / (2 * π)) := by
  set k := round (θ T / (2 * π)) with hk
  have hloop := h.loop _ _ _ (isNondegenerateArc_polarArc hθ hb hθ0 hb0 hlt.ne')
    (isLoopOfDegree_turnLoop hT (-k))
  simp only [turnLoop_comp_polarArc] at hloop
  have hnorm : ∀ t, normSq (exp ((2 * π * (-k : ℤ) * t / T : ℝ) * I) * b t) = normSq (b t) :=
    fun t => by
      rw [normSq_mul, normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I, one_pow,
        one_mul]
  have hhom := h.polarArc_eq
    (Θ := fun p => (1 - p.1) * (θ p.2 + 2 * π * (-k : ℤ) * p.2 / T))
    (B := fun p => exp ((2 * π * (-k : ℤ) * p.2 / T : ℝ) * I) * b p.2)
    (ContinuousOn.mul (by fun_prop)
      ((hθ.comp continuousOn_snd fun p hp => hp.2).add (by fun_prop)))
    (ContinuousOn.mul (by fun_prop) (hb.comp continuousOn_snd fun p hp => hp.2))
    (fun s => by simp [hθ0]) (fun s => by simp [hb0]) fun s hs => by
      have hx : |θ T + 2 * π * (-k : ℤ) * T / T| ≤ π := by
        have h1 := abs_sub_round (θ T / (2 * π))
        have h2 : θ T + 2 * π * (-k : ℤ) * T / T = 2 * π * (θ T / (2 * π) - k) := by
          field_simp
          push_cast
          ring
        rw [h2, abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      have h1 := cos_le_cos_shrink hx hs
      have h2 : Real.cos (θ T + 2 * π * (-k : ℤ) * T / T) = Real.cos (θ T) := by
        rw [mul_div_cancel_right₀ _ hT.ne', mul_comm (2 * π), Real.cos_add_int_mul_two_pi]
      rw [hnorm]
      rw [h2] at h1
      exact (hlt.trans_le (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))).ne'
  have hzero := h.polarArc_zero (b := fun t => exp ((2 * π * (-k : ℤ) * t / T : ℝ) * I) * b t)
    (ContinuousOn.mul (by fun_prop) hb) (by simp [hb0]) (mul_ne_zero (Complex.exp_ne_zero _) ?_)
  · simp only [sub_zero, one_mul, sub_self, zero_mul] at hhom
    have e := hloop.symm.trans (hhom.trans hzero)
    omega
  · intro h0
    rw [h0, map_zero, add_zero, Real.sqrt_one, one_mul] at hlt
    exact hlt.not_ge (Real.cos_le_one _)

/-- An arc whose last map has trace less than two has the number of turns, rounded down, twice
and one more as its index. -/
theorem polarArc_of_lt_one (h : IsConleyZehnder T μ) (hT : 0 < T) {θ : ℝ → ℝ} {b : ℝ → ℂ}
    (hθ : ContinuousOn θ (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) (hθ0 : θ 0 = 0) (hb0 : b 0 = 0)
    (hlt : √(1 + normSq (b T)) * Real.cos (θ T) < 1) :
    μ (polarArc θ b) = 2 * ⌊θ T / (2 * π)⌋ + 1 := by
  set k := ⌊θ T / (2 * π)⌋ with hk
  have hhalf : (fun t => exp ((π * t / T : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) =
      polarArc (fun t => π * t / T) fun _ => 0 := by
    funext t
    simp [polarArc, pairMap_zero]
  have hloop := h.loop _ _ _ (isNondegenerateArc_polarArc (T := T) (θ := fun t => π * t / T)
    (b := fun _ => 0) (by fun_prop) continuousOn_const (by simp) rfl (by
      rw [mul_div_cancel_right₀ _ hT.ne']; norm_num)) (isLoopOfDegree_turnLoop hT k)
  rw [← hhalf, h.halfTurn, hhalf] at hloop
  simp only [turnLoop_comp_polarArc] at hloop
  have hhom := h.polarArc_eq
    (Θ := fun p => (1 - p.1) * θ p.2 + p.1 * (π * p.2 / T + 2 * π * k * p.2 / T))
    (B := fun p => ((1 - p.1 : ℝ) : ℂ) * b p.2)
    (ContinuousOn.add (ContinuousOn.mul (by fun_prop)
      (hθ.comp continuousOn_snd fun p hp => hp.2)) (by fun_prop))
    (ContinuousOn.mul (by fun_prop) (hb.comp continuousOn_snd fun p hp => hp.2))
    (fun s => by simp [hθ0]) (fun s => by simp [hb0]) fun s hs => by
      set x := θ T - k * (2 * π) - π with hx
      have hx' : |x| ≤ π := by
        have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (θ T / (2 * π)))
        have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (θ T / (2 * π)))
        rw [← hk] at h1 h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h1 := cos_le_cos_shrink hx' hs
      have h2 : ∀ y, Real.cos (y + π + k * (2 * π)) = -Real.cos y := fun y => by
        rw [Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
      have h3 : Real.cos (θ T) = -Real.cos x := by
        rw [← h2, hx]
        congr 1
        ring
      have h4 : (1 - s) * θ T + s * (π * T / T + 2 * π * k * T / T) =
          (1 - s) * x + π + k * (2 * π) := by
        rw [mul_div_cancel_right₀ _ hT.ne', mul_div_cancel_right₀ _ hT.ne', hx]
        ring
      have h5 : normSq (((1 - s : ℝ) : ℂ) * b T) ≤ normSq (b T) := by
        rw [normSq_mul, normSq_ofReal]
        exact mul_le_of_le_one_left (normSq_nonneg _) (by nlinarith [hs.1, hs.2])
      refine ne_of_lt ?_
      rw [h4, h2]
      rcases le_or_gt (-Real.cos ((1 - s) * x)) 0 with h6 | h6
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h6).trans_lt one_pos
      · refine lt_of_le_of_lt (mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ h6.le (Real.sqrt_nonneg _)) hlt
        · linarith
        · linarith
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, Complex.ofReal_one,
    Complex.ofReal_zero, mul_zero] at hhom hloop
  exact hhom.trans (hloop.trans (add_comm _ _))

/-- The four properties determine the index of every nondegenerate arc. -/
theorem eq (h : IsConleyZehnder T μ) (hT : 0 < T) (hΦ : IsNondegenerateArc Φ T) :
    μ Φ = conleyZehnderIndex Φ T := by
  obtain ⟨θ, b, hθ, hb, hθ0, hb0, hne, e⟩ := hΦ.exists_polarArc hT.le
  have h' := isConleyZehnder_conleyZehnderIndex hT
  have h1 := h'.congr hT.le hΦ e
  rw [h.congr hT.le hΦ e]
  rcases hne.lt_or_gt with hlt | hlt
  · rw [h.polarArc_of_lt_one hT hθ hb hθ0 hb0 hlt]
    exact (h1.trans (h'.polarArc_of_lt_one hT hθ hb hθ0 hb0 hlt)).symm
  · rw [h.polarArc_of_one_lt hT hθ hb hθ0 hb0 hlt]
    exact (h1.trans (h'.polarArc_of_one_lt hT hθ hb hθ0 hb0 hlt)).symm

end IsConleyZehnder

/-- The index is even exactly when the last map minus the identity has negative determinant. -/
theorem IsNondegenerateArc.even_conleyZehnderIndex_iff (h : IsNondegenerateArc Φ T) (hT : 0 < T) :
    Even (conleyZehnderIndex Φ T) ↔ (Φ T - ContinuousLinearMap.id ℝ ℂ).det < 0 := by
  obtain ⟨θ, b, hθ, hb, hθ0, hb0, hne, e⟩ := h.exists_polarArc hT.le
  have h' := isConleyZehnder_conleyZehnderIndex hT
  have hdet : (Φ T - ContinuousLinearMap.id ℝ ℂ).det =
      2 - 2 * (√(1 + normSq (b T)) * Real.cos (θ T)) := by
    have e1 : Φ T - ContinuousLinearMap.id ℝ ℂ =
        pairMap (√(1 + normSq (b T)) * exp (θ T * I) - 1) (b T) := by
      rw [e (right_mem_Icc.2 hT.le)]
      refine ContinuousLinearMap.ext fun z => ?_
      rw [sub_apply, polarArc, pairMap_apply, pairMap_apply,
        ContinuousLinearMap.id_apply]
      ring
    rw [e1, det_pairMap, normSq_sub, normSq_mul, normSq_ofReal,
      Real.mul_self_sqrt (add_nonneg zero_le_one (normSq_nonneg _)),
      normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I, map_one, map_one, mul_one,
      polar_re]
    ring
  rw [h'.congr hT.le h e, hdet]
  rcases hne.lt_or_gt with hlt | hlt
  · rw [h'.polarArc_of_lt_one hT hθ hb hθ0 hb0 hlt]
    exact iff_of_false (Int.not_even_two_mul_add_one _) (by linarith)
  · rw [h'.polarArc_of_one_lt hT hθ hb hθ0 hb0 hlt]
    exact iff_of_true (even_two_mul _) (by linarith)

end Manifold3

end
