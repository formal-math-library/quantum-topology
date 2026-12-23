/-
The linearised equation along the axis of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaisedHandle

/-!
# The linearised equation along the axis of a handle

The product of the axis of a handle and the line is a holomorphic curve. Its linearised equation has
a wall, and a barrier where the handle is raised.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_axis`: the linearised equation along the axis.
-/

open Complex Filter Manifold Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- Frames along the axis depend only on the field near it. -/
private theorem ExactField.IsAxisFrame.congr {N N' : ExactField (Manifold.Orientation.euclidean 3)}
    {σ t : ℝ} {γ m m' c : ℝ → ℝ} {E : ℝ → ℂ →L[ℝ] ℂ} (A : N.IsAxisFrame σ γ E m c t)
    (hN : N'.frame = N.frame) (h : ∀ᶠ p in 𝓝 (spacePoint (γ t, 0)), N'.form p = N.form p)
    (hm : m' t = m t) : N'.IsAxisFrame σ γ E m' c t := by
  have h1 : N'.field =ᶠ[𝓝 (spacePoint (γ t, 0))] N.field := by
    filter_upwards [h.eventually_nhds] with p hp
    funext k
    rw [N'.field_apply, N.field_apply, extDeriv_congr_of_eventuallyEq hp, hN]
  have h2 : N'.spaceField =ᶠ[𝓝 (spacePoint (γ t, 0))] N.spaceField := by
    filter_upwards [h1] with p hp
    simp only [ExactField.spaceField, ExactField.vector, hp, hN]
    rfl
  have h3 : N'.crossMul (spacePoint (γ t, 0)) = N.crossMul (spacePoint (γ t, 0)) := by
    rw [ExactField.crossMul, ExactField.crossMul, EmbeddedContact.Flat.leftMul_congr
      (fun k => congrFun (congrFun hN k) _) h1.self_of_nhds]
  have h4 : N'.crossDeriv (spacePoint (γ t, 0)) = N.crossDeriv (spacePoint (γ t, 0)) := by
    rw [ExactField.crossDeriv, ExactField.crossDeriv, h2.fderiv_eq]
  exact ⟨A.pos, A.deriv_pos, h1.self_of_nhds ▸ A.dotProduct_self,
    h2.self_of_nhds.trans A.spaceField_apply, A.injective, fun y => h3 ▸ A.crossMul_apply y,
    fun y => by rw [h4, hm, A.crossDeriv_apply]⟩

/-- The frame along the ray. -/
private theorem Handle.isAxisFrame_ray (H : Handle w d) {σ t : ℝ} (hσ : |σ| = 1) {γ m c : ℝ → ℝ}
    {E : ℝ → ℂ →L[ℝ] ℂ} (ht : γ t ∈ Ioo 0 H.tubeLength) (h : ∀ᶠ s in 𝓝 (γ t), H.speed s = 1)
    (hγ : deriv γ t = 1) (hE : ∀ᶠ s in 𝓝 t, ∀ y, E s y = y.re + σ * y.im * I)
    (hm : m t = H.rate (γ t)) (hc : c t = 0) : H.IsAxisFrame σ γ E m c t := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  obtain ⟨h1, h2, -, h3⟩ := H.cross_ray ht h
  have h4 : deriv E t = 0 := by
    have h4 : E =ᶠ[𝓝 t] fun _ => E t := hE.mono fun s hs => ContinuousLinearMap.ext fun y => by
      rw [hs, hE.self_of_nhds]
    rw [h4.deriv_eq, deriv_const]
  have h5 := hE.self_of_nhds
  refine ⟨ht.1, hγ.symm ▸ one_pos, h1, ?_, ?_, fun y => ?_, fun y => ?_⟩
  · rw [H.spaceField_ray ht, h.self_of_nhds, hγ]
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    rw [h5] at hy
    have h6 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ2
    exact Complex.ext (by simpa using congrArg re hy) (by simpa [h6] using congrArg im hy)
  · have h6 : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
    rw [h2, h5, h5, I_mul_re, I_mul_im]
    push_cast
    linear_combination -y.re * I * h6 + σ * y.im * I_mul_I
  · rw [h3, h5, h4, hc, hm, h5]
    simp [Complex.ext_iff]
    ring

/-- Over a compact set the norms of invertible maps are bounded from both sides. -/
private theorem exists_norm_bounds {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set ℝ} (hS : IsCompact S)
    {A : ℝ → V →L[ℝ] W} (hA : Continuous A) (h : ∀ t ∈ S, (A t).IsInvertible) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ S, ∀ v, ‖v‖ ≤ K * ‖A t v‖ ∧ ‖A t v‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn (f := fun t => (A t).inverse) fun t ht =>
    ((h t ht).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      hA.continuousWithinAt
  obtain ⟨K', hK'⟩ := hS.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨max 0 (max K K'), le_max_left _ _, fun t ht v => ⟨?_, ?_⟩⟩
  · refine ((A t).inverse.le_of_opNorm_le ((hK t ht).trans
      ((le_max_left K K').trans (le_max_right _ _))) (A t v)).trans' ?_
    rw [(h t ht).inverse_apply_self]
  · exact (A t).le_of_opNorm_le ((hK' t ht).trans ((le_max_right K K').trans (le_max_right _ _))) v

/-- Lengths in the frame of an exact field, over a compact set. -/
private theorem ExactField.exists_length_bounds
    (N : ExactField (Manifold.Orientation.euclidean 3)) {S : Set ℝ} (hS : IsCompact S)
    {p : ℝ → EuclideanSpace ℝ (Fin 3)} (hp : Continuous p)
    {A : ℝ → ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} (hA : Continuous A)
    (h : ∀ t ∈ S, (A t).IsInvertible) : ∃ K : ℝ, ∀ t ∈ S, ∀ v s (u : Fin 3 → ℝ),
      A t v = (s, N.vector u (p t)) →
        ‖v‖ ^ 2 ≤ K * (s ^ 2 + u ⬝ᵥ u) ∧ s ^ 2 + u ⬝ᵥ u ≤ K * ‖v‖ ^ 2 := by
  have h1 (k : Fin 3) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (N.frame k q : EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_vectorSpace_iff_contDiff.1 (contMDiffOn_univ.1 (N.isFrame.contMDiffOn k))
  let B (t : ℝ) : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (∑ k, (ContinuousLinearMap.proj k).smulRight
      (N.frame k (p t) : EuclideanSpace ℝ (Fin 3)))
  have hB (t : ℝ) (x : ℝ × (Fin 3 → ℝ)) : B t x = (x.1, N.vector x.2 (p t)) := by
    refine Prod.ext rfl ?_
    simp [B, ExactField.vector]
    rfl
  have hBc : Continuous B := (ContinuousLinearMap.prodMapL ℝ ℝ ℝ (Fin 3 → ℝ)
    (EuclideanSpace ℝ (Fin 3))).continuous.comp (continuous_const.prodMk
      (continuous_finsetSum _ fun k _ => (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ)
        (EuclideanSpace ℝ (Fin 3)) (ContinuousLinearMap.proj k)).continuous.comp
          ((h1 k).continuous.comp hp)))
  obtain ⟨K, hK0, hK⟩ := exists_norm_bounds hS hA h
  obtain ⟨L, hL0, hL⟩ := exists_norm_bounds hS hBc fun t ht =>
    let C : (Fin 3 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (N.coord (p t)).symm
    ⟨(ContinuousLinearEquiv.refl ℝ ℝ).prodCongr C.toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x =>
        (congrArg (Prod.mk x.1) (N.coord_symm_apply (p t) x.2)).trans (hB t x).symm⟩
  refine ⟨4 * (K * L) ^ 2, fun t ht v s u hv => ?_⟩
  have h2 := hL t ht (s, u)
  rw [hB t (s, u), ← hv] at h2
  obtain ⟨h3, h4⟩ := hK t ht v
  have h5 (k : Fin 3) : u k ^ 2 ≤ u ⬝ᵥ u := by
    rw [sq]
    exact Finset.single_le_sum (f := fun k => u k * u k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h6 : ‖(s, u)‖ ^ 2 ≤ s ^ 2 + u ⬝ᵥ u :=
    (Real.le_sqrt (norm_nonneg _) (by linarith [sq_nonneg s, sq_nonneg (u 0), h5 0])).1
      (norm_prod_le_iff.2 ⟨Real.abs_le_sqrt (by linarith [sq_nonneg (u 0), h5 0]),
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k =>
          Real.abs_le_sqrt (by linarith [sq_nonneg s, h5 k])⟩)
  have h9 : s ^ 2 + u ⬝ᵥ u ≤ 4 * ‖(s, u)‖ ^ 2 := by
    have h10 (k : Fin 3) : u k ^ 2 ≤ ‖(s, u)‖ ^ 2 :=
      sq_le_sq.2 (((norm_le_pi_norm u k).trans (norm_snd_le (s, u))).trans (le_abs_self _))
    have h11 : s ^ 2 ≤ ‖(s, u)‖ ^ 2 := sq_le_sq.2 ((norm_fst_le (s, u)).trans (le_abs_self _))
    rw [Matrix.vec3_dotProduct]
    linarith [h10 0, h10 1, h10 2]
  have h7 : ‖v‖ ≤ K * L * ‖(s, u)‖ := by
    rw [mul_assoc]
    exact h3.trans (mul_le_mul_of_nonneg_left h2.2 hK0)
  have h8 : ‖(s, u)‖ ≤ K * L * ‖v‖ := by
    rw [mul_comm K, mul_assoc]
    exact h2.1.trans (mul_le_mul_of_nonneg_left h4 hL0)
  have h10 := pow_le_pow_left₀ (norm_nonneg _) h7 2
  have h11 := pow_le_pow_left₀ (norm_nonneg _) h8 2
  rw [mul_pow] at h10 h11
  constructor <;> nlinarith [sq_nonneg (K * L)]

/-- **The axis of a handle**: the linearised equation along the axis has a wall, with a barrier of
any height. The numbers between the neck and the ray do not depend on the barrier, and the path
along the axis does not depend on the sign `σ`, either. -/
theorem Handle.exists_axis (H : Handle w d) (hw : 0 < w) (hd : 0 < d) {a₀ a b : ℝ}
    (ha₀ : 1 ≤ a₀) (ha : a₀ < a) (hab : a < b) (hb : b + 1 ≤ H.tubeLength)
    (hH : ∀ t ≥ a₀, H.speed t = 1) :
    ∃ (T : ℝ) (γ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ γ ∧ (∀ t, 0 < deriv γ t) ∧
      (∀ t ≥ 0, γ t = H.radius t) ∧ (∀ t ≤ -T, γ t = H.tubeLength - 1 / 2 + (t + T)) ∧
      ∀ {σ : ℝ}, |σ| = 1 → ∃ K : ℝ, ∀ H' : Handle w d, H.IsRaised H' a b →
      ∃ (ε : ℝ) (E : ℝ → ℂ →L[ℝ] ℂ) (m c : ℝ → ℝ) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), 0 < ε ∧
        ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ c ∧
        (∀ t ∈ Ico 0 d, m t = 0 ∧ c t = 0 ∧ ∀ y, E t y =
          2 * Real.pi * H.radius t / w * y.re + σ * w / (Real.pi * H.radius t ^ 2) * y.im * I) ∧
        (∀ t ∈ Icc (-T) 0, |m t| ≤ K ∧ |c t| ≤ K) ∧
        (∀ t ≤ -T, m t = H'.rate (γ t) ∧ c t = 0 ∧ ∀ y, E t y = y.re + σ * y.im * I) ∧
        let V : Set ℂ := {z | z.re < d ∧ a₀ < γ z.re}
        let G (x : ℂ × ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
          (x.1.im, spacePoint (γ x.1.re + (E x.1.re x.2).re * I, (E x.1.re x.2).im))
        IsComplexChart H'.isFrame
          (fun _ p => (σ / √(H'.field p ⬝ᵥ H'.field p)) • H'.field p)
          {x | x.1 ∈ V ∧ ‖x.2‖ < ε} G J ∧
        ∀ z ∈ V, (∀ y : ℂ, curveLead J z y = I * y ∧ curveTurn J z y = σ * y ∧
          curveTerm J z y = c z.re * (y - conj y) - m z.re * I * conj y) ∧
          ∀ (x y : ℂ) (u : Fin 3 → ℝ), (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) (x, y) :
            ℝ × EuclideanSpace ℝ (Fin 3)) = (x.im, H'.vector u (G (z, 0)).2) →
            ‖(x, y)‖ ^ 2 ≤ K * (x.im ^ 2 + u ⬝ᵥ u) ∧ x.im ^ 2 + u ⬝ᵥ u ≤ K * ‖(x, y)‖ ^ 2 := by
  have hl : 2 ≤ H.tubeLength := by linarith
  obtain ⟨T, γ, hT, hγ, hγ', hγR, hγT, hγX⟩ := H.exists_axisTime hl
  refine ⟨T, γ, hT, hγ, hγ', hγR, fun t ht => hγT t (by linarith), fun {σ} hσ => ?_⟩
  obtain ⟨E, m, c, hE, hm, hc, h1, h2, h3⟩ :=
    H.exists_isAxisFrame hw hd hσ hl hT hγ hγ' hγR hγT hγX
  have hmono : StrictMono γ := strictMono_of_deriv_pos hγ'
  have hγl (t : ℝ) (ht : -T - 1 / 2 ≤ t) : H.tubeLength - 1 ≤ γ t := by
    have h4 := hmono.monotone ht
    rw [hγT _ (by linarith)] at h4
    linarith
  have hγ1 (t : ℝ) (ht : t < -T + 1 / 2) : deriv γ t = 1 := by
    have h4 : γ =ᶠ[𝓝 t] fun t => H.tubeLength - 1 / 2 + (t + T) :=
      eventually_of_mem (Iio_mem_nhds ht) hγT
    rw [h4.deriv_eq]
    simp
  -- the bounds
  have hB {K K' : ℝ} (hK : K ≤ K') {v : ℂ × ℂ} {r : ℝ} {u : Fin 3 → ℝ}
      (h : ‖v‖ ^ 2 ≤ K * (r ^ 2 + u ⬝ᵥ u) ∧ r ^ 2 + u ⬝ᵥ u ≤ K * ‖v‖ ^ 2) :
      ‖v‖ ^ 2 ≤ K' * (r ^ 2 + u ⬝ᵥ u) ∧ r ^ 2 + u ⬝ᵥ u ≤ K' * ‖v‖ ^ 2 :=
    ⟨h.1.trans (mul_le_mul_of_nonneg_right hK (add_nonneg (sq_nonneg r)
      (Finset.sum_nonneg fun k _ => mul_self_nonneg _))),
      h.2.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))⟩
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := -T) (b := 0)).exists_bound_of_continuousOn
    hm.continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := -T) (b := 0)).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  obtain ⟨K₃, hK₃⟩ : ∃ K : ℝ, ∀ t, t < d → a₀ < γ t → ∀ (x y : ℂ) (u : Fin 3 → ℝ),
      fderiv ℝ (axisMap γ E) (t, 0) (x, y) = (x.im, H.vector u (spacePoint (γ t, 0))) →
        ‖(x, y)‖ ^ 2 ≤ K * (x.im ^ 2 + u ⬝ᵥ u) ∧ x.im ^ 2 + u ⬝ᵥ u ≤ K * ‖(x, y)‖ ^ 2 := by
    have hp : Continuous fun t => spacePoint (γ t, 0) :=
      isBoundedLinearMap_spacePoint.continuous.comp
        ((continuous_ofReal.comp hγ.continuous).prodMk continuous_const)
    obtain ⟨K, hK⟩ := H.exists_length_bounds (isCompact_Icc (a := -T) (b := d)) hp
      (((contDiff_axisMap hγ hE).continuous_fderiv (by simp)).comp
        (continuous_ofReal.prodMk continuous_const))
      fun t ht => (h3 t (by linarith [ht.1])).isInvertible_fderiv (x := (t, 0)) hγ hE
    refine ⟨max K 2, fun t ht hta x y u hu => ?_⟩
    rcases le_or_gt (-T) t with h4 | h4
    · exact hB (le_max_left K 2) (hK t ⟨h4, ht.le⟩ (x, y) x.im u hu)
    · refine hB (le_max_right K 2) ?_
      have h5 : H.vector u (spacePoint (γ t, 0)) = WithLp.toLp 2 u := by
        refine H.vector_eq ?_ u
        have h5 := hγT t (by linarith)
        simp only [spacePoint, ofReal_re, ofReal_im, abs_zero, H.tubeWidth_pos, PiLp.toLp_apply,
          Matrix.cons_val, and_true]
        exact ⟨by linarith, by linarith⟩
      have h6 : u = ![x.re, y.re, σ * y.im] := by
        rw [fderiv_axisMap hγ hE, h5] at hu
        refine (congrArg (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2.ofLp) hu).symm.trans ?_
        funext k
        have h7 := hγ1 t (by linarith)
        fin_cases k <;> simp [spacePoint, crossVector_apply, h7, (h1 t (by linarith)).1]
      have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
      have h7 (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, normSq_apply]
        ring
      have h8 : x.im ^ 2 + u ⬝ᵥ u = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [h6, h7, h7, Matrix.vec3_dotProduct]
        simp
        linear_combination y.im ^ 2 * hσ2
      rw [h8, Prod.norm_def]
      rcases max_cases ‖x‖ ‖y‖ with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;> rw [h9]
      · have h11 := pow_le_pow_left₀ (norm_nonneg _) h10 2
        constructor <;> linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      · have h11 := pow_le_pow_left₀ (norm_nonneg _) h10.le 2
        constructor <;> linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  refine ⟨max (max K₁ K₂) K₃, fun H' h => ?_⟩
  have hr (t : ℝ) (ht : -T - 1 / 2 ≤ t) : H'.rate (γ t) = 0 :=
    (H'.isRayProfile.eq_of_le _ (h.tubeLength_eq ▸ hγl t ht)).2
  let m' (t : ℝ) : ℝ := m t + H'.rate (γ t)
  have hm' (t : ℝ) (ht : -T - 1 / 2 ≤ t) : m' t = m t := by simp [m', hr t ht]
  have hA (t : ℝ) (hta : a₀ < γ t) : H'.IsAxisFrame σ γ E m' c t := by
    rcases lt_or_ge (-T - 1 / 4) t with ht | ht
    · refine (h3 t (by linarith)).congr h.frame_eq ?_ (hm' t (by linarith))
      have h4 : b < spacePoint (γ t, 0) 0 := by
        have h4 := hmono ht
        rw [hγT _ (by linarith)] at h4
        simp [spacePoint]
        linarith
      exact eventually_of_mem
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mem_nhds h4)
          fun p hp => h.form_eq p fun h5 => (h5.2.trans_lt hp).false
    · have h4 : ∀ᶠ s in 𝓝 t, s < -T + 1 / 2 := eventually_lt_nhds (by linarith)
      obtain ⟨-, h5, h6⟩ := h1 t h4.self_of_nhds
      refine H'.isAxisFrame_ray hσ ⟨by linarith, ?_⟩ ?_ (hγ1 t h4.self_of_nhds)
        (h4.mono fun s hs => (h1 s hs).1) (by simp [m', h5]) h6
      · rw [h.tubeLength_eq, hγT t h4.self_of_nhds]
        linarith
      · rw [h.speed_eq]
        exact (eventually_gt_nhds hta).mono fun s hs => hH s hs.le
  have hV : IsOpen {z : ℂ | z.re < d ∧ a₀ < γ z.re} :=
    (isOpen_lt continuous_re continuous_const).inter
      (isOpen_lt continuous_const (hγ.continuous.comp continuous_re))
  obtain ⟨J, hJ, hJ'⟩ := ExactField.exists_isComplexChart_axis (N := H'.toExactField)
    (fun p hp h0 => by simp [H'.eq_zero h0] at hp) hσ hγ hE hV (fun z hz => hA _ hz.2) one_pos
  refine ⟨1, E, m', c, J, one_pos, hE, hm.add (H'.isRayProfile.contDiff_rate.comp hγ), hc,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [hm' t (by linarith [ht.1])]
    exact h2 t ht
  · rw [hm' t (by linarith [ht.1])]
    exact ⟨(hK₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hK₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · obtain ⟨h3, h4, h5⟩ := h1 t (by linarith)
    exact ⟨by simp [m', h4], h5, h3⟩
  intro V G
  have hG : G = axisMap γ E := by
    refine funext fun x => Prod.ext rfl ?_
    change _ = spacePoint (γ x.1.re, 0) + crossVector (E x.1.re x.2)
    rw [crossVector_apply]
    ext k
    fin_cases k <;> simp [G, spacePoint]
  clear_value G
  subst hG
  refine ⟨hJ, fun z hz => ⟨hJ' z hz, fun x y u hu => ?_⟩⟩
  have h4 : (axisMap γ E (z, 0)).2 = spacePoint (γ z.re, 0) := by simp [axisMap]
  rw [mfderiv_axisMap hγ hE, fderiv_axisMap hγ hE, h4, ExactField.vector, h.frame_eq] at hu
  exact hB (le_max_right _ K₃) (hK₃ z.re hz.1 hz.2 x y u ((fderiv_axisMap hγ hE _ _).trans hu))

end SeibergWitten.HeegaardPlug
