/-
Turns of the vectors moved by a path of plane linear maps.
-/
import Canon.Manifold3.ConleyZehnder
import Canon.Lemmas.GoldmanTuraev.RotationNumber
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Turns and the Conley–Zehnder index

The turns are read from any continuous argument, two directions turn by amounts less than one
half apart, and this gives the two cases of the Conley–Zehnder index.

## Main results

* `Manifold3.turns_eq`, `Manifold3.turns_exp_mul`, `Manifold3.abs_turns_sub_turns_lt`
* `Manifold3.conleyZehnderIndex_eq_two_mul`, `Manifold3.conleyZehnderIndex_eq_two_mul_add_one`
-/

open Set Complex ComplexConjugate Real

noncomputable section

namespace Manifold3

variable {Φ : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} {v : ℂ}

/-- The cross product of two plane vectors. -/
def cross (z w : ℂ) : ℝ := (conj z * w).im

theorem cross_eq (z w : ℂ) : cross z w = z.re * w.im - z.im * w.re := by
  simp [cross, Complex.mul_im]; ring

theorem cross_exp (r s a b : ℝ) :
    cross ((r : ℂ) * exp (a * I)) ((s : ℂ) * exp (b * I)) = r * s * Real.sin (b - a) := by
  simp [cross_eq, Complex.exp_re, Complex.exp_im, Real.sin_sub]
  ring

/-- A linear map multiplies cross products by its determinant. -/
theorem cross_map (A : ℂ →ₗ[ℝ] ℂ) (x y : ℂ) :
    cross (A x) (A y) = LinearMap.det A * cross x y := by
  have e : ∀ z : ℂ, A z = z.re • A 1 + z.im • A I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [← LinearMap.det_toMatrix Complex.basisOneI A, Matrix.det_fin_two, e x, e y]
  simp [cross_eq, LinearMap.toMatrix_apply]
  ring

/-- The turns from any continuous argument. -/
theorem turns_eq (hT : 0 ≤ T) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, ∃ r : ℝ, 0 < r ∧ Φ t v = (r : ℂ) * exp (φ t * I)) :
    turns Φ T v = (φ T - φ 0) / (2 * π) := by
  have key : ∀ t ∈ Icc 0 T, (!₂[(Φ t v).re, (Φ t v).im] : EuclideanSpace ℝ (Fin 2)) =
      ‖(!₂[(Φ t v).re, (Φ t v).im] : EuclideanSpace ℝ (Fin 2))‖ •
        !₂[Real.cos (φ t), Real.sin (φ t)] ∧
      (!₂[(Φ t v).re, (Φ t v).im] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun t ht => by
    obtain ⟨r, hr, e⟩ := h t ht
    refine GoldmanTuraev.eq_norm_smul_of_pos hr ?_
    ext i
    fin_cases i <;> simp [e, Complex.exp_re, Complex.exp_im]
  exact GoldmanTuraev.rotationNumber_eq hT (fun t ht => (key t ht).2)
    ⟨hφ, fun t ht => (key t ht).1⟩

/-- A nonvanishing image has a continuous argument. -/
theorem exists_argument (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, Φ t v ≠ 0) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∃ r : ℝ, 0 < r ∧ Φ t v = (r : ℂ) * exp (φ t * I) := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[(Φ t v).re, (Φ t v).im]
  have hne' : ∀ t ∈ Icc 0 T, f t ≠ 0 := fun t ht h0 => hne t ht <| Complex.ext
    (by simpa [f] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0)
    (by simpa [f] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0)
  have hv : ContinuousOn (fun t => Φ t v) (Icc 0 T) := hc.clm_apply continuousOn_const
  have hf : ContinuousOn f (Icc 0 T) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp_continuousOn hv
    · exact Complex.continuous_im.comp_continuousOn hv
  obtain ⟨φ, hφ, e⟩ := GoldmanTuraev.exists_isAngleOn hT hf hne'
  refine ⟨φ, hφ, fun t ht => ⟨‖f t‖, norm_pos_iff.2 (hne' t ht), ?_⟩⟩
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) (e t ht)
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) (e t ht)
  apply Complex.ext
  · simpa [f, Complex.exp_re, Complex.exp_im] using e0
  · simpa [f, Complex.exp_re, Complex.exp_im] using e1

/-- A real multiple of a vector turns like the vector. -/
theorem turns_smul (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, Φ t v ≠ 0) {c : ℝ} (hc0 : c ≠ 0) :
    turns Φ T (c • v) = turns Φ T v := by
  obtain ⟨φ, hφ, e⟩ := exists_argument hT hc hne
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · rw [turns_eq hT (φ := fun t => φ t + π) (hφ.add continuousOn_const) fun t ht => ?_,
      turns_eq hT hφ e]
    · ring
    obtain ⟨r, hr, he⟩ := e t ht
    refine ⟨-c * r, mul_pos (neg_pos.2 hneg) hr, ?_⟩
    rw [map_smul, he, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.real_smul]
    push_cast
    ring
  · rw [turns_eq hT hφ fun t ht => ?_, turns_eq hT hφ e]
    obtain ⟨r, hr, he⟩ := e t ht
    refine ⟨c * r, mul_pos hpos hr, ?_⟩
    rw [map_smul, he, Complex.real_smul]
    push_cast
    ring

/-- Two directions turn by amounts less than one half apart. -/
theorem abs_turns_sub_turns_lt (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t)) {w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    |turns Φ T v - turns Φ T w| < 1 / 2 := by
  have hne : ∀ {z : ℂ}, z ≠ 0 → ∀ t ∈ Icc 0 T, Φ t z ≠ 0 := fun hz t ht h0 =>
    hz (hinj t ht (h0.trans (map_zero _).symm))
  by_cases hdep : ∃ c : ℝ, w = c • v
  · obtain ⟨c, rfl⟩ := hdep
    rw [turns_smul hT hc (hne hv) fun h0 => hw (by simp [h0])]
    norm_num
  obtain ⟨φ, hφ, eφ⟩ := exists_argument hT hc (hne hv)
  obtain ⟨ψ, hψ, eψ⟩ := exists_argument hT hc (hne hw)
  set g := fun t => φ t - ψ t with hg
  have gc : ContinuousOn g (Icc 0 T) := hφ.sub hψ
  have hno : ∀ t ∈ Icc 0 T, Real.sin (g t) ≠ 0 := fun t ht h0 => by
    obtain ⟨r, hr, er⟩ := eφ t ht
    obtain ⟨s, hs, es⟩ := eψ t ht
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    refine hdep ⟨s / r * (-1) ^ n, hinj t ht ?_⟩
    have hexp : exp (φ t * I) = (((-1 : ℝ) ^ n : ℝ) : ℂ) * exp (ψ t * I) := by
      have : φ t = ψ t + n * π := by simp only [hg] at hn; linarith
      rw [this, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
      congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul,
        Complex.exp_pi_mul_I]
      push_cast
      rfl
    have hu : (((-1 : ℝ) ^ n : ℝ) : ℂ) * (((-1 : ℝ) ^ n : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← mul_zpow]
      norm_num
    have hr' : (r : ℂ) ≠ 0 := mod_cast hr.ne'
    rw [map_smul, es, er, Complex.real_smul, hexp, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp
    rw [sq, hu, mul_one]
  have hbd : |g T - g 0| < π := by
    by_contra hge
    have him := intermediate_value_uIcc (uIcc_of_le hT ▸ gc)
    rw [uIcc_of_le hT] at him
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) * π ∈ uIcc (g 0) (g T) := by
      refine ⟨⌈min (g 0) (g T) / π⌉, ?_, ?_⟩
      · exact (div_le_iff₀ Real.pi_pos).1 (Int.le_ceil _)
      · have h2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (min (g 0) (g T) / π))
          Real.pi_pos
        rw [add_mul, div_mul_cancel₀ _ Real.pi_pos.ne', one_mul] at h2
        rcases le_total (g 0) (g T) with h | h
        · rw [min_eq_left h] at h2 ⊢
          rw [max_eq_right h]
          rw [abs_of_nonneg (by linarith)] at hge
          linarith
        · rw [min_eq_right h] at h2 ⊢
          rw [max_eq_left h]
          rw [abs_of_nonpos (by linarith)] at hge
          linarith
    obtain ⟨t, ht, e⟩ := him hn
    exact hno t ht (by rw [e, Real.sin_int_mul_pi])
  rw [turns_eq hT hφ eφ, turns_eq hT hψ eψ, ← sub_div, abs_div, abs_of_pos Real.two_pi_pos,
    div_lt_iff₀ Real.two_pi_pos]
  have : φ T - φ 0 - (ψ T - ψ 0) = g T - g 0 := by simp only [hg]; ring
  rw [this]
  linarith

/-- A rotation added at constant speed adds its turns to those of every vector. -/
theorem turns_exp_mul (hT : 0 < T) (hc : ContinuousOn Φ (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, Φ t v ≠ 0) (m : ℝ) :
    turns (fun t => exp ((2 * π * m * t / T : ℝ) * I) • Φ t) T v = turns Φ T v + m := by
  obtain ⟨φ, hφ, e⟩ := exists_argument hT.le hc hne
  rw [turns_eq hT.le (φ := fun t => φ t + 2 * π * m * t / T)
    (hφ.add (by fun_prop)) fun t ht => ?_, turns_eq hT.le hφ e]
  · field_simp
    ring
  obtain ⟨r, hr, he⟩ := e t ht
  refine ⟨r, hr, ?_⟩
  rw [smul_apply, he, smul_eq_mul, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  ring

/-- If all turns lie strictly between `k` and `k + 1`, the index is `2k + 1`. -/
theorem conleyZehnderIndex_eq_two_mul_add_one {k : ℤ}
    (h : ∀ v : ℂ, ‖v‖ = 1 → turns Φ T v ∈ Ioo (k : ℝ) (k + 1)) :
    conleyZehnderIndex Φ T = 2 * k + 1 := by
  set S := turns Φ T '' Metric.sphere (0 : ℂ) 1 with hS
  have hmem : ∀ x ∈ S, x ∈ Ioo (k : ℝ) (k + 1) := by
    rintro _ ⟨v, hv, rfl⟩
    exact h v (mem_sphere_zero_iff_norm.1 hv)
  have hx : turns Φ T 1 ∈ S := ⟨1, by simp, rfl⟩
  have hlo : BddBelow S := ⟨k, fun x hx => (hmem x hx).1.le⟩
  have hhi : BddAbove S := ⟨k + 1, fun x hx => (hmem x hx).2.le⟩
  have h1 : ⌊sInf S⌋ = k := Int.floor_eq_iff.2
    ⟨le_csInf ⟨_, hx⟩ fun x hx => (hmem x hx).1.le, (csInf_le hlo hx).trans_lt (hmem _ hx).2⟩
  have h2 : ⌈sSup S⌉ = k + 1 := by
    refine Int.ceil_eq_iff.2 ⟨?_, ?_⟩
    · push_cast
      linarith [le_csSup hhi hx, (hmem _ hx).1]
    · exact_mod_cast csSup_le ⟨_, hx⟩ fun x hx => (hmem x hx).2.le
  rw [conleyZehnderIndex, ← hS, h1, h2]
  ring

/-- If a unit vector turns exactly `k` times and the end map has determinant `1` and no
eigenvalue `1`, some unit vectors turn less and others more. -/
theorem exists_turns_lt_lt (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t)) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hdet : LinearMap.det (Φ T : ℂ →ₗ[ℝ] ℂ) = 1) (hnd : ∀ w, Φ T w = w → w = 0)
    {k : ℤ} (hv : ‖v‖ = 1) (hk : turns Φ T v = k) :
    ∃ w₁ w₂ : ℂ, ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧ turns Φ T w₁ < k ∧ k < turns Φ T w₂ := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; norm_num)
  have hne : ∀ {z : ℂ}, z ≠ 0 → ∀ t ∈ Icc 0 T, Φ t z ≠ 0 := fun hz t ht h =>
    hz (hinj t ht (h.trans (map_zero _).symm))
  have hnear : ∀ {w : ℂ}, w ≠ 0 → |turns Φ T w - k| < 1 / 2 := fun hw =>
    hk ▸ abs_turns_sub_turns_lt hT hc hinj hw hv0
  -- the cross product of a vector with its image has the sign of its turning off `k`
  have hturn : ∀ {w : ℂ}, w ≠ 0 → ∃ c : ℝ, 0 < c ∧
      cross w (Φ T w) = c * Real.sin (2 * π * (turns Φ T w - k)) := fun {w} hw => by
    obtain ⟨φ, hφ, e⟩ := exists_argument hT hc (hne hw)
    obtain ⟨r, hr, er⟩ := e 0 (left_mem_Icc.2 hT)
    obtain ⟨s, hs, es⟩ := e T (right_mem_Icc.2 hT)
    refine ⟨r * s, mul_pos hr hs, ?_⟩
    rw [es, show w = (r : ℂ) * exp (φ 0 * I) by simpa [h0] using er, cross_exp,
      ← show w = (r : ℂ) * exp (φ 0 * I) by simpa [h0] using er, turns_eq hT hφ e,
      ← Real.sin_add_int_mul_two_pi (2 * π * ((φ T - φ 0) / (2 * π) - k)) k]
    congr 2
    field_simp
    ring
  have hsign : ∀ {w : ℂ}, w ≠ 0 → cross w (Φ T w) > 0 → (k : ℝ) < turns Φ T w := by
    intro w hw hpos
    obtain ⟨c, hc0, e⟩ := hturn hw
    by_contra hle
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le (by linarith))
      (show -π ≤ 2 * π * (turns Φ T w - k) by nlinarith [abs_lt.1 (hnear hw), Real.pi_pos])
    nlinarith
  have hsign' : ∀ {w : ℂ}, w ≠ 0 → cross w (Φ T w) < 0 → turns Φ T w < k := by
    intro w hw hneg
    obtain ⟨c, hc0, e⟩ := hturn hw
    by_contra hle
    have := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.two_pi_pos.le (show (0 : ℝ) ≤ turns Φ T w - k by linarith))
      (show 2 * π * (turns Φ T w - k) ≤ π by nlinarith [abs_lt.1 (hnear hw), Real.pi_pos])
    nlinarith
  -- the eigenvalue on `v` is positive and not `1`
  obtain ⟨φ, hφ, e⟩ := exists_argument hT hc (hne hv0)
  obtain ⟨r, hr, er⟩ := e 0 (left_mem_Icc.2 hT)
  obtain ⟨s, hs, es⟩ := e T (right_mem_Icc.2 hT)
  have ev : v = (r : ℂ) * exp (φ 0 * I) := by simpa [h0] using er
  have hang : φ T = φ 0 + k * (2 * π) := by
    have := turns_eq hT hφ e
    rw [hk, eq_div_iff Real.two_pi_pos.ne'] at this
    linarith
  set l := s / r with hl
  have hlpos : 0 < l := div_pos hs hr
  have heig : Φ T v = l • v := by
    have hr' : (r : ℂ) ≠ 0 := mod_cast hr.ne'
    rw [Complex.real_smul, es, hang, ev, hl, Complex.ofReal_div]
    have : exp (((φ 0 + k * (2 * π) : ℝ) : ℂ) * I) = exp (φ 0 * I) := by
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this]
    field_simp
  have hl1 : l ≠ 1 := fun h => hv0 (hnd v (by rw [heig, h, one_smul]))
  set u := I * v with hu
  have hvu : cross v u = 1 := by
    have h2 : v.re * v.re + v.im * v.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv]
      norm_num
    simp [cross_eq, hu]
    linarith
  set a := cross v (Φ T u) with ha
  have hdet' : l * a = 1 := by
    have := cross_map (Φ T : ℂ →ₗ[ℝ] ℂ) v u
    rw [hdet, one_mul, hvu, ContinuousLinearMap.coe_coe, heig] at this
    rw [← this, ha]
    simp [cross_eq]
    ring
  -- the cross product of `s v + u` with its image is affine in `s` with slope `a - l`
  have hcross : ∀ s : ℝ, cross (s • v + u) (Φ T (s • v + u)) = s * (a - l) + cross u (Φ T u) := by
    intro s
    rw [map_add, map_smul, heig]
    have e1 : cross u v = -1 := by
      rw [← hvu]; simp [cross_eq]; ring
    simp only [cross_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at e1 ha ⊢
    linear_combination (s * l) * e1 - s * ha
  have hal : a - l ≠ 0 := fun h => hl1 <| by
    have : l * l = 1 := by rw [sub_eq_zero.1 h] at hdet'; exact hdet'
    nlinarith
  have hne0 : ∀ s : ℝ, s • v + u ≠ 0 := fun s h => by
    have : cross v (s • v + u) = 0 := by rw [h]; simp [cross_eq]
    have e : cross v (s • v + u) = cross v u := by simp [cross_eq]; ring
    rw [e, hvu] at this
    exact one_ne_zero this
  have hpick : ∀ c : ℝ, ∃ w, ‖w‖ = 1 ∧ turns Φ T w = turns Φ T (((c - cross u (Φ T u)) / (a - l)) •
      v + u) ∧ cross (((c - cross u (Φ T u)) / (a - l)) • v + u)
        (Φ T (((c - cross u (Φ T u)) / (a - l)) • v + u)) = c := fun c => by
    set w := ((c - cross u (Φ T u)) / (a - l)) • v + u with hw
    refine ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm (hne0 _), turns_smul hT hc (hne (hne0 _))
      (inv_ne_zero (norm_ne_zero_iff.2 (hne0 _))), ?_⟩
    rw [hw, hcross, div_mul_cancel₀ _ hal]
    ring
  obtain ⟨w₁, hw₁, e₁, c₁⟩ := hpick 1
  obtain ⟨w₂, hw₂, e₂, c₂⟩ := hpick (-1)
  exact ⟨w₂, w₁, hw₂, hw₁, e₂ ▸ hsign' (hne0 _) (by rw [c₂]; norm_num),
    e₁ ▸ hsign (hne0 _) (by rw [c₁]; norm_num)⟩

/-- If a unit vector turns exactly `k` times and the end map has determinant `1` and no
eigenvalue `1`, the index is `2k`. -/
theorem conleyZehnderIndex_eq_two_mul (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t)) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hdet : LinearMap.det (Φ T : ℂ →ₗ[ℝ] ℂ) = 1) (hnd : ∀ w, Φ T w = w → w = 0)
    {k : ℤ} (hv : ‖v‖ = 1) (hk : turns Φ T v = k) :
    conleyZehnderIndex Φ T = 2 * k := by
  obtain ⟨w₂, w₁, hw₂, hw₁, hlow, hhigh⟩ := exists_turns_lt_lt hT hc hinj h0 hdet hnd hv hk
  have hv0 : ∀ {w : ℂ}, ‖w‖ = 1 → w ≠ 0 := fun h => norm_ne_zero_iff.1 (by rw [h]; norm_num)
  set S := turns Φ T '' Metric.sphere (0 : ℂ) 1 with hS
  have hmem : ∀ x ∈ S, |x - k| < 1 / 2 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hk ▸ abs_turns_sub_turns_lt hT hc hinj (hv0 (mem_sphere_zero_iff_norm.1 hw)) (hv0 hv)
  have hlo : BddBelow S := ⟨k - 1, fun x hx => by linarith [(abs_lt.1 (hmem x hx)).1]⟩
  have hhi : BddAbove S := ⟨k + 1, fun x hx => by linarith [(abs_lt.1 (hmem x hx)).2]⟩
  have m₁ : turns Φ T w₁ ∈ S := ⟨w₁, mem_sphere_zero_iff_norm.2 hw₁, rfl⟩
  have m₂ : turns Φ T w₂ ∈ S := ⟨w₂, mem_sphere_zero_iff_norm.2 hw₂, rfl⟩
  have f1 : ⌊sInf S⌋ = k - 1 := by
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · push_cast
      exact le_csInf ⟨_, m₁⟩ fun x hx => by linarith [(abs_lt.1 (hmem x hx)).1]
    · push_cast
      linarith [csInf_le hlo m₂]
  have f2 : ⌈sSup S⌉ = k + 1 := by
    refine Int.ceil_eq_iff.2 ⟨?_, ?_⟩
    · push_cast
      linarith [le_csSup hhi m₁]
    · push_cast
      exact csSup_le ⟨_, m₁⟩ fun x hx => by linarith [(abs_lt.1 (hmem x hx)).2]
  rw [conleyZehnderIndex, ← hS, f1, f2]
  ring

end Manifold3

end
