/-
The zeros of a solution are near the zeros of the field.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.MaximumPrinciple
import Canon.Lemmas.SeibergWitten.MovingField.Boxes

/-!
# Confinement

Near a surface of zeros of the field the square of the distance from the surface is strictly
plurisubharmonic for the complex structure given by the field. So by the maximum principle the
zeros of a solution that are near the surface are much nearer.

## Main result

* `SeibergWitten.MovingField.exists_confinement`: confinement.
-/

open Complex EmbeddedContact Metric Set
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace SeibergWitten.MovingField

variable {D : ℝ} {V : Set (ℂ × ℂ)} {s t : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

/-- The linear map given by a field. -/
private theorem norm_pair_le (a b : ℂ) (x : ℂ × ℂ) :
    ‖(I * (a * x.1 - 2 * b * conj x.2), I * (a * x.2 + 2 * b * conj x.1))‖ ≤
      (‖a‖ + 2 * ‖b‖) * ‖x‖ := by
  have h1 := mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg b)
  have h4 := mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg b)
  refine max_le ?_ ?_ <;> dsimp only <;> rw [norm_mul, norm_I, one_mul]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_conj, RCLike.norm_ofNat]
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_conj, RCLike.norm_ofNat]
    linarith

/-- The Levi form of the function of the proof at a point. Here `c` and `w` are the field, `y` is
`x` turned by the complex structure, and `cx`, `cy`, `wx`, `wy` are the derivatives of the field. -/
private theorem levi_le {c l δ k N cx cy : ℝ} {m w z b wx wy : ℂ} {x y : ℂ × ℂ}
    (hl : 0 < l) (hlw : l ^ 2 = c ^ 2 + 4 * ‖w‖ ^ 2) (hlN : l ≤ N) (hN : 2 + 4 * ‖m‖ ≤ N)
    (hy1 : l * y.1 = I * (c * x.1 - 2 * w * conj x.2))
    (hy2 : l * y.2 = I * (c * x.2 + 2 * w * conj x.1)) (hδ : δ ≤ 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hz : ‖z‖ ≤ 2) (hb : k * ‖b‖ ≤ 2) (hw : ‖m‖ ≤ 16 * ‖w‖) (hwz : ‖w - m * conj z‖ ≤ δ)
    (hcx : |cx| ≤ δ * ‖x‖) (hcy : |cy| ≤ δ * ‖y‖) (hwx : ‖wx - m * conj x.2‖ ≤ δ * ‖x‖)
    (hwy : ‖wy - m * conj y.2‖ ≤ δ * ‖y‖) (hμ : 34 * k * N + 64 * δ ≤ ‖m‖ ^ 2 / (64 * N)) :
    ‖m‖ ^ 2 / (64 * N) * ‖x‖ ^ 2 ≤ l * (2 * ‖x.2‖ ^ 2 - 2 * k ^ 2 * ‖x.1‖ ^ 2 +
      (2 * ‖y.2‖ ^ 2 - 2 * k ^ 2 * ‖y.1‖ ^ 2)) +
        (2 * (conj z * (I * (cy * x.2 + 2 * wy * conj x.1) -
            I * (cx * y.2 + 2 * wx * conj y.1))).re -
          2 * k ^ 2 * (conj b * (I * (cy * x.1 - 2 * wy * conj x.2) -
            I * (cx * y.1 - 2 * wx * conj y.2))).re) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hwz
  have hN0 : 0 < N := by linarith [norm_nonneg m]
  have x1 := norm_fst_le x
  have x2 := norm_snd_le x
  have y1 := norm_fst_le y
  have y2 := norm_snd_le y
  -- the length of `y`
  have hy : ‖y‖ ≤ 2 * ‖x‖ := by
    have h1 : |c| ≤ l := abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖w‖]) hl.le
    have h2 : 2 * ‖w‖ ≤ l := le_of_sq_le_sq (by linarith [sq_nonneg c]) hl.le
    have h3 : (l : ℂ) • y = (I * (c * x.1 - 2 * w * conj x.2), I * (c * x.2 + 2 * w * conj x.1)) :=
      Prod.ext hy1 hy2
    have h4 := (congrArg norm h3).trans_le (norm_pair_le c w x)
    rw [norm_smul, norm_real, norm_real, Real.norm_of_nonneg hl.le, Real.norm_eq_abs] at h4
    refine le_of_mul_le_mul_left (h4.trans ?_) hl
    calc _ ≤ (l + l) * ‖x‖ := by gcongr
      _ = _ := by ring
  have hxy : ‖x‖ * ‖y‖ ≤ 2 * ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  -- the main term
  set Q := conj y.2 * conj x.1 - conj x.2 * conj y.1
  have h1 : 2 * ‖m‖ ^ 2 / (64 * N) * ‖x‖ ^ 2 ≤ 4 * (I * w * Q).re := by
    have k1 := congrArg conj hy1
    have k2 := congrArg conj hy2
    simp only [map_mul, map_sub, map_add, conj_ofReal, conj_I, conj_conj, map_ofNat] at k1 k2
    have k3 : (l : ℂ) * (I * w * Q) =
        (2 * ‖w‖ ^ 2 * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) : ℝ) := by
      push_cast
      rw [← conj_mul', ← conj_mul', ← conj_mul']
      linear_combination I * w * conj x.1 * k2 - I * w * conj x.2 * k1 -
        2 * w * conj w * (x.1 * conj x.1 + x.2 * conj x.2) * I_sq
    have k4 := congrArg re k3
    rw [re_ofReal_mul, ofReal_re] at k4
    have k5 : ‖x‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
      rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> rw [Prod.norm_def, h] <;>
        linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
    have k6 : ‖m‖ ^ 2 ≤ 256 * ‖w‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg m) hw 2
      linarith
    have k7 : 0 ≤ (I * w * Q).re := by
      refine nonneg_of_mul_nonneg_right ?_ hl
      rw [k4]
      positivity
    have k8 : 2 * ‖w‖ ^ 2 * ‖x‖ ^ 2 ≤ N * (I * w * Q).re := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hlN k7)
      rw [k4]
      gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right k6 (sq_nonneg ‖x‖)
    linarith
  -- the errors
  set e := (wy - m * conj y.2) * conj x.1 - (wx - m * conj x.2) * conj y.1
  set R := I * (conj z * (cy * x.2 - cx * y.2 + 2 * e) - 2 * (w - m * conj z) * Q)
  have h2 : conj z * (I * (cy * x.2 + 2 * wy * conj x.1) - I * (cx * y.2 + 2 * wx * conj y.1)) =
      2 * (I * w * Q) + R := by
    simp only [e, R, Q]
    ring
  have hδxy : δ * (‖x‖ * ‖y‖) ≤ δ * (2 * ‖x‖ ^ 2) := by gcongr
  have hcy' {u : ℂ} (hu : ‖u‖ ≤ ‖x‖) : ‖cy * u‖ ≤ δ * (‖x‖ * ‖y‖) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hcy hu (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hcx' {u : ℂ} (hu : ‖u‖ ≤ ‖y‖) : ‖cx * u‖ ≤ δ * (‖x‖ * ‖y‖) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hcx hu (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : ‖R‖ ≤ 32 * δ * ‖x‖ ^ 2 := by
    have k1 : ‖e‖ ≤ 2 * (δ * (‖x‖ * ‖y‖)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_conj, norm_conj]
      have := mul_le_mul hwy x1 (norm_nonneg _) (by positivity)
      have := mul_le_mul hwx y1 (norm_nonneg _) (by positivity)
      linarith
    have k2 : ‖Q‖ ≤ 2 * (‖x‖ * ‖y‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_conj, norm_conj, norm_conj, norm_conj]
      have := mul_le_mul y2 x1 (norm_nonneg _) (norm_nonneg _)
      have := mul_le_mul x2 y1 (norm_nonneg _) (norm_nonneg _)
      linarith
    have k3 : ‖cy * x.2 - cx * y.2 + 2 * e‖ ≤ 6 * (δ * (‖x‖ * ‖y‖)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, RCLike.norm_ofNat]
      linarith [norm_sub_le (cy * x.2) (cx * y.2), hcy' x2, hcx' y2]
    rw [norm_mul, norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_conj, RCLike.norm_ofNat]
    have k4 := mul_le_mul hz k3 (norm_nonneg _) zero_le_two
    have k5 := mul_le_mul hwz k2 (norm_nonneg _) hδ0
    linarith
  have h4 : k ^ 2 * ‖conj b * (I * (cy * x.1 - 2 * wy * conj x.2) -
      I * (cx * y.1 - 2 * wx * conj y.2))‖ ≤ 12 * k * N * ‖x‖ ^ 2 := by
    have k1 : ‖wy‖ ≤ (‖m‖ + 1) * ‖y‖ := by
      have := norm_le_norm_add_norm_sub (m * conj y.2) wy
      rw [norm_mul, norm_conj, norm_sub_rev] at this
      have := mul_le_mul_of_nonneg_left y2 (norm_nonneg m)
      have := mul_le_mul_of_nonneg_right hδ (norm_nonneg y)
      linarith
    have k2 : ‖wx‖ ≤ (‖m‖ + 1) * ‖x‖ := by
      have := norm_le_norm_add_norm_sub (m * conj x.2) wx
      rw [norm_mul, norm_conj, norm_sub_rev] at this
      have := mul_le_mul_of_nonneg_left x2 (norm_nonneg m)
      have := mul_le_mul_of_nonneg_right hδ (norm_nonneg x)
      linarith
    have k3 : ‖I * (cy * x.1 - 2 * wy * conj x.2) - I * (cx * y.1 - 2 * wx * conj y.2)‖ ≤
        6 * N * ‖x‖ ^ 2 := by
      rw [← mul_sub, norm_mul, norm_I, one_mul]
      refine (norm_sub_le_of_le (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
      have k4 := hcy' x1
      have k5 := hcx' y1
      simp only [norm_mul, norm_conj, RCLike.norm_ofNat] at k4 k5 ⊢
      have k6 := mul_le_mul k1 x2 (norm_nonneg _) (by positivity)
      have k7 := mul_le_mul k2 y2 (norm_nonneg _) (by positivity)
      have k8 := mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ 2 * ‖x‖ ^ 2)
      have k9 := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 4 * (‖m‖ + 1))
      have k10 := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 6 * ‖x‖ ^ 2)
      have k11 : 0 ≤ ‖m‖ * ‖x‖ ^ 2 := by positivity
      linarith
    rw [norm_mul, norm_conj]
    calc _ ≤ k ^ 2 * (‖b‖ * (6 * N * ‖x‖ ^ 2)) := by gcongr
      _ = (k * ‖b‖) * (6 * k * N * ‖x‖ ^ 2) := by ring
      _ ≤ 2 * (6 * k * N * ‖x‖ ^ 2) := by gcongr
      _ = _ := by ring
  have h5 : k ^ 2 * l * (‖x.1‖ ^ 2 + ‖y.1‖ ^ 2) ≤ 5 * k * N * ‖x‖ ^ 2 := by
    have k1 : ‖x.1‖ ^ 2 + ‖y.1‖ ^ 2 ≤ 5 * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) x1 2
      have := pow_le_pow_left₀ (norm_nonneg _) (y1.trans hy) 2
      linarith
    calc _ ≤ k * N * (5 * ‖x‖ ^ 2) := by
          gcongr
          exact pow_le_of_le_one hk hk1 two_ne_zero
      _ = _ := by ring
  have h6 := neg_le_of_abs_le ((abs_re_le_norm _).trans h3)
  have h7 := le_of_abs_le (abs_re_le_norm (conj b * (I * (cy * x.1 - 2 * wy * conj x.2) -
      I * (cx * y.1 - 2 * wx * conj y.2))))
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg k)
  have h9 := mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖x‖)
  have h10 : 0 ≤ l * (‖x.2‖ ^ 2 + ‖y.2‖ ^ 2) := by positivity
  rw [h2, add_re]
  have h11 : (2 * (I * w * Q)).re = 2 * (I * w * Q).re := by simp
  rw [h11]
  have h12 : 2 * ‖m‖ ^ 2 / (64 * N) = 2 * (‖m‖ ^ 2 / (64 * N)) := by ring
  rw [h12] at h1
  linarith

/-- The function of the proof. -/
private def barrier (k : ℝ) (b : ℂ) (p : ℂ × ℂ) : ℝ := ‖p.2‖ ^ 2 - k ^ 2 * ‖p.1 - b‖ ^ 2

private theorem contDiff_barrier {k : ℝ} {b : ℂ} : ContDiff ℝ 2 (barrier k b) :=
  (contDiff_snd.norm_sq ℝ).sub (contDiff_const.mul ((contDiff_fst.sub contDiff_const).norm_sq ℝ))

private theorem fderiv_barrier (k : ℝ) (b : ℂ) (p x : ℂ × ℂ) : fderiv ℝ (barrier k b) p x =
    2 * (conj p.2 * x.2).re - 2 * k ^ 2 * (conj (p.1 - b) * x.1).re := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1 - b) (ContinuousLinearMap.fst ℝ ℂ ℂ) p :=
    hasFDerivAt_fst.sub_const b
  have h2 : HasFDerivAt (barrier k b) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq.sub (h1.norm_sq.const_mul (k ^ 2))
  rw [h2.fderiv]
  simp [Complex.inner]
  ring

private theorem fderiv_fderiv_barrier (k : ℝ) (b : ℂ) (p x y : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ (barrier k b)) p x y =
      2 * (conj x.2 * y.2).re - 2 * k ^ 2 * (conj x.1 * y.1).re := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ (barrier k b)) p :=
    (contDiff_barrier.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p
  have h2 : fderiv ℝ (fun q => fderiv ℝ (barrier k b) q y) p x =
      fderiv ℝ (fderiv ℝ (barrier k b)) p x y := by
    rw [fderiv_clm_apply h1 (differentiableAt_const y)]
    simp
  have h4 : HasFDerivAt (fun q : ℂ × ℂ => 2 * ⟪q.2, y.2⟫_ℝ - 2 * k ^ 2 * ⟪q.1 - b, y.1⟫_ℝ) _ p :=
    ((hasFDerivAt_snd.inner ℝ (hasFDerivAt_const y.2 p)).const_mul 2).sub
      (((hasFDerivAt_fst.sub_const b).inner ℝ (hasFDerivAt_const y.1 p)).const_mul (2 * k ^ 2))
  have h5 : (fun q => fderiv ℝ (barrier k b) q y) =
      fun q : ℂ × ℂ => 2 * ⟪q.2, y.2⟫_ℝ - 2 * k ^ 2 * ⟪q.1 - b, y.1⟫_ℝ := by
    ext1 q
    rw [fderiv_barrier]
    simp [Complex.inner]
    ring
  rw [← h2, h5, h4.fderiv]
  simp [Complex.inner]
  ring
/-- The structure given by a field, times the length of the field. -/
private theorem smul_fieldStructure_apply (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) (x : ℂ × ℂ) :
    ((‖s p‖ ^ 2 + ‖t p‖ ^ 2) • fieldStructure s t p) x =
      (I * ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) * x.1 - 2 * (conj (s p) * t p) * conj x.2),
        I * ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) * x.2 + 2 * (conj (s p) * t p) * conj x.1)) := by
  have h0 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hm
  ext1
  · simp [fieldStructure]
    field_simp
  · simp [fieldStructure]
    field_simp

private theorem contDiffOn_smul_fieldStructure (hs : IsVacuumOn D V s t) :
    ContDiffOn ℝ ∞ (fun p => (‖s p‖ ^ 2 + ‖t p‖ ^ 2) • fieldStructure s t p) V := by
  have h1 : ContDiffOn ℝ ∞ (fun p => ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) : ℂ)) V :=
    ofRealCLM.contDiff.comp_contDiffOn ((hs.contDiffOn_fst.norm_sq ℝ).sub
      (hs.contDiffOn_snd.norm_sq ℝ))
  have h2 : ContDiffOn ℝ ∞ (fun p => 2 * (conj (s p) * t p)) V :=
    contDiffOn_const.mul ((conjCLE.contDiff.comp_contDiffOn hs.contDiffOn_fst).mul
      hs.contDiffOn_snd)
  refine contDiffOn_clm_apply.2 fun x => ContDiffOn.congr (f := fun p =>
    (I * ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) * x.1 - 2 * (conj (s p) * t p) * conj x.2),
        I * ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) * x.2 + 2 * (conj (s p) * t p) * conj x.1))) ?_
          fun p hp => smul_fieldStructure_apply (hs.norm_sq_pos hp).ne' x
  exact (contDiffOn_const.mul ((h1.mul contDiffOn_const).sub (h2.mul contDiffOn_const))).prodMk
    (contDiffOn_const.mul ((h1.mul contDiffOn_const).add (h2.mul contDiffOn_const)))

private theorem fderiv_smul_fieldStructure (hs : IsVacuumOn D V s t) (hp : p ∈ V) (y x : ℂ × ℂ) :
    fderiv ℝ (fun p => (‖s p‖ ^ 2 + ‖t p‖ ^ 2) • fieldStructure s t p) p y x =
      (I * (fderiv ℝ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) p y * x.1 -
          2 * fderiv ℝ (fun p => conj (s p) * t p) p y * conj x.2),
        I * (fderiv ℝ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) p y * x.2 +
          2 * fderiv ℝ (fun p => conj (s p) * t p) p y * conj x.1)) := by
  have hn := hs.isOpen.mem_nhds hp
  have h1 : HasFDerivAt (fun p => ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) : ℂ)) _ p :=
    ofRealCLM.hasFDerivAt.comp p ((((hs.contDiffOn_fst.norm_sq ℝ).sub
      (hs.contDiffOn_snd.norm_sq ℝ)).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun p => conj (s p) * t p) (fderiv ℝ (fun p => conj (s p) * t p) p) p :=
    ((((conjCLE.contDiff.comp_contDiffOn hs.contDiffOn_fst).mul
      hs.contDiffOn_snd).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have h3 : fderiv ℝ (fun q => ((‖s q‖ ^ 2 + ‖t q‖ ^ 2) • fieldStructure s t q) x) p y =
      fderiv ℝ (fun p => (‖s p‖ ^ 2 + ‖t p‖ ^ 2) • fieldStructure s t p) p y x := by
    rw [fderiv_clm_apply (((contDiffOn_smul_fieldStructure hs).contDiffAt hn).differentiableAt
      (by simp)) (differentiableAt_const x)]
    simp
  have h4 := (((h1.mul_const x.1).fun_sub
    ((h2.const_mul 2).mul_const (conj x.2))).const_mul I).prodMk
      (((h1.mul_const x.2).fun_add ((h2.const_mul 2).mul_const (conj x.1))).const_mul I)
  rw [← h3, Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hn fun q hq =>
    smul_fieldStructure_apply (hs.norm_sq_pos hq).ne' x), h4.fderiv]
  ext1 <;> simp <;> ring


/-- The function is plurisubharmonic for the structure given by the field. -/
private theorem isPlurisubharmonicOn_barrier {D₀ δ k N : ℝ} {m b : ℂ} (hs : IsVacuumOn D V s t)
    (hN : 2 + |D₀| + 4 * ‖m‖ ≤ N) (hδ : δ ≤ 1) (hδm : 16 * δ ≤ ‖m‖) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hμ : 34 * k * N + 64 * δ ≤ ‖m‖ ^ 2 / (64 * N))
    (hV : ∀ p ∈ V, k * ‖p.1 - b‖ ≤ 2 ∧ 1 / 8 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2)
    (h : ∀ p ∈ V, |‖s p‖ ^ 2 - ‖t p‖ ^ 2| ≤ D₀ ∧ ‖conj (s p) * t p - m * conj p.2‖ ≤ δ ∧
      ∀ x, |fderiv ℝ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) p x| ≤ δ * ‖x‖ ∧
        ‖fderiv ℝ (fun p => conj (s p) * t p) p x - m * conj x.2‖ ≤ δ * ‖x‖) :
    IsPlurisubharmonicOn (fieldStructure s t) (fun p => ‖s p‖ ^ 2 + ‖t p‖ ^ 2)
      (‖m‖ ^ 2 / (64 * N)) (N + 8) V (barrier k b) := by
  have hN0 : 0 < N := by linarith [norm_nonneg m, abs_nonneg D₀]
  have hw : ∀ p ∈ V, 2 * ‖conj (s p) * t p‖ ≤ 4 * ‖m‖ + 2 := fun p hp => by
    have h1 := norm_le_norm_add_norm_sub (m * conj p.2) (conj (s p) * t p)
    rw [norm_mul m, norm_conj, norm_sub_rev] at h1
    have := mul_le_mul_of_nonneg_left (hV p hp).2.2 (norm_nonneg m)
    linarith [(h p hp).2.1]
  have hl : ∀ p ∈ V, (‖s p‖ ^ 2 + ‖t p‖ ^ 2) ^ 2 =
      (‖s p‖ ^ 2 - ‖t p‖ ^ 2) ^ 2 + 4 * ‖conj (s p) * t p‖ ^ 2 := fun p hp => by
    rw [norm_mul, norm_conj]
    ring
  have h6 (k : ℝ) (u v u' v' : ℂ) : ‖2 * (conj u * v).re - 2 * k ^ 2 * (conj u' * v').re‖ ≤
      2 * (‖u‖ * ‖v‖) + 2 * (k ^ 2 * (‖u'‖ * ‖v'‖)) := by
    have k1 := abs_re_le_norm (conj u * v)
    have k2 := mul_le_mul_of_nonneg_left (abs_re_le_norm (conj u' * v')) (sq_nonneg k)
    rw [norm_mul, norm_conj] at k1 k2
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two, abs_sq]
    linarith
  refine ⟨contDiff_barrier.contDiffOn, (contDiffOn_smul_fieldStructure hs).of_le (by simp),
    fun p _ => by positivity, fun p hp => ⟨?_, ?_⟩, fun p hp => ⟨?_, ?_⟩, fun p hp x => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [smul_fieldStructure_apply (hs.norm_sq_pos hp).ne']
    refine (norm_pair_le _ _ x).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith [(h p hp).1, hw p hp, le_abs_self D₀])
      (norm_nonneg x)
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun y x => ?_
    rw [fderiv_smul_fieldStructure hs hp]
    refine (norm_pair_le _ _ x).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
    obtain ⟨k1, k2⟩ := (h p hp).2.2 y
    have k3 := norm_le_norm_add_norm_sub (m * conj y.2)
      (fderiv ℝ (fun p => conj (s p) * t p) p y)
    rw [norm_mul m, norm_conj, norm_sub_rev] at k3
    have k4 := mul_le_mul_of_nonneg_left (norm_snd_le y) (norm_nonneg m)
    have k5 := mul_le_mul_of_nonneg_right hδ (norm_nonneg y)
    have k6 := mul_le_mul_of_nonneg_right hN (norm_nonneg y)
    have k7 : 0 ≤ (|D₀| + ‖m‖) * ‖y‖ := by positivity
    have k8 : 0 ≤ ‖m‖ * ‖y‖ := by positivity
    linarith [norm_nonneg y]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [fderiv_barrier]
    have k1 := mul_le_mul (hV p hp).2.2 (norm_snd_le x) (norm_nonneg _) zero_le_two
    have k2 := mul_le_mul (mul_le_mul hk1 (hV p hp).1 (by positivity) zero_le_one)
      (norm_fst_le x) (norm_nonneg _) (by positivity)
    have k3 := mul_nonneg hN0.le (norm_nonneg x)
    refine (h6 k _ _ _ _).trans ?_
    linarith
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun y x => ?_
    rw [fderiv_fderiv_barrier]
    have k1 := mul_le_mul (norm_snd_le y) (norm_snd_le x) (norm_nonneg _) (norm_nonneg _)
    have k2 := mul_le_mul (norm_fst_le y) (norm_fst_le x) (norm_nonneg _) (norm_nonneg _)
    have k3 := mul_le_mul (pow_le_one₀ hk hk1 (n := 2)) k2 (by positivity) zero_le_one
    have k4 : 0 ≤ N * (‖y‖ * ‖x‖) := by positivity
    have k5 : 0 ≤ ‖y‖ * ‖x‖ := by positivity
    refine (h6 k _ _ _ _).trans ?_
    linarith
  · have hm := hs.norm_sq_pos hp
    set y := fieldStructure s t p x with hy
    have h1 := smul_fieldStructure_apply hm.ne' x
    rw [smul_apply, ← hy] at h1
    obtain ⟨k1, k2, k3⟩ := h p hp
    have k4 : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≤ N := by
      have k5 : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≤
          |‖s p‖ ^ 2 - ‖t p‖ ^ 2| + 2 * ‖conj (s p) * t p‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hl p hp, ← sq_abs (‖s p‖ ^ 2 - ‖t p‖ ^ 2)]
        have : 0 ≤ |‖s p‖ ^ 2 - ‖t p‖ ^ 2| * ‖conj (s p) * t p‖ := by positivity
        linarith
      linarith [hw p hp, le_abs_self D₀]
    have k5 : ‖m‖ ≤ 16 * ‖conj (s p) * t p‖ := by
      have k6 := norm_le_norm_add_norm_sub (conj (s p) * t p) (m * conj p.2)
      rw [norm_mul m, norm_conj] at k6
      have k7 := mul_le_mul_of_nonneg_left (hV p hp).2.1 (norm_nonneg m)
      linarith
    have h2 := levi_le (z := p.2) (b := p.1 - b) hm (hl p hp) k4 (by linarith [abs_nonneg D₀])
      (by simpa using congrArg Prod.fst h1) (by simpa using congrArg Prod.snd h1) hδ hk hk1
      (hV p hp).2.2 (hV p hp).1 k5 k2 (k3 x).1 (k3 y).1 (k3 x).2 (k3 y).2 hμ
    refine h2.trans_eq ?_
    rw [fderiv_fderiv_barrier, fderiv_fderiv_barrier, fderiv_barrier,
      fderiv_smul_fieldStructure hs hp, fderiv_smul_fieldStructure hs hp]
    simp only [Prod.fst_sub, Prod.snd_sub, conj_mul']
    norm_cast

/-- **Confinement**: zeros that are near a surface on which the field is small are much nearer. -/
theorem exists_confinement (D₀ : ℝ) {m : ℂ} (hm : m ≠ 0) : ∃ δ L : ℝ, 0 < δ ∧ 1 ≤ L ∧ ∀ D, ∃ K : ℝ,
    0 < K ∧ ∀ {κ : ℝ} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, K ≤ κ →
      let U := {p : ℂ × ℂ | ‖p.1‖ < L ∧ 1 / 8 < ‖p.2‖ ∧ ‖p.2‖ < 2}
      let c := fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2
      let w := fun p => conj (s p) * t p
      IsThickSolution s t α β A D κ U →
      (∀ p ∈ U, |c p| ≤ D₀ ∧ ‖w p - m * conj p.2‖ ≤ δ ∧ ∀ x, |fderiv ℝ c p x| ≤ δ * ‖x‖ ∧
        ‖fderiv ℝ w p x - m * conj x.2‖ ≤ δ * ‖x‖) →
      (∀ p ∈ U, 1 ≤ ‖p.2‖ → 3 / 4 ≤ ‖firstPart s t α β p‖ ^ 2) →
        ∀ p : ℂ × ℂ, ‖p.1‖ < 1 → 1 / 4 ≤ ‖p.2‖ → ‖p.2‖ < 1 → 3 / 4 ≤ ‖firstPart s t α β p‖ ^ 2 := by
  have hm' : 0 < ‖m‖ := norm_pos_iff.2 hm
  -- the constants of the function
  set N := 2 + |D₀| + 4 * ‖m‖
  have hN : 0 < N := by positivity
  set μ := ‖m‖ ^ 2 / (64 * N)
  have hμ : 0 < μ := by positivity
  set k := min 1 (μ / (68 * N))
  have hk : 0 < k := by positivity
  have hk1 : k ≤ 1 := min_le_left _ _
  have hk2 : 34 * k * N ≤ μ / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (μ / (68 * N)))
    linarith
  set δ := min 1 (min (‖m‖ / 16) (μ / 128))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ‖m‖ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ μ / 128 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, 2 + 1 / k, by positivity, by linarith [one_div_pos.2 hk], fun D => ?_⟩
  -- the constants of the boxes
  obtain ⟨K₁, l, hK₁, hl, hbox⟩ := exists_box D (r := 1 / 16) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := exists_isThickCurve_of_isVortexSection K₁
  set B := 1 + 2 * l + 2 / l
  have hB : 0 < B := by positivity
  set K₃ := K₁ + |K₂| + (N + 8) * B ^ 3
  have hN8 : 0 < (N + 8) * B ^ 3 := by positivity
  obtain ⟨d, hd, hmax⟩ := exists_add_le_of_isThickCurve K₃ (c := μ / B ^ 2) (by positivity)
  refine ⟨K₁ + |K₂| + 1 / d ^ 2, by positivity, fun {κ s t α β A} hκ => ?_⟩
  intro U c w h hF hZ p₀ hp1 hp2 hp3
  by_contra! hp
  have hd2 : 0 < 1 / d ^ 2 := by positivity
  have hκ0 : 0 < κ := by linarith [abs_nonneg K₂]
  -- a point of the curve where the function is nearly as large as possible
  set Z := {p ∈ U | ‖firstPart s t α β p‖ ^ 2 < 3 / 4}
  set Φ := barrier k p₀.1
  have hZ1 : ∀ p ∈ Z, ‖p.2‖ < 1 := fun p hp => by
    by_contra! h1
    exact hp.2.not_ge (hZ p hp.1 h1)
  have hb : BddAbove (Φ '' Z) := ⟨1, by
    rintro _ ⟨p, hp, rfl⟩
    have := pow_le_one₀ (norm_nonneg _) (hZ1 p hp).le (n := 2)
    have : 0 ≤ k ^ 2 * ‖p.1 - p₀.1‖ ^ 2 := by positivity
    simp only [Φ, barrier]
    linarith⟩
  have hp₀ : p₀ ∈ Z := ⟨⟨by linarith [one_div_pos.2 hk], by linarith, by linarith⟩, hp⟩
  obtain ⟨q, hq, hq1, hq2⟩ : ∃ q ∈ Z, Φ p₀ ≤ Φ q ∧ sSup (Φ '' Z) < Φ q + d := by
    by_cases h1 : sSup (Φ '' Z) < Φ p₀ + d
    · exact ⟨p₀, hp₀, le_rfl, h1⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (b := sSup (Φ '' Z) - d)
        ⟨_, mem_image_of_mem Φ hp₀⟩ (by linarith)
      exact ⟨q, hq, by linarith, by linarith⟩
  have hq3 : k * ‖q.1 - p₀.1‖ ≤ 1 ∧ 1 / 4 ≤ ‖q.2‖ := by
    have h1 : ‖p₀.2‖ ^ 2 ≤ ‖q.2‖ ^ 2 - (k * ‖q.1 - p₀.1‖) ^ 2 := by
      simpa [Φ, barrier, mul_pow] using hq1
    have h2 := pow_le_one₀ (norm_nonneg _) (hZ1 q hq).le (n := 2)
    exact ⟨le_of_sq_le_sq (by linarith [sq_nonneg ‖p₀.2‖]) zero_le_one,
      hp2.trans (le_of_sq_le_sq (by linarith [sq_nonneg (k * ‖q.1 - p₀.1‖)]) (norm_nonneg _))⟩
  have hV : ∀ p ∈ closedBall q (1 / 16), p ∈ U ∧ k * ‖p.1 - p₀.1‖ ≤ 2 := fun p hp => by
    have h1 := mem_closedBall_iff_norm.1 hp
    have h2 := (norm_fst_le (p - q)).trans h1
    have h3 := (norm_snd_le (p - q)).trans h1
    rw [Prod.fst_sub] at h2
    rw [Prod.snd_sub] at h3
    have h4 : ‖q.1 - p₀.1‖ ≤ 1 / k := (le_div_iff₀' hk).2 hq3.1
    have h5 := norm_sub_le_norm_sub_add_norm_sub p.1 q.1 p₀.1
    have h6 := norm_le_norm_sub_add p.1 p₀.1
    have h7 := norm_le_norm_sub_add p.2 q.2
    have h8 := norm_le_norm_sub_add q.2 p.2
    rw [norm_sub_rev] at h8
    refine ⟨⟨by linarith, by linarith, by linarith [hZ1 q hq]⟩, ?_⟩
    calc _ ≤ k * (1 / 16 + ‖q.1 - p₀.1‖) := by gcongr; linarith
      _ ≤ _ := by linarith
  -- the box
  obtain ⟨a, b, hab, J, -, hφ, hJ, -, h1, h2, -, -, h3⟩ :=
    hbox κ (by linarith [abs_nonneg K₂]) h fun p hp => (hV p hp).1
  let T : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.equivOfInverse (l • turn a b)
    (l⁻¹ • turn (conj a) (-b)) (fun x => by simp [turn_turn hab, hl.ne']) (fun x => by
      have h := turn_turn (a := conj a) (b := -b) (by simpa using hab) x
      simpa [hl.ne'] using h)
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 2 * l + 2 / l := by positivity
    linarith
  have hT (x) : ‖T x‖ ≤ B * ‖x‖ := by
    change ‖l • turn a b x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    have k1 := mul_le_mul_of_nonneg_left ((turn a b).le_of_opNorm_le (norm_turn_le hab) x) hl.le
    have k2 : 0 ≤ (1 + 2 / l) * ‖x‖ := by positivity
    linarith
  have hT' (x) : ‖x‖ ≤ B * ‖T x‖ := by
    change _ ≤ B * ‖l • turn a b x‖
    have k1 := (turn (conj a) (-b)).le_of_opNorm_le (norm_turn_le (by simpa using hab))
      (turn a b x)
    rw [turn_turn hab] at k1
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    calc _ ≤ 2 / l * (l * ‖turn a b x‖) := by
          rwa [← mul_assoc, div_mul_cancel₀ _ hl.ne']
      _ ≤ _ := by
        gcongr
        linarith
  have hV' : ball q (1 / 16) ⊆ U := fun p hp => (hV p (ball_subset_closedBall hp)).1
  have h4 := isPlurisubharmonicOn_barrier (D₀ := D₀) (N := N) (b := p₀.1)
    (h.isVacuumOn.subset isOpen_ball hV') le_rfl hδ1 (by linarith) hk.le hk1 (by linarith)
    (fun p hp => ⟨(hV p (ball_subset_closedBall hp)).2, (hV' hp).2.1.le, (hV' hp).2.2.le⟩)
    fun p hp => hF p (hV' hp)
  have h5 := h4.comp_affine isOpen_ball hμ.le (J' := J) (V := ball 0 1) isOpen_ball (q := q)
    (T := T) (B := B) hB1 hT hT' hφ fun p _ x => by
      change l • turn a b (J p x) = fieldStructure s t (q + l • turn a b p) (l • turn a b x)
      rw [hJ, map_smul]
  have hd3 : 1 / √(2 * κ) ≤ d := by
    rw [div_le_comm₀ (by positivity) hd]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow]
    linarith [abs_nonneg K₂]
  obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := hmax (ε := 1 / √(2 * κ)) (by positivity) hd3
    (h1.of_le (by linarith [abs_nonneg K₂]))
    ((hK₂ _ _ _ _ _ (by linarith [le_abs_self K₂]) isOpen_ball h1 h2).of_le (by positivity)
      (by linarith [le_abs_self K₂])) (h5.of_le (by linarith [abs_nonneg K₂]))
    (h3.trans (by linarith [abs_nonneg K₂])) (by simpa using hq.2)
  rw [map_zero, add_zero] at hp3
  exact (hp3.trans (le_csSup hb (mem_image_of_mem Φ ⟨hV' (hφ hp2), hp1⟩))).not_gt hq2

end SeibergWitten.MovingField
