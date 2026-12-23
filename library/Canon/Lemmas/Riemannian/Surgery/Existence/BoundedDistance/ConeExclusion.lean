/-
A Ricci flow with non-negative Ricci curvature does not end on a cone of positive curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Ricci
import Canon.Lemmas.Riemannian.Coordinate.Laplacian

/-!
# Cones do not arise at the last time

Let a Ricci flow of dimension three have `Ric ≥ 0`, and let the metric at the last time carry a
function `f` whose Hessian is the metric, as half the squared distance from the vertex of a cone.
Then `Ric(∇f, ·) = 0` at that time, and differentiating this twice gives `ΔRic(∇f, ∇f) = 2R`.  The
reaction is not negative on a null vector, so `Ric(∇f, ∇f)` would rise to zero with slope at least
`2R` from values that are not negative: hence `R ≤ 0`.

* `Riemannian.Coord.sum_ginv_cov2_mul_pd`, `sum_ginv_cov3_mul_pd`: contraction of a covariant
  derivative with the differential of a function whose Hessian is the metric.
* `Riemannian.Coord.sum_ginv_lap2_ric_eq`: `ΔRic(∇f, ∇f) = 2R`.
* `Riemannian.Coord.IsFlowOn.scal_nonpos_of_hess_eq_gram`: the exclusion.
-/

open scoped ContDiff Topology Matrix
open Set Finset Matrix

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {f : Space n → ℝ}

/-- The covariant derivative of a contraction with the differential of a function whose Hessian
is the metric: two indices. -/
theorem sum_ginv_cov2_mul_pd (hg : IsMetricOn g U) (hy : y ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ a b, hess g f a b y = gram g y a b) {S : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ a b, DifferentiableAt ℝ (S a b) y) (i j : Fin n) :
    ∑ d, ∑ m, ginv g d m y * (cov2 g S i d j y * pd m f y) =
      cov1 g (fun a z => ∑ d, ∑ m, ginv g d m z * (S d a z * pd m f z)) i j y - S i j y := by
  have hdf : ∀ a, DifferentiableAt ℝ (pd a f) y := fun a =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen hf a) hy
  have hV := pd_sum_ginv_mul hg hy (S := fun d m z => S d j z * pd m f z)
    (fun d m => (hS d j).mul (hdf m)) i
  have hc : ∀ d m, cov2 g (fun d m z => S d j z * pd m f z) i d m y =
      cov2 g S i d j y * pd m f y + ∑ k, gamma g k i j y * (S d k y * pd m f y) +
        S d j y * gram g y i m := fun d m => by
    rw [← hh i m]
    simp only [cov2, hess, cov1, fun a b => pd_mul (hS a j) (hdf b) i, sub_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum]
    ring_nf
  have h1 : ∑ d, ∑ m, ginv g d m y * ∑ k, gamma g k i j y * (S d k y * pd m f y) =
      ∑ k, gamma g k i j y * ∑ d, ∑ m, ginv g d m y * (S d k y * pd m f y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun m _ => by ring
  have h2 : ∑ d, ∑ m, ginv g d m y * (S d j y * gram g y i m) = S i j y := by
    calc _ = ∑ d, S d j y * ∑ m, ginv g d m y * gram g y m i :=
          Finset.sum_congr rfl fun d _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by rw [gram_symm hg y m i]; ring
      _ = S i j y := by simp [sum_ginv_mul_gram hg hy]
  rw [cov1, hV]
  simp only [hc, mul_add, Finset.sum_add_distrib, h1, h2]
  ring

/-- The covariant derivative of a contraction with the differential of a function whose Hessian
is the metric: three indices. -/
theorem sum_ginv_cov3_mul_pd (hg : IsMetricOn g U) (hy : y ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ a b, hess g f a b y = gram g y a b) {F : Fin n → Fin n → Fin n → Space n → ℝ}
    (hF : ∀ a b c, DifferentiableAt ℝ (F a b c) y) (i l j : Fin n) :
    ∑ d, ∑ m, ginv g d m y * (cov3 g F i l d j y * pd m f y) =
      cov2 g (fun a b z => ∑ d, ∑ m, ginv g d m z * (F a d b z * pd m f z)) i l j y -
        F l i j y := by
  have hdf : ∀ a, DifferentiableAt ℝ (pd a f) y := fun a =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen hf a) hy
  have h := sum_ginv_cov2_mul_pd hg hy hf hh (S := fun a b => F l a b) (fun a b => hF l a b) i j
  have hc : ∀ d, cov3 g F i l d j y =
      cov2 g (fun a b => F l a b) i d j y - ∑ k, gamma g k i l y * F k d j y := fun d => by
    simp only [cov3, cov2]
    ring
  have h1 : ∑ d, ∑ m, ginv g d m y * ((∑ k, gamma g k i l y * F k d j y) * pd m f y) =
      ∑ k, gamma g k i l y * ∑ d, ∑ m, ginv g d m y * (F k d j y * pd m f y) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun m _ => by ring
  simp only [hc, sub_mul, mul_sub, Finset.sum_sub_distrib, h1, h]
  simp only [cov1, cov2]
  ring

/-- A covariant derivative of a two-tensor depends only on its germ. -/
theorem cov2_congr {S T : Fin n → Fin n → Space n → ℝ} (hU : IsOpen U) (hy : y ∈ U)
    (h : ∀ a b, EqOn (S a b) (T a b) U) (i j k : Fin n) :
    cov2 g S i j k y = cov2 g T i j k y := by
  simp only [cov2, pd_congr (Filter.eventually_of_mem (hU.mem_nhds hy) (h j k)) i,
    fun a b => h a b hy]

variable (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U)
  (hh : ∀ z ∈ U, ∀ a b, hess g f a b z = gram g z a b)

include hg hf hh

/-- The gradient of a function whose Hessian is the metric is null for the Ricci tensor. -/
theorem sum_ginv_ric_mul_pd_eq_zero (hy : y ∈ U) (j : Fin n) :
    ∑ d, ∑ m, ginv g d m y * (ric g d j y * pd m f y) = 0 := by
  have h := sum_ginv_cov2_hess hg hf hy j
  have h1 : ∀ i l, cov2 g (hess g f) i l j y = 0 := fun i l => by
    rw [cov2_congr hg.isOpen hy (T := fun a b z => gram g z a b) (fun a b z hz => hh z hz a b),
      cov2_gram hg hy]
  have h2 : lap g f =ᶠ[𝓝 y] fun _ => (n : ℝ) :=
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => by
      calc lap g f z = ∑ i, ∑ k, ginv g i k z * gram g z k i :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
              rw [hh z hz, gram_symm hg z i k]
        _ = (n : ℝ) := by simp [sum_ginv_mul_gram hg hz]
  simp only [h1, mul_zero, Finset.sum_const_zero, pd_congr h2] at h
  simpa [pd] using h.symm

/-- Differentiated once: `(∇_i Ric)(∇f, ∂_j) = -R_ij`. -/
theorem sum_ginv_cov2_ric_mul_pd (hy : y ∈ U) (i j : Fin n) :
    ∑ d, ∑ m, ginv g d m y * (cov2 g (ric g) i d j y * pd m f y) = -ric g i j y := by
  rw [sum_ginv_cov2_mul_pd hg hy hf (hh y hy)
    (fun a b => differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg a b) hy) i j]
  have h0 : ∀ a, pd i (fun z => ∑ d, ∑ m, ginv g d m z * (ric g d a z * pd m f z)) y = 0 :=
    fun a => by
      rw [pd_congr (h := fun _ => (0 : ℝ)) (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy)
        fun z hz => sum_ginv_ric_mul_pd_eq_zero hg hf hh hz a)]
      simp [pd]
  simp [cov1, h0, sum_ginv_ric_mul_pd_eq_zero hg hf hh hy]

/-- **Differentiated twice:** `ΔRic(∇f, ∇f) = 2R`. -/
theorem sum_ginv_lap2_ric_eq (hy : y ∈ U) :
    (fun a => ∑ m, ginv g a m y * pd m f y) ⬝ᵥ
      ((Matrix.of fun j k => lap2 g (ric g) j k y) *ᵥ fun a => ∑ m, ginv g a m y * pd m f y) =
      2 * scal g y := by
  set v : Fin n → ℝ := fun a => ∑ m, ginv g a m y * pd m f y with hv
  have hvsum : ∀ F : Fin n → ℝ, ∑ d, v d * F d = ∑ d, ∑ m, ginv g d m y * (F d * pd m f y) :=
    fun F => Finset.sum_congr rfl fun d _ => by
      rw [hv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
  have hs : ∀ z ∈ U, ∀ a b, ric g a b z = ric g b a z := fun z hz => ric_symm hg hz
  have h1 : ∀ i l, ∑ j, v j * cov2 g (ric g) i l j y = -ric g i l y := fun i l => by
    rw [hvsum, ← sum_ginv_cov2_ric_mul_pd hg hf hh hy i l]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => by
      rw [cov2_symm hg hy hs i l d]
  have h2 : ∀ i l j, ∑ d, v d * cov3 g (cov2 g (ric g)) i l d j y =
      -cov2 g (ric g) i l j y - cov2 g (ric g) l i j y := fun i l j => by
    rw [hvsum, sum_ginv_cov3_mul_pd hg hy hf (hh y hy) (fun a b c => differentiableAt_of_contDiffOn
      hg.isOpen (contDiffOn_cov2 hg (fun p q => contDiffOn_ric hg p q) a b c) hy) i l j,
      cov2_congr hg.isOpen hy (T := fun a b z => -ric g a b z)
        (fun a b z hz => sum_ginv_cov2_ric_mul_pd hg hf hh hz a b)]
    have hn : cov2 g (fun a b z => -ric g a b z) i l j y = -cov2 g (ric g) i l j y := by
      simp only [cov2, pd, fderiv_fun_neg, mul_neg, Finset.sum_neg_distrib,
        show ∀ (L : Space n →L[ℝ] ℝ) w, (-L) w = -L w from fun _ _ => rfl]
      ring
    rw [hn]
  calc v ⬝ᵥ ((Matrix.of fun j k => lap2 g (ric g) j k y) *ᵥ v)
      = ∑ i, ∑ l, ginv g i l y * ∑ k, v k * ∑ j, v j * cov3 g (cov2 g (ric g)) i l j k y := by
        simp only [dotProduct_mulVec_eq_sum, Matrix.of_apply, lap2, Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm,
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm,
          Finset.sum_congr rfl fun i _ => Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ l, ginv g i l y * (ric g i l y + ric g l i y) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
        simp only [h2, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h1]
        ring
    _ = 2 * scal g y := by
        simp only [scal, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
          rw [ric_symm hg hy l i]; ring

omit hg hf hh

/-- **No cone at the last time.**  If a flow of dimension three on `[a, b]` has `Ric ≥ 0` at `y`
and the metric at time `b` has near `y` a function with the metric as Hessian, then `R ≤ 0` at
`(y, b)`. -/
theorem IsFlowOn.scal_nonpos_of_hess_eq_gram
    {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {a b : ℝ} {U : Set (Space 3)} {y : Space 3}
    {f : Space 3 → ℝ} (hG : IsFlowOn G (Icc a b) U) (hab : a < b) (hy : y ∈ U)
    (hpos : ∀ t ∈ Icc a b, (ricMatrix (G t) y).PosSemidef) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ z ∈ U, ∀ i j, hess (G b) f i j z = gram (G b) z i j) : scal (G b) y ≤ 0 := by
  have hg := hG.isMetricOn b
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  set v : Fin 3 → ℝ := fun i => ∑ m, ginv (G b) i m y * pd m f y with hv
  have hSv : ricMatrix (G b) y *ᵥ v = 0 := funext fun j => by
    calc (ricMatrix (G b) y *ᵥ v) j
        = ∑ d, ∑ m, ginv (G b) d m y * (ric (G b) d j y * pd m f y) := by
          simp only [Matrix.mulVec, dotProduct, ricMatrix, Matrix.of_apply, hv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => by
            rw [ric_symm hg hy j d]; ring
      _ = 0 := sum_ginv_ric_mul_pd_eq_zero hg hf hh hy j
  -- the value and the derivative of `Ric(v, v)` at time `b`
  set φ : ℝ → ℝ := fun s => v ⬝ᵥ (ricMatrix (G s) y *ᵥ v) with hφ
  have hφb : φ b = 0 := by simp [hφ, hSv]
  have hd : HasDerivWithinAt φ
      (v ⬝ᵥ ((Matrix.of fun j k => ricRate (G b) j k y) *ᵥ v)) (Icc a b) b := by
    simp only [hφ, dotProduct_mulVec_eq_sum, ricMatrix, Matrix.of_apply]
    exact HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun k _ =>
      (hG.hasDerivWithinAt_ric ordConnected_Icc (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hab.le) hb hab.ne) hb hy j k).const_mul _
  have hd0 : v ⬝ᵥ ((Matrix.of fun j k => ricRate (G b) j k y) *ᵥ v) ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ s in 𝓝[Icc a b \ {b}] b, 0 < slope φ b s :=
      (hasDerivWithinAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hlt)
    have hne : (𝓝[Icc a b \ {b}] b).NeBot := by
      rw [Icc_sdiff_right, nhdsWithin_Ico_eq_nhdsLT hab]
      infer_instance
    obtain ⟨s, hs, ⟨hsI, hsb⟩⟩ := (hev.and eventually_mem_nhdsWithin).exists
    have hs1 : s < b := lt_of_le_of_ne hsI.2 hsb
    have h0 : 0 ≤ φ s := by simpa using (hpos s hsI).dotProduct_mulVec_nonneg v
    rw [slope_def_field, hφb, sub_zero] at hs
    exact absurd hs (not_lt.2 (div_nonpos_of_nonneg_of_nonpos h0 (by linarith)))
  rw [dotProduct_ricRate hg hy, sum_ginv_lap2_ric_eq hg hf hh hy] at hd0
  -- the reaction on a null vector
  suffices h : 0 ≤ v ⬝ᵥ (((2 * (((gram (G b) y)⁻¹ * ricMatrix (G b) y) ^ 2).trace -
      ((gram (G b) y)⁻¹ * ricMatrix (G b) y).trace ^ 2) • gram (G b) y +
      (3 * ((gram (G b) y)⁻¹ * ricMatrix (G b) y).trace) • ricMatrix (G b) y -
      (6 : ℝ) • (ricMatrix (G b) y * (gram (G b) y)⁻¹ * ricMatrix (G b) y)) *ᵥ v) by linarith
  have h2 : (ricMatrix (G b) y * (gram (G b) y)⁻¹ * ricMatrix (G b) y) *ᵥ v = 0 := by
    rw [← mulVec_mulVec, hSv, mulVec_zero]
  rcases eq_or_ne v 0 with h0 | h0
  · simp [h0]
  · have h := ThreeDim.least_eigen_reaction (posDef_gram hg hy) (hpos b hb) (a := 0) h0
      (by rw [hSv, zero_smul])
    simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_smul, h2, hSv, smul_zero,
      sub_zero, add_zero] at h ⊢
    exact h

end Coord

end Riemannian
