/-
Distances on the round sphere.
-/
import Canon.Lemmas.Riemannian.LipschitzComplete
import Canon.Published3.Riemannian.RoundSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Distances on the round sphere

The distance of two points of the unit sphere is the angle between them
(`Published3.RoundSphere.riemannianEDist_eq`). It is at most the angle, since the points lie on a
great circle. It is at least the angle, since for `0 ≤ t < 1` the function `arcsin (t ⟪x, ·⟫)` does
not increase distances.
-/

open Bundle Filter MeasureTheory Metric Module Set Topology
open Published3.Riemannian (roundMetric)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Published3.RoundSphere

variable {n : ℕ}

/-- Two unit vectors lie on a great circle, at a distance that is the angle between them. -/
theorem exists_cos_sin_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : 2 ≤ finrank ℝ V) {y z : V} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ∃ e : V, ‖e‖ = 1 ∧ ⟪y, e⟫ = 0 ∧
      z = Real.cos (Real.arccos ⟪y, z⟫) • y + Real.sin (Real.arccos ⟪y, z⟫) • e := by
  set c := ⟪y, z⟫ with hc
  have hc1 : |c| ≤ 1 := by simpa [hy, hz] using abs_real_inner_le_norm y z
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc1
  set d := z - c • y with hd
  have hdy : ⟪y, d⟫ = 0 := by
    rw [hd, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy, ← hc]
    ring
  have hdn : ‖d‖ = √(1 - c ^ 2) := by
    refine (Real.sqrt_sq (norm_nonneg d)).symm.trans (congrArg Real.sqrt ?_)
    rw [hd, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hy, hz,
      real_inner_comm, ← hc, mul_one, sq_abs]
    ring
  obtain ⟨e, he, hye, hde⟩ : ∃ e : V, ‖e‖ = 1 ∧ ⟪y, e⟫ = 0 ∧ d = ‖d‖ • e := by
    rcases eq_or_ne d 0 with h0 | h0
    · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.ker_ne_bot_of_finrank_lt (f := (innerSL ℝ y : V →L[ℝ] ℝ).toLinearMap)
          (by rw [finrank_self]; omega))
      refine ⟨‖u‖⁻¹ • u, ?_, ?_, by simp [h0]⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
      · rw [real_inner_smul_right, show ⟪y, u⟫ = 0 from hu, mul_zero]
    · refine ⟨‖d‖⁻¹ • d, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · rw [real_inner_smul_right, hdy, mul_zero]
      · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]
  refine ⟨e, he, hye, ?_⟩
  rw [Real.cos_arccos hc₁ hc₂, Real.sin_arccos, ← hdn, ← hde, hd, add_sub_cancel]

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The inclusion of the sphere is differentiable. -/
private theorem mdifferentiableAt_coe (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x :=
  (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero

/-- A combination of two orthogonal unit vectors. -/
private theorem norm_add_smul_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {y e : V} (hy : ‖y‖ = 1) (he : ‖e‖ = 1) (hye : ⟪y, e⟫ = 0) (a b : ℝ) :
    ‖a • y + b • e‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hye, norm_smul, norm_smul, hy,
    he]
  simp

/-- The great circle through the unit vector `y` in the direction of the unit vector `e`. -/
def greatCircle {y e : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1) (he : ‖e‖ = 1)
    (hye : ⟪y, e⟫ = 0) : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  codRestrict (fun t => Real.cos t • y + Real.sin t • e) _ fun t => by
    rw [mem_sphere_zero_iff_norm]
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_add_smul_sq hy he hye, Real.cos_sq_add_sin_sq]

section GreatCircle

variable {y e : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1) (he : ‖e‖ = 1) (hye : ⟪y, e⟫ = 0)

/-- A great circle is smooth. -/
theorem contMDiff_greatCircle : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 (greatCircle hy he hye) := by
  have h : ContDiff ℝ 1 fun t : ℝ => Real.cos t • y + Real.sin t • e :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  exact h.contMDiff.codRestrict_sphere fun t => (greatCircle hy he hye t).2

/-- A great circle has speed one. -/
theorem inner_velocity_greatCircle (t : ℝ) :
    (roundMetric n).inner (greatCircle hy he hye t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (greatCircle hy he hye) t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (greatCircle hy he hye) t (1 : ℝ)) = 1 := by
  have hd : HasDerivAt (fun t : ℝ => Real.cos t • y + Real.sin t • e)
      (-Real.sin t • y + Real.cos t • e) t :=
    ((Real.hasDerivAt_cos t).smul_const y).add ((Real.hasDerivAt_sin t).smul_const e)
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (fun t : ℝ => Real.cos t • y + Real.sin t • e) t (1 : ℝ) =
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ((↑) :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          (greatCircle hy he hye t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (greatCircle hy he hye) t (1 : ℝ)) :=
    mfderiv_comp_apply t (mdifferentiableAt_coe _)
      ((contMDiff_greatCircle hy he hye t).mdifferentiableAt one_ne_zero) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h
  have h1 := (hd.deriv.symm.trans fderiv_apply_one_eq_deriv.symm).trans h
  refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin (n + 1)) => ⟪a, b⟫) h1 h1).symm.trans ?_
  rw [real_inner_self_eq_norm_sq, norm_add_smul_sq hy he hye, neg_sq, Real.sin_sq_add_cos_sq]

/-- The distance of two points of a great circle is at most the length of the arc. -/
theorem riemannianEDist_greatCircle_le {t : ℝ} (ht : 0 ≤ t) :
    (letI : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      TangentSpace (𝓡 n) x) := ⟨(roundMetric n).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) (greatCircle hy he hye 0) (greatCircle hy he hye t)) ≤
      ENNReal.ofReal t := by
  let _ : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
    TangentSpace (𝓡 n) x) := ⟨(roundMetric n).toRiemannianMetric⟩
  refine (Manifold.riemannianEDist_le_pathELength
    (contMDiff_greatCircle hy he hye).contMDiffOn rfl rfl ht).trans_eq ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have h (s : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (greatCircle hy he hye) s (1 : ℝ)‖ₑ = 1 := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    exact (congrArg (fun a => ENNReal.ofReal √a) (inner_velocity_greatCircle hy he hye s)).trans
      (by simp)
  refine (lintegral_congr h).trans ?_
  simp

end GreatCircle

/-- The distance of two points of the unit sphere is at most the angle between them. -/
theorem riemannianEDist_le (hn : n ≠ 0) (x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (letI : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      TangentSpace (𝓡 n) x) := ⟨(roundMetric n).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y) ≤
      ENNReal.ofReal (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫) := by
  have hx := mem_sphere_zero_iff_norm.1 x.2
  obtain ⟨e, he, hxe, hy⟩ := exists_cos_sin_eq (by rw [finrank_euclideanSpace_fin]; omega) hx
    (mem_sphere_zero_iff_norm.1 y.2)
  refine le_trans (le_of_eq ?_) (riemannianEDist_greatCircle_le hx he hxe (Real.arccos_nonneg _))
  congr 1
  · exact Subtype.ext (by simp [greatCircle])
  · exact Subtype.ext hy

/-- For a number `t` between zero and one and a unit vector `p` the function `arcsin (t ⟪p, x⟫)`
does not increase distances on the unit sphere. -/
private theorem abs_mfderiv_arcsin_le {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = 1) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t < 1) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      Real.arcsin (t * ⟪p, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫)) ∧
    ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v : TangentSpace (𝓡 n) x),
      @abs ℝ _ _ (mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          Real.arcsin (t * ⟪p, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫)) x v) ≤
        √((roundMetric n).inner x v v) := by
  have hc (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      |⟪p, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫| ≤ 1 := by
    simpa [hp] using abs_real_inner_le_norm p (x : EuclideanSpace ℝ (Fin (n + 1)))
  have hlt (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      |t * ⟪p, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫| < 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 (hc x)).trans_lt h1
  have hne (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      t * ⟪p, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ ≠ -1 ∧
        t * ⟪p, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ ≠ 1 :=
    ⟨(abs_lt.1 (hlt x)).1.ne', (abs_lt.1 (hlt x)).2.ne⟩
  have hcd (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ContDiffAt ℝ 1
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) => Real.arcsin (t * ⟪p, z⟫))
      (x : EuclideanSpace ℝ (Fin (n + 1))) :=
    ContDiffAt.comp (g := Real.arcsin) (x : EuclideanSpace ℝ (Fin (n + 1)))
      (Real.contDiffAt_arcsin (hne x).1 (hne x).2)
      (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))
  refine ⟨fun x => (hcd x).contMDiffAt.comp x (contMDiff_coe_sphere x), fun x v => ?_⟩
  set c := ⟪p, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ with hcdef
  have hx := mem_sphere_zero_iff_norm.1 x.2
  set w : EuclideanSpace ℝ (Fin (n + 1)) :=
    mvfderiv (𝓡 n) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) x v with hw
  have hxw : ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), w⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (range_mvfderiv_subtypeVal (n := n) x ▸ LinearMap.mem_range_self _ v)
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) => Real.arcsin (t * ⟪p, z⟫))
      ((1 / √(1 - (t * c) ^ 2)) • t • innerSL ℝ p) (x : EuclideanSpace ℝ (Fin (n + 1))) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.arcsin) _ (Real.hasDerivAt_arcsin (hne x).1 (hne x).2)
      ((innerSL ℝ p).hasFDerivAt.const_mul t)
  have hm : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      Real.arcsin (t * ⟪p, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫)) x v =
        1 / √(1 - (t * c) ^ 2) * (t * ⟪p, w⟫) := by
    refine (mfderiv_comp_apply x hd.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_coe x) v).trans ?_
    rw [mfderiv_eq_fderiv, hd.fderiv]
    rfl
  have hin : (roundMetric n).inner x v v = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hpw : ⟪p, w⟫ ^ 2 ≤ (1 - c ^ 2) * ‖w‖ ^ 2 := by
    have h2 : ⟪p - c • (x : EuclideanSpace ℝ (Fin (n + 1))), w⟫ = ⟪p, w⟫ := by
      rw [inner_sub_left, real_inner_smul_left, hxw, mul_zero, sub_zero]
    have h3 : ‖p - c • (x : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hp, hx, ← hcdef,
        mul_one, sq_abs]
      ring
    rw [← h2, ← h3, ← mul_pow, ← sq_abs]
    gcongr
    exact abs_real_inner_le_norm _ _
  have hpos : 0 < 1 - (t * c) ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (hlt x))
  rw [hm, hin, Real.sqrt_sq (norm_nonneg w), one_div, abs_mul, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
  have ht : t ^ 2 ≤ 1 := pow_le_one₀ h0 h1.le
  nlinarith [mul_le_mul_of_nonneg_left hpw (sq_nonneg t), mul_nonneg (sub_nonneg.2 ht)
    (sq_nonneg ‖w‖)]

/-- The distance of two points of the unit sphere is the angle between them. -/
theorem riemannianEDist_eq (hn : n ≠ 0) (x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (letI : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      TangentSpace (𝓡 n) x) := ⟨(roundMetric n).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y) =
      ENNReal.ofReal (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫) := by
  let _ : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
    TangentSpace (𝓡 n) x) := ⟨(roundMetric n).toRiemannianMetric⟩
  refine le_antisymm (riemannianEDist_le hn x y) ?_
  have hx := mem_sphere_zero_iff_norm.1 x.2
  set c := ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫ with hc
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal |Real.arcsin (t * 1) - Real.arcsin (t * c)|)
      (𝓝[<] 1) (𝓝 (ENNReal.ofReal (Real.arccos c))) := by
    have h : Continuous fun t : ℝ =>
        ENNReal.ofReal |Real.arcsin (t * 1) - Real.arcsin (t * c)| :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h1 := (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [one_mul, one_mul, Real.arcsin_one, ← Real.arccos_eq_pi_div_two_sub_arcsin,
      abs_of_nonneg (Real.arccos_nonneg c)] at h1
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  obtain ⟨hs, hb⟩ := abs_mfderiv_arcsin_le hx ht.1.le ht.2
  have h := _root_.Riemannian.ofReal_abs_sub_le_riemannianEDist_of_mfderiv hs (fun z v => by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (hb z v)) x y
  rwa [real_inner_self_eq_norm_sq, hx, one_pow] at h

end Published3.RoundSphere
