/-
The radial equations of a metric in normal coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.FlowBootstrap
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBootstrap
import Mathlib.Analysis.Convex.Star

/-!
# Metrics in normal coordinates along rays

In normal coordinates the rays are geodesics, `Γ_y(y, y) = 0`. With the operator
`V_y = Γ_y(·, y)` and the radial curvature `Q_y = R_y(·, y) y` one has, at the point `y` and
differentiating in the direction `y`,

* `∂ g (v, w) = g (V v, w) + g (v, V w)`,
* `∂ V + V + V² + Q = 0`.

These are the equations of Jacobi fields in the form of Riccati.  The curvature term is a
bilinear expression in the inverse metric and the components of the curvature tensor.

* `Riemannian.Coord.IsNormalMetricOn`: a metric in normal coordinates on a star-shaped open set.
* `Riemannian.Coord.IsNormalMetricOn.fderiv_radial`, `fderiv_radialOp`: the two equations.
* `Riemannian.Coord.radialCurvature_apply`: the curvature term.
* `Riemannian.Coord.norm_rmJet_le`, `norm_ginvVal_le`: the sizes of these components.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The metric `g` is written in normal coordinates on the star-shaped open set `U`: the rays
from `0` are geodesics and `g 0` is the inner product of the coordinates. -/
structure IsNormalMetricOn (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)) :
    Prop extends IsMetricOn g U where
  /-- The domain is star-shaped about the origin. -/
  starConvex : StarConvex ℝ (0 : Space n) U
  /-- The rays from the origin are geodesics. -/
  radial : ∀ y ∈ U, christoffel g y y y = 0
  /-- The metric at the origin is the inner product. -/
  at_zero : ∀ v w : Space n, g 0 v w = ⟪v, w⟫

/-- The operator `v ↦ Γ_y(v, y)`, the covariant derivative of the position field less the
identity. -/
noncomputable def radialOp (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    Space n →L[ℝ] Space n :=
  (christoffelCLM g y).flip y

/-- The value of the radial operator. -/
theorem radialOp_apply (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y v : Space n) :
    radialOp g y v = christoffel g y v y := rfl

/-- A form composed with an operator, symmetrised: `(v, w) ↦ B (A v, w) + B (A w, v)`. -/
noncomputable def symComp (n : ℕ) :
    (Space n →L[ℝ] Space n →L[ℝ] ℝ) →L[ℝ] (Space n →L[ℝ] Space n) →L[ℝ]
      Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (A : Space n →L[ℝ] Space n) =>
      B.comp A + (B.comp A).flip)
    (fun B B' A => by ext; simp; ring)
    (fun c B A => by ext; simp)
    (fun B A A' => by ext; simp; ring)
    (fun c B A => by ext; simp)).toContinuousBilinearMap

/-- The value of `symComp`. -/
theorem symComp_apply (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (A : Space n →L[ℝ] Space n)
    (v w : Space n) : symComp n B A v w = B (A v) w + B (A w) v := rfl

/-- The norm of a symmetrised composition is at most twice the product of the norms. -/
theorem norm_symComp_le (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (A : Space n →L[ℝ] Space n) :
    ‖symComp n B A‖ ≤ 2 * ‖B‖ * ‖A‖ :=
  calc ‖B.comp A + (B.comp A).flip‖ ≤ ‖B.comp A‖ + ‖(B.comp A).flip‖ := norm_add_le _ _
    _ ≤ 2 * ‖B‖ * ‖A‖ := by
        rw [ContinuousLinearMap.opNorm_flip]
        linarith [ContinuousLinearMap.opNorm_comp_le B A]

namespace IsNormalMetricOn

variable (h : IsNormalMetricOn g U)
include h

/-- A nonempty domain of normal coordinates contains the origin. -/
theorem zero_mem (hy : y ∈ U) : (0 : Space n) ∈ U := by
  simpa using h.starConvex.smul_mem hy le_rfl zero_le_one

/-- The segment from the origin lies in the domain. -/
theorem smul_mem (hy : y ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • y ∈ U :=
  h.starConvex.smul_mem hy ht.1 ht.2

/-- The Christoffel symbols vanish at the centre of normal coordinates. -/
theorem christoffelCLM_zero (h0 : (0 : Space n) ∈ U) : christoffelCLM g 0 = 0 := by
  have hdiag : ∀ v, christoffelCLM g 0 v v = 0 := fun v => by
    let f : ℝ → Space n := fun s => christoffelCLM g (s • v) v v
    have hc : ContinuousAt f 0 := by
      have hC := (h.contDiffOn_christoffelCLM.continuousOn.continuousAt
        (h.isOpen.mem_nhds h0))
      exact (ContinuousAt.comp_of_eq hC (continuous_id.smul continuous_const).continuousAt
        (zero_smul ℝ v)).clm_apply continuousAt_const |>.clm_apply continuousAt_const
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), f s = 0 := by
      have hU : ∀ᶠ s in 𝓝 (0 : ℝ), s • v ∈ U :=
        (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (h.isOpen.mem_nhds (by simpa using h0))
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with s hs hs0
      have e := h.radial _ hs
      simp only [← christoffelCLM_apply, map_smul, smul_apply, smul_smul] at e
      exact (smul_eq_zero.1 e).resolve_left (mul_ne_zero hs0 hs0)
    have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun _ hs => hs.symm))
    simpa [f] using this
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have e := hdiag (v + w)
  simp only [map_add, add_apply, hdiag, zero_add, add_zero] at e
  rw [show christoffelCLM g 0 w v = christoffelCLM g 0 v w from christoffel_comm h.symm 0 w v,
    ← two_smul ℝ] at e
  simpa using (smul_eq_zero.1 e).resolve_left two_ne_zero

/-- The differential of the metric vanishes at the centre. -/
theorem fderiv_metric_zero (h0 : (0 : Space n) ∈ U) : fderiv ℝ g 0 = 0 := by
  ext a v w
  rw [fderiv_eq_christoffel h.symm (h.isInvertible h0), ← christoffelCLM_apply,
    ← christoffelCLM_apply, h.christoffelCLM_zero h0]
  simp

/-- The first variation along a ray: `∂ g = g (V ·, ·) + g (·, V ·)`. -/
theorem fderiv_radial (hy : y ∈ U) : fderiv ℝ g y y = symComp n (g y) (radialOp g y) := by
  ext v w
  rw [symComp_apply, fderiv_eq_christoffel h.symm (h.isInvertible hy),
    christoffel_comm h.symm y y v, christoffel_comm h.symm y y w, radialOp_apply, radialOp_apply,
    h.symm y v]

/-- The radial operator is smooth. -/
theorem contDiffOn_radialOp : ContDiffOn ℝ ∞ (radialOp g) U :=
  (((ContinuousLinearMap.flipₗᵢ ℝ (Space n) (Space n) (Space n)).toContinuousLinearEquiv.contDiff
    ).comp_contDiffOn h.contDiffOn_christoffelCLM).clm_apply contDiffOn_id

/-- The derivative of the radial operator. -/
theorem fderiv_radialOp_apply (hy : y ∈ U) (w v : Space n) :
    fderiv ℝ (radialOp g) y w v =
      fderiv ℝ (christoffelCLM g) y w v y + christoffelCLM g y v w := by
  have hd := ((h.contDiffOn_radialOp.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  have hd' := ((h.differentiableAt_christoffelCLM hy).hasFDerivAt.clm_apply
    (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_id y)
  have e := congrArg (fun L : Space n →L[ℝ] Space n => L w) (hd.unique hd')
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, zero_apply, map_zero, zero_add, id_eq] at e
  rw [e, add_comm]

/-- The derivative of the radial operator vanishes at the centre. -/
theorem fderiv_radialOp_zero (h0 : (0 : Space n) ∈ U) : fderiv ℝ (radialOp g) 0 = 0 := by
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
  rw [h.fderiv_radialOp_apply h0, h.christoffelCLM_zero h0]
  simp

/-- **The Riccati equation along a ray**: `∂V + V + V² + R(·, y) y = 0`. -/
theorem fderiv_radialOp (hy : y ∈ U) (v : Space n) :
    fderiv ℝ (radialOp g) y y v + radialOp g y v + radialOp g y (radialOp g y v) +
      curvature g y v y y = 0 := by
  set C := christoffelCLM g with hC
  have hs : ∀ z a b, C z a b = C z b a := fun z a b => christoffel_comm h.symm z a b
  have hz : ∀ z ∈ U, C z z z = 0 := fun z hz => h.radial z hz
  -- differentiate `Γ_y(y, y) = 0` in the direction `v`
  have hd : HasFDerivAt C (fderiv ℝ C y) y :=
    (h.differentiableAt_christoffelCLM hy).hasFDerivAt
  have h1 := (hd.clm_apply (hasFDerivAt_id y)).clm_apply (hasFDerivAt_id y)
  have h2 : HasFDerivAt (fun z => C z z z) (0 : Space n →L[ℝ] Space n) y :=
    (hasFDerivAt_const (0 : Space n) y).congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hy) hz)
  have h3 := congrArg (fun L : Space n →L[ℝ] Space n => L v) (h2.unique h1)
  simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, id_eq] at h3
  rw [h.curvature_eq hy, h.fderiv_radialOp_apply hy, ← hC]
  simp only [radialOp, ← hC, ContinuousLinearMap.flip_apply, hz y hy, map_zero]
  rw [hs y (C y v y) y]
  rw [hs y y v] at h3
  linear_combination (norm := module) -h3

end IsNormalMetricOn

/-- The tuple of the components of `∇^m Rm` at a point. -/
noncomputable def rmJet (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (m : ℕ) (y : Space n) :
    (Fin (4 + m) → Fin n) → ℝ :=
  fun a => covIter g m (rmComp g) a y

/-- The components `R_ijkp`, indexed in the order `j, k, i, p`. -/
noncomputable def radialSlots (n : ℕ) :
    ((Fin 4 → Fin n) → ℝ) →L[ℝ] (Fin n → Fin n → Fin n → Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun p =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 → Fin n => ℝ) ![i, j, k, p]

/-- The operator `v ↦ v^i N_ip g^pl`. -/
noncomputable def raiseMap (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) →L[ℝ] Space n →L[ℝ] Space n :=
  (LinearMap.mk₂ ℝ
    (fun (G N : Fin n → Fin n → ℝ) => dirCLM (n := n) (Space n) fun i =>
      ∑ l, (∑ p, N i p * G p l) • (vec l : Space n))
    (fun G G' N => by
      rw [← map_add]; congr 1; funext i
      simp [mul_add, Finset.sum_add_distrib, add_smul])
    (fun c G N => by
      rw [← map_smul]; congr 1; funext i
      simp only [Pi.smul_apply, Finset.smul_sum, smul_smul, Finset.mul_sum, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => congrArg (· • (vec l : Space n))
        (Finset.sum_congr rfl fun p _ => by ring))
    (fun G N N' => by
      rw [← map_add]; congr 1; funext i
      simp [add_mul, Finset.sum_add_distrib, add_smul])
    (fun c G N => by
      rw [← map_smul]; congr 1; funext i
      simp [Finset.smul_sum, smul_smul, Finset.mul_sum, mul_assoc])).toContinuousBilinearMap

/-- The radial curvature `v ↦ R_y(v, y) y`, from the inverse metric and the components. -/
noncomputable def radialCurvature (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    Space n →L[ℝ] Space n :=
  raiseMap n (ginvVal g y) (dirCLM _ (dirCLM _ (radialSlots n (rmJet g 0 y)) y) y)

/-- The radial curvature is the curvature tensor on the radial vector. -/
theorem radialCurvature_apply (hg : IsMetricOn g U) (hy : y ∈ U) (v : Space n) :
    radialCurvature g y v = curvature g y v y y := by
  have hc := hg.curvature_eq hy
  have lin1 : ∀ u p q, ∑ a, u a • curvature g y (vec a) p q = curvature g y u p q := fun u p q => by
    conv_rhs => rw [← sum_smul_vec u]
    simp only [hc, map_sum, map_smul, sum_apply, smul_apply, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have lin2 : ∀ u q p, ∑ a, u a • curvature g y p (vec a) q = curvature g y p u q := fun u q p => by
    conv_rhs => rw [← sum_smul_vec u]
    simp only [hc, map_sum, map_smul, sum_apply, smul_apply, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have lin3 : ∀ u p q, ∑ a, u a • curvature g y p q (vec a) = curvature g y p q u := fun u p q => by
    conv_rhs => rw [← sum_smul_vec u]
    simp only [hc, map_sum, map_smul, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have key : ∀ i j k l, riem g i j k l y =
      ∑ p, rmJet g 0 y ![i, j, k, p] * ginvVal g y p l := fun i j k l => by
    calc riem g i j k l y = ∑ q, riem g i j k q y * (if q = l then 1 else 0) := by simp
      _ = ∑ q, riem g i j k q y * ∑ p, gram g y q p * ginv g p l y := by
          simp only [sum_gram_mul_ginv hg hy]
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [rmJet, covIter, rmComp, ginvVal, Finset.sum_mul, mul_assoc]
  have hvec : ∀ i j k, curvature g y (vec i) (vec j) (vec k) =
      ∑ l, riem g i j k l y • (vec l : Space n) := fun i j k => (sum_smul_vec _).symm
  calc radialCurvature g y v = ∑ i, v i • ∑ j, y j • ∑ k, y k •
        curvature g y (vec i) (vec j) (vec k) := by
        simp only [radialCurvature, raiseMap, LinearMap.toContinuousBilinearMap_apply,
          LinearMap.mk₂_apply, dirCLM_apply, hvec, key, radialSlots]
        simp only [ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.smul_sum, smul_smul,
          Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => enter [2, j]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        conv_rhs => enter [2, j]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          congr 1; ring
    _ = ∑ a, v a • curvature g y (vec a) y y := by
        refine Finset.sum_congr rfl fun a _ => congrArg (v a • ·) ?_
        conv_rhs => rw [← lin2 y y (vec a)]
        refine Finset.sum_congr rfl fun b _ => congrArg (y b • ·) ?_
        rw [← lin3 y (vec a) (vec b)]
    _ = _ := lin1 v y y

/-- The components of `∇^m Rm` are smooth. -/
theorem contDiffOn_rmJet (hg : IsMetricOn g U) (m : ℕ) : ContDiffOn ℝ ∞ (rmJet g m) U :=
  contDiffOn_pi.2 fun a => contDiffOn_covIter hg (contDiffOn_rmComp hg) m a

/-- The components of the inverse metric are smooth. -/
theorem contDiffOn_ginvVal (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (ginvVal g) U :=
  contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => contDiffOn_ginv hg i j

/-- The radial curvature is smooth. -/
theorem contDiffOn_radialCurvature (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (radialCurvature g) U :=
  ((raiseMap n).contDiff.comp_contDiffOn (contDiffOn_ginvVal hg)).clm_apply
    (((dirCLM (n := n) (Fin n → Fin n → ℝ)).contDiff.comp_contDiffOn
      (((dirCLM (n := n) (Fin n → Fin n → Fin n → ℝ)).contDiff.comp_contDiffOn
      ((radialSlots n).contDiff.comp_contDiffOn (contDiffOn_rmJet hg 0))).clm_apply
        contDiffOn_id)).clm_apply contDiffOn_id)

/-- The inverse metric is bounded by `2 n` where `g ≥ |v|² / 2`. -/
theorem norm_ginvVal_le (hg : IsMetricOn g U) (hy : y ∈ U)
    (hlo : ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ g y v v) : ‖ginvVal g y‖ ≤ 2 * n := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  exact (abs_ginv_le hg hy one_half_pos hlo i j).trans_eq (by ring)

/-- The components of `∇^m Rm` are bounded by its norm where `g ≤ 2 |v|²`. -/
theorem norm_rmJet_le (hg : IsMetricOn g U) (hy : y ∈ U)
    (hhi : ∀ v, g y v v ≤ 2 * ‖v‖ ^ 2) (m : ℕ) :
    ‖rmJet g m y‖ ≤ 2 ^ (4 + m) * √(derivSq g m y) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [Real.norm_eq_abs]
  refine (abs_apply_le hg hy hhi (S := covIter g m (rmComp g)) le_rfl a).trans ?_
  rw [Real.sqrt_mul (compSq_nonneg hg hy _), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity,
    le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero⟩) (Real.sqrt_nonneg _)

end Coord

end Riemannian
