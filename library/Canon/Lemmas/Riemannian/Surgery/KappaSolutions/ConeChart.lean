/-
Flat metrics with a function whose Hessian is the metric are locally Euclidean cones.
-/
import Canon.Lemmas.Analysis.AffineIsometryRigidity
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.Frame

/-!
# Flat cones in coordinates

Let `g` be a flat metric in coordinates and `φ` a function with `Hess φ = g` and `|dφ|² = 2 φ`.
If `X` is the gradient of `φ` then `∇X = id`, so a parallel frame `A` carries `X` to a map
`F = A X` with `dF = A`: an isometry into Euclidean space with `|F|² = 2 φ`.

* `Riemannian.FlatCone.exists_isometry`: such a map on a ball about each point.
* `Riemannian.FlatCone.exists_linearIsometryEquiv`: an isometry between open sets of Euclidean
  space that keeps the norm is linear near each point.
* `Riemannian.FlatCone.hess_apply`, `Riemannian.FlatCone.sharp_apply`: the hypotheses in index
  notation give those without indices.
-/

open Set Metric Filter
open scoped ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.FlatCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {φ : E → ℝ}

/-- The gradient of `φ` for the metric `g`. -/
def sharp (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y : E) : E :=
  (g y).inverse (fderiv ℝ φ y)

/-- The gradient represents the differential. -/
theorem apply_sharp (h : IsMetricOn g U) {y : E} (hy : y ∈ U) (φ : E → ℝ) :
    g y (sharp g φ y) = fderiv ℝ φ y :=
  (h.isInvertible hy).self_apply_inverse (fderiv ℝ φ y)

/-- The gradient of a smooth function is smooth. -/
theorem contDiffOn_sharp (h : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (sharp g φ) U := fun y hy =>
  ((h.isInvertible hy).contDiffAt_map_inverse.comp y (h.contDiffAt hy)).clm_apply
    ((hφ.contDiffAt (h.isOpen.mem_nhds hy)).fderiv_right (by simp)) |>.contDiffWithinAt

/-- If the Hessian of `φ` is the metric, the covariant derivative of its gradient is the
identity. -/
theorem hasFDerivAt_sharp (h : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hH : ∀ y ∈ U, ∀ u v,
      fderiv ℝ (fderiv ℝ φ) y u v - fderiv ℝ φ y (christoffel g y u v) = g y u v)
    {y : E} (hy : y ∈ U) :
    HasFDerivAt (sharp g φ)
      (ContinuousLinearMap.id ℝ E - (christoffelCLM g y).flip (sharp g φ y)) y := by
  have hX := (((contDiffOn_sharp h hφ).contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  refine hX.congr_fderiv (ContinuousLinearMap.ext fun u => (h.isInvertible hy).injective ?_)
  have h2 : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    ((hφ.contDiffAt (h.isOpen.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hd := ((((h.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt.clm_apply
    hX).congr_of_eventuallyEq (eventually_of_mem (h.isOpen.mem_nhds hy)
      fun z hz => (apply_sharp h hz φ).symm)).unique h2.hasFDerivAt
  refine ContinuousLinearMap.ext fun v => ?_
  have e := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) hd
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at e
  rw [fderiv_eq_christoffel h.symm (h.isInvertible hy)] at e
  have hs : g y (sharp g φ y) (christoffel g y u v) = fderiv ℝ φ y (christoffel g y u v) := by
    rw [apply_sharp h hy]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
    christoffelCLM_apply, map_sub]
  linarith [hH y hy u v]

/-- A map whose derivative solves the parallel transport equation keeps the metric. -/
theorem inner_eq_of_hasFDerivAt (h : IsMetricOn g U) {c : E} {r : ℝ} (hr : 0 < r)
    (hrU : closedBall c r ⊆ U) {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A (ball c r))
    (hAd : ∀ y ∈ ball c r, ∀ p, HasFDerivAt (fun z => A z p)
      ((A y).comp ((christoffelCLM g y).flip p)) y)
    (h0 : ∀ p q, ⟪A c p, A c q⟫ = g c p q) :
    ∀ y ∈ ball c r, ∀ p q, ⟪A y p, A y q⟫ = g y p q := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    (h.contDiffOn_christoffelCLM.continuousOn.mono hrU)
  have hU : ∀ y ∈ ball c r, y ∈ U := fun y hy => hrU (ball_subset_closedBall hy)
  let IP : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  set D : E → E →L[ℝ] E →L[ℝ] ℝ := fun y => g y - IP.bilinearComp (A y) (A y)
  have hDval : ∀ z p q, D z p q = g z p q - ⟪A z p, A z q⟫ := fun _ _ _ => rfl
  have hDdiff : ∀ y ∈ ball c r, DifferentiableAt ℝ D y := fun y hy => by
    have hs : ContDiffOn ℝ ∞ D (ball c r) :=
      contDiffOn_clm_apply.2 fun p => contDiffOn_clm_apply.2 fun q => by
        simp only [hDval]
        exact (((h.contDiffOn.mono hU).clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
          ((hA.clm_apply contDiffOn_const).inner ℝ (hA.clm_apply contDiffOn_const))
    exact (hs.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have hz : ∀ y ∈ ball c r, D y = 0 := by
    refine eqOn_zero_of_norm_fderiv_le (convex_ball c r) (mem_ball_self hr)
      (C := C + C) (f' := fun y => fderiv ℝ D y) (fun y hy => (hDdiff y hy).hasFDerivAt)
      (fun y hy u => ?_) ?_
    · have hval : ∀ p q, fderiv ℝ D y u p q =
          D y (christoffel g y u p) q + D y p (christoffel g y u q) := fun p q => by
        have e1 := (((h.contDiffAt (hU y hy)).differentiableAt (by simp)).hasFDerivAt.clm_apply
          (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const q y)
        have e := e1.sub ((hAd y hy p).inner ℝ (hAd y hy q))
        have hq := (((hDdiff y hy).hasFDerivAt.clm_apply (hasFDerivAt_const p y)).clm_apply
          (hasFDerivAt_const q y)).unique
            (e.congr_of_eventuallyEq (Eventually.of_forall fun z => hDval z p q))
        have := congrArg (fun L : E →L[ℝ] ℝ => L u) hq
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero, zero_add,
          ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, christoffelCLM_apply] at this
        rw [this, fderiv_eq_christoffel h.symm (h.isInvertible (hU y hy)), hDval, hDval]
        ring
      have h0' : 0 ≤ C * ‖u‖ :=
        mul_nonneg ((norm_nonneg _).trans (hC y (ball_subset_closedBall hy))) (norm_nonneg _)
      have hω : ∀ p, ‖christoffel g y u p‖ ≤ C * ‖u‖ * ‖p‖ := fun p =>
        ((christoffelCLM g y).le_opNorm₂ u p).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hC y (ball_subset_closedBall hy)) (norm_nonneg u))
          (norm_nonneg p))
      refine ContinuousLinearMap.opNorm_le_bound₂ _
        (mul_nonneg (by linarith) (norm_nonneg _)) fun p q => ?_
      rw [hval]
      refine (norm_add_le _ _).trans ?_
      have b1 : ‖D y (christoffel g y u p) q‖ ≤ ‖D y‖ * (C * ‖u‖ * ‖p‖) * ‖q‖ :=
        ((D y).le_opNorm₂ _ _).trans (by gcongr; exact hω p)
      have b2 : ‖D y p (christoffel g y u q)‖ ≤ ‖D y‖ * ‖p‖ * (C * ‖u‖ * ‖q‖) :=
        ((D y).le_opNorm₂ _ _).trans (by gcongr; exact hω q)
      calc _ ≤ ‖D y‖ * (C * ‖u‖ * ‖p‖) * ‖q‖ + ‖D y‖ * ‖p‖ * (C * ‖u‖ * ‖q‖) := add_le_add b1 b2
        _ = _ := by ring
    · exact ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q => by
        simp [hDval, h0]
  intro y hy p q
  have := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L p q) (hz y hy)
  simp [hDval, sub_eq_zero] at this
  exact this.symm

/-- A flat metric has a flat connection form. -/
theorem christoffelCLM_flat (h : IsMetricOn g U)
    (hR : ∀ y ∈ U, ∀ u v w, curvature g y u v w = 0) {y : E} (hy : y ∈ U) (u v : E) :
    fderiv ℝ (christoffelCLM g) y u v - fderiv ℝ (christoffelCLM g) y v u +
      (christoffelCLM g y u * christoffelCLM g y v -
        christoffelCLM g y v * christoffelCLM g y u) = 0 := by
  refine ContinuousLinearMap.ext fun p => ?_
  have hc := hR y hy u v p
  rw [h.curvature_eq hy] at hc
  simp only [add_apply, sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    zero_apply]
  linear_combination (norm := module) hc

/-- **A flat cone is locally Euclidean.** -/
theorem exists_isometry (h : IsMetricOn g U) (hR : ∀ y ∈ U, ∀ u v w, curvature g y u v w = 0)
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hH : ∀ y ∈ U, ∀ u v,
      fderiv ℝ (fderiv ℝ φ) y u v - fderiv ℝ φ y (christoffel g y u v) = g y u v)
    (hN : ∀ y ∈ U, fderiv ℝ φ y (sharp g φ y) = 2 * φ y) {c : E} (hc : c ∈ U) :
    ∃ r > 0, ball c r ⊆ U ∧ ∃ F : E → E, ContDiffOn ℝ ∞ F (ball c r) ∧ ∀ y ∈ ball c r,
      φ y = ‖F y‖ ^ 2 / 2 ∧ ∀ u v, ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫ = g y u v := by
  obtain ⟨R, hR0, hRU⟩ := Metric.isOpen_iff.1 h.isOpen c hc
  have hr : R / 2 < R := by linarith
  have hballU : closedBall c (R / 2) ⊆ U := (closedBall_subset_ball hr).trans hRU
  obtain ⟨A, hA, hAc, hAd⟩ := FlatPrimitive.exists_primitive (a := christoffelCLM g) hr
    (h.contDiffOn_christoffelCLM.mono hRU) fun x hx u v => christoffelCLM_flat h hR (hRU hx) u v
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_inner_eq (P := E) (W := E) rfl (g c)
    (fun p q => h.symm c p q) (fun p hp => h.pos c hc p hp)
  set T : E → E →L[ℝ] E := fun y => (Φ : E →L[ℝ] E).comp (A y) with hT
  have hTd : ∀ y ∈ ball c (R / 2), ∀ p,
      HasFDerivAt (fun z => T z p) ((T y).comp ((christoffelCLM g y).flip p)) y := by
    intro y hy p
    have := (Φ : E →L[ℝ] E).hasFDerivAt.comp y ((hAd y hy).clm_apply (hasFDerivAt_const p y))
    refine HasFDerivAt.congr_fderiv this ?_
    ext u
    simp [hT, ContinuousLinearMap.mul_def]
  have hTs : ContDiff ℝ ∞ T := contDiff_const.clm_comp hA
  have hTi := inner_eq_of_hasFDerivAt h (by linarith) hballU hTs.contDiffOn hTd
    (fun p q => by simp [hT, hAc, hΦ])
  have hTfull : ∀ y ∈ ball c (R / 2), HasFDerivAt T (fderiv ℝ T y) y := fun y _ =>
    (hTs.differentiable (by simp) y).hasFDerivAt
  refine ⟨R / 2, by linarith, (ball_subset_closedBall).trans hballU,
    fun y => T y (sharp g φ y), hTs.contDiffOn.clm_apply
      ((contDiffOn_sharp h hφ).mono (ball_subset_closedBall.trans hballU)), fun y hy => ?_⟩
  have hyU : y ∈ U := hballU (ball_subset_closedBall hy)
  have hd : fderiv ℝ (fun z => T z (sharp g φ z)) y = T y := by
    rw [((hTfull y hy).clm_apply (hasFDerivAt_sharp h hφ hH hyU)).fderiv]
    refine ContinuousLinearMap.ext fun u => ?_
    have e := congrArg (fun L : E →L[ℝ] E => L u)
      (((hTfull y hy).clm_apply (hasFDerivAt_const (sharp g φ y) y)).unique (hTd y hy _))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      sub_apply, ContinuousLinearMap.id_apply, map_sub, ContinuousLinearMap.comp_zero,
      zero_add] at e ⊢
    rw [e]
    abel
  refine ⟨?_, fun u v => by rw [hd, hTi y hy]⟩
  rw [← real_inner_self_eq_norm_sq, hTi y hy, apply_sharp h hyU, hN y hyU]
  ring

/-- **Rigidity.** A smooth isometry between open sets of Euclidean space that keeps the norm is
near each point an orthogonal map. -/
theorem exists_linearIsometryEquiv {h : E → E} {z : E}
    (hh : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ h y ∧ ‖h y‖ = ‖y‖ ∧
      ∀ u v, ⟪fderiv ℝ h y u, fderiv ℝ h y v⟫ = ⟪u, v⟫) :
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ᶠ y in 𝓝 z, h y = O y := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hh
  obtain ⟨A, hA⟩ := exists_affineIsometryEquiv_eqOn isOpen_ball (convex_ball z r).isPreconnected
    (mem_ball_self hr) (fun y hy => (hb y hy).1.contDiffWithinAt) fun y hy => (hb y hy).2.2
  -- the translation vanishes, as the norm is kept on a ball
  set O := A.linearIsometryEquiv
  have hAy : ∀ y, A y = O y + A 0 := congrFun A.coe_eq_linear_add
  set c := O.symm (A 0)
  have hnorm : ∀ y ∈ ball z r, 2 * ⟪y, c⟫ + ‖c‖ ^ 2 = 0 := fun y hy => by
    have h1 : ‖y + c‖ = ‖y‖ := by
      rw [← O.norm_map (y + c), map_add, LinearIsometryEquiv.apply_symm_apply, ← hAy, ← hA hy,
        (hb y hy).2.1]
    have h2 := norm_add_sq_real y c
    rw [h1] at h2
    linarith
  have hc : c = 0 := by
    set t := r / (2 * (‖c‖ + 1))
    have ht : 0 < t := by positivity
    have hmem : z + t • c ∈ ball z r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg c]
    have h1 := hnorm _ hmem
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have h2 : t * ‖c‖ ^ 2 = 0 := by linarith [hnorm z (mem_ball_self hr)]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h2).resolve_left ht.ne'))
  refine ⟨O, eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun y hy => ?_⟩
  rw [hA hy, hAy, ← O.apply_symm_apply (A 0)]
  show O y + O c = O y
  rw [hc, map_zero, add_zero]

section Index

open Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {φ : Space n → ℝ} {y : Space n}

/-- A Hessian equal to the metric in index notation is so on vectors. -/
theorem hess_apply (hU : IsMetricOn g U) (hy : y ∈ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (h : ∀ i j, hess g φ i j y = gram g y i j) (u v : Space n) :
    fderiv ℝ (fderiv ℝ φ) y u v - fderiv ℝ φ y (christoffel g y u v) = g y u v := by
  let B : Space n →L[ℝ] Space n →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ φ) y -
      (ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ (fderiv ℝ φ y)).comp (christoffelCLM g y)
  have hB : B = g y := by
    refine ContinuousLinearMap.coe_inj.1 ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => ?_)
    refine ContinuousLinearMap.coe_inj.1 ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun j => ?_)
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    show fderiv ℝ (fderiv ℝ φ) y (vec i) (vec j) -
      fderiv ℝ φ y (christoffel g y (vec i) (vec j)) = gram g y i j
    rw [← h i j, Coord.hess, Coord.cov1]
    congr 1
    · have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
        (((hφ.contDiffAt (hU.isOpen.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt
          (by simp)).hasFDerivAt
      show _ = fderiv ℝ (fun z => fderiv ℝ φ z (vec j)) y (vec i)
      rw [(hd.clm_apply (hasFDerivAt_const (vec j) y)).fderiv]
      simp
    · rw [fderiv_apply_eq_sum]
      rfl
  exact congrArg (fun L : Space n →L[ℝ] Space n →L[ℝ] ℝ => L u v) hB

/-- The squared length of the differential is its value on the gradient. -/
theorem sharp_apply (hU : IsMetricOn g U) (hy : y ∈ U) :
    fderiv ℝ φ y (sharp g φ y) = gradInner g φ φ y := by
  set X := sharp g φ y
  have hX : ∀ j, pd j φ y = ∑ p, X p * gram g y p j := fun j => by
    rw [pd, ← apply_sharp hU hy φ]
    show g y X (vec j) = _
    conv_lhs => rw [← sum_smul_vec X]
    simp [gram, map_sum]
  have hX' : ∀ i, X i = ∑ j, ginv g i j y * pd j φ y := fun i => by
    calc X i = ∑ p, X p * ∑ j, gram g y p j * ginv g j i y := by
          simp [sum_gram_mul_ginv hU hy]
      _ = _ := by
          simp only [hX, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by
            rw [ginv_symm hU y i j]; ring
  rw [fderiv_apply_eq_sum]
  simp only [hX', gradInner, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Index

end Riemannian.FlatCone
