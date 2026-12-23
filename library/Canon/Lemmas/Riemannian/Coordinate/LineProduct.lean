/-
The curvature of a product with a line.
-/
import Canon.Lemmas.Riemannian.Coordinate.Transform

/-!
# The product of a metric with a line

For coordinates `L : F × ℝ ≃ E` and a metric `h` on `F`, `lineProduct L h` is `h + ds²` read on
`E`.  Its Christoffel symbols, curvature and Ricci tensor are those of `h`.

* `Riemannian.lineProduct`, `Riemannian.isMetricOn_lineProduct`.
* `Riemannian.christoffel_lineProduct`, `Riemannian.curvature_lineProduct`.
* `Riemannian.ricci_lineProduct`.
* `Riemannian.Coord.snocEquiv`, `Riemannian.Coord.scal_lineProduct`,
  `Riemannian.Coord.curvatureNormSq_lineProduct`: contractions in the standard coordinates.
-/

open Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : (F × ℝ) ≃L[ℝ] E)
  {h : F → F →L[ℝ] F →L[ℝ] ℝ} {W : Set F} {w : E}

/-- The metric `h + ds²` in the coordinates `L`. -/
noncomputable def lineProduct (h : F → F →L[ℝ] F →L[ℝ] ℝ) (w : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (h (L.symm w).1).bilinearComp ((ContinuousLinearMap.fst ℝ F ℝ).comp (L.symm : E →L[ℝ] F × ℝ))
      ((ContinuousLinearMap.fst ℝ F ℝ).comp (L.symm : E →L[ℝ] F × ℝ)) +
    ((ContinuousLinearMap.snd ℝ F ℝ).comp (L.symm : E →L[ℝ] F × ℝ)).smulRight
      ((ContinuousLinearMap.snd ℝ F ℝ).comp (L.symm : E →L[ℝ] F × ℝ))

theorem lineProduct_apply (u v : E) :
    lineProduct L h w u v = h (L.symm w).1 (L.symm u).1 (L.symm v).1 + (L.symm u).2 * (L.symm v).2 := by
  simp [lineProduct]

variable [FiniteDimensional ℝ E]

/-- The product with a line of a metric is a metric. -/
theorem isMetricOn_lineProduct (hh : IsMetricOn h W) :
    IsMetricOn (lineProduct L h) ((fun w => (L.symm w).1) ⁻¹' W) := by
  have hp : ContDiff ℝ ∞ fun w => (L.symm w).1 := contDiff_fst.comp L.symm.contDiff
  refine ⟨hh.isOpen.preimage hp.continuous, ?_, fun z u v => ?_, fun z hz u hu => ?_⟩
  · refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
    simp only [lineProduct_apply]
    exact (((hh.contDiffOn.comp hp.contDiffOn (mapsTo_preimage _ W)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const
  · rw [lineProduct_apply, lineProduct_apply, hh.symm, mul_comm]
  · rw [lineProduct_apply]
    rcases eq_or_ne (L.symm u).1 0 with h1 | h1
    · have h2 : (L.symm u).2 ≠ 0 := fun h2 =>
        hu (L.symm.injective (by rw [map_zero]; exact Prod.ext h1 h2))
      simp only [h1, map_zero, zero_add]
      exact mul_self_pos.2 h2
    · exact add_pos_of_pos_of_nonneg (hh.pos _ hz _ h1) (mul_self_nonneg _)

variable [FiniteDimensional ℝ F]

/-- The Christoffel symbols of a product with a line are those of the factor. -/
theorem christoffel_lineProduct (hh : IsMetricOn h W) (hw : (L.symm w).1 ∈ W) (u v : E) :
    christoffel (lineProduct L h) w u v =
      L (christoffel h (L.symm w).1 (L.symm u).1 (L.symm v).1, 0) := by
  have hm := isMetricOn_lineProduct L hh
  have hd : ∀ a b c, fderiv ℝ (lineProduct L h) w a b c =
      fderiv ℝ h (L.symm w).1 (L.symm a).1 (L.symm b).1 (L.symm c).1 := fun a b c => by
    rw [← fderiv_bilin_apply ((hm.contDiffAt hw).differentiableAt (by simp)),
      ← fderiv_bilin_apply ((hh.contDiffAt hw).differentiableAt (by simp))]
    simp only [lineProduct_apply]
    have h1 : HasFDerivAt (fun z : F => h z (L.symm b).1 (L.symm c).1)
        (fderiv ℝ (fun z : F => h z (L.symm b).1 (L.symm c).1) (L.symm w).1) (L.symm w).1 :=
      ((((hh.contDiffAt hw).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)).clm_apply (differentiableAt_const _)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : E => h (L.symm z).1 (L.symm b).1 (L.symm c).1 +
        (L.symm b).2 * (L.symm c).2) _ w := (h1.comp w ((ContinuousLinearMap.fst ℝ F ℝ).comp
      (L.symm : E →L[ℝ] F × ℝ)).hasFDerivAt).add_const _
    rw [h2.fderiv]
    rfl
  have hi := hm.isInvertible (y := w) hw
  refine hi.injective (ContinuousLinearMap.ext fun t => ?_)
  rw [christoffel, hi.self_apply_inverse, lineProduct_apply, L.symm_apply_apply, zero_mul,
    add_zero, christoffel, (hh.isInvertible hw).self_apply_inverse, christoffelLower_eq,
    christoffelLower_eq, hd, hd, hd]

/-- The curvature of a product with a line is that of the factor. -/
theorem curvature_lineProduct (hh : IsMetricOn h W) (hw : (L.symm w).1 ∈ W) (u v t : E) :
    curvature (lineProduct L h) w u v t =
      L (curvature h (L.symm w).1 (L.symm u).1 (L.symm v).1 (L.symm t).1, 0) := by
  have key : ∀ a b c, fderiv ℝ (fun z => christoffel (lineProduct L h) z b c) w a =
      L (fderiv ℝ (fun z => christoffel h z (L.symm b).1 (L.symm c).1) (L.symm w).1 (L.symm a).1,
        0) := fun a b c => by
    have h1 : HasFDerivAt (fun z => christoffel h z (L.symm b).1 (L.symm c).1)
        (fderiv ℝ (fun z => christoffel h z (L.symm b).1 (L.symm c).1) (L.symm w).1)
        (L.symm w).1 :=
      (((hh.differentiableAt_christoffelCLM hw).clm_apply (differentiableAt_const (L.symm b).1)).clm_apply
        (differentiableAt_const (L.symm c).1)).hasFDerivAt
    have h2 := ((L : F × ℝ →L[ℝ] E).comp (ContinuousLinearMap.inl ℝ F ℝ)).hasFDerivAt.comp w
      (h1.comp w ((ContinuousLinearMap.fst ℝ F ℝ).comp (L.symm : E →L[ℝ] F × ℝ)).hasFDerivAt)
    have h3 : HasFDerivAt (fun z => christoffel (lineProduct L h) z b c) _ w :=
      h2.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isMetricOn_lineProduct L hh).isOpen.mem_nhds hw)
        fun z hz => christoffel_lineProduct L hh hz b c)
    rw [h3.fderiv]
    rfl
  simp only [curvature, key, christoffel_lineProduct L hh hw, L.symm_apply_apply]
  rw [← map_sub, ← map_add, ← map_sub]
  congr 1
  simp

/-- The Ricci tensor of a product with a line is that of the factor. -/
theorem ricci_lineProduct {n m : ℕ} (L : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {W : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin m)} (hh : IsMetricOn h W) (hw : (L.symm w).1 ∈ W)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ricci (lineProduct L h) w u v = ricci h (L.symm w).1 (L.symm u).1 (L.symm v).1 := by
  rw [ricci_eq_trace (isMetricOn_lineProduct L hh) hw, ricci_eq_trace hh hw]
  set R := ((curvatureLM hh hw).flip (L.symm u).1).flip (L.symm v).1
  let p : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.fst ℝ _ ℝ).comp L.symm.toLinearMap
  let j : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    L.toLinearMap.comp (LinearMap.inl ℝ _ ℝ)
  have e : ((curvatureLM (isMetricOn_lineProduct L hh) hw).flip u).flip v = j.comp (R.comp p) :=
    LinearMap.ext fun a => by
      simp only [LinearMap.flip_apply, curvatureLM_apply, LinearMap.comp_apply, R, j, p]
      exact curvature_lineProduct L hh hw a u v
  rw [e, LinearMap.trace_comp_comm']
  congr 1
  refine LinearMap.ext fun a => ?_
  simp [p, j]

namespace Coord

/-- The standard coordinates on the product with a line: the line is the last axis. -/
noncomputable def snocEquiv (n : ℕ) : (Space n × ℝ) ≃L[ℝ] Space (n + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)
      invFun := fun x => (WithLp.toLp 2 fun i => x i.castSucc, x (Fin.last n))
      map_add' := fun p q => by ext i; induction i using Fin.lastCases <;> simp
      map_smul' := fun c p => by ext i; induction i using Fin.lastCases <;> simp
      left_inv := fun p => by ext <;> simp
      right_inv := fun x => by ext i; induction i using Fin.lastCases <;> simp }

@[simp]
theorem snocEquiv_symm_vec_castSucc {n : ℕ} (i : Fin n) :
    (snocEquiv n).symm (vec i.castSucc) = (vec i, 0) := by
  ext <;> simp [snocEquiv, vec, (Fin.castSucc_lt_last i).ne']

@[simp]
theorem snocEquiv_symm_vec_last (n : ℕ) :
    (snocEquiv n).symm (vec (Fin.last n)) = (0, 1) := by
  ext <;> simp [snocEquiv, vec, (Fin.castSucc_lt_last _).ne]

variable {n : ℕ} {h : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {W : Set (Space n)}
  {w : Space (n + 1)}

/-- Contraction with the inverse of a product metric. -/
theorem sum_inv_gram_lineProduct (hh : IsMetricOn h W) (hw : ((snocEquiv n).symm w).1 ∈ W)
    (S : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ i, ∑ a, (gram (lineProduct (snocEquiv n) h) w)⁻¹ i a * S i a =
      (∑ i, ∑ a, (gram h ((snocEquiv n).symm w).1)⁻¹ i a * S i.castSucc a.castSucc) +
        S (Fin.last n) (Fin.last n) := by
  set B := gram h ((snocEquiv n).symm w).1
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i a =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) a) (fun i' => Fin.lastCases 0 (fun a' => B⁻¹ i' a') a) i
  have hA : (gram (lineProduct (snocEquiv n) h) w)⁻¹ = A := by
    refine Matrix.inv_eq_right_inv (Matrix.ext fun i a => ?_)
    have hB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 (det_gram_pos hh hw).ne')
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction i using Fin.lastCases <;> induction a using Fin.lastCases <;>
      simp [gram, lineProduct_apply, A, Matrix.one_apply, (Fin.castSucc_lt_last _).ne,
        (Fin.castSucc_lt_last _).ne']
    rename_i i a
    simpa [Matrix.mul_apply, Matrix.one_apply, B, gram] using congrFun (congrFun hB i) a
  rw [hA]
  simp [Fin.sum_univ_castSucc, A]

/-- The scalar curvature of a product with a line is that of the factor. -/
theorem scal_lineProduct (hh : IsMetricOn h W) (hw : ((snocEquiv n).symm w).1 ∈ W) :
    scal (lineProduct (snocEquiv n) h) w = scal h ((snocEquiv n).symm w).1 := by
  have hric : ∀ i j, ric (lineProduct (snocEquiv n) h) i j w = ricci h ((snocEquiv n).symm w).1
      ((snocEquiv n).symm (vec i)).1 ((snocEquiv n).symm (vec j)).1 := fun i j =>
    ricci_lineProduct (snocEquiv n) hh hw (vec i) (vec j)
  simp only [scal, ginv, sum_inv_gram_lineProduct hh hw, hric, snocEquiv_symm_vec_castSucc,
    snocEquiv_symm_vec_last]
  rw [ricci_eq_trace hh hw 0 0]
  simp
  rfl

/-- The norm of the curvature of a product with a line is that of the factor. -/
theorem curvatureNormSq_lineProduct (hh : IsMetricOn h W)
    (hw : ((snocEquiv n).symm w).1 ∈ W) :
    curvatureNormSq (lineProduct (snocEquiv n) h) w =
      curvatureNormSq h ((snocEquiv n).symm w).1 := by
  have hg : ∀ {m : ℕ} (g : Space m → Space m →L[ℝ] Space m →L[ℝ] ℝ) (y : Space m),
      (Matrix.of fun i a => g y (EuclideanSpace.single i 1) (EuclideanSpace.single a 1)) =
        gram g y := fun g y => rfl
  have h0 : ∀ a b c : Space n, a = 0 ∨ b = 0 ∨ c = 0 →
      curvature h ((snocEquiv n).symm w).1 a b c = 0 := fun a b c habc => by
    rw [← curvatureLM_apply hh hw]
    rcases habc with rfl | rfl | rfl <;>
      simp only [map_zero, LinearMap.zero_apply]
  simp only [curvatureNormSq, hg, sum_inv_gram_lineProduct hh hw]
  simp only [curvature_lineProduct (snocEquiv n) hh hw, lineProduct_apply, ContinuousLinearEquiv.symm_apply_apply,
    snocEquiv_symm_vec_castSucc, snocEquiv_symm_vec_last, mul_zero, add_zero]
  simp [h0]

end Coord

end Riemannian
