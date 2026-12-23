/-
Products of Kähler metrics.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic

/-!
# Products of Kähler metrics

A sum of Kähler potentials of the coordinates is a Kähler potential, whose metric is the product of
the metrics of the coordinates.

## Main results

* `KahlerPotential.kahlerForm_sum`
* `KahlerPotential.isKahlerPotential_sum`
-/

open scoped ContDiff

namespace KahlerPotential

variable {ι : Type*} [Fintype ι] {f : ι → ℂ → ℝ} {y v w : EuclideanSpace ℂ ι}

theorem liouvilleForm_sum (hf : ∀ i, Differentiable ℝ (f i)) :
    liouvilleForm (fun p : EuclideanSpace ℂ ι => ∑ i, f i (p i)) y v =
      ∑ i, liouvilleForm (f i) (y i) (v i) := by
  have h : HasFDerivAt (fun p : EuclideanSpace ℂ ι => ∑ i, f i (p i))
      (∑ i, (fderiv ℝ (f i) (y i)).comp
        ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ)) y :=
    HasFDerivAt.fun_sum fun i _ => (hf i (y i)).hasFDerivAt.comp y
      ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
  rw [liouvilleForm, h.fderiv]
  simp [liouvilleForm]

/-- **The form of a sum of potentials of the coordinates.** -/
theorem kahlerForm_sum (hf : ∀ i, ContDiff ℝ 2 (f i)) :
    kahlerForm (fun p : EuclideanSpace ℂ ι => ∑ i, f i (p i)) y v w =
      ∑ i, kahlerForm (f i) (y i) (v i) (w i) := by
  have h (v w : EuclideanSpace ℂ ι) :
      fderiv ℝ (fun p : EuclideanSpace ℂ ι => ∑ i, liouvilleForm (f i) (p i) (w i)) y v =
        ∑ i, fderiv ℝ (fun z => liouvilleForm (f i) z (w i)) (y i) (v i) := by
    have h1 (i : ι) : DifferentiableAt ℝ (fun z => liouvilleForm (f i) z (w i)) (y i) :=
      ((((hf i).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (y i)).clm_apply
        (differentiableAt_const _)).neg
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h1 i).hasFDerivAt.comp y
      ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
    refine (DFunLike.congr_fun h2.fderiv v).trans ?_
    simp
  simp only [kahlerForm, liouvilleForm_sum fun i => (hf i).differentiable (by simp), h,
    Finset.sum_sub_distrib]

/-- A sum of Kähler potentials of the coordinates is one. -/
theorem isKahlerPotential_sum (hf : ∀ i, IsKahlerPotential (f i)) :
    IsKahlerPotential fun p : EuclideanSpace ℂ ι => ∑ i, f i (p i) where
  contDiff := ContDiff.sum fun i _ => (hf i).contDiff.comp
    ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  pos y v hv := by
    rw [kahlerForm_sum fun i => contDiff_infty.1 (hf i).contDiff 2]
    have h0 (i : ι) (hi : v i = 0) : kahlerForm (f i) (y i) (v i) (Complex.I • v i) = 0 := by
      simp [hi, kahlerForm, liouvilleForm]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (PiLp.ext h)
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, (hf i).pos _ _ hi⟩
    rcases eq_or_ne (v j) 0 with hj | hj
    · exact (h0 j hj).ge
    · exact ((hf j).pos _ _ hj).le

end KahlerPotential
