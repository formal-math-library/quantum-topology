import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Displacements along one coordinate

A displacement of space along one coordinate whose slope in that coordinate is above `-1` is
injective and has positive Jacobian determinant everywhere, and so has every composite of such
displacements.

## Main definitions

* `Canon.coordShear`: the displacement by a function along a coordinate.
* `Canon.coordMatrix`: the matrix of a linear map of space in the standard coordinates.

## Main results

* `Canon.injective_coordShear`, `Canon.surjective_coordShear`,
  `Canon.det_coordMatrix_coordShear_pos`.
* `Canon.det_coordMatrix_comp`.
-/

noncomputable section

open scoped ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The matrix of a linear map of space in the standard coordinates. -/
def coordMatrix (L : E3 →L[ℝ] E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => L (EuclideanSpace.single k 1) i

/-- The determinant of a composite is the product of the determinants. -/
lemma det_coordMatrix_comp (A B : E3 →L[ℝ] E3) :
    (coordMatrix (A.comp B)).det = (coordMatrix A).det * (coordMatrix B).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i k
  have hB : B (EuclideanSpace.single k 1) =
      ∑ j, B (EuclideanSpace.single k 1) j • EuclideanSpace.single j (1 : ℝ) := by
    ext l
    simp [Fin.sum_univ_three]
    fin_cases l <;> simp
  show A (B (EuclideanSpace.single k 1)) i =
    ∑ j, A (EuclideanSpace.single j 1) i * B (EuclideanSpace.single k 1) j
  conv_lhs => rw [hB]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A linear map of space with non-zero determinant is injective. -/
lemma injective_of_det_coordMatrix_ne_zero {L : E3 →L[ℝ] E3} (h : (coordMatrix L).det ≠ 0) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hsum : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext l
    simp [Fin.sum_univ_three]
    fin_cases l <;> simp
  have hM : (coordMatrix L).mulVec (WithLp.ofLp v) = 0 := by
    funext i
    show ∑ j, L (EuclideanSpace.single j 1) i * v j = 0
    have := congrArg (fun w : E3 => w i) ((congrArg L hsum).symm.trans hv)
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  ext i
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hM) i

/-- The displacement of space by `f` along coordinate `k`. -/
def coordShear (k : Fin 3) (f : E3 → ℝ) (q : E3) : E3 :=
  q + f q • EuclideanSpace.single k 1

variable {k : Fin 3} {f : E3 → ℝ}

lemma coordShear_apply_same (q : E3) : coordShear k f q k = q k + f q := by simp [coordShear]

lemma coordShear_apply_ne {l : Fin 3} (h : l ≠ k) (q : E3) : coordShear k f q l = q l := by
  simp [coordShear, h]

lemma coordShear_of_eq_zero {q : E3} (h : f q = 0) : coordShear k f q = q := by
  simp [coordShear, h]

lemma contDiff_coordShear (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (coordShear k f) :=
  contDiff_id.add (hf.smul contDiff_const)

lemma fderiv_coordShear_apply (hf : ContDiff ℝ ∞ f) (q v : E3) :
    fderiv ℝ (coordShear k f) q v = v + fderiv ℝ f q v • EuclideanSpace.single k 1 := by
  have h : HasFDerivAt (coordShear k f) (ContinuousLinearMap.id ℝ E3 +
      (fderiv ℝ f q).smulRight (EuclideanSpace.single k 1)) q :=
    (hasFDerivAt_id q).add ((hf.differentiable (by simp) q).hasFDerivAt.smul_const _)
  rw [h.fderiv]
  simp

/-- The Jacobian determinant of a displacement along coordinate `k` is one plus its slope in that
coordinate. -/
lemma det_coordMatrix_coordShear (hf : ContDiff ℝ ∞ f) (q : E3) :
    (coordMatrix (fderiv ℝ (coordShear k f) q)).det =
      1 + fderiv ℝ f q (EuclideanSpace.single k 1) := by
  have h : ∀ i j, coordMatrix (fderiv ℝ (coordShear k f) q) i j =
      (if i = j then 1 else 0) +
        fderiv ℝ f q (EuclideanSpace.single j 1) * if i = k then 1 else 0 := fun i j => by
    simp [coordMatrix, fderiv_coordShear_apply hf, PiLp.single_apply]
  rw [Matrix.det_fin_three]
  simp only [h]
  fin_cases k <;> simp

/-- A slope above `-1` makes the Jacobian determinant positive. -/
lemma det_coordMatrix_coordShear_pos (hf : ContDiff ℝ ∞ f)
    (hslope : ∀ q, -1 < fderiv ℝ f q (EuclideanSpace.single k 1)) (q : E3) :
    0 < (coordMatrix (fderiv ℝ (coordShear k f) q)).det := by
  rw [det_coordMatrix_coordShear hf]
  linarith [hslope q]

/-- A slope above `-1` makes the displacement injective. -/
theorem injective_coordShear (hf : ContDiff ℝ ∞ f)
    (hslope : ∀ q, -1 < fderiv ℝ f q (EuclideanSpace.single k 1)) :
    Function.Injective (coordShear k f) := by
  intro x y h
  have hl : y = x + (y k - x k) • EuclideanSpace.single k (1 : ℝ) := by
    ext l
    rcases eq_or_ne l k with rfl | hne
    · simp
    · have := congrArg (fun w : E3 => w l) h
      simp only [coordShear_apply_ne hne] at this
      simp [hne, this]
  let g : ℝ → ℝ := fun t => x k + t + f (x + t • EuclideanSpace.single k (1 : ℝ))
  have hd : ∀ t, HasDerivAt g (1 + fderiv ℝ f (x + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k 1) t := by
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single k (1 : ℝ))).const_add x
    exact ((hasDerivAt_id t).const_add (x k)).add
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1)
  have hmono : StrictMono g :=
    strictMono_of_hasDerivAt_pos hd
      fun t => by linarith [hslope (x + t • EuclideanSpace.single k 1)]
  have hg : g (y k - x k) = g 0 := by
    have e := congrArg (fun w : E3 => w k) h
    simp only [coordShear_apply_same] at e
    simp only [g, ← hl, zero_smul, add_zero]
    linarith
  have := hmono.injective hg
  rw [hl, this, zero_smul, add_zero]

/-- A displacement along a coordinate that moves only a bounded range of it is surjective. -/
theorem surjective_coordShear (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hout : ∀ q : E3, q k ∉ Set.Ioo a b → f q = 0) : Function.Surjective (coordShear k f) := by
  intro y
  by_cases hy : y k ∈ Set.Ioo a b
  swap; · exact ⟨y, coordShear_of_eq_zero (hout y hy)⟩
  let γ : ℝ → E3 := fun t => y + (t - y k) • EuclideanSpace.single k (1 : ℝ)
  have hk : ∀ t, γ t k = t := fun t => by simp [γ]
  have hend : ∀ t, t ∉ Set.Ioo a b → t + f (γ t) = t := fun t ht => by
    rw [hout (γ t) (by rwa [hk]), add_zero]
  have hg : Continuous fun t : ℝ => t + f (γ t) := by fun_prop
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hab hg.continuousOn
    (by rw [hend a (by simp), hend b (by simp)]; exact Set.Ioo_subset_Icc_self hy :
      y k ∈ Set.Icc (a + f (γ a)) (b + f (γ b)))
  refine ⟨γ t, ?_⟩
  ext l
  rcases eq_or_ne l k with rfl | hne
  · rw [coordShear_apply_same, hk]; exact ht
  · rw [coordShear_apply_ne hne]
    simp [γ, hne]

end Canon

end
