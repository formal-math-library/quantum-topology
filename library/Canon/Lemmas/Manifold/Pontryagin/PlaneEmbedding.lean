/-
The tangent bundle of the projective plane inside the trivial bundle of matrices.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Manifold.Pontryagin.PlaneEmbeddingChart
import Canon.Lemmas.Manifold.Pontryagin.PlaneTensor
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The tangent bundle of the projective plane inside the matrices

The line of a point of the projective plane is the image of a projection `p`, and `u ↦ dp u · p`
identifies the tangent space with the maps from the line to its complement, the image of
`X ↦ (1 - p) X p`. In an affine chart with affine vector `v` the inverse reads the coordinates
from `X v`: they are the other entries of `X v - (X v)ᵢ v`.

## Main definitions

* `Manifold.PlaneProjection.embedding`: the projection on the line of a point.
* `Manifold.PlaneProjection.tangentData`: the tangent data of the plane.
-/

open Matrix Kirby Filter Set
open Kirby.ProjectivePlane (chartInv chartFun index affine pairing)
open Kirby.ProjectivePlane renaming vec → affVec
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold.PlaneProjection

/-- Four-space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- The fibre of the trivial bundle. -/
private abbrev F₃ := Fin 3 → Fin 3 → ℂ

/-- The projection applied to a vector is a multiple of the affine vector. -/
theorem embedding_mulVec (i : Fin 3) (z : E₄) (w : Fin 3 → ℂ) :
    of (embedding (chartInv i z)) *ᵥ w =
      ((∑ l, conj (affVec i (toR4.symm z) l) * w l) /
        ∑ l, affVec i (toR4.symm z) l * conj (affVec i (toR4.symm z) l)) • affVec i (toR4.symm z) := by
  funext a
  simp only [mulVec, dotProduct, of_apply, embedding_chartInv, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The projection fixes the affine vector. -/
theorem embedding_mulVec_vec (i : Fin 3) (z : E₄) :
    of (embedding (chartInv i z)) *ᵥ affVec i (toR4.symm z) = affVec i (toR4.symm z) := by
  rw [embedding_mulVec]
  simp only [mul_comm (conj _)]
  rw [div_self (sum_vec_mul_conj_ne_zero i z), one_smul]

/-- The projection is a multiple of `v v*`. -/
theorem of_embedding_eq (i : Fin 3) (z : E₄) :
    of (embedding (chartInv i z)) =
      (∑ l, affVec i (toR4.symm z) l * conj (affVec i (toR4.symm z) l))⁻¹ •
        vecMulVec (affVec i (toR4.symm z)) (star (affVec i (toR4.symm z))) := by
  ext a b
  simp [embedding_chartInv, vecMulVec_apply, div_eq_inv_mul]

/-- The variation of an affine vector. -/
def vecDeriv (i : Fin 3) (u : E₄) : Fin 3 → ℂ :=
  i.insertNth 0 ![(toR4.symm u).1, (toR4.symm u).2]

/-- The derivative of the affine vector along a line. -/
theorem hasDerivAt_vec (i k : Fin 3) (z u : E₄) :
    HasDerivAt (fun t : ℝ => affVec i (toR4.symm (z + t • u)) k) (vecDeriv i u k) 0 := by
  have e : (fun t : ℝ => affVec i (toR4.symm (z + t • u)) k) =
      fun t : ℝ => affVec i (toR4.symm z) k + t • vecDeriv i u k := by
    funext t
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simp [ProjectivePlane.vec_self, vecDeriv]
    · simp only [ProjectivePlane.vec_succAbove, vecDeriv, Fin.insertNth_apply_succAbove]
      fin_cases j <;> simp [map_add, map_smul]
  rw [e]
  exact (((hasDerivAt_id (0 : ℝ)).smul_const (vecDeriv i u k)).const_add _).congr_deriv (one_smul _ _)

/-- The derivative of the projection in a chart. -/
def chartDeriv (i : Fin 3) (z : E₄) : E₄ →L[ℝ] F₃ :=
  fderiv ℝ (embedding ∘ chartInv i) z

/-- The derivative of the projection moves the affine vector to the part of its variation off the
line. -/
theorem chartDeriv_mulVec (i : Fin 3) (z u : E₄) :
    of (chartDeriv i z u) *ᵥ affVec i (toR4.symm z) =
      vecDeriv i u - of (embedding (chartInv i z)) *ᵥ vecDeriv i u := by
  funext a
  have hP : HasFDerivAt (embedding ∘ chartInv i) (chartDeriv i z) z :=
    ((contDiff_embedding_chartInv i).differentiable (by simp) z).hasFDerivAt
  have hd : ∀ b, HasDerivAt (fun t : ℝ => embedding (chartInv i (z + t • u)) a b)
      (chartDeriv i z u a b) 0 := fun b => by
    have h := hP.hasLineDerivAt u
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h a) b
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    fun b _ => (hd b).fun_mul (hasDerivAt_vec i b z u)
  have hfix : (fun t : ℝ => ∑ b, embedding (chartInv i (z + t • u)) a b *
      affVec i (toR4.symm (z + t • u)) b) = fun t : ℝ => affVec i (toR4.symm (z + t • u)) a :=
    funext fun t => congrFun (embedding_mulVec_vec i (z + t • u)) a
  rw [hfix] at h
  have h2 := h.unique (hasDerivAt_vec i a z u)
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at h2
  simp only [mulVec, dotProduct, of_apply, Pi.sub_apply]
  rw [← h2]
  ring

/-- The inclusion of the coordinates in a chart: `u ↦ dp u · p`. -/
def inclAt (i : Fin 3) (z : E₄) : E₄ →L[ℝ] F₃ :=
  (sandwich 1 (of (embedding (chartInv i z)))).comp (chartDeriv i z)

/-- The inverse of the inclusion in a chart, as a linear map. -/
def retractLin (i : Fin 3) (z : E₄) : F₃ →ₗ[ℝ] E₄ where
  toFun X := toR4 (
    (of X *ᵥ affVec i (toR4.symm z)) (i.succAbove 0) -
      (of X *ᵥ affVec i (toR4.symm z)) i * affVec i (toR4.symm z) (i.succAbove 0),
    (of X *ᵥ affVec i (toR4.symm z)) (i.succAbove 1) -
      (of X *ᵥ affVec i (toR4.symm z)) i * affVec i (toR4.symm z) (i.succAbove 1))
  map_add' X Y := by
    rw [← map_add]
    congr 1
    simp [← of_add_of, add_mulVec]
    constructor <;> ring
  map_smul' r X := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    simp [← smul_of, smul_mulVec, Prod.smul_def]
    constructor <;> ring

/-- The inverse of the inclusion in a chart. -/
def retractAt (i : Fin 3) (z : E₄) : F₃ →L[ℝ] E₄ :=
  LinearMap.toContinuousLinearMap (retractLin i z)

/-- The inverse in coordinates. -/
theorem retractAt_apply (i : Fin 3) (z : E₄) (X : F₃) : retractAt i z X = toR4 (
    (of X *ᵥ affVec i (toR4.symm z)) (i.succAbove 0) -
      (of X *ᵥ affVec i (toR4.symm z)) i * affVec i (toR4.symm z) (i.succAbove 0),
    (of X *ᵥ affVec i (toR4.symm z)) (i.succAbove 1) -
      (of X *ᵥ affVec i (toR4.symm z)) i * affVec i (toR4.symm z) (i.succAbove 1)) :=
  rfl

/-- The inverse inverts the inclusion. -/
theorem retractAt_inclAt (i : Fin 3) (z u : E₄) : retractAt i z (inclAt i z u) = u := by
  have hw : of (inclAt i z u) *ᵥ affVec i (toR4.symm z) =
      vecDeriv i u - of (embedding (chartInv i z)) *ᵥ vecDeriv i u := by
    rw [inclAt, ContinuousLinearMap.comp_apply, sandwich_apply, one_mul,
      Equiv.apply_symm_apply, ← mulVec_mulVec, embedding_mulVec_vec, chartDeriv_mulVec]
  rw [retractAt_apply, hw, embedding_mulVec]
  simp [vecDeriv, ProjectivePlane.vec_self]

/-- The inclusion composed with its inverse is the projection on the tangent space. -/
theorem inclAt_retractAt (i : Fin 3) (z : E₄) (X : F₃) :
    inclAt i z (retractAt i z X) = tangentProjector (of (embedding (chartInv i z))) X := by
  set p := of (embedding (chartInv i z)) with hp
  set v := affVec i (toR4.symm z) with hv
  set w := of X *ᵥ v with hw
  have hd : vecDeriv i (retractAt i z X) = w - w i • v := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simp [vecDeriv, hv, ProjectivePlane.vec_self]
    · simp only [vecDeriv, retractAt_apply, ← hv, ← hw,
        ContinuousLinearEquiv.symm_apply_apply, Fin.insertNth_apply_succAbove, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> rfl
  have hq : of (chartDeriv i z (retractAt i z X)) *ᵥ v = (1 - p) *ᵥ (of X *ᵥ v) := by
    rw [chartDeriv_mulVec, ← hp, hd, mulVec_sub, mulVec_smul, embedding_mulVec_vec, sub_mulVec,
      one_mulVec, ← hw, ← hv]
    abel
  rw [inclAt, ContinuousLinearMap.comp_apply, tangentProjector, sandwich_apply, sandwich_apply,
    one_mul, ← hp]
  congr 1
  rw [← mul_assoc, hp, of_embedding_eq, ← hv, Matrix.mul_smul, Matrix.mul_smul, mul_vecMulVec,
    mul_vecMulVec, ← mulVec_mulVec, ← of_embedding_eq, ← hp, hq]

/-- `X ↦ A X B` as a bilinear map of the pair of factors. -/
def sandwichL : F₃ →L[ℝ] F₃ →L[ℝ] (F₃ →L[ℝ] F₃) :=
  LinearMap.toContinuousBilinearMap
      (LinearMap.mk₂ ℝ (fun A B => sandwich (of A) (of B))
        (fun A A' B => ContinuousLinearMap.ext fun X => by
          simp [sandwich_apply, ← of_add_of, add_mul]
          rfl)
        (fun r A B => ContinuousLinearMap.ext fun X => by
          simp [sandwich_apply, ← smul_of]
          rfl)
        (fun A B B' => ContinuousLinearMap.ext fun X => by
          simp [sandwich_apply, ← of_add_of, mul_add]
          rfl)
        (fun r A B => ContinuousLinearMap.ext fun X => by
          simp [sandwich_apply, ← smul_of]
          rfl))

/-- The value of the bilinear map. -/
theorem sandwichL_apply (A B : F₃) : sandwichL A B = sandwich (of A) (of B) :=
  rfl

/-- The inclusion depends smoothly on the point of the chart. -/
theorem contDiff_inclAt (i : Fin 3) : ContDiff ℝ ∞ (inclAt i) := by
  have h1 : ContDiff ℝ ∞ fun z => sandwichL (of.symm 1) (embedding (chartInv i z)) :=
    (sandwichL (of.symm 1)).contDiff.comp (contDiff_embedding_chartInv i)
  simp only [sandwichL_apply, Equiv.apply_symm_apply] at h1
  exact h1.clm_comp ((contDiff_embedding_chartInv i).fderiv_right (by simp))

/-- The inverse depends smoothly on the point of the chart. -/
theorem contDiff_retractAt (i : Fin 3) : ContDiff ℝ ∞ (retractAt i) := by
  refine contDiff_clm_apply_iff.2 fun X => ?_
  simp only [retractAt_apply, mulVec, dotProduct, of_apply]
  refine toR4.contDiff.comp (ContDiff.prodMk ?_ ?_) <;>
    exact (ContDiff.sum fun b _ => contDiff_const.mul (contDiff_vec_toR4 i b)).sub
      ((ContDiff.sum fun b _ => contDiff_const.mul (contDiff_vec_toR4 i b)).mul
        (contDiff_vec_toR4 i _))

/-- A point is in the domain of its chart. -/
theorem mem_affine_index (x : ProjectivePlane) : x ∈ affine (index x) :=
  (ProjectivePlane.exists_mem_affine x).choose_spec

/-- The inclusions of two charts differ by the change of coordinates of tangent vectors. -/
theorem inclAt_tangentCoordChange {x₀ x : ProjectivePlane} (hx : x ∈ affine (index x₀))
    (u : E₄) :
    inclAt (index x) (chartFun (index x) x) (tangentCoordChange (𝓡 4) x₀ x x u) =
      inclAt (index x₀) (chartFun (index x₀) x) u := by
  set i := index x₀
  set j := index x
  have hback : chartInv i (chartFun i x) = x := ProjectivePlane.chartInv_chartFun hx
  have hj : chartInv i (chartFun i x) ∈ affine j := by rw [hback]; exact mem_affine_index x
  have ht : tangentCoordChange (𝓡 4) x₀ x x =
      fderiv ℝ (chartFun j ∘ chartInv i) (chartFun i x) := by
    rw [tangentCoordChange_def]
    simp only [mfld_simps, fderivWithin_univ]
    rfl
  have he : embedding ∘ chartInv i =ᶠ[𝓝 (chartFun i x)]
      (embedding ∘ chartInv j) ∘ (chartFun j ∘ chartInv i) := by
    filter_upwards [((ProjectivePlane.isOpen_affine j).preimage
      (ProjectivePlane.continuous_chartInv i)).mem_nhds hj] with z hz
    simp [ProjectivePlane.chartInv_chartFun hz]
  have hD : chartDeriv i (chartFun i x) =
      (chartDeriv j (chartFun j x)).comp (tangentCoordChange (𝓡 4) x₀ x x) := by
    rw [chartDeriv, he.fderiv_eq, fderiv_comp _
      ((contDiff_embedding_chartInv j).differentiable (by simp) _)
      ((ProjectivePlane.contDiffAt_chartFun_chartInv hj).differentiableAt (by simp)), ht,
      Function.comp_apply, hback]
    rfl
  simp only [inclAt, ContinuousLinearMap.comp_apply, hD, hback]
  rw [ProjectivePlane.chartInv_chartFun (show x ∈ affine j from mem_affine_index x)]

/-- **The tangent data of the projective plane.** -/
def tangentData : TangentData (𝓡 4) ProjectivePlane F₃ where
  incl x := inclAt (index x) (chartFun (index x) x)
  proj x := retractAt (index x) (chartFun (index x) x)
  proj_incl x v := retractAt_inclAt _ _ v
  smooth_incl x₀ := by
    refine (((contDiff_inclAt (index x₀)).contMDiff).contMDiffAt.comp x₀
      (ProjectivePlane.contMDiffAt_chartFun (mem_affine_index x₀))).congr_of_eventuallyEq ?_
    filter_upwards [(ProjectivePlane.isOpen_affine (index x₀)).mem_nhds (mem_affine_index x₀)]
      with x hx
    exact ContinuousLinearMap.ext fun u => inclAt_tangentCoordChange hx u
  smooth_proj x₀ := by
    refine (((contDiff_retractAt (index x₀)).contMDiff).contMDiffAt.comp x₀
      (ProjectivePlane.contMDiffAt_chartFun (mem_affine_index x₀))).congr_of_eventuallyEq ?_
    filter_upwards [(ProjectivePlane.isOpen_affine (index x₀)).mem_nhds (mem_affine_index x₀)]
      with x hx
    refine ContinuousLinearMap.ext fun X => ?_
    set u := tangentCoordChange (𝓡 4) x x₀ x (retractAt (index x) (chartFun (index x) x) X)
    have hs : x ∈ (extChartAt (𝓡 4) x₀).source := by rw [extChartAt_source]; exact hx
    have hu : inclAt (index x₀) (chartFun (index x₀) x) u =
        inclAt (index x) (chartFun (index x) x) (retractAt (index x) (chartFun (index x) x) X) := by
      rw [← inclAt_tangentCoordChange hx,
        tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hs⟩, mem_extChartAt_source x⟩,
        tangentCoordChange_self (mem_extChartAt_source x)]
    have hu' : inclAt (index x₀) (chartFun (index x₀) x) u = inclAt (index x₀) (chartFun (index x₀) x)
        (retractAt (index x₀) (chartFun (index x₀) x) X) := by
      rw [hu, inclAt_retractAt, inclAt_retractAt,
        ProjectivePlane.chartInv_chartFun (mem_affine_index x),
        ProjectivePlane.chartInv_chartFun hx]
    have := congrArg (retractAt (index x₀) (chartFun (index x₀) x)) hu'
    rwa [retractAt_inclAt, retractAt_inclAt] at this

/-- The projector of the data. -/
theorem tangentData_projector (x : ProjectivePlane) :
    tangentData.projector x = tangentProjector (of (embedding x)) :=
  ContinuousLinearMap.ext fun X =>
    (inclAt_retractAt _ _ X).trans
      (by rw [ProjectivePlane.chartInv_chartFun (mem_affine_index x)])

end Manifold.PlaneProjection

end
