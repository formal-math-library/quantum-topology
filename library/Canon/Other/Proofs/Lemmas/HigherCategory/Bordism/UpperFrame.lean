import Canon.Other.Proofs.HigherCategory.Bordism.PBord
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Moving frames along changes of the upper times

A change of the times from the `i`-th on has a derivative `D` which fixes the earlier times and
whose later values only see the later times. A vector `e` of a space surjecting onto the later
times is moved by the earlier part of the shortest lift, with respect to a frame of the space, of
the change of its later times, and then lands in the preimage of the space under `D`. The moving
map fixes the later times and changes the others through these alone, so it is injective.

## Main definitions

* `Canon.Bordism.timesLift`: the shortest lift of later times with respect to a frame.
* `Canon.Bordism.upperMap`: the map moving the frame.
-/

open Matrix Set Filter
open scoped Topology

noncomputable section

namespace Canon.Bordism

variable {n : ℕ} (i : Fin n) (v : Fin n → Ambient n) (D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)

/-- The later times of the vectors of a frame, as a matrix. -/
def upperTimesMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j a ↦ if i ≤ j then (v a).2 j else 0

/-- The Gram matrix of the later times, filled up by the identity in the earlier ones. -/
def upperGram : Matrix (Fin n) (Fin n) ℝ :=
  upperTimesMatrix i v * (upperTimesMatrix i v)ᵀ + diagonal fun j ↦ if i ≤ j then 0 else 1

/-- The combination of the frame with the smallest coefficients having given later times. -/
def timesLift : (Fin n → ℝ) →ₗ[ℝ] Ambient n :=
  Fintype.linearCombination ℝ v ∘ₗ
    ((upperTimesMatrix i v)ᵀ * (upperGram i v)⁻¹ *
      diagonal fun j ↦ if i ≤ j then 1 else 0).mulVecLin

/-- Forgetting the times from the `i`-th on. -/
def timeMask : Ambient n →ₗ[ℝ] Ambient n :=
  LinearMap.id.prodMap (diagonal fun j ↦ if i ≤ j then (0 : ℝ) else 1).mulVecLin

/-- A vector moved by the earlier part of the lift of the change of its later times. -/
def upperMap : Ambient n →ₗ[ℝ] Ambient n :=
  LinearMap.id + timeMask i ∘ₗ timesLift i v ∘ₗ (D.toLinearMap - LinearMap.id) ∘ₗ
    LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ)

variable {i v D}

/-- Where the later times are surjective the Gram matrix is invertible. -/
theorem isUnit_det_upperGram (h : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) i) :
    IsUnit (upperGram i v).det := by
  refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)
  refine (injective_iff_map_eq_zero (upperGram i v).mulVecLin).2 fun y (hy : upperGram i v *ᵥ y = 0)
    ↦ ?_
  set P := upperTimesMatrix i v
  have h0 : (Pᵀ *ᵥ y) ⬝ᵥ (Pᵀ *ᵥ y) + ∑ j, (if i ≤ j then 0 else y j * y j) = 0 := by
    have h' := congrArg (y ⬝ᵥ ·) hy
    simp only [upperGram, add_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_zero] at h'
    rw [dotProduct_mulVec, ← mulVec_transpose] at h'
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)) h'
    simp only [mulVec_diagonal]
    split <;> ring
  rw [add_eq_zero_iff_of_nonneg (show 0 ≤ (Pᵀ *ᵥ y) ⬝ᵥ (Pᵀ *ᵥ y) from
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ by split <;> simp [mul_self_nonneg]),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by split <;> simp [mul_self_nonneg]),
    dotProduct_self_eq_zero] at h0
  obtain ⟨e, he, hey⟩ := h y
  let φ : Ambient n →ₗ[ℝ] ℝ := ∑ j, (if i ≤ j then y j else 0) •
    (LinearMap.proj j ∘ₗ LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))
  have hsum : Submodule.span ℝ (range v) ≤ LinearMap.ker φ := Submodule.span_le.2 <| by
    rintro _ ⟨a, rfl⟩
    refine Eq.trans ?_ (congrFun h0.1 a)
    simp only [φ, P, upperTimesMatrix, mulVec, dotProduct, transpose_apply, of_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by split <;> ring
  funext j
  have hj := h0.2 j (Finset.mem_univ j)
  by_cases hij : i ≤ j
  · have hsq : ∑ j, (if i ≤ j then y j * y j else 0) = 0 := by
      refine Eq.trans ?_ (LinearMap.mem_ker.1 (hsum he))
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.proj_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split <;> simp [hey j, *]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      split <;> simp [mul_self_nonneg]).1 hsq j (Finset.mem_univ j)
    simpa [hij] using this
  · simpa [hij] using hj

/-- The lift lies in the span of the frame. -/
theorem timesLift_mem (ν : Fin n → ℝ) : timesLift i v ν ∈ Submodule.span ℝ (range v) := by
  rw [← Fintype.range_linearCombination (R := ℝ) v]
  exact ⟨_, rfl⟩

/-- The lift has the given later times. -/
theorem timesLift_snd (h : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) i) (ν : Fin n → ℝ)
    {j : Fin n} (hj : i ≤ j) : (timesLift i v ν).2 j = ν j := by
  set P := upperTimesMatrix i v
  set ν' := (diagonal fun j ↦ if i ≤ j then (1 : ℝ) else 0) *ᵥ ν
  set y := (upperGram i v)⁻¹ *ᵥ ν'
  have hℓ : timesLift i v ν = ∑ b, (Pᵀ *ᵥ y) b • v b := by
    simp only [timesLift, LinearMap.comp_apply, Fintype.linearCombination_apply, mulVecLin_apply,
      ← mulVec_mulVec]
    rfl
  have h₁ : (timesLift i v ν).2 j = (P *ᵥ (Pᵀ *ᵥ y)) j := by
    rw [hℓ, Prod.snd_sum, Finset.sum_apply, mulVec]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [P, upperTimesMatrix, hj, mul_comm]
  have h₂ : (upperGram i v *ᵥ y) j = ν' j := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_upperGram h), one_mulVec]
  rw [upperGram, add_mulVec, ← mulVec_mulVec] at h₂
  simp only [Pi.add_apply, mulVec_diagonal, hj, if_true, zero_mul, add_zero] at h₂
  rw [h₁, h₂]
  simp [ν', mulVec_diagonal, hj]

/-- Where the change of times is the identity nothing moves. -/
theorem upperMap_id : upperMap i v (ContinuousLinearMap.id ℝ _) = LinearMap.id := by
  simp [upperMap]

/-- The later times of a moved vector are its own. -/
theorem upperMap_snd {e : Ambient n} {j : Fin n} (hj : i ≤ j) :
    (upperMap i v D e).2 j = e.2 j := by
  simp [upperMap, timeMask, mulVec_diagonal, hj]

/-- The moving map is injective. -/
theorem upperMap_injective
    (hge : ∀ w : Fin n → ℝ, (∀ j, i ≤ j → w j = 0) → ∀ j, i ≤ j → D w j = 0) :
    Function.Injective (upperMap i v D) := by
  refine (injective_iff_map_eq_zero _).2 fun e he ↦ ?_
  have h0 : ∀ j, i ≤ j → e.2 j = 0 := fun j hj ↦ by
    rw [← upperMap_snd (v := v) (D := D) hj, he]
    rfl
  have hν : timesLift i v (D e.2 - e.2) = 0 := by
    have : (diagonal fun j ↦ if i ≤ j then (1 : ℝ) else 0) *ᵥ (D e.2 - e.2) = 0 := by
      funext j
      by_cases hj : i ≤ j <;> simp [mulVec_diagonal, hj, hge _ h0, h0]
    simp only [timesLift, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, this,
      mulVec_zero, map_zero]
  simpa [upperMap, hν] using he

/-- The derivative carries a moved vector to the vector plus its lift. -/
theorem prodMap_upperMap (h : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) i)
    (hlt : ∀ w, ∀ j < i, D w j = w j)
    (hge : ∀ w : Fin n → ℝ, (∀ j, i ≤ j → w j = 0) → ∀ j, i ≤ j → D w j = 0) (e : Ambient n) :
    LinearMap.id.prodMap D.toLinearMap (upperMap i v D e) =
      e + timesLift i v (D e.2 - e.2) := by
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · simp [upperMap, timeMask]
  · show D (upperMap i v D e).2 j = _
    by_cases hj : i ≤ j
    · have : D ((upperMap i v D e).2 - e.2) j = 0 :=
        hge _ (fun j hj ↦ by simp [upperMap_snd hj]) j hj
      rw [map_sub, Pi.sub_apply, sub_eq_zero] at this
      simp [this, timesLift_snd h _ hj]
    · rw [hlt _ j (not_le.1 hj)]
      simp [upperMap, timeMask, mulVec_diagonal, hj]

/-- The moved vectors of a frame depend continuously on the frame and on the derivative where the
later times are surjective. -/
theorem continuousAt_upperMap {X : Type*} [TopologicalSpace X] {v : X → Fin n → Ambient n}
    {D : X → (Fin n → ℝ) →L[ℝ] Fin n → ℝ} {x : X} (hv : ContinuousAt v x) (hD : ContinuousAt D x)
    (h : SurjectsOntoTimesFrom (Submodule.span ℝ (range (v x))) i) (a : Fin n) :
    ContinuousAt (fun y ↦ upperMap i (v y) (D y) (v y a)) x := by
  have hva : ∀ b, ContinuousAt (fun y ↦ v y b) x := fun b ↦
    (continuous_apply b).continuousAt.comp hv
  have hvs : ∀ b j, ContinuousAt (fun y ↦ (v y b).2 j) x := fun b j ↦
    ((continuous_apply j).comp continuous_snd).continuousAt.comp (hva b)
  have hP : ContinuousAt (fun y ↦ upperTimesMatrix i (v y)) x :=
    continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun b ↦ by
      by_cases hj : i ≤ j <;> simp [upperTimesMatrix, hj, hvs b j, continuousAt_const]
  have hG : ContinuousAt (fun y ↦ upperGram i (v y)) x :=
    ((continuous_fst.matrix_mul continuous_snd.matrix_transpose).continuousAt.comp
      (hP.prodMk hP)).add continuousAt_const
  have hGi : ContinuousAt (fun y ↦ (upperGram i (v y))⁻¹) x := by
    refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) hG
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_det_upperGram h).ne_zero
  have hν : ContinuousAt (fun y ↦ D y (v y a).2 - (v y a).2) x :=
    (hD.clm_apply (continuous_snd.continuousAt.comp (hva a))).sub
      (continuous_snd.continuousAt.comp (hva a))
  have hc : ContinuousAt (fun y ↦ ((upperTimesMatrix i (v y))ᵀ * (upperGram i (v y))⁻¹ *
      diagonal fun j ↦ if i ≤ j then (1 : ℝ) else 0) *ᵥ (D y (v y a).2 - (v y a).2)) x :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
      ((((continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul
        continuous_const).continuousAt.comp (hP.prodMk hGi)).prodMk hν)
  have hℓ : ContinuousAt (fun y ↦ timesLift i (v y) (D y (v y a).2 - (v y a).2)) x := by
    simp only [timesLift, LinearMap.comp_apply, Fintype.linearCombination_apply, mulVecLin_apply]
    exact tendsto_finsetSum _ fun b _ ↦ ((continuous_apply b).continuousAt.comp hc).smul (hva b)
  exact (hva a).add ((continuous_fst.prodMk
    ((Continuous.matrix_mulVec continuous_const continuous_snd))).continuousAt.comp hℓ)

end Canon.Bordism
