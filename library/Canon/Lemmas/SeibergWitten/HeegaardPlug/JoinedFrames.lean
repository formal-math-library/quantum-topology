/-
Paths of frames of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Frame
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Paths of frames

We compare two metrics on a three-manifold by a path of frames. Near some given points the metric
changes by constant factors only.

## Main definitions

* `SeibergWitten.HeegaardPlug.JoinedFrames Z e e'`: there is such a path.
* `SeibergWitten.HeegaardPlug.IsCoordinateFrame f e`: frames that belong to coordinates.
-/

open Complex Filter Manifold Matrix Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Z : Set M} {e e' e'' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The vector fields `e` are joined to `e'` by a smooth path of frames of the same orientation.
Near the points of `Z` the frames of the path are multiples of `e`. -/
def JoinedFrames (Z : Set M) (e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) : Prop :=
  ∃ A : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => A p i j) ∧ (∀ p, 0 < (A p).det) ∧
      (∀ x, A (0, x) = 1) ∧ (∀ i x, e' i x = ∑ j, A (1, x) i j • e j x) ∧
        ∀ z ∈ Z, ∃ c : ℝ → ℝ, (∀ s, 0 < c s) ∧ ∀ᶠ x in 𝓝 z, ∀ s, A (s, x) = c s • 1

/-- Near the point `f 0` the vectors of `e` are those of the coordinates `f`. -/
def IsCoordinateFrame (f : OpenPartialHomeomorph (ℂ × ℝ) M)
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) : Prop :=
  ∀ᶠ p in 𝓝 0, ∀ k, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k) = e k (f p)

namespace JoinedFrames

protected theorem refl (Z : Set M) (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) :
    JoinedFrames Z e e :=
  ⟨fun _ => 1, fun _ _ => contMDiff_const, fun _ => by simp, fun _ => rfl,
    fun i x => by simp [Matrix.one_apply], fun _ _ => ⟨fun _ => 1, fun _ => one_pos, by simp⟩⟩

protected theorem mono {Z' : Set M} (h : JoinedFrames Z' e e') (hZ : Z ⊆ Z') :
    JoinedFrames Z e e' := by
  obtain ⟨A, hA, hA1, hA0, hAe, hAZ⟩ := h
  exact ⟨A, hA, hA1, hA0, hAe, fun z hz => hAZ z (hZ hz)⟩

protected theorem trans (h : JoinedFrames Z e e') (h' : JoinedFrames Z e' e'') :
    JoinedFrames Z e e'' := by
  obtain ⟨A, hA, hA1, hA0, hAe, hAZ⟩ := h
  obtain ⟨B, hB, hB1, hB0, hBe, hBZ⟩ := h'
  refine ⟨fun p => B p * A p, fun i j => ?_, fun p => ?_, fun x => ?_, fun i x => ?_,
    fun z hz => ?_⟩
  · simp only [Matrix.mul_apply]
    exact contMDiff_finsetSum fun k _ => (hB i k).mul (hA k j)
  · rw [det_mul]
    exact mul_pos (hB1 p) (hA1 p)
  · simp only [hB0, hA0, one_mul]
  · simp only [hBe, hAe, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  · obtain ⟨c, hc, h⟩ := hAZ z hz
    obtain ⟨d, hd, h'⟩ := hBZ z hz
    refine ⟨fun s => d s * c s, fun s => mul_pos (hd s) (hc s), ?_⟩
    filter_upwards [h, h'] with x hx hx' s
    rw [hx, hx', smul_mul_smul_comm, one_mul]

protected theorem symm (h : JoinedFrames Z e e') : JoinedFrames Z e' e := by
  obtain ⟨A, hA, hA1, hA0, hAe, hAZ⟩ := h
  have hu (p) : IsUnit (A p).det := (hA1 p).ne'.isUnit
  refine ⟨fun p => (A p)⁻¹, fun i j => ?_, fun p => ?_, fun x => ?_, fun i x => ?_, fun z hz => ?_⟩
  · have h (p) : (A p)⁻¹ i j = (A p).det⁻¹ * ((A p).updateRow j (Pi.single i 1)).det := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    have hd {B : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ}
        (hB : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => B p i j) :
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => (B p).det := by
      simp only [det_apply']
      exact contMDiff_finsetSum fun σ _ => contMDiff_const.mul
        (contMDiff_finsetProd fun k _ => hB _ _)
    simp only [h]
    refine ((hd hA).inv₀ fun p => (hA1 p).ne').mul (hd fun k l => ?_)
    by_cases hk : k = j
    · simp only [hk, updateRow_self]
      exact contMDiff_const
    · simp only [updateRow_ne hk]
      exact hA _ _
  · rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (hA1 p)
  · simp only [hA0, inv_one]
  · simp only [hAe, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, nonsing_inv_mul _ (hu _)]
    simp [Matrix.one_apply]
  · obtain ⟨c, hc, h⟩ := hAZ z hz
    refine ⟨fun s => (c s)⁻¹, fun s => inv_pos.2 (hc s), ?_⟩
    filter_upwards [h] with x hx s
    rw [hx]
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ (hc s).ne', one_mul, one_smul]

end JoinedFrames

end SeibergWitten.HeegaardPlug
