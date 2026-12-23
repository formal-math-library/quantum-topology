/-
The metrics of two frames of a three-manifold, in the coordinates of a third one.
-/
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FittedMetric
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Frame

/-!
# The metric of a frame in coordinates

A frame `f` with the matrix `A` in a fixed frame `e` gives the metric in which the scalar products
of the covectors dual to `e` are the entries of `Aᵀ A`.  So two frames have the same lengths if and
only if these products are the same.

## Main results

* `SeibergWitten.HeegaardPlug.hasSameLengths_iff`: frames with the same lengths.
* `SeibergWitten.HeegaardPlug.isUnitAt_iff`: frames that fit to a two-form and a one-form.
-/

open Manifold Matrix Module Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Matrices

/-- A linear map multiplies volumes by its determinant. -/
theorem dotProduct_cross_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3 → ℝ) :
    (A *ᵥ a) ⬝ᵥ ((A *ᵥ b) ⨯₃ (A *ᵥ c)) = A.det * (a ⬝ᵥ (b ⨯₃ c)) := by
  simp only [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, det_fin_three,
    cons_val_zero, cons_val_one, cons_val]
  ring

variable {A B : Matrix (Fin 3) (Fin 3) ℝ}

private theorem isUnit_det_transpose (hA : A.det ≠ 0) : IsUnit Aᵀ.det := by
  rw [det_transpose]
  exact hA.isUnit

/-- The two-form with the components `w` is the area of the planes orthogonal to the vector with the
components `A h`, in the frame with the matrix `A`, and this is a unit vector. -/
theorem forall_dotProduct_cross_iff (hA : A.det ≠ 0) (h w : Fin 3 → ℝ) :
    ((∀ a b, w ⬝ᵥ ((Aᵀ *ᵥ a) ⨯₃ (Aᵀ *ᵥ b)) = (A *ᵥ h) ⬝ᵥ (a ⨯₃ b)) ∧
      (A *ᵥ h) ⬝ᵥ (A *ᵥ h) = 1) ↔
    A.det * (h ⬝ᵥ w) = 1 ∧ (h ⬝ᵥ w) • ((Aᵀ * A) *ᵥ h) = w := by
  have h1 (a b : Fin 3 → ℝ) : ((Aᵀ * A) *ᵥ h) ⬝ᵥ ((Aᵀ *ᵥ a) ⨯₃ (Aᵀ *ᵥ b)) =
      A.det * ((A *ᵥ h) ⬝ᵥ (a ⨯₃ b)) := by
    rw [← mulVec_mulVec, dotProduct_cross_mulVec, det_transpose]
  have h2 : (A *ᵥ h) ⬝ᵥ (A *ᵥ h) = h ⬝ᵥ ((Aᵀ * A) *ᵥ h) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : (Aᵀ * A) *ᵥ h = A.det • w := by
      have h6 (a b : Fin 3 → ℝ) : ((Aᵀ * A) *ᵥ h - A.det • w) ⬝ᵥ (a ⨯₃ b) = 0 := by
        have h7 (c : Fin 3 → ℝ) : Aᵀ *ᵥ ((Aᵀ)⁻¹ *ᵥ c) = c := by
          rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose hA), one_mulVec]
        rw [← h7 a, ← h7 b, sub_dotProduct, h1, smul_dotProduct, h3, smul_eq_mul, sub_self]
      refine sub_eq_zero.1 (dotProduct_eq_zero _ fun c => ?_)
      have h7 : c = (c 0 • Pi.single 1 1) ⨯₃ Pi.single 2 1 +
          (c 1 • Pi.single 2 1) ⨯₃ Pi.single 0 1 + (c 2 • Pi.single 0 1) ⨯₃ Pi.single 1 1 := by
        ext i
        fin_cases i <;> simp [cross_apply]
      rw [h7, dotProduct_add, dotProduct_add, h6, h6, h6, add_zero, add_zero]
    have h6 : A.det * (h ⬝ᵥ w) = 1 := by rw [← h4, h2, h5, dotProduct_smul, smul_eq_mul]
    exact ⟨h6, by rw [h5, smul_smul, mul_comm, h6, one_smul]⟩
  · rintro ⟨h3, h4⟩
    refine ⟨fun a b => ?_, ?_⟩
    · rw [← h4, smul_dotProduct, h1, smul_eq_mul, ← mul_assoc, mul_comm _ A.det, h3, one_mul]
    · have h5 : h ⬝ᵥ w ≠ 0 := fun h0 => by simp [h0] at h3
      refine h2.trans (mul_left_cancel₀ h5 ?_)
      rw [← smul_eq_mul, ← dotProduct_smul, h4, mul_one]

/-- Two matrices give the same lengths if and only if the products with their transposed matrices
are the same. -/
theorem forall_dotProduct_self_iff (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (∀ a b, Aᵀ *ᵥ a = Bᵀ *ᵥ b → a ⬝ᵥ a = b ⬝ᵥ b) ↔ Aᵀ * A = Bᵀ * B := by
  have hB' := isUnit_det_transpose hB
  constructor
  · intro h
    let R := (Bᵀ)⁻¹ * Aᵀ
    have h1 (a : Fin 3 → ℝ) : a ⬝ᵥ a = (R *ᵥ a) ⬝ᵥ (R *ᵥ a) := h a _ (by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hB', Matrix.one_mul])
    have h2 (a b : Fin 3 → ℝ) : a ⬝ᵥ b = (R *ᵥ a) ⬝ᵥ (R *ᵥ b) := by
      have h3 := h1 (a + b)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, ← h1] at h3
      rw [dotProduct_comm b a, dotProduct_comm (R *ᵥ b)] at h3
      linarith
    have h3 : Rᵀ * R = 1 := by
      refine ext_iff_mulVec.2 fun b => dotProduct_eq _ _ fun a => ?_
      rw [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, one_mulVec, ← h2]
    have h4 : Bᵀ * R = Aᵀ := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hB', Matrix.one_mul]
    rw [← transpose_transpose A, ← h4, transpose_transpose, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc R, mul_eq_one_comm.1 h3, Matrix.one_mul]
  · intro h a b hab
    have h1 (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.det ≠ 0) (c : Fin 3 → ℝ) :
        c ⬝ᵥ c = (Cᵀ *ᵥ c) ⬝ᵥ ((Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ c)) := by
      rw [Matrix.mul_inv_rev, ← mulVec_mulVec, mulVec_mulVec c,
        nonsing_inv_mul _ (isUnit_det_transpose hC), one_mulVec, mulVec_transpose,
        ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hC.isUnit, one_mulVec]
    rw [h1 A hA, h1 B hB, h, hab]

end Matrices

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-form on combinations of three vectors. -/
theorem twoForm_sum_smul (η : E [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 3 → E) (a b : Fin 3 → ℝ) :
    η ![∑ k, a k • e k, ∑ k, b k • e k] = (fun k => η ![e (k + 1), e (k + 2)]) ⬝ᵥ (a ⨯₃ b) := by
  obtain ⟨B, hB⟩ := EmbeddedContact.exists_pairing (E := E)
  have h0 (u u' : E) : B η u u' = -B η u' u := by rw [hB, hB, EmbeddedContact.form_swap]
  have h1 (u : E) : B η u u = 0 := by linarith [h0 u u]
  simp only [← hB]
  simp only [Fin.sum_univ_three, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, h1, h0 (e 1) (e 0), h0 (e 2) (e 1), h0 (e 0) (e 2), cross_apply,
    Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
    Fin.isValue, Fin.reduceAdd]
  ring

/-- A one-form on combinations of three vectors. -/
theorem oneForm_sum_smul (η : E [⋀^Fin 1]→L[ℝ] ℝ) (e : Fin 3 → E) (a : Fin 3 → ℝ) :
    (η fun _ => ∑ k, a k • e k) = a ⬝ᵥ fun k => η fun _ => e k :=
  (map_sum ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm η) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)

end Forms

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e f g : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {x : M}

/-- Combinations of one frame in another frame. -/
theorem sum_smul_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (a : Fin 3 → ℝ) : ∑ k, a k • f k x = ∑ j, ((frameMatrix he f x)ᵀ *ᵥ a) j • e j x := by
  simp only [← sum_frameMatrix_smul he f, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

/-- **Frames with the same lengths.** -/
theorem hasSameLengths_iff (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : (frameMatrix he f x).det ≠ 0) (hg : (frameMatrix he g x).det ≠ 0) :
    HasSameLengths f g x ↔ (frameMatrix he f x)ᵀ * frameMatrix he f x =
      (frameMatrix he g x)ᵀ * frameMatrix he g x := by
  rw [← forall_dotProduct_self_iff hf hg]
  refine forall₂_congr fun a b => imp_congr_left ?_
  rw [sum_smul_eq he (f := f), sum_smul_eq he (f := g)]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 (c : Fin 3 → ℝ) := (he.toBasisAt (mem_univ x)).repr_sum_self c
  simp only [IsLocalFrameOn.toBasisAt_coe] at h1
  exact (h1 _).symm.trans
    ((congrArg (fun u => ⇑((he.toBasisAt (mem_univ x)).repr u)) h).trans (h1 _))

/-- **Frames that fit to a two-form and a one-form.** -/
theorem isUnitAt_iff (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : (frameMatrix he f x).det ≠ 0)
    (α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    let h (k : Fin 3) := η x fun _ => e k x
    let w (k : Fin 3) := extDeriv (𝓡 3) α x ![e (k + 1) x, e (k + 2) x]
    IsUnitAt α η f x ↔ (frameMatrix he f x).det * (h ⬝ᵥ w) = 1 ∧
      (h ⬝ᵥ w) • (((frameMatrix he f x)ᵀ * frameMatrix he f x) *ᵥ h) = w := by
  intro h w
  rw [← forall_dotProduct_cross_iff hf]
  have h1 (a b : Fin 3 → ℝ) : extDeriv (𝓡 3) α x ![∑ k, a k • f k x, ∑ k, b k • f k x] =
      w ⬝ᵥ (((frameMatrix he f x)ᵀ *ᵥ a) ⨯₃ ((frameMatrix he f x)ᵀ *ᵥ b)) := by
    rw [sum_smul_eq he (f := f), sum_smul_eq he (f := f)]
    exact twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) _ (fun k => e k x) _ _
  have h2 : (fun k => η x fun _ => f k x) = frameMatrix he f x *ᵥ h := by
    funext k
    rw [← sum_frameMatrix_smul he f]
    exact oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (η x) (fun k => e k x) _
  rw [← h2]
  simp only [← h1]
  exact ⟨fun h => ⟨h.extDeriv_apply, h.dotProduct_self⟩, fun h => ⟨h.1, h.2⟩⟩

end SeibergWitten.HeegaardPlug
