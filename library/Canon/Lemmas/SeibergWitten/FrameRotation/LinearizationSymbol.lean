/-
The pointwise expression of the linearised Seiberg-Witten operator in a rotated frame.
-/
import Canon.SeibergWitten.Linearization
import Canon.Lemmas.SeibergWitten.FrameRotation.Monopole
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# The linearised operator and rotations of the frame: the pointwise expression

Let `e` and `e'` be smooth frames of a three-manifold such that the matrix `A` of `e'` in `e` is
a rotation at every point, and let `u` be a smooth vector field without zeros.  The rotation of
configurations `(ψ, a) ↦ (rotQ A ψ, A (a - β))` (`SeibergWitten.rotatedJet`) has the linear part
`(φ, b, f) ↦ (rotQ A φ, A b, f)` on the triples on which the linearised operator with gauge
fixing `T_(ψ,A)` acts.

* `SeibergWitten.rotTriple`: the rotation of a triple of a spinor, a one-form and a function.
* `SeibergWitten.rotatedTripleJet`: the first-order jet in `e'` of the rotation of a triple.
* `SeibergWitten.linearizationSymbol_rotatedTripleJet`: the pointwise expression of `T` in the
  frame `e'`, at the rotated configuration and the rotated jet, is the rotation of the
  expression in `e`.
-/

open Set Manifold MeasureTheory Matrix Quaternion Filter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The rotation of a triple of a spinor, a one-form and a function: the spinor is rotated by
`SeibergWitten.rotQ`, the components of the one-form are multiplied by the matrix, the function
is kept. -/
def rotTriple (A : Matrix (Fin 3) (Fin 3) ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (rotQ A v.1, A *ᵥ v.2.1, v.2.2)

/-- The first-order jet at `x`, in the frame `e'`, of the rotation of a triple `(φ, b, f)` with
the jet `J` in the frame `e`: the linear part of `SeibergWitten.rotatedJet`, and the function
with its derivatives along `e'`. -/
def rotatedTripleJet (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace I x) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  ((rotQ (frameMatrix he e' x) J.1.1, (fun m => ∑ n, frameMatrix he e' x m n * J.1.2.1 n),
      J.1.2.2),
    fun i => (∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x)
        ((J.2 k).1 + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * J.1.1
          - J.1.1 * imQ (frameAngularVelocity he e' k x))),
      (fun j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * J.1.2.1 l
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * (J.2 k).2.1 l)),
      ∑ k, frameMatrix he e' x i k * (J.2 k).2.2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The polarised quadratic map of two rotated spinors on a basis vector. -/
theorem quadraticPolar_rotQ_single {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (i : Fin 3) :
    (quadraticPolar (A *ᵥ n) (rotQ A ψ) (rotQ A φ) (Pi.single i 1)).im =
      ∑ l, A i l * (quadraticPolar n ψ φ (Pi.single l 1)).im := by
  have him : ∀ z w : ℂ, ((1 / 4 : ℂ) * (z - w)).im = (1 / 4 : ℝ) * (z.im - w.im) := by
    intro z w
    have h4 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [h4, Complex.im_ofReal_mul, Complex.sub_im]
  unfold quadraticPolar
  simp only [him]
  rw [← rotQ_add, ← rotQ_sub, quadratic_rotQ_single hA hdet, quadratic_rotQ_single hA hdet,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The Hermitian product of spinors is invariant under rotations. -/
theorem spinorInner_rotQ {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hdet : A.det = 1)
    (n : Fin 3 → ℝ) (φ ψ : ℍ[ℝ]) :
    spinorInner (A *ᵥ n) (rotQ A φ) (rotQ A ψ) = spinorInner n φ ψ := by
  unfold spinorInner
  rw [← rotQ_spinorSMul hA hdet, ← rotQ_star, ← rotQ_star, ← rotQ_mul hA hdet,
    ← rotQ_mul hA hdet]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The columns of an orthogonal matrix are orthonormal. -/
theorem sum_mul_col_of_orthogonal {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (k l : Fin 3) : ∑ i, A i k * A i l = (1 : Matrix (Fin 3) (Fin 3) ℝ) k l := by
  have h2 : Aᵀ * A = 1 := mul_eq_one_comm.mp hA
  rw [← h2, Matrix.mul_apply]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The algebraic identity behind the invariance of the codifferential under a rotation of the
frame: `A` is the rotation, `F k i l` the derivative along `e k` of its entry `A i l`. -/
theorem sum_codifferential_of_rotation_aux (A : Matrix (Fin 3) (Fin 3) ℝ)
    (F : Fin 3 → Fin 3 → Fin 3 → ℝ) (d b : Fin 3 → ℝ) (db : Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ k l, ∑ i, A i k * A i l = (1 : Matrix (Fin 3) (Fin 3) ℝ) k l)
    (hder : ∀ k l, ∑ i, (A i k * F k i l + F k i k * A i l) = 0) :
    ∑ i, (∑ l, ((∑ k, A i k * F k i l) * b l + A i l * ∑ k, A i k * db k l)
        + (∑ j, (F j i j + d j * A i j)) * ∑ n, A i n * b n) =
      ∑ i, (db i i + d i * b i) := by
  have c00 : A 0 0 * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0 = 1 := by
    rw [← Fin.sum_univ_three (fun i => A i 0 * A i 0), hcol 0 0]
    simp
  have c01 : A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 0 * A i 1), hcol 0 1]
    simp
  have c02 : A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 0 * A i 2), hcol 0 2]
    simp
  have c10 : A 0 1 * A 0 0 + A 1 1 * A 1 0 + A 2 1 * A 2 0 = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 1 * A i 0), hcol 1 0]
    simp
  have c11 : A 0 1 * A 0 1 + A 1 1 * A 1 1 + A 2 1 * A 2 1 = 1 := by
    rw [← Fin.sum_univ_three (fun i => A i 1 * A i 1), hcol 1 1]
    simp
  have c12 : A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 1 * A i 2), hcol 1 2]
    simp
  have c20 : A 0 2 * A 0 0 + A 1 2 * A 1 0 + A 2 2 * A 2 0 = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 2 * A i 0), hcol 2 0]
    simp
  have c21 : A 0 2 * A 0 1 + A 1 2 * A 1 1 + A 2 2 * A 2 1 = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 2 * A i 1), hcol 2 1]
    simp
  have c22 : A 0 2 * A 0 2 + A 1 2 * A 1 2 + A 2 2 * A 2 2 = 1 := by
    rw [← Fin.sum_univ_three (fun i => A i 2 * A i 2), hcol 2 2]
    simp
  have r00 : A 0 0 * F 0 0 0 + F 0 0 0 * A 0 0 + (A 1 0 * F 0 1 0 + F 0 1 0 * A 1 0)
      + (A 2 0 * F 0 2 0 + F 0 2 0 * A 2 0) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 0 * F 0 i 0 + F 0 i 0 * A i 0)]
    exact hder 0 0
  have r01 : A 0 0 * F 0 0 1 + F 0 0 0 * A 0 1 + (A 1 0 * F 0 1 1 + F 0 1 0 * A 1 1)
      + (A 2 0 * F 0 2 1 + F 0 2 0 * A 2 1) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 0 * F 0 i 1 + F 0 i 0 * A i 1)]
    exact hder 0 1
  have r02 : A 0 0 * F 0 0 2 + F 0 0 0 * A 0 2 + (A 1 0 * F 0 1 2 + F 0 1 0 * A 1 2)
      + (A 2 0 * F 0 2 2 + F 0 2 0 * A 2 2) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 0 * F 0 i 2 + F 0 i 0 * A i 2)]
    exact hder 0 2
  have r10 : A 0 1 * F 1 0 0 + F 1 0 1 * A 0 0 + (A 1 1 * F 1 1 0 + F 1 1 1 * A 1 0)
      + (A 2 1 * F 1 2 0 + F 1 2 1 * A 2 0) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 1 * F 1 i 0 + F 1 i 1 * A i 0)]
    exact hder 1 0
  have r11 : A 0 1 * F 1 0 1 + F 1 0 1 * A 0 1 + (A 1 1 * F 1 1 1 + F 1 1 1 * A 1 1)
      + (A 2 1 * F 1 2 1 + F 1 2 1 * A 2 1) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 1 * F 1 i 1 + F 1 i 1 * A i 1)]
    exact hder 1 1
  have r12 : A 0 1 * F 1 0 2 + F 1 0 1 * A 0 2 + (A 1 1 * F 1 1 2 + F 1 1 1 * A 1 2)
      + (A 2 1 * F 1 2 2 + F 1 2 1 * A 2 2) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 1 * F 1 i 2 + F 1 i 1 * A i 2)]
    exact hder 1 2
  have r20 : A 0 2 * F 2 0 0 + F 2 0 2 * A 0 0 + (A 1 2 * F 2 1 0 + F 2 1 2 * A 1 0)
      + (A 2 2 * F 2 2 0 + F 2 2 2 * A 2 0) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 2 * F 2 i 0 + F 2 i 2 * A i 0)]
    exact hder 2 0
  have r21 : A 0 2 * F 2 0 1 + F 2 0 2 * A 0 1 + (A 1 2 * F 2 1 1 + F 2 1 2 * A 1 1)
      + (A 2 2 * F 2 2 1 + F 2 2 2 * A 2 1) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 2 * F 2 i 1 + F 2 i 2 * A i 1)]
    exact hder 2 1
  have r22 : A 0 2 * F 2 0 2 + F 2 0 2 * A 0 2 + (A 1 2 * F 2 1 2 + F 2 1 2 * A 1 2)
      + (A 2 2 * F 2 2 2 + F 2 2 2 * A 2 2) = 0 := by
    rw [← Fin.sum_univ_three (fun i => A i 2 * F 2 i 2 + F 2 i 2 * A i 2)]
    exact hder 2 2
  simp only [Fin.sum_univ_three]
  linear_combination db 0 0 * c00 + db 0 1 * c01 + db 0 2 * c02 + db 1 0 * c10 + db 1 1 * c11
    + db 1 2 * c12 + db 2 0 * c20 + db 2 1 * c21 + db 2 2 * c22 + d 0 * b 0 * c00
    + d 0 * b 1 * c01 + d 0 * b 2 * c02 + d 1 * b 0 * c10 + d 1 * b 1 * c11 + d 1 * b 2 * c12
    + d 2 * b 0 * c20 + d 2 * b 1 * c21 + d 2 * b 2 * c22 + b 0 * r00 + b 1 * r01 + b 2 * r02
    + b 0 * r10 + b 1 * r11 + b 2 * r12 + b 0 * r20 + b 1 * r21 + b 2 * r22

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The derivative along a field of `e` of the orthogonality relation of two columns of the
matrix of a rotated frame. -/
theorem sum_frameDeriv_frameMatrix_col (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) (k j l : Fin 3) (x : M) :
    ∑ i, (frameMatrix he e' x i j * frameDeriv e k (fun y => frameMatrix he e' y i l) x
      + frameDeriv e k (fun y => frameMatrix he e' y i j) x * frameMatrix he e' x i l) = 0 := by
  have hc : (fun y => ∑ i, frameMatrix he e' y i j * frameMatrix he e' y i l) =
      fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) j l :=
    funext fun y => sum_mul_col_of_orthogonal (hA y) j l
  have hs : ∀ i, ContMDiff I 𝓘(ℝ) ∞
      fun y => frameMatrix he e' y i j * frameMatrix he e' y i l :=
    fun i => (contMDiff_frameMatrix he he' i j).mul (contMDiff_frameMatrix he he' i l)
  have h2 : frameDeriv e k (fun y => ∑ i, frameMatrix he e' y i j * frameMatrix he e' y i l) x =
      ∑ i, frameDeriv e k (fun y => frameMatrix he e' y i j * frameMatrix he e' y i l) x :=
    frameDeriv_finsetSum e k Finset.univ fun i _ => (hs i).mdifferentiableAt (by simp)
  rw [hc, frameDeriv_fun_const] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => (frameDeriv_mul_of_contMDiff
    (contMDiff_frameMatrix he he' i j) (contMDiff_frameMatrix he he' i l) k x).symm

/-- The divergences of the fields of a rotated frame, in terms of the first frame. -/
theorem frameDivergence_of_rotation [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (i : Fin 3) (x : M) :
    frameDivergence he' i x = ∑ j, (frameDeriv e j (fun y => frameMatrix he e' y i j) x
      + frameDivergence he j x * frameMatrix he e' x i j) := by
  have hr : ∀ y, frameRatio he e' y = 1 := fun y => by simp [frameRatio, hdet y]
  have h := frameRatio_mul_frameDivergence he he' i x
  simp only [hr, one_mul] at h
  exact h

/-- The codifferential term `∑ i, (e i (b i) + div (e i) * b i)` of a one-form does not depend on
the orthonormal frame. -/
theorem sum_frameDeriv_add_frameDivergence_mul_of_rotation [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (x : M) (b : Fin 3 → ℝ)
    (db : Fin 3 → Fin 3 → ℝ) :
    ∑ i, (∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y i l) x * b l
          + frameMatrix he e' x i l * ∑ k, frameMatrix he e' x i k * db k l)
        + frameDivergence he' i x * ∑ n, frameMatrix he e' x i n * b n) =
      ∑ i, (db i i + frameDivergence he i x * b i) := by
  simp only [frameDivergence_of_rotation he he' hdet, frameDeriv_eq_sum_frameMatrix_smul he e',
    smul_eq_mul]
  exact sum_codifferential_of_rotation_aux (frameMatrix he e' x)
    (fun k i l => frameDeriv e k (fun y => frameMatrix he e' y i l) x)
    (fun j => frameDivergence he j x) b db (fun k l => sum_mul_col_of_orthogonal (hA x) k l)
    (fun k l => sum_frameDeriv_frameMatrix_col he he' hA k k l x)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The spinor component of the linearised operator in a rotated frame. -/
theorem linearizationSpinor_of_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (f : ℝ)
    (dφ : Fin 3 → ℍ[ℝ]) :
    linearizationSpinor he' u x (rotQ (frameMatrix he e' x) ψ)
        (fun m => ∑ n, frameMatrix he e' x m n * (a n - frameRotationForm he e' u n x))
        (rotQ (frameMatrix he e' x) φ) (fun m => ∑ n, frameMatrix he e' x m n * b n) f
        (fun i => ∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x)
          (dφ k + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * φ
            - φ * imQ (frameAngularVelocity he e' k x)))) =
      rotQ (frameMatrix he e' x) (linearizationSpinor he u x ψ a φ b f dφ) := by
  have hb : (fun m => ∑ n, frameMatrix he e' x m n * b n) = frameMatrix he e' x *ᵥ b := rfl
  unfold linearizationSpinor
  rw [dirac_of_rotation he he' hA hdet hu hu0 x a φ dφ, direction_eq_mulVec he he' (hA x) u, hb,
    rotQ_sub, rotQ_add, rotQ_smul, rotQ_smul, rotQ_spinorSMul (hA x) (hdet x),
    rotQ_spinorSMul (hA x) (hdet x)]
  unfold clifford
  rw [rotQ_mul (hA x) (hdet x), rotQ_imQ]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The one-form component of the linearised operator in a rotated frame. -/
theorem linearizationForm_of_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (u : (x : M) → TangentSpace I x) (x : M)
    (ψ φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (db : Fin 3 → Fin 3 → ℝ) (df : Fin 3 → ℝ) (k : Fin 3) :
    linearizationForm he' u x (rotQ (frameMatrix he e' x) ψ) (rotQ (frameMatrix he e' x) φ)
        (fun m => ∑ n, frameMatrix he e' x m n * b n)
        (fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * b l
          + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * db k l))
        (fun i => ∑ k, frameMatrix he e' x i k * df k) k =
      ∑ l, frameMatrix he e' x k l * linearizationForm he u x ψ φ b db df l := by
  have hq := quadraticPolar_rotQ_single (hA x) (hdet x) (direction he u x) ψ φ k
  rw [← direction_eq_mulVec he he' (hA x) u] at hq
  have hd := frameExteriorDerivative_of_frames he he' b db (k + 1) (k + 2) x
  have hc : ∀ p l m, structureFunction he l p m x = -structureFunction he p l m x := by
    intro p l m
    unfold structureFunction
    rw [VectorField.mlieBracket_swap_apply, map_neg]
  have hG := sum_mul_mul_of_rotation (hA x) (hdet x)
    (G := fun p l => db p l - db l p - ∑ n, structureFunction he p l n x * b n)
    (fun p l => by
      simp only [hc p l, neg_mul, Finset.sum_neg_distrib]
      ring) k
  unfold linearizationForm
  rw [hq, hd, hG, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The function component of the linearised operator in a rotated frame. -/
theorem linearizationFunction_of_rotation [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (u : (x : M) → TangentSpace I x) (x : M)
    (ψ φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (db : Fin 3 → Fin 3 → ℝ) :
    linearizationFunction he' u x (rotQ (frameMatrix he e' x) ψ)
        (rotQ (frameMatrix he e' x) φ) (fun m => ∑ n, frameMatrix he e' x m n * b n)
        (fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * b l
          + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * db k l)) =
      linearizationFunction he u x ψ φ b db := by
  unfold linearizationFunction
  rw [direction_eq_mulVec he he' (hA x) u, spinorInner_rotQ (hA x) (hdet x),
    sum_frameDeriv_add_frameDivergence_mul_of_rotation he he' hA hdet x b db]

/-- **The linearised operator in a rotated frame.**  Let the matrix `A` of the smooth frame `e'`
in the smooth frame `e` of a Hausdorff, sigma-compact three-manifold without boundary be a
rotation at every point and let `u` be a smooth vector field without zeros.  At the rotated
configuration `(rotQ A ψ, A (a - β))` and at the rotated jet of a triple
(`SeibergWitten.rotatedTripleJet`), the pointwise expression of the operator `T_(ψ,A)` in the
frame `e'` is the rotation (`SeibergWitten.rotTriple`) of its expression in the frame `e`. -/
theorem linearizationSymbol_rotatedTripleJet [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he' u x (rotQ (frameMatrix he e' x) ψ)
        (fun m => ∑ n, frameMatrix he e' x m n * (a n - frameRotationForm he e' u n x))
        (rotatedTripleJet he e' x J) =
      rotTriple (frameMatrix he e' x) (linearizationSymbol he u x ψ a J) := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · exact linearizationSpinor_of_rotation he he' hA hdet hu hu0 x ψ a J.1.1 J.1.2.1 J.1.2.2
      (fun i => (J.2 i).1)
  · exact linearizationForm_of_rotation he he' hA hdet u x ψ J.1.1 J.1.2.1
      (fun i => (J.2 i).2.1) (fun i => (J.2 i).2.2) k
  · exact linearizationFunction_of_rotation he he' hA hdet u x ψ J.1.1 J.1.2.1
      (fun i => (J.2 i).2.1)

end SeibergWitten
