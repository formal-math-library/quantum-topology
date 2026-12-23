/-
Two frames of one metric: the components of forms and the curvature in a rotated frame.
-/
import Canon.InstantonFloer.Closed.Continuation
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.FrameComparison.ExteriorDerivative
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Frames rotated point by point

Two positively oriented frames are orthonormal for the same metric when the matrix of one in the
other is a rotation at every point.  A 1-form with the components `A` in the first has then the
components `T A` in the second, `T` the rotation, and so has a 2-form read through the Hodge
star: the cofactors of a rotation are its entries.

## Main definitions

* `FarTopology.InstantonClosed.IsRotation e e'`: the matrix of `e'` in `e` is a rotation.

## Main results

* `FarTopology.InstantonClosed.sum_rotation_mul_rotation_smul`: a rotation acts on antisymmetric
  arrays as on vectors.
* `FarTopology.InstantonClosed.IsRotation.starCurvature_matForm`: the curvature in the rotated
  frame.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Matrix

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- The entries of a rotation are its cofactors. -/
theorem rotation_minor {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : T ∈ specialOrthogonalGroup (Fin 3) ℝ) (a b : Fin 3) :
    T (a + 1) (b + 1) * T (a + 2) (b + 2) - T (a + 1) (b + 2) * T (a + 2) (b + 1) = T a b := by
  obtain ⟨hO, hdet⟩ := mem_specialOrthogonalGroup_iff.1 hT
  have h1 : T * Tᵀ = 1 := by
    have h := mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ) |>.1 hO
    simpa [star_eq_conjTranspose] using h
  have h2 : adjugate T = Tᵀ := by
    calc adjugate T = adjugate T * (T * Tᵀ) := by rw [h1, mul_one]
      _ = Tᵀ := by rw [← Matrix.mul_assoc, adjugate_mul, hdet, one_smul, one_mul]
  have h3 := congrFun (congrFun h2 b) a
  rw [transpose_apply, adjugate_fin_three] at h3
  fin_cases a <;> fin_cases b <;> simp [Fin.isValue] at h3 ⊢ <;> linarith

/-- **A rotation acts on antisymmetric arrays as on vectors.** -/
theorem sum_rotation_mul_rotation_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Matrix (Fin 3) (Fin 3) ℝ} (hT : T ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (X : Fin 3 → Fin 3 → V) (hd : ∀ k, X k k = 0) (hX : ∀ k l, X k l = -X l k) (a : Fin 3) :
    ∑ k, ∑ l, (T (a + 1) k * T (a + 2) l) • X k l = ∑ b, T a b • X (b + 1) (b + 2) := by
  have e0 := rotation_minor hT a 0
  have e1 := rotation_minor hT a 1
  have e2 := rotation_minor hT a 2
  simp only [Fin.sum_univ_three, Fin.isValue, ← e0, ← e1, ← e2, hd, smul_zero, zero_add]
  simp only [Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hX 1 0, hX 2 1, hX 0 2]
  module

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The matrix of the frame `e'` in the frame `e` is a rotation at every point: the two frames
are orthonormal for the same metric. -/
def IsRotation (e e' : OrientedFrame o) : Prop :=
  ∀ x, e.transition e' x ∈ specialOrthogonalGroup (Fin 3) ℝ

variable {e e' : OrientedFrame o}

/-- The transition is the matrix of the second frame in the first. -/
theorem transition_eq_frameMatrix (e e' : OrientedFrame o) :
    e.transition e' = Manifold.frameMatrix e.isFrame e'.toFun :=
  rfl

/-- The entries of the transition are smooth. -/
theorem contMDiff_transition (e e' : OrientedFrame o) (a b : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => e.transition e' x a b :=
  Manifold.contMDiff_frameMatrix e.isFrame e'.isFrame a b

/-- The derivatives along the fields of the second frame. -/
theorem deriv_eq_sum_transition (e e' : OrientedFrame o) (a : Fin 3) (f : M → ℍ[ℝ]) (x : M) :
    e'.deriv a f x = ∑ b, e.transition e' x a b • e.deriv b f x :=
  Manifold.frameDeriv_eq_sum_frameMatrix_smul e.isFrame e'.toFun a f x

/-- Matrices compose as their action on forms. -/
theorem matForm_matForm {X : Type*} (S T : X → Matrix (Fin 3) (Fin 3) ℝ) (A : Form X) :
    matForm S (matForm T A) = matForm (fun x => S x * T x) A := by
  funext a x
  simp only [matForm, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- The inverse of a rotation is its transpose. -/
theorem IsRotation.transpose_mul (h : IsRotation e e') (x : M) :
    (e.transition e' x)ᵀ * e.transition e' x = 1 := by
  obtain ⟨hO, -⟩ := mem_specialOrthogonalGroup_iff.1 (h x)
  simpa [star_eq_conjTranspose] using (mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 hO

/-- A rotation times its transpose. -/
theorem IsRotation.mul_transpose (h : IsRotation e e') (x : M) :
    e.transition e' x * (e.transition e' x)ᵀ = 1 := by
  obtain ⟨hO, -⟩ := mem_specialOrthogonalGroup_iff.1 (h x)
  simpa [star_eq_conjTranspose] using (mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).1 hO

/-- The transition of the other direction. -/
theorem IsRotation.transition_symm (h : IsRotation e e') (x : M) :
    e'.transition e x = (e.transition e' x)ᵀ := by
  have hone : e'.transition e x * e.transition e' x = 1 := by
    ext a b
    simp only [Matrix.mul_apply, OrientedFrame.transition, Matrix.of_apply]
    have hv : ∑ c, e'.isFrame.coeff c x (e.toFun a x) • e'.toFun c x = e.toFun a x :=
      (e'.isFrame.coeff_sum_eq (e.toFun a) (mem_univ x)).symm
    have hc := congrArg (fun v => e.isFrame.coeff b x v) hv
    simp only [map_sum, map_smul, smul_eq_mul, e.isFrame.coeff_self (mem_univ x)] at hc
    rw [hc, Matrix.one_apply]
  calc e'.transition e x = e'.transition e x * (e.transition e' x * (e.transition e' x)ᵀ) := by
        rw [h.mul_transpose, mul_one]
    _ = (e.transition e' x)ᵀ := by rw [← Matrix.mul_assoc, hone, one_mul]

/-- The relation is symmetric. -/
theorem IsRotation.symm (h : IsRotation e e') : IsRotation e' e := fun x => by
  rw [h.transition_symm, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, det_transpose]
  exact ⟨by simpa [star_eq_conjTranspose] using h.transpose_mul x,
    (mem_specialOrthogonalGroup_iff.1 (h x)).2⟩

/-- Going to the rotated frame and back. -/
theorem IsRotation.matForm_symm (h : IsRotation e e') (A : Form M) :
    matForm (e'.transition e) (matForm (e.transition e') A) = A := by
  rw [matForm_matForm]
  funext a x
  simp [matForm, h.transition_symm, h.transpose_mul x, Matrix.one_apply, ite_smul]

/-- The components of a smooth imaginary form in another frame. -/
theorem isConnection_matForm (e e' : OrientedFrame o) {A : Form M} (hA : IsConnection A) :
    IsConnection (matForm (e.transition e') A) := fun a => by
  refine ⟨?_, fun x => ?_⟩
  · exact contMDiff_finsetSum fun b _ => (contMDiff_transition e e' a b).smul (hA b).1
  · simp [matForm, Fin.sum_univ_three, (hA 0).2 x, (hA 1).2 x, (hA 2).2 x]

/-- The derivative of a component in another frame, by the product rule. -/
theorem deriv_matForm (e e' : OrientedFrame o) {A : Form M}
    (hA : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A l)) (i j : Fin 3) (x : M) :
    e'.deriv i (matForm (e.transition e') A j) x =
      ∑ l, (Manifold.frameDeriv e'.toFun i (fun y => e.transition e' y j l) x • A l x +
        e.transition e' x j l • ∑ k, e.transition e' x i k • e.deriv k (A l) x) := by
  have hd : ∀ l, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => e.transition e' y j l) x := fun l =>
    (contMDiff_transition e e' j l x).mdifferentiableAt (by simp)
  have hs : ∀ l, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
      (fun y => e.transition e' y j l • A l y) x := fun l =>
    (((contMDiff_transition e e' j l).smul (hA l)) x).mdifferentiableAt (by simp)
  have h : e'.deriv i (matForm (e.transition e') A j) x =
      ∑ l, e'.deriv i (fun y => e.transition e' y j l • A l y) x := by
    have h3 : matForm (e.transition e') A j = fun y => e.transition e' y j 0 • A 0 y +
        e.transition e' y j 1 • A 1 y + e.transition e' y j 2 • A 2 y := by
      funext y
      simp [matForm, Fin.sum_univ_three]
    rw [h3, Fin.sum_univ_three]
    refine (e'.deriv_fun_add i ((hs 0).add (hs 1)) (hs 2)).trans ?_
    exact congrArg (· + _) (e'.deriv_fun_add i (hs 0) (hs 1))
  refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
  refine (Manifold.frameDeriv_fun_smul e'.toFun i (hd l)
    ((hA l x).mdifferentiableAt (by simp))).trans ?_
  rw [← deriv_eq_sum_transition e e' i (A l) x, add_comm]
  rfl

/-- **The exterior derivative of a 1-form in another frame.** -/
theorem exteriorDeriv_matForm (e e' : OrientedFrame o) {A : Form M}
    (hA : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A l)) (i j : Fin 3) (x : M) :
    e'.deriv i (matForm (e.transition e') A j) x - e'.deriv j (matForm (e.transition e') A i) x -
        ∑ m, Manifold.structureFunction e'.isFrame i j m x • matForm (e.transition e') A m x =
      ∑ k, ∑ l, (e.transition e' x i k * e.transition e' x j l) •
        (e.deriv k (A l) x - e.deriv l (A k) x -
          ∑ n, Manifold.structureFunction e.isFrame k l n x • A n x) := by
  refine ext_inner_right ℝ fun w => ?_
  have h := Manifold.frameExteriorDerivative_of_frames e.isFrame e'.isFrame
    (fun l => ⟪A l x, w⟫) (fun k l => ⟪e.deriv k (A l) x, w⟫) i j x
  rw [deriv_matForm e e' hA, deriv_matForm e e' hA]
  simp only [matForm, inner_sub_left, sum_inner, inner_add_left, real_inner_smul_left] at h ⊢
  simpa only [transition_eq_frameMatrix] using h

/-- The bracket of two components in another frame. -/
theorem lie_matForm {X : Type*} (T : X → Matrix (Fin 3) (Fin 3) ℝ) (A b : Form X) (i j : Fin 3)
    (x : X) : ⁅matForm T A i x, matForm T b j x⁆ =
      ∑ k, ∑ l, (T x i k * T x j l) • ⁅A k x, b l x⁆ := by
  simp only [matForm, Ring.lie_def, Finset.sum_mul_sum, smul_sub, Finset.sum_sub_distrib,
    smul_mul_smul_comm]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The structure functions are antisymmetric. -/
theorem structureFunction_swap (e : OrientedFrame o) (i j k : Fin 3) (x : M) :
    Manifold.structureFunction e.isFrame i j k x =
      -Manifold.structureFunction e.isFrame j i k x := by
  unfold Manifold.structureFunction
  rw [VectorField.mlieBracket_swap_apply, map_neg]

/-- The structure functions vanish at two equal indices. -/
theorem structureFunction_swap_self (e : OrientedFrame o) (i k : Fin 3) (x : M) :
    Manifold.structureFunction e.isFrame i i k x = 0 := by
  linarith [structureFunction_swap e i i k x]

/-- **The curvature in a rotated frame.** -/
theorem IsRotation.starCurvature_matForm (h : IsRotation e e') {A : Form M} (hA : IsConnection A) :
    starCurvature e' (matForm (e.transition e') A) =
      matForm (e.transition e') (starCurvature e A) := by
  funext a x
  have hs : ∀ k l, Manifold.structureFunction e.isFrame k l =
      fun m y => Manifold.structureFunction e.isFrame k l m y := fun _ _ => rfl
  simp only [starCurvature]
  rw [exteriorDeriv_matForm e e' (fun l => (hA l).1), lie_matForm, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← smul_add]
  rw [sum_rotation_mul_rotation_smul (h x) _ (fun k => ?_) (fun k l => ?_) a]
  · rfl
  · simp [structureFunction_swap_self e k, Ring.lie_def]
  · simp only [fun m => structureFunction_swap e k l m x, neg_smul, Finset.sum_neg_distrib,
      Ring.lie_def]
    abel

end FarTopology.InstantonClosed
