/-
The hexagon form of differentiable families of corner frames.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Identity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The hexagon form of families of frames

A family of matrices with differentiable entries has at each point and for two directions a
matrix of jets. Corner frames varying differentiably, with minors the exponentials of given
functions, then have as hexagon form the face and side forms of the derivatives of those
functions.

## Main definitions

* `Ptolemy.Jet.jetAt`, `Ptolemy.Jet.matJetAt`: jets of functions and of families of matrices.

## Main results

* `Ptolemy.Hexagon.form_matJetAt_eq`.
-/

noncomputable section

open Matrix

namespace Ptolemy

namespace Jet

open TrivSqZeroExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v w : E)

/-- The value and the derivatives at `x` in the directions `v` and `w` of a function. -/
def jetAt (φ : E → ℂ) : Jet := inl (φ x) + inr ![fderiv ℝ φ x v, fderiv ℝ φ x w]

@[simp] lemma fst_jetAt (φ : E → ℂ) : (jetAt x v w φ).fst = φ x := by simp [jetAt]

@[simp] lemma snd_jetAt (φ : E → ℂ) :
    (jetAt x v w φ).snd = ![fderiv ℝ φ x v, fderiv ℝ φ x w] := by simp [jetAt]

lemma jetAt_const (c : ℂ) : jetAt x v w (fun _ => c) = inl c := by
  refine TrivSqZeroExt.ext (by simp) (funext fun i => ?_)
  fin_cases i <;> simp

variable {x v w}

lemma jetAt_mul {φ ψ : E → ℂ} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    jetAt x v w (fun y => φ y * ψ y) = jetAt x v w φ * jetAt x v w ψ := by
  refine TrivSqZeroExt.ext (by simp) (funext fun i => ?_)
  rw [snd_mul_apply, snd_jetAt, snd_jetAt, snd_jetAt, fst_jetAt, fst_jetAt,
    fderiv_fun_mul hφ hψ]
  fin_cases i <;> simp <;> ring

lemma jetAt_sum {ι : Type*} (s : Finset ι) {φ : ι → E → ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x) :
    jetAt x v w (fun y => ∑ i ∈ s, φ i y) = ∑ i ∈ s, jetAt x v w (φ i) := by
  refine TrivSqZeroExt.ext ?_ (funext fun i => ?_)
  · rw [fst_jetAt, TrivSqZeroExt.fst_sum]
    simp
  · rw [TrivSqZeroExt.snd_sum, Finset.sum_apply]
    simp only [snd_jetAt, fderiv_fun_sum h, _root_.sum_apply]
    fin_cases i <;> simp

lemma jetAt_prod {ι : Type*} (s : Finset ι) {φ : ι → E → ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x) :
    jetAt x v w (fun y => ∏ i ∈ s, φ i y) = ∏ i ∈ s, jetAt x v w (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jetAt_const x v w 1
  | insert k s hk ih =>
    have h' := fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.prod_insert hk]
    rw [jetAt_mul (h k (Finset.mem_insert_self _ _))
      (HasFDerivAt.finsetProd fun i hi => (h' i hi).hasFDerivAt).differentiableAt, ih h']

lemma dlog_jetAt_exp {ℓ : E → ℂ} (h : DifferentiableAt ℝ ℓ x) :
    dlog (jetAt x v w fun y => Complex.exp (ℓ y)) = ![fderiv ℝ ℓ x v, fderiv ℝ ℓ x w] := by
  funext i
  simp only [dlog, fst_jetAt, snd_jetAt, (h.hasFDerivAt.cexp).fderiv]
  fin_cases i <;> simp [Complex.exp_ne_zero]

variable {ι κ μ : Type*}

/-- The matrix of jets of a family of matrices. -/
def matJetAt (x v w : E) (A : E → Matrix ι κ ℂ) : Matrix ι κ Jet :=
  Matrix.of fun i j => jetAt x v w fun y => A y i j

lemma matJetAt_mul [Fintype κ] {A : E → Matrix ι κ ℂ} {B : E → Matrix κ μ ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) :
    matJetAt x v w (fun y => A y * B y) = matJetAt x v w A * matJetAt x v w B := by
  refine Matrix.ext fun i k => ?_
  simp only [matJetAt, of_apply, Matrix.mul_apply]
  rw [jetAt_sum _ fun j _ => (hA i j).fun_mul (hB j k)]
  exact Finset.sum_congr rfl fun j _ => jetAt_mul (hA i j) (hB j k)

lemma det_matJetAt [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
    (matJetAt x v w A).det = jetAt x v w fun y => (A y).det := by
  simp only [det_apply', matJetAt, of_apply]
  have hp : ∀ σ : Equiv.Perm ι, DifferentiableAt ℝ (fun y => ∏ i, A y (σ i) i) x :=
    fun σ => (HasFDerivAt.finsetProd fun i _ => (hA (σ i) i).hasFDerivAt).differentiableAt
  rw [jetAt_sum _ fun σ _ => (differentiableAt_const _).fun_mul (hp σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [jetAt_mul (differentiableAt_const _) (hp σ), jetAt_prod _ fun i _ => hA _ _, jetAt_const]
  congr 1

lemma matDlog_matJetAt [Fintype ι] [DecidableEq ι] (A : E → Matrix ι ι ℂ) (i : Fin 2) :
    matDlog (matJetAt x v w A) i =
      (Matrix.of fun a b => fderiv ℝ (fun y => A y a b) x (![v, w] i)) * (A x)⁻¹ := by
  rw [matDlog]
  congr 1
  · refine Matrix.ext fun a b => ?_
    fin_cases i <;> simp [matDeriv, matJetAt]
  · congr 1
    refine Matrix.ext fun a b => ?_
    simp [matValue, matJetAt]

/-- A unitriangular family has unitriangular jets. -/
lemma isUnitriangular_matJetAt [LinearOrder ι] {U : E → Matrix ι ι ℂ}
    (h : ∀ y, IsUnitriangular (U y)) : IsUnitriangular (matJetAt x v w U) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · show jetAt x v w (fun y => U y i j) = 0
    simp only [fun y => (h y).1 hij]
    simpa using jetAt_const x v w 0
  · show jetAt x v w (fun y => U y i i) = 1
    simp only [fun y => (h y).2 i]
    simpa using jetAt_const x v w 1

end Jet

namespace Hexagon

open Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- **The hexagon form of a family of corner frames.** If six families of frames, in the cyclic
order `01, 10, 12, 21, 20, 02`, satisfy the relations of corner frames at every point, with
differentiable entries and transition matrices, and their minors are the exponentials of `ℓ`, then
the hexagon form of their derivatives is `-2` times the face form plus the side form of those of
`ℓ`. -/
theorem form_matJetAt_eq (A : Fin 6 → E → Matrix (Fin n) (Fin n) ℂ)
    (U : Fin 3 → E → Matrix (Fin n) (Fin n) ℂ) (Z : Fin 3 → E → Matrix (Fin n) (Fin n) ℂ)
    (ℓ : ℕ → ℕ → ℕ → E → ℂ) {x v w : E}
    (hA : ∀ k i j, DifferentiableAt ℝ (fun y => A k y i j) x)
    (hU : ∀ k i j, DifferentiableAt ℝ (fun y => U k y i j) x)
    (hZ : ∀ k i j, DifferentiableAt ℝ (fun y => Z k y i j) x)
    (hU₁ : ∀ k y, IsUnitriangular (U k y)) (hZ₁ : ∀ k y, IsAntiDiagonal (Z k y))
    (h02 : ∀ y, A 5 y = A 0 y * U 0 y) (h12 : ∀ y, A 2 y = A 1 y * U 1 y)
    (h20 : ∀ y, A 4 y = A 3 y * U 2 y) (h10 : ∀ y, A 1 y = A 0 y * Z 0 y)
    (h21 : ∀ y, A 3 y = A 2 y * Z 1 y) (h02' : ∀ y, A 5 y = A 4 y * Z 2 y)
    (hℓ : ∀ a b c, a + b + c = n → DifferentiableAt ℝ (ℓ a b c) x ∧ ∀ y,
      blockDet ![colSeq (A 0 y), colSeq (A 2 y), colSeq (A 4 y), 0] ![a, b, c, 0] =
        Complex.exp (ℓ a b c y)) :
    (Hexagon.mk (matJetAt x v w (A 0)) (matJetAt x v w (A 1)) (matJetAt x v w (A 2))
        (matJetAt x v w (A 3)) (matJetAt x v w (A 4)) (matJetAt x v w (A 5))).form =
      -2 * faceForm (fun a b c => ![fderiv ℝ (ℓ a b c) x v, fderiv ℝ (ℓ a b c) x w]) n +
        sideForm (fun a b c => ![fderiv ℝ (ℓ a b c) x v, fderiv ℝ (ℓ a b c) x w]) n := by
  set H := Hexagon.mk (matJetAt x v w (A 0)) (matJetAt x v w (A 1)) (matJetAt x v w (A 2))
    (matJetAt x v w (A 3)) (matJetAt x v w (A 4)) (matJetAt x v w (A 5))
  have hanti : ∀ k, IsAntiDiagonal (matJetAt x v w (Z k)) := fun k i j hij => by
    show jetAt x v w (fun y => Z k y i j) = 0
    simp only [fun y => hZ₁ k y i j hij]
    simpa using jetAt_const x v w 0
  have hminor : ∀ a b c, a + b + c = n →
      H.minor a b c = jetAt x v w fun y => Complex.exp (ℓ a b c y) := by
    intro a b c h
    simp only [← (hℓ a b c h).2, minor, blockDet, seqDet]
    rw [← det_matJetAt (A := fun y => Matrix.of fun r (k : Fin n) =>
      blockCol ![colSeq (A 0 y), colSeq (A 2 y), colSeq (A 4 y), 0] ![a, b, c, 0] k r)]
    · congr 1
      refine Matrix.ext fun r k => ?_
      obtain ⟨l, j, hj, hk⟩ := exists_start_add (t := ![a, b, c, 0]) (k := k)
        (by simp [Fin.sum_univ_four]; omega)
      simp only [matJetAt, of_apply, hk, blockCol_start_add _ hj]
      fin_cases l <;> simp [H, matJetAt] at hj ⊢ <;>
        simp [colSeq_apply _ (show j < n by omega)]
    · intro r k
      obtain ⟨l, j, hj, hk⟩ := exists_start_add (t := ![a, b, c, 0]) (k := k)
        (by simp [Fin.sum_univ_four]; omega)
      simp only [of_apply, hk, blockCol_start_add _ hj]
      fin_cases l <;> simp at hj ⊢ <;>
        simp only [colSeq_apply _ (show j < n by omega)] <;> exact hA _ _ _
  have hgen : H.IsGeneric := by
    refine ⟨⟨_, isUnitriangular_matJetAt (x := x) (v := v) (w := w) (hU₁ 0), ?_⟩,
      ⟨_, isUnitriangular_matJetAt (x := x) (v := v) (w := w) (hU₁ 1), ?_⟩,
      ⟨_, isUnitriangular_matJetAt (x := x) (v := v) (w := w) (hU₁ 2), ?_⟩,
      ⟨_, hanti 0, ?_⟩, ⟨_, hanti 1, ?_⟩, ⟨_, hanti 2, ?_⟩, fun a b c h => ?_⟩
    · show matJetAt x v w (A 5) = _
      rw [funext h02, matJetAt_mul (hA 0) (hU 0)]
    · show matJetAt x v w (A 2) = _
      rw [funext h12, matJetAt_mul (hA 1) (hU 1)]
    · show matJetAt x v w (A 4) = _
      rw [funext h20, matJetAt_mul (hA 3) (hU 2)]
    · show matJetAt x v w (A 1) = _
      rw [funext h10, matJetAt_mul (hA 0) (hZ 0)]
    · show matJetAt x v w (A 3) = _
      rw [funext h21, matJetAt_mul (hA 2) (hZ 1)]
    · show matJetAt x v w (A 5) = _
      rw [funext h02', matJetAt_mul (hA 4) (hZ 2)]
    · rw [hminor a b c h, TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_jetAt]
      exact isUnit_iff_ne_zero.2 (Complex.exp_ne_zero _)
  have hlog : ∀ a b c, a + b + c = n →
      H.logMinor a b c = ![fderiv ℝ (ℓ a b c) x v, fderiv ℝ (ℓ a b c) x w] := fun a b c h => by
    rw [logMinor, hminor a b c h, dlog_jetAt_exp (hℓ a b c h).1]
  rw [form_eq hgen, faceForm_congr _ hlog, sideForm_congr _ hlog]

end Hexagon

end Ptolemy
