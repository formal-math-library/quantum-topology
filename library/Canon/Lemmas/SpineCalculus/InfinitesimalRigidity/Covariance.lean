/-
Invariance of the norm and the flux of one-forms with values in the adjoint bundle.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Frame
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invariance of the norm and the flux

A sum over the orthonormal basis of a bilinear form is unchanged by an orthogonal map.  So the
squared norm and the flux of a one-form commute with orientation preserving isometries.

## Main results

* `SpineCalculus.InfinitesimalRigidity.formDensity_eq_of_covariant`
* `SpineCalculus.InfinitesimalRigidity.formFlux_eq_of_covariant`
-/

noncomputable section

open Matrix ComplexConjugate
open scoped MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The coordinates of a tangent vector in the orthonormal basis. -/
def tangentCoord (v : ℂ × ℝ) : Fin 3 → ℝ :=
  ![v.1.re, v.1.im, v.2]

/-- A tangent vector is the sum of its coordinates times the basis. -/
theorem sum_tangentCoord_smul (v : ℂ × ℝ) : ∑ i, tangentCoord v i • tangentBasis i = v := by
  refine Prod.ext ?_ ?_
  · simp [Fin.sum_univ_three, tangentCoord, tangentBasis, Complex.real_smul]
  · simp [Fin.sum_univ_three, tangentCoord, tangentBasis]

/-- The trace of a bilinear form over the orthonormal basis is invariant under maps preserving
lengths. -/
theorem sum_bilin_comp_eq (R : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ)
    (hR : ∀ v, Complex.normSq (R v).1 + (R v).2 ^ 2 = Complex.normSq v.1 + v.2 ^ 2)
    (B : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ →ₗ[ℝ] ℝ) :
    ∑ i, B (R (tangentBasis i)) (R (tangentBasis i)) =
      ∑ i, B (tangentBasis i) (tangentBasis i) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => tangentCoord (R (tangentBasis j)) i
  have hM : Mᵀ * M = 1 := by
    have hn : ∀ v : ℂ × ℝ, Complex.normSq v.1 + v.2 ^ 2 =
        tangentCoord v 0 ^ 2 + tangentCoord v 1 ^ 2 + tangentCoord v 2 ^ 2 := fun v => by
      simp [tangentCoord, Complex.normSq_apply]
      ring
    have hadd : ∀ v w : ℂ × ℝ, ∀ i, tangentCoord (v + w) i = tangentCoord v i + tangentCoord w i :=
      fun v w i => by fin_cases i <;> simp [tangentCoord]
    ext i j
    have h1 := hR (tangentBasis i + tangentBasis j)
    have h2 := hR (tangentBasis i)
    have h3 := hR (tangentBasis j)
    simp only [hn, map_add, hadd] at h1 h2 h3
    have hd : 2 * (tangentCoord (R (tangentBasis i)) 0 * tangentCoord (R (tangentBasis j)) 0 +
          tangentCoord (R (tangentBasis i)) 1 * tangentCoord (R (tangentBasis j)) 1 +
          tangentCoord (R (tangentBasis i)) 2 * tangentCoord (R (tangentBasis j)) 2) =
        2 * (tangentCoord (tangentBasis i) 0 * tangentCoord (tangentBasis j) 0 +
          tangentCoord (tangentBasis i) 1 * tangentCoord (tangentBasis j) 1 +
          tangentCoord (tangentBasis i) 2 * tangentCoord (tangentBasis j) 2) := by
      linear_combination h1 - h2 - h3
    have hid : tangentCoord (tangentBasis i) 0 * tangentCoord (tangentBasis j) 0 +
          tangentCoord (tangentBasis i) 1 * tangentCoord (tangentBasis j) 1 +
          tangentCoord (tangentBasis i) 2 * tangentCoord (tangentBasis j) 2 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      fin_cases i <;> fin_cases j <;> simp [tangentCoord, tangentBasis]
    rw [Matrix.mul_apply, Fin.sum_univ_three, ← hid]
    show tangentCoord (R (tangentBasis i)) 0 * tangentCoord (R (tangentBasis j)) 0 +
        tangentCoord (R (tangentBasis i)) 1 * tangentCoord (R (tangentBasis j)) 1 +
        tangentCoord (R (tangentBasis i)) 2 * tangentCoord (R (tangentBasis j)) 2 = _
    linear_combination hd / 2
  have hM' : M * Mᵀ = 1 := mul_eq_one_comm.1 hM
  have hR' : ∀ i, R (tangentBasis i) = ∑ j, M j i • tangentBasis j := fun i =>
    (sum_tangentCoord_smul _).symm
  have hjk : ∀ j k, ∑ i, M j i * M k i = if j = k then 1 else 0 := fun j k => by
    have := congrFun (congrFun hM' j) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ i, B (R (tangentBasis i)) (R (tangentBasis i))
      = ∑ i, ∑ j, ∑ k, M j i * M k i * B (tangentBasis j) (tangentBasis k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hR', map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j, ∑ k, (∑ i, M j i * M k i) * B (tangentBasis j) (tangentBasis k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ i, B (tangentBasis i) (tangentBasis i) := by simp [hjk, ite_mul]

/-- The inner product is symmetric. -/
theorem frobInner_comm (v w : Fin 3 → ℂ) : frobInner v w = frobInner w v := by
  simp [frobInner]; ring

/-- The inner product is additive on the left. -/
theorem frobInner_add_left (u v w : Fin 3 → ℂ) :
    frobInner (u + v) w = frobInner u w + frobInner v w := by
  simp [frobInner]; ring

/-- The inner product is additive on the right. -/
theorem frobInner_add_right (u v w : Fin 3 → ℂ) :
    frobInner u (v + w) = frobInner u v + frobInner u w := by
  simp [frobInner]; ring

/-- The inner product is homogeneous on the left. -/
theorem frobInner_smul_left (c : ℝ) (v w : Fin 3 → ℂ) :
    frobInner (c • v) w = c * frobInner v w := by
  simp [frobInner]; ring

/-- The inner product is homogeneous on the right. -/
theorem frobInner_smul_right (c : ℝ) (v w : Fin 3 → ℂ) :
    frobInner v (c • w) = c * frobInner v w := by
  simp [frobInner]; ring

/-- The inner product as a bilinear map. -/
def frobInnerL : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ frobInner frobInner_add_left frobInner_smul_left frobInner_add_right
    frobInner_smul_right

/-- The self-adjoint action is additive in both arguments. -/
theorem symAct_add (v v' : ℂ × ℝ) (w w' : Fin 3 → ℂ) :
    symAct (v + v') w = symAct v w + symAct v' w ∧
      symAct v (w + w') = symAct v w + symAct v w' := by
  constructor <;> ext i <;> fin_cases i <;> simp [symAct, bracket] <;> ring

/-- The self-adjoint action is homogeneous in both arguments. -/
theorem symAct_smul (c : ℝ) (v : ℂ × ℝ) (w : Fin 3 → ℂ) :
    symAct (c • v) w = c • symAct v w ∧ symAct v (c • w) = c • symAct v w := by
  constructor <;> ext i <;> fin_cases i <;> simp [symAct, bracket, Complex.real_smul] <;> ring

/-- The self-adjoint action as a bilinear map. -/
def symActL : ℂ × ℝ →ₗ[ℝ] (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℝ symAct (fun v v' w => (symAct_add v v' w w).1)
    (fun c v w => (symAct_smul c v w).1) (fun v w w' => (symAct_add v v w w').2)
    (fun c v w => (symAct_smul c v w).2)

/-- Reading in the frame is additive. -/
theorem frameAd_add (y : ℂ × ℝ) (v w : Fin 3 → ℂ) :
    frameAd y (v + w) = frameAd y v + frameAd y w := by
  ext i; fin_cases i <;> simp [frameAd] <;> ring

/-- Reading in the frame is homogeneous. -/
theorem frameAd_smul (y : ℂ × ℝ) (c : ℝ) (v : Fin 3 → ℂ) :
    frameAd y (c • v) = c • frameAd y v := by
  ext i; fin_cases i <;> simp [frameAd, Complex.real_smul] <;> ring

/-- The reading of a one-form as a linear map. -/
def frameFormL (y : ℂ × ℝ) (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) : ℂ × ℝ →ₗ[ℝ] (Fin 3 → ℂ) where
  toFun := frameForm y A
  map_add' v w := by simp [frameForm, smul_add, map_add, frameAd_add]
  map_smul' c v := by simp [frameForm, smul_comm y.2 c, map_smul, frameAd_smul]

/-- The linear rotation of the tangent space by a matrix fixing the base point. -/
theorem tangentRot_linear {k : SL(2, ℂ)} (hk : moebius k basePoint = basePoint) :
    ∃ R : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ, (∀ v, R v = tangentRot k v) ∧
      ∀ v, Complex.normSq (R v).1 + (R v).2 ^ 2 = Complex.normSq v.1 + v.2 ^ 2 := by
  refine ⟨(fderiv ℝ (coordinateMap (moebius k)) (coords basePoint)).toLinearMap,
    fun v => fderiv_moebius_basePoint hk v, fun v => ?_⟩
  have := normSq_fderiv_coordinateMap (moebius k) basePoint v
  rw [hk, basePoint_t] at this
  simpa using this

section covariant

variable {g : SL(2, ℂ)} {p : UpperHalfSpace} {A A' : ℂ × ℝ →L[ℝ] Fin 3 → ℂ}
  (h : ∀ v, A' (fderiv ℝ (coordinateMap (moebius g)) (coords p) v) = adVec g (A v))
include h

/-- An isometry rotates the frame by a matrix fixing the base point, both on tangent vectors and on
the values of the reading. -/
theorem exists_frameForm_covariant :
    ∃ k : SL(2, ℂ), moebius k basePoint = basePoint ∧
      (∀ v, fderiv ℝ (coordinateMap (moebius g)) (coords p) (p.t • v) =
        (moebius g p).t • tangentRot k v) ∧
      ∀ v, frameForm (coords (moebius g p)) A' (tangentRot k v) =
        adVec k (frameForm (coords p) A v) := by
  obtain ⟨k, hk, hAd, hD⟩ := exists_frame_covariant g p
  refine ⟨k, hk, hD, fun v => ?_⟩
  simp only [frameForm, coords_snd]
  rw [← hAd, ← h, hD]

/-- The squared norm of a one-form is invariant. -/
theorem formDensity_eq_of_covariant :
    formDensity (coords (moebius g p)) A' = formDensity (coords p) A := by
  obtain ⟨k, hk, -, hF⟩ := exists_frameForm_covariant h
  obtain ⟨R, hRk, hR⟩ := tangentRot_linear hk
  have := sum_bilin_comp_eq R hR (frobInnerL.compl₁₂ (frameFormL (coords (moebius g p)) A')
    (frameFormL (coords (moebius g p)) A'))
  simp only [formDensity, frameTriple]
  refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  show frobInner (frameForm _ A' (R _)) (frameForm _ A' (R _)) = _
  rw [hRk, hF, frobInner_adVec hk]

/-- The flux of a one-form is invariant. -/
theorem formFlux_eq_of_covariant (w : ℂ × ℝ) :
    formFlux (coords (moebius g p)) A'
        ((moebius g p).t⁻¹ • fderiv ℝ (coordinateMap (moebius g)) (coords p) w) =
      formFlux (coords p) A (p.t⁻¹ • w) := by
  obtain ⟨k, hk, hD, hF⟩ := exists_frameForm_covariant h
  obtain ⟨R, hRk, hR⟩ := tangentRot_linear hk
  set v := p.t⁻¹ • w
  have hw : w = p.t • v := by rw [smul_inv_smul₀ p.t_pos.ne']
  rw [hw, hD, inv_smul_smul₀ (moebius g p).t_pos.ne']
  set F := frameFormL (coords (moebius g p)) A'
  have hFR : ∀ u, F (R u) = adVec k (frameForm (coords p) A u) := fun u => by
    rw [hRk]; exact hF u
  have hsum := sum_bilin_comp_eq R hR (((symActL.compl₂ F).compr₂
    (frobInnerL (frameForm (coords (moebius g p)) A' (tangentRot k v)))))
  have hsum' := sum_bilin_comp_eq R hR
    (frobInnerL.compl₁₂ ((symActL (tangentRot k v)).comp F) F)
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply] at hsum hsum'
  simp only [formFlux, fluxForm, symTrace, frameTriple]
  have e1 : ∀ a : Fin 3 → ℂ, ∀ b : Fin 3 → Fin 3 → ℂ,
      frobInner a (∑ j, b j) = ∑ j, frobInner a (b j) := fun a b =>
    map_sum (frobInnerL a) b Finset.univ
  rw [e1, e1]
  refine congrArg₂ (fun x y : ℝ => x - 1 / 2 * y) (hsum.symm.trans ?_) (hsum'.symm.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    show frobInner _ (symAct _ (F (R _))) = _
    rw [hFR, hRk, hF, symAct_tangentRot hk, frobInner_adVec hk]
  · refine Finset.sum_congr rfl fun j _ => ?_
    show frobInner (symAct _ (F (R _))) (F (R _)) = _
    rw [hFR, symAct_tangentRot hk, frobInner_adVec hk]

end covariant

end SpineCalculus.InfinitesimalRigidity

end
