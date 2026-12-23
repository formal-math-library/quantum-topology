import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Velocities of families of representations in `SU(2)`

The velocity of a differentiable family of homomorphisms, moved back to the identity, is a cocycle
with values in `su(2)`. It determines the derivative of every trace function, and a cocycle is
determined by its values on generators.
-/

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator Topology ContDiff

namespace Canon.CharacterVariety

variable {π : Type*} [Group π] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : π →* specialUnitaryGroup (Fin 2) ℂ}

/-- The entries of a matrix, as continuous linear maps. -/
def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

@[simp]
theorem entryCLM_apply (i j : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ) : entryCLM i j X = X i j := rfl

theorem contDiffAt_matrix_iff {n : WithTop ℕ∞} {f : V → Matrix (Fin 2) (Fin 2) ℂ} {v : V} :
    ContDiffAt ℝ n f v ↔ ∀ i j, ContDiffAt ℝ n (fun s => f s i j) v := by
  refine ⟨fun h i j => (entryCLM i j).contDiff.contDiffAt.comp v h, fun h => ?_⟩
  have e : f = fun s => ∑ i, ∑ j,
      (ContinuousLinearMap.id ℝ ℂ).smulRight (1 : ℂ) (f s i j) • Matrix.single i j (1 : ℂ) := by
    funext s
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f s)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [e]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (((ContinuousLinearMap.id ℝ ℂ).smulRight (1 : ℂ)).contDiff.contDiffAt.comp v (h i j)).smul
      contDiffAt_const

/-- A matrix family with differentiable entries is differentiable. -/
theorem differentiableAt_matrix {f : V → Matrix (Fin 2) (Fin 2) ℂ} {v : V}
    (h : ∀ i j, DifferentiableAt ℝ (fun s => f s i j) v) : DifferentiableAt ℝ f v := by
  have e : f = fun s => ∑ i, ∑ j, f s i j • Matrix.single i j (1 : ℂ) := by
    funext s
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f s)]
    simp
  rw [e]
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (h i j).smul_const _

/-- The entries of the derivative are the derivatives of the entries. -/
theorem fderiv_entry {f : V → Matrix (Fin 2) (Fin 2) ℂ} {v : V} (h : DifferentiableAt ℝ f v)
    (i j : Fin 2) (e : V) : fderiv ℝ (fun s => f s i j) v e = fderiv ℝ f v e i j := by
  have := ((entryCLM i j).hasFDerivAt.comp v h.hasFDerivAt).fderiv
  exact DFunLike.congr_fun this e

/-- The derivative of a family of homomorphisms at `v` in the direction `e`, moved back to the
identity. -/
def velocityAt (φ : V → π →* specialUnitaryGroup (Fin 2) ℂ) (v e : V) (x : π) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fderiv ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v e *
    star (φ v x : Matrix (Fin 2) (Fin 2) ℂ)

theorem velocityCocycle_eq {n : ℕ} {φ : (Fin n → ℝ) → IrreducibleSUTwoRep π} {t : Fin n → ℝ}
    (h : ∀ x i j, DifferentiableAt ℝ (fun s => ((φ s).1 x : Matrix (Fin 2) (Fin 2) ℂ) i j) t)
    (k : Fin n) : velocityCocycle φ t k = velocityAt (fun s => (φ s).1) t (Pi.single k 1) := by
  funext x
  rw [velocityCocycle, velocityAt]
  congr 1
  ext i j
  exact fderiv_entry (differentiableAt_matrix (h x)) i j _

variable {φ : V → π →* specialUnitaryGroup (Fin 2) ℂ} {v : V}

theorem velocityAt_mul_self (e : V) (x : π) :
    velocityAt φ v e x * (φ v x : Matrix (Fin 2) (Fin 2) ℂ) =
      fderiv ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v e := by
  rw [velocityAt, mul_assoc, star_mul_self_suTwo, mul_one]

/-- The velocity of a family of homomorphisms is an adjoint cocycle. -/
theorem isAdjointCocycle_velocityAt
    (h : ∀ x, DifferentiableAt ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v) (e : V) :
    IsAdjointCocycle (φ v) (velocityAt φ v e) := fun x y => by
  have hd : fderiv ℝ (fun s => (φ s (x * y) : Matrix (Fin 2) (Fin 2) ℂ)) v e =
      (φ v x : Matrix (Fin 2) (Fin 2) ℂ) *
          fderiv ℝ (fun s => (φ s y : Matrix (Fin 2) (Fin 2) ℂ)) v e +
        fderiv ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v e *
          (φ v y : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [map_mul, Submonoid.coe_mul]
    exact DFunLike.congr_fun ((h x).hasFDerivAt.mul' (h y).hasFDerivAt).fderiv e
  rw [velocityAt, hd]
  simp only [velocityAt, adjointMap, map_mul, Submonoid.coe_mul, star_mul, add_mul, mul_assoc]
  rw [← mul_assoc (φ v y : Matrix (Fin 2) (Fin 2) ℂ), self_mul_star_suTwo, one_mul, add_comm]

/-- The velocity of a family in `SU(2)` takes its values in `su(2)`. -/
theorem isSUTwoMatrix_velocityAt
    (h : ∀ x, DifferentiableAt ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v) (e : V)
    (x : π) : IsSUTwoMatrix (velocityAt φ v e x) := by
  set D := fderiv ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v e with hD
  set R := (φ v x : Matrix (Fin 2) (Fin 2) ℂ) with hR
  have hE : ∀ i j, HasFDerivAt (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ) i j)
      ((entryCLM i j).comp (fderiv ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v)) v :=
    fun i j => (entryCLM i j).hasFDerivAt.comp v (h x).hasFDerivAt
  have hone : ∀ s, (((φ s x : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2 +
      ((φ s x : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im ^ 2) +
      (((φ s x : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re ^ 2 +
        ((φ s x : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im ^ 2) = 1 := fun s => by
    have := suTwo_sq_add (φ s x)
    simp [toCoords, Fin.sum_univ_three] at this
    linarith
  have re0 := (Complex.reCLM.hasFDerivAt.comp v (hE 0 0)).pow 2
  have im0 := (Complex.imCLM.hasFDerivAt.comp v (hE 0 0)).pow 2
  have re1 := (Complex.reCLM.hasFDerivAt.comp v (hE 0 1)).pow 2
  have im1 := (Complex.imCLM.hasFDerivAt.comp v (hE 0 1)).pow 2
  have hsum := DFunLike.congr_fun (((re0.fun_add im0).fun_add (re1.fun_add
      im1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => (hone s).symm) |>.unique (hasFDerivAt_const 1 v)) e
  simp [← hD, ← hR] at hsum
  have hd : DifferentiableAt ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v := h x
  have h11 : D 1 1 = star (D 0 0) := by
    rw [hD, ← fderiv_entry hd, ← fderiv_entry hd]
    rw [show (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
      fun s => star ((φ s x : Matrix (Fin 2) (Fin 2) ℂ) 0 0) from
      funext fun s => (suTwo_apply (φ s x)).1, fderiv_star]
    rfl
  have h10 : D 1 0 = -star (D 0 1) := by
    rw [hD, ← fderiv_entry hd, ← fderiv_entry hd]
    rw [show (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
      fun s => -star ((φ s x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) from
      funext fun s => (suTwo_apply (φ s x)).2, fderiv_fun_neg, fderiv_star]
    rfl
  obtain ⟨r11, r10⟩ := suTwo_apply (φ v x)
  rw [← hR] at r11 r10
  refine ⟨?_, ?_⟩
  · ext i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [velocityAt, ← hD, ← hR, Matrix.mul_apply, Fin.sum_univ_two, star_apply, h11, h10, r11,
        r10] <;> linarith
  · apply Complex.ext <;>
      simp [velocityAt, ← hD, ← hR, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, star_apply,
        h11, h10, r11, r10] <;> linarith

/-- The trace of an element of `su(2)` times an element of `SU(2)` is real. -/
theorem IsSUTwoMatrix.trace_mul_im {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSUTwoMatrix X)
    (A : specialUnitaryGroup (Fin 2) ℂ) :
    (Matrix.trace (X * (A : Matrix (Fin 2) (Fin 2) ℂ))).im = 0 := by
  rw [← hX.ofCoords_toCoords, suTwo_eq_re_add A, mul_add, Matrix.mul_smul, mul_one, trace_add,
    trace_smul]
  generalize toCoords X = p
  generalize toCoords (A : Matrix (Fin 2) (Fin 2) ℂ) = q
  simp [ofCoords, trace_fin_two]
  ring

/-- The derivative of a trace function, read on the velocity. -/
theorem fderiv_trace_re
    (h : ∀ x, DifferentiableAt ℝ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v) (e : V)
    (x : π) :
    fderiv ℝ (fun s => (Matrix.trace (φ s x : Matrix (Fin 2) (Fin 2) ℂ)).re) v e =
      (Matrix.trace (velocityAt φ v e x * (φ v x : Matrix (Fin 2) (Fin 2) ℂ))).re := by
  rw [velocityAt_mul_self]
  let T : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin 2) ℝ ℂ)
  exact DFunLike.congr_fun (T.hasFDerivAt.comp v (h x).hasFDerivAt).fderiv e

theorem adjointMap_smul (c : ℝ) (x : π) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap ρ x (c • X) = c • adjointMap ρ x X := by
  simp [adjointMap]

theorem adjointMap_neg (x : π) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap ρ x (-X) = -adjointMap ρ x X := by
  simp [adjointMap]

theorem adjointMap_zero (x : π) : adjointMap ρ x 0 = 0 := by
  simp [adjointMap]

theorem adjointMap_sum {ι : Type*} (s : Finset ι) (x : π) (X : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap ρ x (∑ i ∈ s, X i) = ∑ i ∈ s, adjointMap ρ x (X i) := by
  simp [adjointMap, Finset.mul_sum, Finset.sum_mul]

theorem IsSUTwoMatrix.adjointMap {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSUTwoMatrix X) (x : π) :
    IsSUTwoMatrix (adjointMap ρ x X) :=
  hX.conj (ρ x)

variable {u w : π → Matrix (Fin 2) (Fin 2) ℂ}

theorem IsAdjointCocycle.sub (hu : IsAdjointCocycle ρ u) (hw : IsAdjointCocycle ρ w) :
    IsAdjointCocycle ρ (u - w) := fun x y => by
  simp only [Pi.sub_apply, hu x y, hw x y, adjointMap_sub]
  abel

theorem IsAdjointCocycle.sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {z : ι → π → Matrix (Fin 2) (Fin 2) ℂ} (hz : ∀ i, IsAdjointCocycle ρ (z i)) :
    IsAdjointCocycle ρ fun x => ∑ i ∈ s, c i • z i x := fun x y => by
  simp only [hz _ x y, smul_add, Finset.sum_add_distrib, adjointMap_sum, adjointMap_smul]

theorem IsAdjointCocycle.map_inv (hu : IsAdjointCocycle ρ u) (x : π) :
    u x⁻¹ = -adjointMap ρ x⁻¹ (u x) := by
  have h := hu x⁻¹ x
  rw [inv_mul_cancel, hu.map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Two cocycles which agree on generators agree. -/
theorem IsAdjointCocycle.ext_of_surjective {ι : Type*} {f : FreeGroup ι →* π}
    (hf : Function.Surjective f) (hu : IsAdjointCocycle ρ u) (hw : IsAdjointCocycle ρ w)
    (h : ∀ i, u (f (FreeGroup.of i)) = w (f (FreeGroup.of i))) : u = w := by
  funext y
  obtain ⟨z, rfl⟩ := hf y
  induction z using FreeGroup.induction_on with
  | C1 => rw [_root_.map_one, hu.map_one, hw.map_one]
  | of i => exact h i
  | inv_of i ih => rw [_root_.map_inv, hu.map_inv, hw.map_inv, h i]
  | mul p q hp hq => rw [map_mul, hu, hw, hp, hq]

end Canon.CharacterVariety

end
