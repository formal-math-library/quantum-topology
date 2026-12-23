/-
Smooth families in the special linear group.
-/
import Canon.Lemmas.Analysis.CubeTriangulation
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Ptolemy.Hexagon.CubicDensity
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Smooth families in `SL(n, ℂ)`

A family is a map of `ℝᵏ` to `SL(n, ℂ)` that is smooth as a map to matrices. It gives a singular
simplex, its restriction to the coordinates of the standard simplex, and a cube chain. Three
parameter families carry the cubic density `-(1/2) tr (a₀ [a₁, a₂])`, `aᵢ = f⁻¹ ∂ᵢ f`, the
coefficient of `-(1/6) tr (f⁻¹ df)³`.

## Main definitions

* `Ptolemy.Family n k`, `Ptolemy.Family.simplex`.
* `Ptolemy.Family.cubicDensity`.
-/

noncomputable section

open Matrix SingularSubdivision
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

/-- A map of `ℝᵏ` to `SL(n, ℂ)`, smooth as a map to matrices. -/
structure Family (n k : ℕ) where
  /-- The map. -/
  toMap : C(Fin k → ℝ, SpecialLinearGroup (Fin n) ℂ)
  /-- It is smooth. -/
  contDiff' : ContDiff ℝ ∞ fun x => (toMap x : Matrix (Fin n) (Fin n) ℂ)

namespace Family

variable {n k m : ℕ}

/-- The matrix at a point. -/
def val (F : Family n k) (x : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℂ := F.toMap x

/-- The inverse matrix at a point. -/
def inv (F : Family n k) (x : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((F.toMap x)⁻¹ : SpecialLinearGroup (Fin n) ℂ)

lemma contDiff (F : Family n k) : ContDiff ℝ ∞ F.val := F.contDiff'

lemma contDiff_entry (F : Family n k) (i j : Fin n) : ContDiff ℝ ∞ fun x => F.val x i j :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.comp F.contDiff

/-- A matrix whose entries are smooth is smooth. -/
lemma contDiff_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, ContDiff ℝ ∞ fun x => F x i j) :
    ContDiff ℝ ∞ F := by
  rw [show F = fun x => ∑ i, ∑ j, F x i j • Matrix.single i j (1 : ℂ) from funext fun x => by
    conv_lhs => rw [matrix_eq_sum_single (F x)]
    simp [Matrix.smul_single]]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (h i j).smul contDiff_const

lemma contDiff_inv (F : Family n k) : ContDiff ℝ ∞ F.inv := by
  refine contDiff_of_entries fun i j => ?_
  simp only [inv, SpecialLinearGroup.coe_inv, adjugate_apply, det_apply]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun l _ => ?_)
  by_cases h : σ l = j
  · simp only [updateRow_apply, h, if_true]
    exact contDiff_const
  · simp only [updateRow_apply, h, if_false]
    exact F.contDiff_entry _ _

lemma isInversePair (F : Family n k) : Cubic.IsInversePair F.val F.inv where
  contDiff := F.contDiff.of_le (by norm_cast)
  contDiff_inv := F.contDiff_inv.of_le (by norm_cast)
  mul_inv x := by rw [val, inv, ← SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  inv_mul x := by rw [val, inv, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl

/-- The family of a smooth map with values of determinant one. -/
def ofFun (F : (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℂ) (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ x, (F x).det = 1) : Family n k where
  toMap := ⟨fun x => ⟨F x, hdet x⟩, hF.continuous.subtype_mk _⟩
  contDiff' := hF

@[simp] lemma val_ofFun (F : (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℂ) (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ x, (F x).det = 1) : (ofFun F hF hdet).val = F := rfl

/-- The restriction along a smooth map of parameters. -/
def comp (F : Family n k) (φ : C(Fin m → ℝ, Fin k → ℝ)) (hφ : ContDiff ℝ ∞ φ) : Family n m where
  toMap := F.toMap.comp φ
  contDiff' := F.contDiff.comp hφ

@[simp] lemma val_comp (F : Family n k) (φ : C(Fin m → ℝ, Fin k → ℝ)) (hφ : ContDiff ℝ ∞ φ) :
    (F.comp φ hφ).val = F.val ∘ φ := rfl

/-- The pointwise product. -/
def mul (F G : Family n k) : Family n k where
  toMap := ⟨fun x => F.toMap x * G.toMap x, by fun_prop⟩
  contDiff' := F.contDiff.mul G.contDiff

@[simp] lemma val_mul (F G : Family n k) : (F.mul G).val = fun x => F.val x * G.val x := rfl

/-- The coordinates of the standard simplex other than the first. -/
def coordMap (k : ℕ) : C(Splx k, Fin k → ℝ) :=
  ⟨fun t i => t i.succ, continuous_pi fun i =>
    (continuous_apply i.succ).comp continuous_subtype_val⟩

/-- The singular simplex of a family. -/
def simplex (F : Family n k) : C(Splx k, SpecialLinearGroup (Fin n) ℂ) :=
  F.toMap.comp (coordMap k)

/-- The cubic density `-(1/2) tr (a₀ [a₁, a₂])` of a family with three parameters. -/
def cubicDensity (F : Family n 3) (x : Fin 3 → ℝ) : ℂ :=
  -(1 / 2) * Cubic.density (Gauge.traceCLM n) F.val F.inv (Pi.single 0 1) (Pi.single 1 1)
    (Pi.single 2 1) x

/-- The derivative of the family in a direction is continuous, so is the density. -/
lemma continuous_cubicDensity (F : Family n 3) : Continuous F.cubicDensity := by
  have h1 : ∀ v, Continuous fun x => Cubic.leftD F.val F.inv v x := fun v =>
    F.contDiff_inv.continuous.mul
      ((F.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact continuous_const.mul ((Gauge.traceCLM n).continuous.comp
    ((h1 _).mul (((h1 _).mul (h1 _)).sub ((h1 _).mul (h1 _)))))

end Family

end Ptolemy
