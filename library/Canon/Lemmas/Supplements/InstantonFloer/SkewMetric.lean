/-
A flat metric on the three-torus that is not diagonal.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusValues

/-!
# A skew metric on the flat torus

On the flat torus we take the constant metric in which the first two coordinate vectors have the
square length two and the inner product one.

## Main definition

* `Supplements.SkewTorus.skewMetric`: this metric.

## Main result

* `Supplements.SkewTorus.covAdjoint_skewMetric`: the adjoint of the covariant derivative at the
  constant connection, on forms that are constant on the charts.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible InstantonFloer.Admissible.TorusModel

noncomputable section

namespace Supplements.SkewTorus

/-- The Gram matrix of the skew metric. -/
def skewGram : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 1, 2, 0; 0, 0, 1]

theorem posDef_skewGram : skewGram.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [skewGram]
  · have e : dotProduct (star x) (skewGram.mulVec x) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp [skewGram, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [e]
    by_contra h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i => by fin_cases i <;> assumption)

/-- The flat metric in which the first two coordinate vectors have the inner product one. -/
def skewMetric : BifoldMetric atlas where
  gram _ _ := skewGram
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := posDef_skewGram
  gram_lift i j U ψ hl r hr := by simp [jacobian_lift hl hr]

theorem inv_skewGram : skewGram⁻¹ = !![2 / 3, -1 / 3, 0; -1 / 3, 2 / 3, 0; 0, 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewGram, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

variable {i : atlas.Index} {x : Coord 3}

/-- The raised components of a form that is constant on a chart. -/
theorem raised_skewMetric {b : FrameOneForm atlas} {v : Fin 3 → Fin 3 → ℝ}
    (hb : ∀ y ∈ atlas.domain i, ∀ μ, b i y μ = so3 (v μ 0) (v μ 1) (v μ 2)) (μ : Fin 3) {y : Coord 3}
    (hy : y ∈ atlas.domain i) :
    raised skewMetric b i μ y = Real.sqrt skewGram.det •
      so3 (∑ ν, skewGram⁻¹ μ ν * v ν 0) (∑ ν, skewGram⁻¹ μ ν * v ν 1)
        (∑ ν, skewGram⁻¹ μ ν * v ν 2) := by
  show Real.sqrt skewGram.det • ∑ ν, skewGram⁻¹ μ ν • b i y ν = _
  simp only [hb y hy, smul_so3, Fin.sum_univ_three, add_so3]

/-- The adjoint for the skew metric on a form that is constant on a chart. -/
theorem covAdjoint_skewMetric {b : FrameOneForm atlas} {v : Fin 3 → Fin 3 → ℝ}
    (hb : ∀ y ∈ atlas.domain i, ∀ μ, b i y μ = so3 (v μ 0) (v μ 1) (v μ 2))
    (hx : x ∈ atlas.domain i) :
    covAdjoint skewMetric connection b i x =
      so3 ((v 0 2 - 2 * v 1 2) / 3) ((2 * v 0 2 - v 1 2) / 3)
        ((2 * v 1 0 - v 0 0 + v 1 1 - 2 * v 0 1) / 3) := by
  have hs : Real.sqrt skewGram.det ≠ 0 := (Real.sqrt_pos.2 posDef_skewGram.det_pos).ne'
  have hd (μ : Fin 3) : pderiv μ (raised skewMetric b i μ) x = 0 :=
    pderiv_eq_zero (fun y hy => raised_skewMetric hb μ hy) hx μ
  show -((Real.sqrt skewGram.det)⁻¹ • ∑ μ, (pderiv μ (raised skewMetric b i μ) x +
    (connection i x μ * raised skewMetric b i μ x -
      raised skewMetric b i μ x * connection i x μ))) = _
  simp only [hd, raised_skewMetric hb _ hx, connection_apply hx, Fin.sum_univ_three, components,
    inv_skewGram, smul_so3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bracket_so3,
    Matrix.of_apply, zero_add, add_so3, neg_so3]
  congr 1 <;> field_simp <;> ring

/-- A coclosed form that is constant on the charts is horizontal for the skew metric. -/
theorem exists_horizontal_skewMetric {v : Fin 3 → Fin 3 → ℝ} (h₀ : v 0 2 = 0) (h₁ : v 1 2 = 0)
    (h : 2 * v 1 0 + v 1 1 = v 0 0 + 2 * v 0 1) : ∃ θ, bundle.IsZeroForm θ ∧ ∀ i, ∀ x ∈ atlas.domain i,
      (∀ μ, constForm v i x μ = constForm v i x μ - covDeriv connection θ i x μ) ∧
        covAdjoint skewMetric connection (constForm v) i x = 0 := by
  refine ⟨constZero (so3 0 0 0), isZeroForm_constZero (star_so3 _ _ _),
    fun i x hx => ⟨fun μ => by simp [covDeriv_constZero _ _ hx, so3_zero], ?_⟩⟩
  rw [covAdjoint_skewMetric (fun y hy μ => constForm_apply v hy μ) hx, ← so3_zero, h₀, h₁]
  congr 1 <;> linarith

end Supplements.SkewTorus

end
