import Canon.Lemmas.SingularHomology.SimplexChain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Real chains carried by singular simplices

The real singular chain carried by one singular simplex, written as a continuous map from the
standard simplex, in the form of a finitely supported real function on the simplices of the
singular simplicial set; the faces of a singular simplex; and three singular simplices used as
examples: constant simplices, the unit path of the real line and the loops of the circle.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology

namespace TopCat

variable (X : TopCat.{u})

/-- The finitely supported real function on the singular `n`-simplices of `X` with value `1` at
the simplex given by the continuous map `σ : Δⁿ → X` and `0` elsewhere. -/
noncomputable def realChainOf {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (toSSet.obj X) _⦋n⦌ →₀ ℝ :=
  Finsupp.single ((X.toSSetObjEquiv (op ⦋n⦌)).symm σ) 1

variable {X}

/-- Distinct singular simplices carry distinct chains. -/
theorem realChainOf_injective (n : ℕ) : Function.Injective (X.realChainOf (n := n)) :=
  fun _ _ h => (X.toSSetObjEquiv (op ⦋n⦌)).symm.injective
    (Finsupp.single_left_injective (one_ne_zero (α := ℝ)) h)

/-- The value of the chain of `σ` at the simplex of `τ`. -/
theorem realChainOf_apply {n : ℕ} (σ τ : C(stdSimplex ℝ (Fin (n + 1)), X)) [Decidable (σ = τ)] :
    X.realChainOf σ ((X.toSSetObjEquiv (op ⦋n⦌)).symm τ) = if σ = τ then 1 else 0 := by
  classical
  rw [realChainOf, Finsupp.single_apply]
  by_cases h : σ = τ
  · rw [if_pos (congrArg _ h), if_pos h]
  · rw [if_neg fun h' => h ((X.toSSetObjEquiv (op ⦋n⦌)).symm.injective h'), if_neg h]

/-- The `i`-th face map of the singular simplicial set sends the simplex of `σ` to the simplex
of the restriction of `σ` to the `i`-th face of the standard simplex. -/
theorem toSSet_δ_symm {n : ℕ} (i : Fin (n + 2)) (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    (toSSet.obj X).δ i ((X.toSSetObjEquiv (op ⦋n + 1⦌)).symm σ) =
      (X.toSSetObjEquiv (op ⦋n⦌)).symm (σ.comp (stdFace i)) :=
  rfl

/-- A continuous map `f` sends the simplex of `σ` to the simplex of `f ∘ σ`. -/
theorem toSSet_map_symm {Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (toSSet.map f).app (op ⦋n⦌) ((X.toSSetObjEquiv (op ⦋n⦌)).symm σ) =
      (Y.toSSetObjEquiv (op ⦋n⦌)).symm (f.hom.comp σ) :=
  rfl

/-- The constant singular `n`-simplex at a point `x`. -/
def constantSimplex (x : X) (n : ℕ) : C(stdSimplex ℝ (Fin (n + 1)), X) :=
  ContinuousMap.const _ x

/-- Every face of a constant simplex is constant. -/
theorem constantSimplex_comp_stdFace (x : X) {n : ℕ} (i : Fin (n + 2)) :
    (constantSimplex x (n + 1)).comp (stdFace i) = constantSimplex x n :=
  rfl

/-- Constant simplices at distinct points are distinct. -/
theorem constantSimplex_injective (n : ℕ) :
    Function.Injective fun x : X => constantSimplex x n := fun _ _ h =>
  congrArg (fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) => σ (stdSimplex.vertex 0)) h

/-- The unit path of the real line as a singular `1`-simplex: the point `(t₀, t₁)` of the
standard `1`-simplex goes to `t₁`, so the vertex `0` goes to `0` and the vertex `1` to `1`. -/
def unitPathSimplex : C(stdSimplex ℝ (Fin 2), TopCat.of ℝ) :=
  ⟨fun t => t.1 1, (continuous_apply 1).comp continuous_subtype_val⟩

/-- The face of the unit path opposite to the vertex `0` is the constant simplex at `1`. -/
theorem unitPathSimplex_comp_stdFace_zero :
    unitPathSimplex.comp (stdFace 0) = constantSimplex (X := TopCat.of ℝ) (1 : ℝ) 0 := by
  ext s
  have h := stdFace_apply_succAbove (0 : Fin 2) s 0
  have hs : s 0 = 1 := by simp
  show (stdFace (0 : Fin 2) s) 1 = 1
  rw [← hs]
  exact h

/-- The face of the unit path opposite to the vertex `1` is the constant simplex at `0`. -/
theorem unitPathSimplex_comp_stdFace_one :
    unitPathSimplex.comp (stdFace 1) = constantSimplex (X := TopCat.of ℝ) (0 : ℝ) 0 := by
  ext s
  exact stdFace_apply_self (1 : Fin 2) s

/-- The loop of the circle that winds `k` times around it, as a singular `1`-simplex: the point
`(t₀, t₁)` of the standard `1`-simplex goes to `exp (2πk t₁ i)`. -/
noncomputable def circleLoopSimplex (k : ℤ) : C(stdSimplex ℝ (Fin 2), TopCat.of Circle) :=
  ⟨fun t => Circle.exp (2 * Real.pi * k * t.1 1),
    Circle.exp.continuous.comp (continuous_const.mul
      ((continuous_apply 1).comp continuous_subtype_val))⟩

/-- Both faces of a loop of the circle are the constant simplex at the point `1`. -/
theorem circleLoopSimplex_comp_stdFace (k : ℤ) (i : Fin 2) :
    (circleLoopSimplex k).comp (stdFace i) = constantSimplex (X := TopCat.of Circle) 1 0 := by
  refine ContinuousMap.ext fun s => ?_
  have hs : s 0 = 1 := by simp
  show Circle.exp (2 * Real.pi * k * (stdFace i s) 1) = (1 : Circle)
  fin_cases i
  · have h := stdFace_apply_succAbove (0 : Fin 2) s 0
    have h1 : (stdFace (0 : Fin 2) s) 1 = 1 := by rw [← hs]; exact h
    show Circle.exp (2 * Real.pi * k * (stdFace (0 : Fin 2) s) 1) = (1 : Circle)
    rw [h1, mul_one, Circle.exp_two_pi_mul_int]
  · have h1 : (stdFace (1 : Fin 2) s) 1 = 0 := stdFace_apply_self (1 : Fin 2) s
    show Circle.exp (2 * Real.pi * k * (stdFace (1 : Fin 2) s) 1) = (1 : Circle)
    rw [h1, mul_zero, Circle.exp_zero]

/-- The point `(1 - t, t)` of the standard `1`-simplex, for `t` in the unit interval. -/
def stdSimplexPoint (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : stdSimplex ℝ (Fin 2) :=
  ⟨![1 - t, t], fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_two]⟩

/-- The loop winding `k` times around the circle passes through `exp (2πkt i)` at time `t`. -/
theorem circleLoopSimplex_stdSimplexPoint (k : ℤ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    circleLoopSimplex k (stdSimplexPoint t h0 h1) = Circle.exp (2 * Real.pi * k * t) :=
  rfl

/-- Loops of the circle with distinct winding numbers are distinct singular simplices. -/
theorem circleLoopSimplex_injective : Function.Injective circleLoopSimplex := by
  intro k l h
  by_contra hkl
  have hd1 : (1 : ℝ) ≤ |((k - l : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hkl)
  have hd : (0 : ℝ) < |((k - l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos hd1
  have ht0 : (0 : ℝ) ≤ 1 / (2 * |((k - l : ℤ) : ℝ)|) := by positivity
  have ht1 : 1 / (2 * |((k - l : ℤ) : ℝ)|) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h1 : Circle.exp (2 * Real.pi * k * (1 / (2 * |((k - l : ℤ) : ℝ)|))) =
      Circle.exp (2 * Real.pi * l * (1 / (2 * |((k - l : ℤ) : ℝ)|))) :=
    congrArg (fun σ : C(stdSimplex ℝ (Fin 2), TopCat.of Circle) =>
      σ (stdSimplexPoint _ ht0 ht1)) h
  rw [Circle.exp_eq_exp] at h1
  obtain ⟨m, hm⟩ := h1
  have hpi := Real.pi_pos
  have h3 : ((k - l : ℤ) : ℝ) = 2 * m * |((k - l : ℤ) : ℝ)| := by
    have h4 : 2 * Real.pi * ((k : ℝ) - l) * (1 / (2 * |((k - l : ℤ) : ℝ)|)) = 2 * Real.pi * m := by
      linarith
    have h5 : ((k : ℝ) - l) * (1 / (2 * |((k - l : ℤ) : ℝ)|)) = m := by
      have h6 : 2 * Real.pi * (((k : ℝ) - l) * (1 / (2 * |((k - l : ℤ) : ℝ)|)) - m) = 0 := by
        linarith
      rcases mul_eq_zero.1 h6 with h7 | h7
      · linarith
      · linarith
    rw [← Int.cast_sub] at h5
    field_simp at h5
    linarith
  have h8 : |((k - l : ℤ) : ℝ)| = 2 * |(m : ℝ)| * |((k - l : ℤ) : ℝ)| := by
    conv_lhs => rw [h3]
    rw [abs_mul, abs_mul, abs_abs]
    norm_num
  have h9 : (1 : ℝ) = 2 * |(m : ℝ)| :=
    mul_right_cancel₀ hd.ne' ((one_mul _).trans h8)
  have h10 : (1 : ℤ) = 2 * |m| := by
    rw [← Int.cast_abs] at h9
    exact_mod_cast h9
  omega

end TopCat
