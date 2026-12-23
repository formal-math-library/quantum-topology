/-
The operators that orient singular instanton homology, in flat coordinates.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The orientation operators in flat coordinates

Let the metric of a bifold be the standard one in a chart and let the field be `∂/∂x₀`.  On the
cylinder over the chart the almost complex structure has the coordinates `z = t + i x₀` and
`w = x₁ + i x₂`.  A pair `(γ, b)` of a section and a 1-form stands for the form `f dz̄ + h dw̄` with
the coefficients `f = γ + i b₀` and `h = b₁ + i b₂`.  Without a perturbation the linearised operator
along a path of connections is then `∂̄ + ∂̄*`.  It is complex linear, so the homotopy to its
complex linear part is constant.

## Main result

* `FarTopology.Excision.pathOperator_flat`: the operator is `∂̄ + ∂̄*` in flat coordinates.
-/

open Set InstantonWeb

noncomputable section

namespace FarTopology.Excision

/-- The covariant derivative along the coordinate `μ`, at a point where the connection form has the
components `B`. -/
def nabla (B : Fin 3 → End3) (μ : Fin 3) (f : Coord 3 → End3) (x : Coord 3) : End3 :=
  pderiv μ f x + (B μ * f x - f x * B μ)

/-- The covariant derivative of the endomorphisms `f.1 + i f.2` with complex coefficients. -/
def complexNabla (B : Fin 3 → End3) (μ : Fin 3) (f : Coord 3 → End3 × End3) (x : Coord 3) :
    End3 × End3 :=
  (nabla B μ (fun y => (f y).1) x, nabla B μ (fun y => (f y).2) x)

/-- The product with `i` of the endomorphism `f.1 + i f.2` with complex coefficients. -/
def timesI (f : End3 × End3) : End3 × End3 := (-f.2, f.1)

private theorem nabla_neg (B : Fin 3 → End3) (μ : Fin 3) (f : Coord 3 → End3) (x : Coord 3) :
    nabla B μ (fun y => -f y) x = -nabla B μ f x := by
  have : pderiv μ (fun y => -f y) x = -pderiv μ f x := by
    rw [pderiv, fderiv_fun_neg]
    rfl
  rw [nabla, nabla, this, GaugeAnalysis.neg_mul_end3, GaugeAnalysis.mul_neg_end3]
  abel

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
  {g : BifoldMetric A} {P : BifoldBundle A} (L : SpinLift P (univ \ (K ∪ w))) {i : A.Index}
  (hg : ∀ x, g.gram i x = 1)

include hg

/-- The extended Hessian in flat coordinates. -/
private theorem extendedHessian_flat (B : FrameOneForm A) (u : FramePair A) (x : Coord 3) :
    (extendedHessian g [] L B u).1 i x = ∑ μ, nabla (B i x) μ (fun y => u.2 i y μ) x ∧
      ∀ μ, (extendedHessian g [] L B u).2 i x μ =
        nabla (B i x) (μ + 1) (fun y => u.2 i y (μ + 2)) x -
          nabla (B i x) (μ + 2) (fun y => u.2 i y (μ + 1)) x - nabla (B i x) μ (u.1 i) x := by
  have hr (μ : Fin 3) : raised g u.2 i μ = fun y => u.2 i y μ := funext fun y => by
    fin_cases μ <;> simp [raised, hg, Matrix.one_apply, FlatModel.zero_smul_end]
  have hd : Perturbation.gradientDeriv ([] : Perturbation A univ w) g L B u.2 = 0 := by
    funext j y μ
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  refine ⟨by simp [extendedHessian, covAdjoint, hr, hg, nabla], fun μ => ?_⟩
  have : (extendedHessian g [] L B u).2 i x μ =
      covCurl B u.2 i x (μ + 1) (μ + 2) - covDeriv B u.1 i x μ := by
    fin_cases μ <;>
      simp [extendedHessian, hd, starTwo, hg, Matrix.one_apply, FlatModel.zero_smul_end]
  rw [this, covCurl, covDeriv, nabla, nabla, nabla]
  abel

variable {ξ : OrbifoldField g} (hξ : ∀ x, ξ.toFun i x = EuclideanSpace.single 0 1)

include hξ

/-- The complex structure in flat coordinates. -/
private theorem pairI_flat (u : FramePair A) (x : Coord 3) :
    (ξ.pairI u).1 i x = -u.2 i x 0 ∧ (ξ.pairI u).2 i x 0 = u.1 i x ∧
      (ξ.pairI u).2 i x 1 = -u.2 i x 2 ∧ (ξ.pairI u).2 i x 2 = u.2 i x 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [OrbifoldField.pairI, OrbifoldField.flat, hξ, starTwo, hg, Fin.sum_univ_three,
      FlatModel.zero_smul_end]

/-- In flat coordinates the extended Hessian commutes with the complex structure. -/
private theorem pairI_extendedHessian (B : FrameOneForm A) (u : FramePair A) (x : Coord 3) :
    (ξ.pairI (extendedHessian g [] L B (ξ.pairI u))).1 i x = -(extendedHessian g [] L B u).1 i x ∧
      ∀ μ, (ξ.pairI (extendedHessian g [] L B (ξ.pairI u))).2 i x μ =
        -(extendedHessian g [] L B u).2 i x μ := by
  obtain ⟨a0, a1, a2, a3⟩ := pairI_flat hg hξ (extendedHessian g [] L B (ξ.pairI u)) x
  obtain ⟨c0, c⟩ := extendedHessian_flat L hg B (ξ.pairI u) x
  obtain ⟨d0, d⟩ := extendedHessian_flat L hg B u x
  have h0 : (ξ.pairI u).1 i = fun y => -u.2 i y 0 := funext fun y => (pairI_flat hg hξ u y).1
  have h (y : Coord 3) := (pairI_flat hg hξ u y).2
  refine ⟨?_, fun μ => ?_⟩
  · rw [a0, c, d0, h0]
    simp [h, nabla_neg, Fin.sum_univ_three]
    abel
  · fin_cases μ
    · simp [a1, c0, d, h, nabla_neg, Fin.sum_univ_three]
      abel
    · simp [a2, c, d, h, h0, nabla_neg]
      abel
    · simp [a3, c, d, h, h0, nabla_neg]
      abel

/-- **The orientation operator is `∂̄ + ∂̄*`** in flat coordinates with the field `∂/∂x₀`, along
every path of connections and at every stage of the homotopy.  On the form `f dz̄ + h dw̄`, for
`z = t + i x₀` and `w = x₁ + i x₂`, the first component is `-∂̄*`, which is `2 (∇_z f + ∇_w h)`,
and the second one is the coefficient `2 (∇_z̄ h - ∇_w̄ f)` of `2 ∂̄` at `dz̄ ∧ dw̄`. -/
theorem pathOperator_flat (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) (u : PairPaths A) (t : ℝ)
    {x : Coord 3} (hx : x ∈ A.domain i) {f h : ℝ → Coord 3 → End3 × End3}
    (hf : ∀ t x, f t x = ((u t).1 i x, (u t).2 i x 0))
    (hh : ∀ t x, h t x = ((u t).2 i x 1, (u t).2 i x 2)) :
    ((pathOperator ξ [] L B s u t).1 i x, (pathOperator ξ [] L B s u t).2 i x 0) =
        (deriv (fun r => (f r x).1) t, deriv (fun r => (f r x).2) t) -
          timesI (complexNabla (B t i x) 0 (f t) x) +
        (complexNabla (B t i x) 1 (h t) x - timesI (complexNabla (B t i x) 2 (h t) x)) ∧
      ((pathOperator ξ [] L B s u t).2 i x 1, (pathOperator ξ [] L B s u t).2 i x 2) =
        (deriv (fun r => (h r x).1) t, deriv (fun r => (h r x).2) t) +
          timesI (complexNabla (B t i x) 0 (h t) x) -
        (complexNabla (B t i x) 1 (f t) x + timesI (complexNabla (B t i x) 2 (f t) x)) := by
  obtain rfl : f = fun t x => ((u t).1 i x, (u t).2 i x 0) := funext₂ hf
  obtain rfl : h = fun t x => ((u t).2 i x 1, (u t).2 i x 2) := funext₂ hh
  obtain ⟨d0, d⟩ := extendedHessian_flat L hg (B t) (u t) x
  obtain ⟨e0, e⟩ := pairI_extendedHessian L hg hξ (B t) (u t) x
  have m0 : (pathOperator ξ [] L B s u t).1 i x =
      deriv (fun r => (u r).1 i x) t + (extendedHessian g [] L (B t) (u t)).1 i x := by
    have : (pathOperator ξ [] L B s u t).1 i x = deriv (fun r => (u r).1 i x) t +
        ((1 - s t / 2) • (extendedHessian g [] L (B t) (u t)).1 i x -
          (s t / 2) • (ξ.pairI (extendedHessian g [] L (B t) (ξ.pairI (u t)))).1 i x) := by
      simp [pathOperator, restrictToCharts, hx, timeDerivative, homotopyHessian]
    rw [this, e0]
    module
  have m (μ : Fin 3) : (pathOperator ξ [] L B s u t).2 i x μ =
      deriv (fun r => (u r).2 i x μ) t + (extendedHessian g [] L (B t) (u t)).2 i x μ := by
    have : (pathOperator ξ [] L B s u t).2 i x μ = deriv (fun r => (u r).2 i x μ) t +
        ((1 - s t / 2) • (extendedHessian g [] L (B t) (u t)).2 i x μ -
          (s t / 2) • (ξ.pairI (extendedHessian g [] L (B t) (ξ.pairI (u t)))).2 i x μ) := by
      simp [pathOperator, restrictToCharts, hx, timeDerivative, homotopyHessian]
    rw [this, e]
    module
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp [m0, m, d0, d, timesI, complexNabla, Fin.sum_univ_three] <;> abel

end FarTopology.Excision
