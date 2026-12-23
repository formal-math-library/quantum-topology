/-
Self-dual forms and complex structures in a flat chart of a four-dimensional bifold.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel

/-!
# Flat charts

In a chart where the metric is the identity the self-dual part pairs the components `01` and `23`,
the adjoint of the covariant derivative at the product connection is minus the divergence, and the
structure `e₀ ↦ e₁`, `e₂ ↦ e₃` acts on forms by explicit formulas.  Ends over a space with no
points carry no forms.

## Main results

* `FarTopology.Excision.FlatChart.selfDual_flat`: the self-dual part.
* `FarTopology.Excision.FlatChart.endsForm_eq_zero`: forms supported in ends without points.
-/

noncomputable section

namespace FarTopology.Excision.FlatChart

open scoped Manifold ContDiff Matrix
open Set
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {i : A.Index} {z : Coord 4}

/-- The matrix of `e₀ ↦ e₁`, `e₂ ↦ e₃`. -/
def flatJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The self-dual part of an alternating form in flat coordinates: the components `01` and `23`
are both the mean of the two, and the diagonal ones vanish. -/
theorem selfDual_flat (hg : g.gram i z = 1) (v : FrameTwoForm A)
    (ha : ∀ a b, v i z b a = -v i z a b) :
    selfDual g v i z 0 1 = (2 : ℝ)⁻¹ • (v i z 0 1 + v i z 2 3) ∧
      selfDual g v i z 2 3 = (2 : ℝ)⁻¹ • (v i z 0 1 + v i z 2 3) ∧
      selfDual g v i z 1 0 = -((2 : ℝ)⁻¹ • (v i z 0 1 + v i z 2 3)) ∧
      selfDual g v i z 3 2 = -((2 : ℝ)⁻¹ • (v i z 0 1 + v i z 2 3)) ∧
      selfDual g v i z 0 0 = 0 ∧ selfDual g v i z 1 1 = 0 := by
  have hd : ∀ a, v i z a a = 0 := fun a => by
    have h : (2 : ℝ) • v i z a a = 0 :=
      (two_smul ℝ (v i z a a)).trans (eq_neg_iff_add_eq_zero.1 (ha a a))
    exact ((smul_eq_zero (R := ℝ) (M := End3)).1 h).resolve_left two_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [selfDual, hg, Matrix.det_one, Real.sqrt_one, mul_one, det_arrangement,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul_end, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
     simp [Fin.sum_univ_four, arrangementSign, zero_smul_end, hd, ha 0 1, ha 2 3])
  all_goals module

/-- At a point where the connection has no components the covariant derivative of a 1-form is
its exterior derivative. -/
theorem covCurl_flat {B : FrameOneForm A} (hB : B i z = 0) (u : FrameOneForm A) (μ ν : Fin 4) :
    covCurl B u i z μ ν =
      pderiv μ (fun y => u i y ν) z - pderiv ν (fun y => u i y μ) z := by
  simp [covCurl, hB]

/-- There the adjoint is minus the divergence, the metric being the identity. -/
theorem covAdjoint_flat (hg : ∀ y, g.gram i y = 1) {B : FrameOneForm A} (hB : B i z = 0)
    (u : FrameOneForm A) :
    covAdjoint g B u i z = -∑ μ, pderiv μ (fun y => u i y μ) z := by
  have e : ∀ μ, raised g u i μ = fun y => u i y μ := fun μ => funext fun y => by
    simp [raised, hg, Matrix.one_apply, zero_smul_end]
  simp [covAdjoint, e, hg, hB]

/-- The action on 1-forms of the standard structure. -/
theorem oneFormI_flat {J : ComplexField g} {y : Coord 4} (hJ : J.toFun i y = flatJ)
    (u : FrameOneForm A) :
    J.oneFormI u i y 0 = -u i y 1 ∧ J.oneFormI u i y 1 = u i y 0 ∧
      J.oneFormI u i y 2 = -u i y 3 ∧ J.oneFormI u i y 3 = u i y 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [ComplexField.oneFormI, hJ, flatJ, Fin.sum_univ_four, zero_smul_end] <;> module

/-- The action of the standard structure on a function and a form: the function and the component
`01`. -/
theorem valueI_flat {J : ComplexField g} (hJ : J.toFun i z = flatJ) (hg : g.gram i z = 1)
    (v : FrameZeroForm A × FrameTwoForm A) :
    (J.valueI v).1 i z =
        -((4 : ℝ)⁻¹ • (v.2 i z 0 1 - v.2 i z 1 0 + v.2 i z 2 3 - v.2 i z 3 2)) ∧
      (J.valueI v).2 i z 0 1 = v.1 i z - (2 : ℝ)⁻¹ • (v.2 i z 1 1 - v.2 i z 0 0) := by
  constructor
  · simp [ComplexField.valueI, hJ, flatJ, hg, Fin.sum_univ_four, zero_smul_end]
    module
  · simp only [ComplexField.valueI, hJ, hg, Fin.sum_univ_four, Matrix.mul_one,
      Matrix.transpose_apply]
    simp [flatJ, zero_smul_end]
    module

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g₃ : BifoldMetric A₃}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {S' : Set M'}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃' : BifoldMetric A₃'} {collar : ℝ × M → W}
  {collar' : ℝ × M' → W} [IsEmpty M] [IsEmpty M']

/-- Forms supported in ends without points are zero. -/
theorem endsForm_eq_zero (e : CylindricalEnd g g₃ collar (Iio (-1)))
    (e' : CylindricalEnd g g₃' collar' (Ioi 1)) (P : BifoldBundle A)
    (p : ℝ → FramePair A₃) (p' : ℝ → FramePair A₃') : endsForm e e' P p p' = 0 := by
  have hu : ∀ v, IsEndsForm e e' P p p' v → v = 0 := by
    rintro v ⟨⟨-, hz, -, -⟩, ⟨-, ht, -, -, -⟩, -, hoff, -, -⟩
    have h : ∀ j y, v.1 j y = 0 ∧ v.2 j y = 0 := fun j y => by
      by_cases hj : y ∈ A.domain j
      · exact hoff j y hj (fun ⟨q, _⟩ => isEmptyElim q.2) fun ⟨q, _⟩ => isEmptyElim q.2
      · exact ⟨hz j y hj, ht j y hj⟩
    exact Prod.ext (funext fun j => funext fun y => (h j y).1)
      (funext fun j => funext fun y => (h j y).2)
  have h0 : IsEndsForm e e' P p p' 0 :=
    ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp [star_zero_end],
        fun _ _ _ _ _ _ _ _ => by simp⟩,
      ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp [star_zero_end],
        fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [smul_zero_end]⟩,
      fun _ _ _ _ _ => by simp [selfDual, smul_zero_end], fun _ _ _ _ _ => ⟨rfl, rfl⟩,
      fun j _ _ x _ => isEmptyElim (A₃.chart j x), fun j _ _ x _ => isEmptyElim (A₃'.chart j x)⟩
  unfold endsForm
  split
  · rename_i h
    exact hu _ h.2.choose_spec.1
  · rfl

end FarTopology.Excision.FlatChart

end
