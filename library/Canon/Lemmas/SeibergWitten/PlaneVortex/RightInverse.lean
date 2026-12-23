/-
The linearised vortex equation is onto.
-/
import Canon.Lemmas.Analysis.InnerProductSpace.AdjointBound
import Canon.Lemmas.SeibergWitten.PlaneVortex.Coercive
import Canon.Lemmas.SeibergWitten.PlaneVortex.WeakSolution
import Mathlib.Analysis.Distribution.TestFunction

/-!
# The linearised vortex equation is onto

The formal adjoint of the linearised vortex equation is bounded below in square mean, so the
equation has a square integrable solution for every smooth square integrable right hand side.

## Main definitions

* `SeibergWitten.PlaneVortex.testMap`, `SeibergWitten.PlaneVortex.adjointMap`: test functions and
  their images under the formal adjoint in the space of square integrable functions.

## Main results

* `SeibergWitten.PlaneVortex.IsVortex.exists_linearised_eq`: solutions of the linearised equation.
-/

open Complex MeasureTheory StableMappingClass.Moduli TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α f g : ℂ → ℂ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ}

/-- The operators `D₁ ± i D₂` are complex linear. -/
theorem dbar_add_smul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (c : ℂ) :
    dbar q (fun w => f w + c * g w) z = dbar q f z + c * dbar q g z ∧
      del q (fun w => f w + c * g w) z = del q f z + c * del q g z := by
  have h1 := wirtinger_add hf (hg.const_mul c)
  have h2 := wirtinger_const_mul c hg
  constructor
  · rw [dbar, dbar, dbar, h1.2, h2.2]
    ring
  · rw [del, del, del, h1.1, h2.1]
    ring

/-- The formal adjoint is complex linear. -/
theorem adjointLinearised_add_smul (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (c : ℂ) (z : ℂ) :
    adjointLinearised κ q α (x + c • y) z =
      adjointLinearised κ q α x z + c • adjointLinearised κ q α y z := by
  have hx' := fun i => (contDiff_apply hx i).differentiable (by simp) z
  have hy' := fun i => (contDiff_apply hy i).differentiable (by simp) z
  have h1 := (wirtinger_add (hx' 0) ((hy' 0).const_mul c)).2
  have h2 := (wirtinger_const_mul c (hy' 0)).2
  have h3 := (dbar_add_smul (q := q) (hx' 1) (hy' 1) c).2
  ext i
  fin_cases i
  · simp [adjointLinearised, h1, h2]
    ring
  · simp [adjointLinearised, h3]
    ring

/-- The pairs of test functions on the plane. -/
abbrev TestPair : Type := 𝓓((⊤ : Opens ℂ), EuclideanSpace ℂ (Fin 2))

/-- The square integrable pairs of functions on the plane. -/
abbrev PairSpace : Type := Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℂ)

/-- Test functions are square integrable. -/
theorem memLp_test (y : TestPair) : MemLp y 2 :=
  y.continuous.memLp_of_hasCompactSupport y.hasCompactSupport

/-- The images of test functions under the formal adjoint are square integrable. -/
theorem memLp_adjointLinearised (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) (y : TestPair) :
    MemLp (adjointLinearised κ q α y) 2 :=
  (contDiff_adjointLinearised hq hα y.contDiff).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_adjointLinearised y.hasCompactSupport)

/-- Test functions as square integrable functions. -/
def testMap : TestPair →ₗ[ℂ] PairSpace where
  toFun y := (memLp_test y).toLp y
  map_add' y y' := (memLp_test y).toLp_add (memLp_test y')
  map_smul' c y := (memLp_test y).toLp_const_smul c

variable (κ) in
/-- The images of test functions under the formal adjoint. -/
def adjointMap (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) : TestPair →ₗ[ℂ] PairSpace where
  toFun y := (memLp_adjointLinearised (κ := κ) hq hα y).toLp _
  map_add' y y' := by
    rw [← MemLp.toLp_add]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ fun z => ?_)
    simpa using adjointLinearised_add_smul y.contDiff y'.contDiff 1 z
  map_smul' c y := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ fun z => ?_)
    have h := adjointLinearised_add_smul (κ := κ) (q := q) (α := α) (x := 0) contDiff_const
      y.contDiff c z
    have h0 : adjointLinearised κ q α 0 z = 0 := by
      ext i
      fin_cases i <;> simp [adjointLinearised, del, wirtinger, wirtingerBar]
    rw [zero_add, h0, zero_add] at h
    exact h

section SquareIntegrable

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {x y : X → V}

/-- The scalar product of square integrable functions. -/
theorem inner_toLp (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    inner ℂ (hx.toLp x) (hy.toLp y) = ∫ z, inner ℂ (x z) (y z) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with z h1 h2
  rw [h1, h2]

/-- The norm of a square integrable function. -/
theorem norm_toLp_sq (hx : MemLp x 2 μ) : ‖hx.toLp x‖ ^ 2 = ∫ z, ‖x z‖ ^ 2 ∂μ := by
  have h := inner_toLp hx hx
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

end SquareIntegrable

/-- The formal adjoint is bounded below in the space of square integrable functions, uniformly for
all vortices of bounded energy. -/
theorem exists_norm_testMap_le (hκ : 0 < κ) (A : ℝ) :
    ∃ C, 0 < C ∧ ∀ {q α : ℂ → ℂ} (h : IsVortex κ q α), ∫ z, (1 - ‖α z‖ ^ 2) ≤ A → ∀ y,
      ‖testMap y‖ ≤ C * ‖adjointMap κ h.contDiff_connection h.contDiff_section y‖ := by
  obtain ⟨c, hc, hle⟩ := exists_le_adjointLinearised hκ A
  refine ⟨(√c)⁻¹, by positivity, fun {q α} h hA y => ?_⟩
  have h1 : c * ‖testMap y‖ ^ 2 ≤
      ‖adjointMap κ h.contDiff_connection h.contDiff_section y‖ ^ 2 := by
    rw [testMap, adjointMap, LinearMap.coe_mk, AddHom.coe_mk, norm_toLp_sq, LinearMap.coe_mk,
      AddHom.coe_mk, norm_toLp_sq]
    refine (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
      (integrable_graph h.contDiff_connection y.contDiff y.hasCompactSupport)
        (ae_of_all _ fun z => ?_)) hc.le).trans (hle h hA y y.contDiff y.hasCompactSupport)
    dsimp only
    have := sq_nonneg ‖wirtinger (fun w => y w 0) z‖
    have := sq_nonneg ‖wirtingerBar (fun w => y w 0) z‖
    have := sq_nonneg ‖del q (fun w => y w 1) z‖
    have := sq_nonneg ‖dbar q (fun w => y w 1) z‖
    linarith
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rwa [mul_pow, Real.sq_sqrt hc.le]

/-- **The linearised vortex equation is onto.** -/
theorem IsVortex.exists_linearised_eq (h : IsVortex κ q α) (hκ : 0 < κ)
    {f : ℂ → EuclideanSpace ℂ (Fin 2)} (hf : ContDiff ℝ ∞ f) (hf2 : MemLp f 2) :
    ∃ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x ∧ MemLp x 2 ∧
      ∀ z, linearised κ q α x z = f z := by
  obtain ⟨C, -, hC⟩ := exists_norm_testMap_le hκ (∫ z, (1 - ‖α z‖ ^ 2))
  obtain ⟨w, hw⟩ := LinearMap.exists_inner_eq_of_norm_le (hC h le_rfl) (hf2.toLp f)
  obtain ⟨x, hx, hwx, hxf⟩ := exists_contDiff_of_weak (κ := κ) h.contDiff_connection
    h.contDiff_section (Lp.memLp w) hf fun y hy hys => by
      have h1 := inner_toLp (Lp.memLp w) (memLp_adjointLinearised (κ := κ) h.contDiff_connection
        h.contDiff_section ⟨y, hy, hys, Set.subset_univ _⟩)
      rw [Lp.toLp_coeFn] at h1
      exact h1.symm.trans ((hw _).trans (inner_toLp hf2 (memLp_test _)))
  exact ⟨x, hx, (memLp_congr_ae hwx).1 (Lp.memLp w), hxf⟩

end SeibergWitten.PlaneVortex
