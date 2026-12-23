/-
Every continuous map to the unit circle has a class.
-/
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Every continuous map to the unit circle has a class

## Main results

* `AlgebraicTopology.exists_isWindingHom`: every continuous map to the unit circle has a class.
* `AlgebraicTopology.eq_zero_of_forall_loop`: a homomorphism on first homology is zero when it
  vanishes on the classes of loops.
* `AlgebraicTopology.IsWindingHom.eq_zero_of_forall_eq`: a constant map to the circle has class zero
  only.
* `Manifold.eq_of_angularForm_eq_zero`: a map to the circle with vanishing angular form is constant
  on a connected manifold.
-/

open AlgebraicTopology CategoryTheory Module Opposite Simplicial
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {F : X → ℂ}

/-- Every continuous map to the unit circle has a class. -/
theorem exists_isWindingHom (hF : Continuous F) (h1 : ∀ x, ‖F x‖ = 1) :
    ∃ α, IsWindingHom F α := by
  obtain ⟨α, hα⟩ := exists_addEquiv_isWindingHom_circle
  exact ⟨_, hα.comp_continuousMap
    ⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, hF.subtype_mk _⟩⟩

/-- A homomorphism on first homology is zero when it vanishes on the classes of loops. -/
theorem eq_zero_of_forall_loop
    (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ)
    (h : ∀ σ : C(stdSimplex ℝ (Fin 2), X),
      σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) →
        α (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) = 0) : α = 0 := by
  obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq (k := 1)
    { toFun := α, map_add' := map_add α, map_smul' := fun n y => map_intCast_smul α ℤ ℤ n y }
  have hloop : ∀ (x : X) (γ : Path x x),
      (φ : singularCochain X ℤ 1) (SingularSimplex.ofPath γ) = 0 := fun x γ => by
    set s := TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) (SingularSimplex.ofPath γ) with hs
    have hs' : singularChainComplexB.ofSimplex ℤ 1 s =
        singularSimplexChain ℤ (SingularSimplex.ofPath γ) := by
      rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain, hs, Equiv.symm_apply_apply]
    have hv : s (stdSimplex.vertex 0) = s (stdSimplex.vertex 1) :=
      ((SingularSimplex.toMap_ofPath γ _).trans <| (congrArg γ (Subtype.ext (by
        simp [stdSimplex.vertex]))).trans γ.source).trans
        ((SingularSimplex.toMap_ofPath γ _).trans <| (congrArg γ (Subtype.ext (by
        simp [stdSimplex.vertex]))).trans γ.target).symm
    have hc := isCycle_ofSimplex_one ℤ s hv.symm
    have he := h s hv
    rw [show α = (singularCocycleEval ℤ 1 φ).toAddMonoidHom from
      DFunLike.ext _ _ fun y => (LinearMap.congr_fun hφ y).symm] at he
    rw [cycleClass_of_isCycle ℤ 1 _ hc] at he
    have e := (singularCocycleEval_homologyπ ℤ φ _).symm.trans he
    rw [iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc, hs', singularChainEval_singularSimplexChain] at e
    exact e
  have hφ1 : (φ : singularCochain X ℤ 1) ∈ SingularCochain.oneCocycles X ℤ :=
    (SingularCochain.mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ X ℤ).le φ.2)
  have hcob := SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨_, hφ1⟩ hloop
  have hmk : (Submodule.Quotient.mk φ : singularCohomologyB ℤ X ℤ 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ((singularCoboundaries_one_eq ℤ X ℤ).ge
      ((SingularCochain.mem_oneCoboundariesSubmodule ℤ).2 hcob))
  refine DFunLike.ext _ _ fun y => ?_
  rw [show α y = singularCocycleEval ℤ 1 φ y from (LinearMap.congr_fun hφ y).symm]
  have : singularCohomologyB.kronecker ℤ X ℤ 1 (Submodule.Quotient.mk φ) = 0 := by
    exact (congrArg (singularCohomologyB.kronecker ℤ X ℤ 1) hmk).trans (map_zero _)
  exact LinearMap.congr_fun this y

/-- A constant map to the circle has class zero only. -/
theorem IsWindingHom.eq_zero_of_forall_eq
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ}
    (h : IsWindingHom F α) (hF : ∀ x y, F x = F y) : α = 0 :=
  eq_zero_of_forall_loop α fun σ hσ => by
    obtain ⟨θ, hθ⟩ := exists_angle_stdSimplex
      ⟨fun _ => F (σ (stdSimplex.vertex 0)), continuous_const⟩ fun _ => h.2.1 _
    have := h.2.2 σ (ContinuousMap.const _ (θ (stdSimplex.vertex 0))) hσ
      fun s => (hF _ _).trans (hθ _)
    rw [ContinuousMap.const_apply, ContinuousMap.const_apply, sub_self] at this
    exact_mod_cast this

end AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A map to the circle with vanishing angular form is constant on a connected manifold. -/
theorem eq_of_angularForm_eq_zero [PreconnectedSpace M] {F : M → ℂ}
    (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1) (h : angularForm I F = 0) (x y : M) :
    F x = F y := by
  have hmd : ∀ z, MDifferentiableAt I 𝓘(ℝ, ℂ) F z := fun z =>
    (hF z).mdifferentiableAt (by simp)
  have hd : ∀ z, mfderiv I 𝓘(ℝ, ℂ) F z = 0 := fun z => by
    refine ContinuousLinearMap.ext fun v => ?_
    have him : (F z).re * Complex.im (mfderiv I 𝓘(ℝ, ℂ) F z v) -
        (F z).im * Complex.re (mfderiv I 𝓘(ℝ, ℂ) F z v) = 0 := by
      have hz : angularForm I F z = 0 := by rw [h]; rfl
      have hv := DFunLike.congr_fun hz (fun _ => v)
      simp [angularForm, mvfderiv, Complex.mul_im] at hv
      have hv' : (Real.pi⁻¹ * 2⁻¹) *
          ((F z).re * Complex.im (mfderiv I 𝓘(ℝ, ℂ) F z v) +
            (-(F z).im) * Complex.re (mfderiv I 𝓘(ℝ, ℂ) F z v)) = 0 := hv
      have hv2 := (mul_eq_zero.1 hv').resolve_left
        (mul_ne_zero (inv_ne_zero Real.pi_ne_zero) (inv_ne_zero two_ne_zero))
      linarith
    have hre : (F z).re * Complex.re (mfderiv I 𝓘(ℝ, ℂ) F z v) +
        (F z).im * Complex.im (mfderiv I 𝓘(ℝ, ℂ) F z v) = 0 := by
      have h2 := (hasStrictFDerivAt_norm_sq (F z)).hasFDerivAt.hasMFDerivAt.comp z
        (hmd z).hasMFDerivAt
      have h3 : HasMFDerivAt I 𝓘(ℝ, ℝ) ((fun c : ℂ => ‖c‖ ^ 2) ∘ F) z 0 := by
        rw [show (fun c : ℂ => ‖c‖ ^ 2) ∘ F = fun _ => (1 : ℝ) from funext fun x => by simp [h1]]
        exact hasMFDerivAt_const (1 : ℝ) z
      have h4 : (2 • innerSL ℝ (F z)) (mfderiv I 𝓘(ℝ, ℂ) F z v) = 0 :=
        DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) v
      have key : ∀ w : ℂ, (2 • innerSL ℝ (F z)) w = 0 →
          (F z).re * w.re + (F z).im * w.im = 0 := fun w hw => by
        have hw' : (2 : ℕ) • (inner ℝ (F z) w : ℝ) = 0 := hw
        simp [Complex.inner, Complex.mul_re] at hw'
        linarith
      exact key _ h4
    have hn : (F z).re * (F z).re + (F z).im * (F z).im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, h1, one_pow]
    refine Complex.ext ?_ ?_
    · show Complex.re (mfderiv I 𝓘(ℝ, ℂ) F z v) = 0
      linear_combination (F z).re * hre - (F z).im * him -
        Complex.re (mfderiv I 𝓘(ℝ, ℂ) F z v) * hn
    · show Complex.im (mfderiv I 𝓘(ℝ, ℂ) F z v) = 0
      linear_combination (F z).im * hre + (F z).re * him -
        Complex.im (mfderiv I 𝓘(ℝ, ℂ) F z v) * hn
  refine (IsLocallyConstant.iff_eventually_eq F).2 (fun x₀ => ?_) |>.apply_eq_of_preconnectedSpace x y
  have ht : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht _ (mem_extChartAt_target x₀)
  have hs : ∀ w ∈ (extChartAt I x₀).target,
      MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm w := fun w hw =>
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt (ht.mem_nhds hw)).mdifferentiableAt
      (by simp)
  have hconst := fun z (hz : extChartAt I x₀ z ∈ Metric.ball (extChartAt I x₀ x₀) ε) =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := F ∘ (extChartAt I x₀).symm)
      (convex_ball _ _).isPreconnected
      (fun w hw => (((hmd _).comp w (hs w (hball hw))).differentiableAt).differentiableWithinAt)
      (fun w hw => by
        rw [← mfderiv_eq_fderiv, mfderiv_comp w (hmd _) (hs w (hball hw)), hd]
        exact ContinuousLinearMap.zero_comp _)
      hz (Metric.mem_ball_self hε)
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀,
    (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)]
    with z hz hzb
  have hc := hconst z hzb
  rw [Function.comp_apply, Function.comp_apply, (extChartAt I x₀).left_inv hz,
    extChartAt_to_inv] at hc
  exact hc

end Manifold
