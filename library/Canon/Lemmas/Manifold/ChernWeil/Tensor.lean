/-
The curvature of a connection is a tensor.
-/
import Canon.Lemmas.Manifold.ChernWeil.Connection
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# The curvature of a connection is a tensor
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {cov : CovariantDerivative I F V}

omit [ContMDiffVectorBundle ∞ F V I] in
/-- A smooth connection takes a section that is smooth near a point and a field that is
differentiable there to a section that is differentiable there. -/
theorem mdifferentiableAt_cov_apply
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {U : Set M} (hU : IsOpen U) {σ : (x : M) → V x} (hσ : CMDiff[U] ∞ (T% σ)) {x : M} (hx : x ∈ U)
    {X : (x : M) → TangentSpace I x} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% (fun y => cov σ y (X y))) x := by
  obtain ⟨σ', hσ', hev⟩ := FiberBundle.exists_contMDiff_section_eventuallyEq I F hU hσ hx
  have h1 : MDiffAt (T% (fun y => cov σ' y (X y))) x :=
    ((contMDiffOn_univ.1 (hc.contMDiff.contMDiff (σ := σ') hσ'.contMDiffOn) x).mdifferentiableAt
      (by simp)).clm_bundle_apply hX
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev.eventually_nhds, hU.mem_nhds hx] with y hy hyU
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq ((hσ' y).mdifferentiableAt (by simp))
    (((hσ y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)) Filter.univ_mem hy]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- The curvature of a smooth section is a tensor in the first field. -/
theorem tensorialAt_extDerivOneForm
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {U : Set M} (hU : IsOpen U) {σ : (x : M) → V x} (hσ : CMDiff[U] ∞ (T% σ)) {x : M} (hx : x ∈ U)
    (Y : (x : M) → TangentSpace I x) :
    TensorialAt I E (fun X => cov.extDerivOneForm (cov σ) X Y x) x where
  smul {f X} hf hX := by
    have h1 := cov.isCovariantDerivativeOnUniv.leibniz
      (mdifferentiableAt_cov_apply hc hU hσ hx hX) hf
    have h2 : (fun y => cov σ y ((f • X) y)) = f • fun y => cov σ y (X y) := funext fun y => by simp
    rw [CovariantDerivative.extDerivOneForm, h2, h1, VectorField.mlieBracket_smul_left hf hX,
      CovariantDerivative.extDerivOneForm]
    simp
    module
  add {X X'} hX hX' := by
    have h1 := cov.isCovariantDerivativeOnUniv.add (mdifferentiableAt_cov_apply hc hU hσ hx hX)
      (mdifferentiableAt_cov_apply hc hU hσ hx hX')
    have h2 : (fun y => cov σ y ((X + X') y)) =
        (fun y => cov σ y (X y)) + fun y => cov σ y (X' y) := funext fun y => by simp
    rw [CovariantDerivative.extDerivOneForm, h2, h1, VectorField.mlieBracket_add_left hX hX',
      CovariantDerivative.extDerivOneForm, CovariantDerivative.extDerivOneForm]
    simp
    module

omit [ContMDiffVectorBundle ∞ F V I] in
/-- The curvature of a smooth section depends on the fields only through their values. -/
theorem extDerivOneForm_congr_fields
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {U : Set M} (hU : IsOpen U) {σ : (x : M) → V x} (hσ : CMDiff[U] ∞ (T% σ)) {x : M} (hx : x ∈ U)
    {X X' Y Y' : (x : M) → TangentSpace I x} (hX : MDiffAt (T% X) x) (hX' : MDiffAt (T% X') x)
    (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x) (hXX' : X x = X' x) (hYY' : Y x = Y' x) :
    cov.extDerivOneForm (cov σ) X Y x = cov.extDerivOneForm (cov σ) X' Y' x := by
  have hswap : ∀ X Y : (x : M) → TangentSpace I x,
      cov.extDerivOneForm (cov σ) X Y x = -cov.extDerivOneForm (cov σ) Y X x := fun X Y => by
    simp only [CovariantDerivative.extDerivOneForm]
    rw [VectorField.mlieBracket_swap_apply, map_neg]
    module
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  rw [(tensorialAt_extDerivOneForm hc hU hσ hx Y).pointwise hX hX' hXX', hswap X' Y, hswap X' Y',
    (tensorialAt_extDerivOneForm hc hU hσ hx X').pointwise hY hY' hYY']

section Sum

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂] [NormedSpace 𝕂 F]
  [IsScalarTower ℝ 𝕂 F] [∀ x, Module 𝕂 (V x)] [VectorBundle 𝕂 F V]
  {J : Type*} [Fintype J] {s : J → (x : M) → V x} {a : J → E → 𝕂} {x₀ q : M}

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- The covariant derivative of a combination of sections with smooth coefficients. -/
theorem cov_sum_smul_chartField (hL : HasLeibniz 𝕂 cov) (hs : ∀ j, MDiffAt (T% (s j ·)) q)
    (hq : q ∈ (extChartAt I x₀).source)
    (ha : ∀ j, DifferentiableAt ℝ (a j) (extChartAt I x₀ q)) (v : E) :
    cov (∑ j, (fun z => a j (extChartAt I x₀ z)) • s j) q (chartField I x₀ v q) =
      ∑ j, (a j (extChartAt I x₀ q) • cov (s j) q (chartField I x₀ v q) +
        fderiv ℝ (a j) (extChartAt I x₀ q) v • s j q) := by
  have h : ∀ j, MDifferentiableAt I 𝓘(ℝ, 𝕂) (fun z => a j (extChartAt I x₀ z)) q := fun j =>
    (ha j).mdifferentiableAt.comp q (mdifferentiableAt_extChartAt (by simpa using hq))
  rw [hL.sum _ hs h]
  simp only [mvfderiv_comp_extChartAt hq (ha _)]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- **The curvature is linear in the section**, with smooth functions as coefficients. -/
theorem extDerivOneForm_sum_smul (hL : HasLeibniz 𝕂 cov)
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) {U : Set M} (hU : IsOpen U)
    (hs : ∀ j, CMDiff[U] ∞ (T% (s j ·))) (hqU : q ∈ U) (hq : q ∈ (extChartAt I x₀).source)
    (ha : ∀ j, ContDiffAt ℝ ∞ (a j) (extChartAt I x₀ q)) {σ : (x : M) → V x}
    (hσ : CMDiff[U] ∞ (T% σ)) (hσa : ∀ z ∈ U, σ z = ∑ j, a j (extChartAt I x₀ z) • s j z)
    (v w : E) :
    cov.extDerivOneForm (cov σ) (chartField I x₀ v) (chartField I x₀ w) q =
      ∑ j, a j (extChartAt I x₀ q) •
        cov.extDerivOneForm (cov (s j)) (chartField I x₀ v) (chartField I x₀ w) q := by
  have key : ∀ v w : E, cov (fun z => cov σ z (chartField I x₀ w z)) q (chartField I x₀ v q) =
      ∑ j, (a j (extChartAt I x₀ q) •
          cov (fun z => cov (s j) z (chartField I x₀ w z)) q (chartField I x₀ v q) +
        fderiv ℝ (a j) (extChartAt I x₀ q) v • cov (s j) q (chartField I x₀ w q)) +
      ∑ j, (fderiv ℝ (a j) (extChartAt I x₀ q) w • cov (s j) q (chartField I x₀ v q) +
        fderiv ℝ (fderiv ℝ (a j)) (extChartAt I x₀ q) v w • s j q) := by
    intro v w
    have ha2 : ∀ j, ContDiffAt ℝ 2 (a j) (extChartAt I x₀ q) := fun j =>
      (ha j).of_le (WithTop.coe_le_coe.2 le_top)
    have hd : ∀ j, DifferentiableAt ℝ (fderiv ℝ (a j)) (extChartAt I x₀ q) := fun j =>
      ((ha2 j).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsd : ∀ j, ∀ z ∈ U, MDiffAt (T% (s j ·)) z := fun j z hz =>
      ((hs j).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
    have hX : MDiffAt (T% (chartField I x₀ w)) q := ((contMDiffOn_chartField x₀ w).contMDiffAt
      ((isOpen_extChartAt_source x₀).mem_nhds hq)).mdifferentiableAt (by simp)
    have hτ : ∀ j, MDiffAt (T% (fun z => cov (s j) z (chartField I x₀ w z))) q := fun j =>
      mdifferentiableAt_cov_apply hc hU (hs j) hqU hX
    have hφ : ∀ {g : E → 𝕂}, DifferentiableAt ℝ g (extChartAt I x₀ q) →
        MDifferentiableAt I 𝓘(ℝ, 𝕂) (fun z => g (extChartAt I x₀ z)) q := fun hg =>
      hg.mdifferentiableAt.comp q (mdifferentiableAt_extChartAt (by simpa using hq))
    have hw : ∀ j, DifferentiableAt ℝ (fun y => fderiv ℝ (a j) y w) (extChartAt I x₀ q) :=
      fun j => (hd j).clm_apply (differentiableAt_const w)
    have h1 : MDiffAt (T% (∑ j, (fun z => a j (extChartAt I x₀ z)) •
        fun z => cov (s j) z (chartField I x₀ w z))) q :=
      mdifferentiableAt_sum_smul_section _ hτ fun j => hφ ((ha j).differentiableAt (by simp))
    have h2 : MDiffAt (T% (∑ j, (fun z => fderiv ℝ (a j) (extChartAt I x₀ z) w) • s j)) q :=
      mdifferentiableAt_sum_smul_section _ (fun j => hsd j q hqU) fun j => hφ (hw j)
    have h3 : ∀ᶠ z in 𝓝 q, cov σ z (chartField I x₀ w z) =
        ((∑ j, (fun z => a j (extChartAt I x₀ z)) • fun z => cov (s j) z (chartField I x₀ w z)) +
          ∑ j, (fun z => fderiv ℝ (a j) (extChartAt I x₀ z) w) • s j) z := by
      have h4 : ∀ᶠ z in 𝓝 q, ∀ j, ContDiffAt ℝ 2 (a j) (extChartAt I x₀ z) :=
        Filter.eventually_all.2 fun j => (continuousAt_extChartAt' hq).eventually
          ((ha2 j).eventually (by simp))
      filter_upwards [h4, hU.mem_nhds hqU, (isOpen_extChartAt_source x₀).mem_nhds hq]
        with z hz hzU hzs
      have h5 : MDiffAt (T% (∑ j, (fun z => a j (extChartAt I x₀ z)) • s j)) z :=
        mdifferentiableAt_sum_smul_section _ (fun j => hsd j z hzU) fun j =>
          ((hz j).differentiableAt two_ne_zero).mdifferentiableAt.comp z
            (mdifferentiableAt_extChartAt (by simpa using hzs))
      have h6 : ∀ᶠ y in 𝓝 z, σ y = (∑ j, (fun z => a j (extChartAt I x₀ z)) • s j) y := by
        filter_upwards [hU.mem_nhds hzU] with y hy
        rw [hσa y hy, Finset.sum_apply]
        rfl
      rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hσ.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)) h5 Filter.univ_mem h6,
        cov_sum_smul_chartField hL (fun j => hsd j z hzU) hzs
        (fun j => (hz j).differentiableAt two_ne_zero) w, Pi.add_apply, Finset.sum_apply,
        Finset.sum_apply, Finset.sum_add_distrib]
      rfl
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_cov_apply hc hU hσ hqU hX)
      (mdifferentiableAt_add_section h1 h2) Filter.univ_mem h3,
      cov.isCovariantDerivativeOnUniv.add h1 h2, add_apply, cov_sum_smul_chartField hL hτ hq
        (fun j => (ha j).differentiableAt (by simp)) v,
      cov_sum_smul_chartField hL (fun j => hsd j q hqU) hq hw v]
    simp only [fderiv_clm_apply (hd _) (differentiableAt_const w)]
    simp
  rw [CovariantDerivative.extDerivOneForm, mlieBracket_chartField hq, map_zero, sub_zero, key, key]
  have hsymm : ∀ j, fderiv ℝ (fderiv ℝ (a j)) (extChartAt I x₀ q) v w =
      fderiv ℝ (fderiv ℝ (a j)) (extChartAt I x₀ q) w v := fun j =>
    ((ha j).isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq v w
  simp only [CovariantDerivative.extDerivOneForm, mlieBracket_chartField hq, map_zero, sub_zero,
    smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsymm]
  abel

end Sum

end ChernWeil
