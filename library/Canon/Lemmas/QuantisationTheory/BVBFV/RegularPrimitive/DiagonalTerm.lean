/-
The term at the diagonal in Stokes' theorem for a kernel with logarithmic corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Cutoff
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.KernelLimit

/-!
# The term at the diagonal

Let `η` be a form on the square with logarithmic corners with `dη = D` off the diagonal, `D`
smooth.  The failure of Stokes' theorem for the pairings through `η` is the limit of the pairings
through `η ∧ dχ` for the cut-offs `χ`.  As `dχ` times the difference of a function at the two
points stays bounded and tends to zero, a function passes from one form to the other across this
term.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.diagonalTerm`: the term.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.tendsto_diagonalTerm`: it is the limit.
* `QuantisationTheory.BVBFV.RegularPrimitive.diagonalTerm_fun_smul`: **functions pass across it.**

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function Filter Manifold
open FieldTheoryResults.BVBFV
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm PowerVector wedgeForm wedgeValue)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n d p q : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- A pair of points as a configuration. -/
def pairPoint (x : N × N) : Fin 2 → N := ![x.1, x.2]

/-- A product with a form of degree zero on the right. -/
theorem wedgeAt_degree_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : E [⋀^Fin k]→L[ℝ] ℝ) (b : E [⋀^Fin 0]→L[ℝ] ℝ) :
    Manifold.wedgeAt a b = b ![] • a := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [WedgeAlgebra.wedgeAt_comm, Nat.mul_zero, pow_zero, one_smul,
    LocalCohomology.wedgeAt_degree_zero, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact congrArg (_ * ·) (congrArg a (funext fun i => congrArg v (Fin.ext rfl)))

variable [IsManifold (𝓡 n) ∞ N]

/-- A form whose reading on pairs has logarithmic corners is smooth off the diagonal. -/
theorem contDiffWithinAt_of_isLogForm [T2Space N]
    {η : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ}
    (hη : IsLogForm (pairReading η)) {x : N × N} (hx : x.1 ≠ x.2) :
    ContDiffWithinAt ℝ ∞ (formInChartB ((𝓡 n).prod (𝓡 n)) x η) (range ((𝓡 n).prod (𝓡 n)))
      (extChartAt ((𝓡 n).prod (𝓡 n)) x x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : E × E →L[ℝ] PowerVector n 2 :=
    ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ E E)
      (Fin.cons (ContinuousLinearMap.snd ℝ E E) finZeroElim))
  set c : Fin 2 → N := pairPoint x
  set S : Set (PowerVector n 2) := {u | (∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target) ∧
    Injective fun v => (extChartAt (𝓡 n) (c v)).symm (u v)}
  set G : PowerVector n 2 → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ := fun u =>
    (pairReading η fun v => (extChartAt (𝓡 n) (c v)).symm (u v)).compContinuousLinearMap
      (ContinuousLinearMap.pi fun v => (show E →L[ℝ] E from
        tangentCoordChange (𝓡 n) (c v) ((extChartAt (𝓡 n) (c v)).symm (u v))
          ((extChartAt (𝓡 n) (c v)).symm (u v))).comp (ContinuousLinearMap.proj v))
  have hG : ContDiffOn ℝ ∞ G S := hη.1 c
  set z₀ : E × E := (extChartAt (𝓡 n) x.1 x.1, extChartAt (𝓡 n) x.2 x.2)
  have hz₀ : extChartAt ((𝓡 n).prod (𝓡 n)) x x = z₀ := by
    rw [extChartAt_prod]
    rfl
  have hΦ : ∀ z : E × E, Φ z 0 = z.1 ∧ Φ z 1 = z.2 := fun z => ⟨rfl, rfl⟩
  have hmem : ∀ᶠ z in 𝓝 z₀, Φ z ∈ S := by
    have h1 : ∀ᶠ z : E × E in 𝓝 z₀, z.1 ∈ (extChartAt (𝓡 n) x.1).target ∧
        z.2 ∈ (extChartAt (𝓡 n) x.2).target :=
      ((isOpen_extChartAt_target x.1).prod (isOpen_extChartAt_target x.2)).eventually_mem
        ⟨mem_extChartAt_target x.1, mem_extChartAt_target x.2⟩
    have hc : ContinuousAt (fun z : E × E => ((extChartAt (𝓡 n) x.1).symm z.1,
        (extChartAt (𝓡 n) x.2).symm z.2)) z₀ :=
      (ContinuousAt.comp (g := (extChartAt (𝓡 n) x.1).symm) (f := Prod.fst)
        (continuousAt_extChartAt_symm x.1) continuousAt_fst).prodMk
        (ContinuousAt.comp (g := (extChartAt (𝓡 n) x.2).symm) (f := Prod.snd)
          (continuousAt_extChartAt_symm x.2) continuousAt_snd)
    have h2 : ∀ᶠ z : E × E in 𝓝 z₀,
        (extChartAt (𝓡 n) x.1).symm z.1 ≠ (extChartAt (𝓡 n) x.2).symm z.2 := by
      refine hc.eventually_mem (x := z₀) (s := {w : N × N | w.1 ≠ w.2}) ?_
      have ho : IsOpen {w : N × N | w.1 ≠ w.2} := isClosed_diagonal.isOpen_compl
      refine ho.mem_nhds ?_
      simpa [z₀, extChartAt_to_inv] using hx
    filter_upwards [h1, h2] with z hz hne
    refine ⟨Fin.forall_fin_two.2 ⟨hz.1, hz.2⟩, fun a b hab => ?_⟩
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => rfl
      | succ b => rw [Subsingleton.elim b 0] at hab; exact absurd hab hne
    | succ a => induction b using Fin.cases with
      | zero => rw [Subsingleton.elim a 0] at hab; exact absurd hab.symm hne
      | succ b => rw [Subsingleton.elim a b]
  have hcomp : ContDiffWithinAt ℝ ∞ (fun z : E × E => (G (Φ z)).compContinuousLinearMap Φ)
      (range ((𝓡 n).prod (𝓡 n))) z₀ := by
    have h1 : ContDiffWithinAt ℝ ∞ (fun z : E × E => G (Φ z)) {z | Φ z ∈ S} z₀ :=
      (hG.contDiffWithinAt hmem.self_of_nhds).comp z₀ Φ.contDiff.contDiffWithinAt fun _ h => h
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM Φ :
      (PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ) →L[ℝ] _).contDiff.contDiffAt.comp_contDiffWithinAt z₀
        (h1.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hmem))
  rw [hz₀]
  have heq : ∀ z : E × E, Φ z ∈ S → formInChartB ((𝓡 n).prod (𝓡 n)) x η z =
      (G (Φ z)).compContinuousLinearMap Φ := fun z hz => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (formInChart_apply x η z v).trans ?_
    have hs : (extChartAt ((𝓡 n).prod (𝓡 n)) x).symm z =
        ((extChartAt (𝓡 n) x.1).symm z.1, (extChartAt (𝓡 n) x.2).symm z.2) := by
      rw [extChartAt_prod]
      rfl
    rw [hs]
    refine congrArg (η _) (funext fun i => ?_)
    rw [tangentCoordChange_prod (p := x)
      (q := ((extChartAt (𝓡 n) x.1).symm z.1, (extChartAt (𝓡 n) x.2).symm z.2))
      (z := ((extChartAt (𝓡 n) x.1).symm z.1, (extChartAt (𝓡 n) x.2).symm z.2))
      ⟨(extChartAt (𝓡 n) x.1).map_target (hz.1 0), mem_extChartAt_source _⟩
      ⟨(extChartAt (𝓡 n) x.2).map_target (hz.1 1), mem_extChartAt_source _⟩]
    rfl
  exact hcomp.congr_of_eventuallyEq
    (mem_nhdsWithin_of_mem_nhds (hmem.mono fun z hz => heq z hz)) (heq _ hmem.self_of_nhds)

variable [T2Space N] [CompactSpace N] {D : ℕ} {ε : N → EuclideanSpace ℝ (Fin D)}
  {η : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ}

omit [CompactSpace N] in
/-- The cut-off form is smooth. -/
theorem isSmoothForm_cutoff_smul (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (hη : IsLogForm (pairReading η)) (k : ℕ) :
    IsSmoothForm ((𝓡 n).prod (𝓡 n)) (fun x => cutoff ε k x • η x) := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  by_cases hx : x.1 = x.2
  · have h := formInChart_eventuallyEq_of_eventuallyEq (η := fun x => cutoff ε k x • η x)
      (η' := 0) x (mem_extChartAt_target x) (by
        rw [extChartAt_to_inv]
        exact (eventually_cutoff_eq_zero hε k hx).mono fun z hz => by
          rw [hz, zero_smul]
          rfl)
    exact ((isSmoothForm_zero (I := (𝓡 n).prod (𝓡 n))).contDiffWithinAt x).congr_of_eventuallyEq
      h (h.self_of_nhdsWithin (mem_range_self _))
  · have hχ : ContDiffWithinAt ℝ ∞ (fun z => cutoff ε k ((extChartAt ((𝓡 n).prod (𝓡 n)) x).symm z))
        (range ((𝓡 n).prod (𝓡 n))) (extChartAt ((𝓡 n).prod (𝓡 n)) x x) := by
      have h := (contMDiffAt_iff.1 ((contMDiff_cutoff hε k).contMDiffAt (x := x))).2
      simpa [Function.comp_def, chartAt_self_eq] using h
    exact (hχ.smul (contDiffWithinAt_of_isLogForm hη hx)).congr
      (fun z _ => ContinuousAlternatingMap.ext fun _ => rfl)
      (ContinuousAlternatingMap.ext fun _ => rfl)

omit [CompactSpace N] in
/-- **The derivative of the cut-off form off the diagonal.** -/
theorem extDeriv_cutoff_smul (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (hinj : Injective ε) (hη : IsLogForm (pairReading η)) (k : ℕ) {x : N × N}
    (hx : x.1 ≠ x.2) :
    Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) (fun z => cutoff ε k z • η z) x =
      cutoff ε k x • Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) η x +
        (-1 : ℝ) ^ d • ∑ i, cutoffCoefficient ε k i x •
          Manifold.wedgeForms η
            (Manifold.differential ((𝓡 n).prod (𝓡 n)) (coordinateGap ε i)) x := by
  obtain ⟨j, hj⟩ := (eventually_cutoff_eq_one hε hinj hx).exists
  set η' : (z : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin d]→L[ℝ] ℝ :=
    fun z => cutoff ε j z • η z
  have hη' : IsSmoothForm ((𝓡 n).prod (𝓡 n)) η' := isSmoothForm_cutoff_smul hε hη j
  have heq : ∀ᶠ z in 𝓝 x, η' z = η z := hj.mono fun z hz => by
    show cutoff ε j z • η z = η z
    rw [hz, one_smul]
  set φ := functionForm ((𝓡 n).prod (𝓡 n)) (cutoff ε k)
  have hφ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) φ := isSmoothForm_functionForm (contMDiff_cutoff hε k)
  have hval : ∀ z, Manifold.wedgeForms η' φ z = cutoff ε k z • η' z := fun z =>
    wedgeAt_degree_zero_right (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) _ _
  rw [extDeriv_congr_of_eventuallyEq (η' := Manifold.wedgeForms η' φ)
    (heq.mono fun z hz => ((hval z).trans (congrArg _ hz)).symm)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (WedgeAlgebra.extDeriv_wedgeForms_apply hη' hφ x v).trans ?_
  have hd : Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) η' x = Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) η x :=
    extDeriv_congr_of_eventuallyEq heq
  have hdφ : Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) φ x =
      ∑ i, cutoffCoefficient ε k i x •
        Manifold.differential ((𝓡 n).prod (𝓡 n)) (coordinateGap ε i) x :=
    differential_cutoff hε k x
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  set B : V [⋀^Fin d]→L[ℝ] ℝ := η x
  have hlin : ∀ (s : Finset (Fin D)) (a : Fin D → ℝ) (b : Fin D → V [⋀^Fin 1]→L[ℝ] ℝ),
      Manifold.wedgeAt B (∑ i ∈ s, a i • b i) = ∑ i ∈ s, a i • Manifold.wedgeAt B (b i) := by
    intro s a b
    obtain ⟨T, hT⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ) (E := V)
      (p := d) (q := 1)
    simp only [← hT, map_sum, map_smul]
  have h1 : Manifold.wedgeForms η' (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) φ) x =
      ∑ i, cutoffCoefficient ε k i x •
        Manifold.wedgeForms η
          (Manifold.differential ((𝓡 n).prod (𝓡 n)) (coordinateGap ε i)) x := by
    show Manifold.wedgeAt (E := V) (η' x) (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) φ x) = _
    rw [heq.self_of_nhds, hdφ]
    exact hlin _ _ _
  have h2 : Manifold.wedgeForms (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) η') φ x =
      cutoff ε k x • Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) η x := by
    refine (wedgeAt_degree_zero_right (E := V) _ _).trans ?_
    rw [hd]
    rfl
  rw [h1, h2]
  rfl

variable (oN : Manifold.Orientation (𝓡 n) N)
  {γ δ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ}
  {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
  {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}

/-- The pairing only sees distinct points. -/
theorem pairValue_congr (h : ∀ y, Injective y → γ y = δ y) :
    pairValue oN γ β α = pairValue oN δ β α := by
  refine congrArg (formPairing oN β) (funext fun x => ?_)
  have hden : lastPointDensity oN (kernelProduct γ α (d + q - n)) (fun _ : Fin 1 => x) =
      lastPointDensity oN (kernelProduct δ α (d + q - n)) (fun _ : Fin 1 => x) := by
    funext z
    by_cases hz : z ∈ range fun _ : Fin 1 => x
    · simp only [lastPointDensity, if_pos hz]
    · have hy : Injective (Fin.snoc (fun _ : Fin 1 => x) z : Fin 2 → N) :=
        Fin.snoc_injective_iff.2 ⟨injective_of_subsingleton _, hz⟩
      simp only [lastPointDensity, if_neg hz, kernelProduct, h _ hy]
  simp only [kernelValue, lastPointIntegral, hden]
  rfl

/-- The zero kernel pairs to zero. -/
theorem pairValue_zero_kernel (hβ : IsSmoothForm (𝓡 n) β) (hα : IsSmoothForm (𝓡 n) α) :
    pairValue oN (0 : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ) β α = 0 := by
  have h := pairValue_add_smul_kernel oN (d := d) isLogForm_zero isLogForm_zero hβ hα 1
  rw [one_smul, add_zero, one_mul] at h
  linarith

/-- The pairing of a finite combination of kernels. -/
theorem pairValue_sum_smul_kernel {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    {F : κ → (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ} (hF : ∀ i, IsLogForm (F i))
    (hβ : IsSmoothForm (𝓡 n) β) (hα : IsSmoothForm (𝓡 n) α) :
    pairValue oN (∑ i ∈ s, c i • F i) β α = ∑ i ∈ s, c i * pairValue oN (F i) β α := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pairValue_zero_kernel oN hβ hα
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm,
      pairValue_add_smul_kernel oN (isLogForm_sum s fun j _ => (hF j).smul (c j)) (hF i) hβ hα, ih,
      add_comm]

/-- The term at the diagonal in Stokes' theorem for the pairings through `η`. -/
def diagonalTerm (η : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ)
    (D' : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin (d + 1)]→L[ℝ] ℝ)
    (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  -(-1 : ℝ) ^ p * pairValue oN (pairReading η) (Manifold.extDeriv (𝓡 n) β) α -
    pairValue oN (pairReading D') β α -
    (-1 : ℝ) ^ d * pairValue oN (pairReading η) β (Manifold.extDeriv (𝓡 n) α)

variable {D' : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin (d + 1)]→L[ℝ] ℝ}

/-- The kernels with the differentials of the coordinate differences. -/
def gapKernel (η : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ)
    (ε : N → EuclideanSpace ℝ (Fin D)) (i : Fin D) (y : Fin 2 → N) :
    PowerVector n 2 [⋀^Fin (d + 1)]→L[ℝ] ℝ :=
  Manifold.wedgeAt (pairReading η y)
    (pairReading (Manifold.differential ((𝓡 n).prod (𝓡 n)) (coordinateGap ε i)) y)

/-- These kernels have logarithmic corners. -/
theorem isLogForm_gapKernel (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (hη : IsLogForm (pairReading η)) (i : Fin D) : IsLogForm (gapKernel η ε i) :=
  hη.wedge (isLogForm_pairReading (isSmoothForm_differential (contMDiff_coordinateGap hε i)))

/-- **The term at the diagonal is the limit of the pairings through `η ∧ dχ`.** -/
theorem tendsto_diagonalTerm (hn : n ≠ 0)
    (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (hinj : Injective ε)
    (hη : IsLogForm (pairReading η)) (hD : IsSmoothForm ((𝓡 n).prod (𝓡 n)) D')
    (hdη : ∀ x : N × N, x.1 ≠ x.2 → Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) η x = D' x)
    (hβ : IsSmoothForm (𝓡 n) β) (hα : IsSmoothForm (𝓡 n) α)
    (hdeg : p + (d + q) + 1 = n + n) :
    Tendsto (fun k => (-1 : ℝ) ^ (p + d) * ∑ i,
        pairValue oN (fun y => cutoffCoefficient ε k i (y 0, y 1) • gapKernel η ε i y) β α)
      atTop (𝓝 ((-1 : ℝ) ^ p * diagonalTerm oN η D' β α)) := by
  set γ := pairReading η
  set δ := pairReading D'
  have hδ : IsLogForm δ := isLogForm_pairReading hD
  have hlim : ∀ {e p' q' : ℕ} (F : (Fin 2 → N) → PowerVector n 2 [⋀^Fin e]→L[ℝ] ℝ),
      IsLogForm F → ∀ (b : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p']→L[ℝ] ℝ)
        (a : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q']→L[ℝ] ℝ),
        IsSmoothForm (𝓡 n) b → IsSmoothForm (𝓡 n) a →
          Tendsto (fun k => pairValue oN (fun y => cutoff ε k (y 0, y 1) • F y) b a) atTop
            (𝓝 (pairValue oN F b a)) := fun F hF b a hb ha => by
    have h := tendsto_pairValue oN hF hb ha (fun k => cutoff ε k) (fun _ => 1)
      (fun k => contMDiff_cutoff hε k) contMDiff_const 1 (abs_cutoff_le_one ε)
      fun x hx => tendsto_cutoff hε hinj hx
    simpa only [one_smul] using h
  have hlogc : ∀ k i, IsLogForm fun y => cutoffCoefficient ε k i (y 0, y 1) • gapKernel η ε i y :=
    fun k i => isLogForm_pairFun_smul (isLogForm_gapKernel hε hη i)
      (contMDiff_cutoffCoefficient hε k i)
  have hstep : ∀ k, (-1 : ℝ) ^ (p + d) * ∑ i,
      pairValue oN (fun y => cutoffCoefficient ε k i (y 0, y 1) • gapKernel η ε i y) β α =
      -pairValue oN (fun y => cutoff ε k (y 0, y 1) • γ y) (Manifold.extDeriv (𝓡 n) β) α -
        (-1 : ℝ) ^ p * pairValue oN (fun y => cutoff ε k (y 0, y 1) • δ y) β α -
        (-1 : ℝ) ^ (p + d) *
          pairValue oN (fun y => cutoff ε k (y 0, y 1) • γ y) β (Manifold.extDeriv (𝓡 n) α) := by
    intro k
    have hK := isSmoothForm_cutoff_smul hε hη k
    have h := pairValue_pairReading_stokes oN hn hK hβ hα hdeg
    have hKγ : pairReading (fun x => cutoff ε k x • η x) =
        fun y => cutoff ε k (y 0, y 1) • γ y :=
      funext fun y => ContinuousAlternatingMap.ext fun _ => rfl
    have hdK : pairValue oN
        (pairReading (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) fun x => cutoff ε k x • η x)) β α =
        pairValue oN ((fun y => cutoff ε k (y 0, y 1) • δ y) + (-1 : ℝ) ^ d • ∑ i, (1 : ℝ) •
          fun y => cutoffCoefficient ε k i (y 0, y 1) • gapKernel η ε i y) β α := by
      refine pairValue_congr oN fun y hy => ?_
      have hx : (y 0, y 1).1 ≠ (y 0, y 1).2 := fun he => absurd (hy he) Fin.zero_ne_one
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [pairReading_apply, extDeriv_cutoff_smul hε hinj hη k hx, hdη _ hx]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, one_smul,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      refine congrArg₂ (fun a b : ℝ => a + b) rfl (congrArg₂ (fun a b : ℝ => a * b) rfl ?_)
      refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => congrArg₂ (fun a b : ℝ => a * b) rfl
        (show Manifold.wedgeForms η (Manifold.differential ((𝓡 n).prod (𝓡 n)) (coordinateGap ε i))
          (y 0, y 1) (fun j => pairTangent n (v j)) = gapKernel η ε i y v by
          rw [gapKernel, ← pairReading_wedgeForms, pairReading_apply]))
      exact ContinuousAlternatingMap.sum_apply _ _
    rw [hKγ, hdK, pairValue_add_smul_kernel oN (isLogForm_pairFun_smul hδ (contMDiff_cutoff hε k))
      (isLogForm_sum _ fun i _ => (hlogc k i).smul 1) hβ hα,
      pairValue_sum_smul_kernel oN _ _ (hlogc k) hβ hα] at h
    simp only [one_mul] at h
    rw [pow_add] at h ⊢
    linear_combination h
  simp only [hstep]
  have h1 := (hlim γ hη _ _ hβ.extDeriv hα).neg
  have h2 := (hlim δ hδ β α hβ hα).const_mul ((-1 : ℝ) ^ p)
  have h3 := (hlim γ hη _ _ hβ hα.extDeriv).const_mul ((-1 : ℝ) ^ (p + d))
  refine ((h1.sub h2).sub h3).congr' EventuallyEq.rfl |>.trans_eq ?_
  rw [diagonalTerm]
  have hs : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  congr 1
  rw [pow_add]
  linear_combination (pairValue oN γ (Manifold.extDeriv (𝓡 n) β) α) * hs

/-- **A function passes across the term at the diagonal.** -/
theorem diagonalTerm_fun_smul (hn : n ≠ 0)
    (hη : IsLogForm (pairReading η)) (hD : IsSmoothForm ((𝓡 n).prod (𝓡 n)) D')
    (hdη : ∀ x : N × N, x.1 ≠ x.2 → Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) η x = D' x)
    {f : N → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hβ : IsSmoothForm (𝓡 n) β) (hα : IsSmoothForm (𝓡 n) α)
    (hdeg : p + (d + q) + 1 = n + n) :
    diagonalTerm oN η D' (fun y => f y • β y) α =
      diagonalTerm oN η D' β (fun y => f y • α y) := by
  obtain ⟨D, ε, hε, hεe, himm⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  have hinj : Injective ε := hεe.injective
  have h1 := tendsto_diagonalTerm oN hn hε hinj hη hD hdη (hβ.fun_smul hf) hα hdeg
  have h2 := tendsto_diagonalTerm oN hn hε hinj hη hD hdη hβ (hα.fun_smul hf) hdeg
  set Δ : N × N → ℝ := fun x => f x.2 - f x.1
  have hΔ : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ Δ :=
    (hf.comp contMDiff_snd).sub (hf.comp contMDiff_fst)
  obtain ⟨C, hC⟩ := exists_abs_cutoffCoefficient_mul_sub_le hε hinj himm hf
  have h0 : ∀ i : Fin D, Tendsto (fun k => pairValue oN
      (fun y => (cutoffCoefficient ε k i (y 0, y 1) * Δ (y 0, y 1)) • gapKernel η ε i y) β α)
      atTop (𝓝 0) := fun i => by
    have h := tendsto_pairValue oN (isLogForm_gapKernel hε hη i) hβ hα
      (fun k x => cutoffCoefficient ε k i x * Δ x) (fun _ => 0)
      (fun k => (contMDiff_cutoffCoefficient hε k i).mul hΔ) contMDiff_const C
      (fun k x => hC k i x) fun x hx => tendsto_const_nhds.congr'
        ((eventually_cutoffCoefficient_eq_zero hinj i hx).mono fun k hk => by simp [hk])
    simp only [zero_smul] at h
    rwa [show pairValue oN (fun _ : Fin 2 → N => (0 : PowerVector n 2 [⋀^Fin (d + 1)]→L[ℝ] ℝ)) β α
      = 0 from pairValue_zero_kernel oN hβ hα] at h
  have hsum : Tendsto (fun k => (-1 : ℝ) ^ (p + d) * ∑ i, pairValue oN
      (fun y => (cutoffCoefficient ε k i (y 0, y 1) * Δ (y 0, y 1)) • gapKernel η ε i y) β α)
      atTop (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun i _ => h0 i).const_mul ((-1 : ℝ) ^ (p + d))
    simpa using this
  have hdiff : ∀ (k : ℕ) (i : Fin D), pairValue oN
      (fun y => cutoffCoefficient ε k i (y 0, y 1) • gapKernel η ε i y) β (fun y => f y • α y) =
      pairValue oN (fun y => cutoffCoefficient ε k i (y 0, y 1) • gapKernel η ε i y)
        (fun y => f y • β y) α + pairValue oN
      (fun y => (cutoffCoefficient ε k i (y 0, y 1) * Δ (y 0, y 1)) • gapKernel η ε i y) β α := by
    intro k i
    have hl := isLogForm_pairFun_smul (isLogForm_gapKernel hε hη i)
      (contMDiff_cutoffCoefficient hε k i)
    rw [pairValue_fun_smul_right, pairValue_fun_smul_left]
    have h := pairValue_add_smul_kernel oN
      (isLogForm_pairFun_smul hl (hf.comp contMDiff_fst))
      (isLogForm_pairFun_smul (isLogForm_gapKernel hε hη i)
        ((contMDiff_cutoffCoefficient hε k i).mul hΔ)) hβ hα 1
    rw [one_mul] at h
    refine Eq.trans (pairValue_congr oN fun y _ => ?_) h
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [Pi.add_apply, one_smul, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, comp_apply, Pi.mul_apply, Δ]
    ring
  have h3 : Tendsto (fun k => (-1 : ℝ) ^ (p + d) * ∑ i, pairValue oN
      (fun y => cutoffCoefficient ε k i (y 0, y 1) • gapKernel η ε i y) β (fun y => f y • α y))
      atTop (𝓝 ((-1 : ℝ) ^ p * diagonalTerm oN η D' (fun y => f y • β y) α + 0)) := by
    refine (h1.add hsum).congr fun k => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => (hdiff k i).symm)
  have h := tendsto_nhds_unique h3 h2
  rw [add_zero] at h
  exact mul_left_cancel₀ (pow_ne_zero p (by norm_num)) h

end QuantisationTheory.BVBFV.RegularPrimitive

end
