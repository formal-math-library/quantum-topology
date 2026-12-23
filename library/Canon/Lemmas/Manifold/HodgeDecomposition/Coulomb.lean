/-
Coclosed representatives of forms modulo exact ones.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.HodgeDecomposition.Decomposition

/-!
# The Coulomb gauge

On a closed oriented Riemannian manifold every smooth form of positive degree becomes coclosed
on adding an exact form, by the Hodge decomposition.  For a one-form the exact form is the
differential of a function, unique up to a constant when the manifold is connected, and for a
closed one-form the coclosed representative is harmonic.

## Main results

* `Manifold.codiff_codiff`: `δδ = 0`.
* `Manifold.mem_harmonicForms_succ_iff`: harmonic forms are the closed and coclosed ones.
* `Manifold.exists_codiff_add_extDeriv_eq_zero`: coclosed representatives.
* `Manifold.exists_coulomb_function`, `Manifold.coulomb_function_unique`: the Coulomb gauge of a
  one-form and its uniqueness up to constants.
* `Manifold.exists_mem_harmonicForms_add_differential`: a closed one-form is a harmonic one plus
  the differential of a function.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff Topology Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M} {j : ℕ}

/-- The harmonic forms of positive degree are the closed and coclosed smooth forms. -/
theorem mem_harmonicForms_succ_iff
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ} :
    η ∈ harmonicForms g o (j + 1) ↔
      IsSmoothForm (𝓡 n) η ∧ extDeriv (𝓡 n) η = 0 ∧ codiff g o j η = 0 :=
  ⟨fun h => ⟨h.1, h.2.1, codiff_eq_zero_of_mem_harmonicForms h⟩,
    fun h => ⟨h.1, h.2.1, extDeriv_hodgeStar_eq_zero h.2.2⟩⟩

variable [T2Space M] [CompactSpace M]

/-- The codifferential squares to zero. -/
theorem codiff_codiff {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1 + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) : codiff g o j (codiff g o (j + 1) η) = 0 := by
  have h1 := hη.codiff (g := g) (o := o)
  have h2 := h1.codiff (g := g) (o := o)
  refine eq_zero_of_formInner_self (g := g) (o := o) h2 ?_
  rw [← formInner_extDeriv_left h2 h1, ← formInner_extDeriv_left h2.extDeriv hη,
    extDeriv_extDeriv h2, formInner_zero_left]

/-- An exact coclosed form vanishes. -/
theorem extDeriv_eq_zero_of_codiff_eq_zero
    {ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ} (hζ : IsSmoothForm (𝓡 n) ζ)
    (h : codiff g o j (extDeriv (𝓡 n) ζ) = 0) : extDeriv (𝓡 n) ζ = 0 := by
  refine eq_zero_of_formInner_self (g := g) (o := o) hζ.extDeriv ?_
  rw [formInner_extDeriv_left hζ hζ.extDeriv, h, formInner_comm hζ isSmoothForm_zero,
    formInner_zero_left]

variable (g o) in
/-- **Coclosed representatives.**  Every smooth form of positive degree becomes coclosed on
adding an exact form. -/
theorem exists_codiff_add_extDeriv_eq_zero
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    ∃ ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) ζ ∧
      codiff g o j (η + extDeriv (𝓡 n) ζ) = 0 := by
  obtain ⟨h, hh, e, ⟨⟨α, hα⟩, rfl⟩, β, hβ, rfl⟩ := exists_hodge_decomposition g o hη
  refine ⟨(-1 : ℝ) • α, hα.const_smul _, ?_⟩
  show codiff g o j (h + extDeriv (𝓡 n) α + codiff g o (j + 1) β +
    extDeriv (𝓡 n) ((-1 : ℝ) • α)) = 0
  rw [extDeriv_smul, show h + extDeriv (𝓡 n) α + codiff g o (j + 1) β +
      (-1 : ℝ) • extDeriv (𝓡 n) α = h + codiff g o (j + 1) β by module,
    codiff_add hh.1 hβ.codiff, codiff_eq_zero_of_mem_harmonicForms hh, codiff_codiff hβ, add_zero]

variable (g o) in
/-- **The Coulomb gauge.**  A smooth one-form becomes coclosed on adding the differential of a
smooth function. -/
theorem exists_coulomb_function {a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 n) a) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ codiff g o 0 (a + extDeriv (𝓡 n) fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f x)) = 0 := by
  obtain ⟨ζ, hζ, h⟩ := exists_codiff_add_extDeriv_eq_zero g o ha
  refine ⟨fun x => ζ x ![], ?_, by rwa [← eq_constOfIsEmpty ζ]⟩
  rw [eq_constOfIsEmpty ζ] at hζ
  exact (isSmoothForm_constOfIsEmpty_iff _).1 hζ

/-- The function of the Coulomb gauge is unique up to a constant on a connected manifold. -/
theorem coulomb_function_unique [PreconnectedSpace M]
    {a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 n) a)
    {f f' : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hf' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f')
    (h : codiff g o 0 (a + extDeriv (𝓡 n) fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f x)) = 0)
    (h' : codiff g o 0 (a + extDeriv (𝓡 n) fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f' x)) = 0)
    (x y : M) : f x - f' x = f y - f' y := by
  set ζ := fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f x)
    with hζdef
  set ζ' := fun x =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f' x) with hζ'def
  have hζ : IsSmoothForm (𝓡 n) ζ := (isSmoothForm_constOfIsEmpty_iff f).2 hf
  have hζ' : IsSmoothForm (𝓡 n) ζ' := (isSmoothForm_constOfIsEmpty_iff f').2 hf'
  have hd : IsSmoothForm (𝓡 n) (ζ + (-1 : ℝ) • ζ') := hζ.add (hζ'.const_smul _)
  have key : extDeriv (𝓡 n) (ζ + (-1 : ℝ) • ζ') = 0 := by
    refine extDeriv_eq_zero_of_codiff_eq_zero (g := g) (o := o) hd ?_
    rw [extDeriv_add hζ (hζ'.const_smul _), extDeriv_smul,
      show extDeriv (𝓡 n) ζ + (-1 : ℝ) • extDeriv (𝓡 n) ζ' =
        (a + extDeriv (𝓡 n) ζ) + (-1 : ℝ) • (a + extDeriv (𝓡 n) ζ') by module,
      codiff_add (ha.add hζ.extDeriv) ((ha.add hζ'.extDeriv).const_smul _), codiff_smul, h, h',
      smul_zero, add_zero]
  simpa [hζdef, hζ'def, sub_eq_add_neg] using eq_of_extDeriv_eq_zero hd key x y

variable (g o) in
/-- A closed one-form is a harmonic one plus the differential of a smooth function. -/
theorem exists_mem_harmonicForms_add_differential
    {a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 n) a) (hd : extDeriv (𝓡 n) a = 0) :
    ∃ h ∈ harmonicForms g o 1, ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      a = h + extDeriv (𝓡 n) fun x =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f x) := by
  obtain ⟨h, hh, e, ⟨⟨ζ, hζ⟩, rfl⟩, rfl⟩ := exists_harmonic_add_exact g o ha hd
  refine ⟨h, hh, fun x => ζ x ![], ?_, ?_⟩
  · rw [eq_constOfIsEmpty ζ] at hζ
    exact (isSmoothForm_constOfIsEmpty_iff _).1 hζ
  · rw [← eq_constOfIsEmpty ζ]
    rfl

end Manifold

end
