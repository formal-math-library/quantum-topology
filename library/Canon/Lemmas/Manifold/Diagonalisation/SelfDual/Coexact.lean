/-
The self-dual part of the derivative of coexact one-forms.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Coulomb
import Canon.Lemmas.Manifold.HodgeDecomposition.SelfDualPairing

/-!
# `d⁺` on coexact one-forms

On a closed oriented Riemannian four-manifold without closed self-dual two-forms other than zero,
every smooth self-dual two-form is `d⁺a` for a coexact one-form `a`.  On coexact one-forms the
norm of `d⁺a` bounds the norms of `a` and of `da`.

## Main definitions

* `Manifold.coexactOneForms g o`: the codifferentials of smooth two-forms.

## Main results

* `Manifold.exists_mem_coexactOneForms_selfDualPart_eq`: `d⁺` is onto the self-dual forms.
* `Manifold.exists_formInner_le_selfDualPart`: the estimate on coexact forms.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

section Components

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

/-- A form pairs with a family only through the component of its degree. -/
theorem sectionInner_formSingle_left {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) (s : ∀ x : M, FormsAt n x) :
    (formCharts g o).sectionInner volume (formSingle k η) s =
      formInner g o η fun x => s x k := by
  have h : (formCharts g o).innerDensity (formSingle k η) s =
      (formCharts g o).innerDensity (formSingle k η) (formSingle k fun x => s x k) :=
    funext fun x => by
      show volumeDensity g o x * ⟪pointCoeff _ _, pointCoeff _ _⟫ =
        volumeDensity g o x * ⟪pointCoeff _ _, pointCoeff _ _⟫
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
      rw [pointCoeff_apply, pointCoeff_apply, pointCoeff_apply,
        FormCoeff.formCoeff_apply (k := S.card) rfl, FormCoeff.formCoeff_apply (k := S.card) rfl,
        FormCoeff.formCoeff_apply (k := S.card) rfl]
      rcases eq_or_ne S.card k with hS | hS
      · subst hS
        rw [congrFun (formSingle_same S.card fun x => s x S.card) x]
      · rw [congrFun (formSingle_of_ne hS η) x]
        simp
  simp only [formInner, DiracSystem.SectionCharts.sectionInner, h]

omit [T2Space M] [CompactSpace M] in
/-- `d + δ` takes a coclosed form of positive degree to its derivative. -/
theorem totalOperator_formSection_of_codiff_eq_zero {j : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (h : codiff g o j η = 0) :
    totalOperator g o (formSection g o η hη) =
      formSection g o (extDeriv (𝓡 n) η) hη.extDeriv :=
  Subtype.ext <| by
    show totalD (formSingle (j + 1) η) + totalCodiff g o (formSingle (j + 1) η) = formSingle _ _
    rw [totalD_formSingle, totalCodiff_formSingle_succ, h]
    exact funext fun x => (congrArg _
      (Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) j)).trans (add_zero _)

/-- **A coclosed form orthogonal to the harmonic ones is bounded by its derivative.** -/
theorem exists_formInner_le_extDeriv (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) η → codiff g o j η = 0 →
      (∀ h ∈ harmonicForms g o (j + 1), formInner g o η h = 0) →
        formInner g o η η ≤ C * formInner g o (extDeriv (𝓡 n) η) (extDeriv (𝓡 n) η) := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  obtain ⟨m, hm, hb⟩ := (isDirac_totalOperator g o).exists_pos_le_norm_apply
  refine ⟨(m ^ 2)⁻¹, by positivity, fun η hη hc horth => ?_⟩
  have hmem : formSection g o η hη ∈ (LinearMap.ker (totalOperator g o))ᗮ := by
    refine fun s hs => (real_inner_comm _ _).trans ?_
    refine (sectionInner_formSingle_left η s.1).trans ?_
    exact horth _ (mem_harmonicForms_of_totalOperator_eq_zero (LinearMap.mem_ker.1 hs) (j + 1))
  have h := pow_le_pow_left₀ (by positivity) (hb _ hmem) 2
  rw [totalOperator_formSection_of_codiff_eq_zero hη hc, mul_pow,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

end Components

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

variable (g o) in
/-- The coexact one-forms: the codifferentials of smooth two-forms. -/
def coexactOneForms : Submodule ℝ ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) where
  carrier := {a | ∃ β, IsSmoothForm (𝓡 4) β ∧ codiff g o 1 β = a}
  add_mem' := by
    rintro _ _ ⟨β, hβ, rfl⟩ ⟨γ, hγ, rfl⟩
    exact ⟨β + γ, hβ.add hγ, codiff_add hβ hγ⟩
  zero_mem' := ⟨0, isSmoothForm_zero, codiff_zero 1⟩
  smul_mem' := by
    rintro r _ ⟨β, hβ, rfl⟩
    exact ⟨r • β, hβ.const_smul r, codiff_smul r β⟩

/-- Coexact one-forms are smooth. -/
theorem isSmoothForm_of_mem_coexactOneForms {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : a ∈ coexactOneForms g o) : IsSmoothForm (𝓡 4) a := by
  obtain ⟨β, hβ, rfl⟩ := ha
  exact hβ.codiff

variable [T2Space M] [CompactSpace M]

/-- Coexact one-forms are coclosed. -/
theorem codiff_eq_zero_of_mem_coexactOneForms
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : a ∈ coexactOneForms g o) :
    codiff g o 0 a = 0 := by
  obtain ⟨β, hβ, rfl⟩ := ha
  exact codiff_codiff hβ

/-- Coexact one-forms are orthogonal to the harmonic ones. -/
theorem formInner_harmonic_of_mem_coexactOneForms
    {a h : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : a ∈ coexactOneForms g o)
    (hh : h ∈ harmonicForms g o 1) : formInner g o a h = 0 := by
  obtain ⟨β, hβ, rfl⟩ := ha
  rw [formInner_comm hβ.codiff hh.1, formInner_harmonic_codiff hh hβ]

/-- **Without closed self-dual forms, `d⁺` takes the coexact one-forms onto the smooth self-dual
two-forms.** -/
theorem exists_mem_coexactOneForms_selfDualPart_eq
    (h0 : ∀ η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 4) η → extDeriv (𝓡 4) η = 0 → IsSelfDual g o η → η = 0)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 4) β)
    (hs : IsSelfDual g o β) :
    ∃ a ∈ coexactOneForms g o, selfDualPart g o (extDeriv (𝓡 4) a) = β := by
  have hself : selfDualPart g o β = β := by
    show (2 : ℝ)⁻¹ • (β + hodgeStar g o 2 β) = β
    rw [show hodgeStar g o 2 β = β from hs]
    module
  obtain ⟨h, hh, e, ⟨⟨α, hα⟩, rfl⟩, γ, hγ, hsum⟩ := exists_hodge_decomposition g o hβ
  -- the self-dual part of the harmonic component is closed, so it is zero
  have hharm : selfDualPart g o h = 0 := by
    refine h0 _ hh.1.selfDualPart ?_ ?_
    · show extDeriv (𝓡 4) ((2 : ℝ)⁻¹ • (h + hodgeStar g o 2 h)) = 0
      rw [extDeriv_smul, extDeriv_add hh.1 (hh.1.hodgeStar 2), hh.2.1, hh.2.2, add_zero,
        smul_zero]
    · show hodgeStar g o 2 ((2 : ℝ)⁻¹ • (h + hodgeStar g o 2 h)) =
        (2 : ℝ)⁻¹ • (h + hodgeStar g o 2 h)
      rw [map_smul, map_add, hodgeStar_hodgeStar (g := g) (o := o) (k := 2) (l := 2) rfl]
      norm_num
      rw [add_comm]
  set b := hodgeStar g o (4 - (2 + 1)) γ with hb
  have hbs : IsSmoothForm (𝓡 4) b := hγ.hodgeStar _
  set r : ℝ := (-1) ^ (4 * 2 + 1) with hr
  -- both remaining components are self-dual parts of exact forms
  obtain ⟨h₁, hh₁, e₁, he₁, β₁, hβ₁, hsum₁⟩ :=
    exists_hodge_decomposition g o (hα.add (hbs.const_smul r))
  refine ⟨codiff g o 1 β₁, ⟨β₁, hβ₁, rfl⟩, ?_⟩
  obtain ⟨he₁s, he₁d⟩ := isSmoothForm_of_mem_exactForms he₁
  have hd : extDeriv (𝓡 4) (α + r • b) = extDeriv (𝓡 4) (codiff g o 1 β₁) := by
    rw [hsum₁, extDeriv_add (hh₁.1.add he₁s) hβ₁.codiff, extDeriv_add hh₁.1 he₁s, hh₁.2.1, he₁d,
      zero_add, zero_add]
  have hcod : selfDualPart g o (codiff g o 2 γ) =
      r • selfDualPart g o (extDeriv (𝓡 4) b) := by
    show selfDualPart g o (r • hodgeStar g o 2 (extDeriv (𝓡 4) b)) = _
    rw [map_smul, selfDualPart_hodgeStar]
  rw [← hd, extDeriv_add hα (hbs.const_smul r), extDeriv_smul, map_add, map_smul, ← hcod,
    ← hself, hsum, map_add, map_add, hharm, zero_add]
  rfl

/-- **On coexact one-forms `d⁺` bounds the form and its derivative.** -/
theorem exists_formInner_le_selfDualPart :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ coexactOneForms g o,
      formInner g o a a + formInner g o (extDeriv (𝓡 4) a) (extDeriv (𝓡 4) a) ≤
        C * formInner g o (selfDualPart g o (extDeriv (𝓡 4) a))
          (selfDualPart g o (extDeriv (𝓡 4) a)) := by
  obtain ⟨C, hC, hle⟩ := exists_formInner_le_extDeriv (g := g) (o := o) 0
  refine ⟨2 * (C + 1), by positivity, fun a ha => ?_⟩
  have has := isSmoothForm_of_mem_coexactOneForms ha
  have h := hle a has (codiff_eq_zero_of_mem_coexactOneForms ha) fun h hh =>
    formInner_harmonic_of_mem_coexactOneForms ha hh
  have h2 := formInner_selfDualPart_extDeriv (g := g) (o := o) has
  linear_combination h + (C + 1) * h2.ge

end Manifold

end
