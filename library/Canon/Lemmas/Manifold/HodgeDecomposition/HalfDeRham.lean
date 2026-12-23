/-
The kernel and the cokernel of the operator `(d⁺, δ)` on one-forms of a four-manifold.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Coulomb
import Canon.Lemmas.Manifold.HodgeDecomposition.SelfDualPairing
import Canon.Lemmas.Manifold.SelfDualForms.Positive

/-!
# The half de Rham operator

On a closed oriented Riemannian four-manifold the operator `a ↦ (d⁺a, δa)` on one-forms has the
harmonic one-forms as kernel.  The self-dual forms orthogonal to its range are the closed ones
and, on a connected manifold, the functions orthogonal to it are the constants.  By the Hodge
decomposition every self-dual form is a closed one plus a `d⁺a`.

## Main results

* `Manifold.selfDualPart_extDeriv_eq_zero_and_codiff_eq_zero_iff`: the kernel.
* `Manifold.forall_formInner_selfDualPart_extDeriv_eq_zero_iff`,
  `Manifold.forall_formInner_codiff_eq_zero_iff`: the cokernel.
* `Manifold.exists_closedSelfDual_add_selfDualPart_extDeriv`: self-dual forms decompose.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- A self-dual form is its own self-dual part. -/
theorem selfDualPart_eq_of_isSelfDual {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsSelfDual g o η) : selfDualPart g o η = η := by
  show (2 : ℝ)⁻¹ • (η + hodgeStar g o 2 η) = η
  rw [show hodgeStar g o 2 η = η from h]
  module

/-- The self-dual part of a harmonic two-form is a closed self-dual form. -/
theorem selfDualPart_mem_closedSelfDualForms
    {h : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hh : h ∈ harmonicForms g o 2) :
    selfDualPart g o h ∈ closedSelfDualForms g o := by
  obtain ⟨hs, hd, hd'⟩ := hh
  refine (mem_closedSelfDualForms_iff g o).2
    ⟨hs.selfDualPart, isSelfDual_selfDualPart h, ?_⟩
  show extDeriv (𝓡 4) ((2 : ℝ)⁻¹ • (h + hodgeStar g o 2 h)) = 0
  rw [extDeriv_smul, extDeriv_add hs (hs.hodgeStar 2), hd,
    show extDeriv (𝓡 4) (hodgeStar g o 2 h) = 0 from hd', add_zero, smul_zero]

variable [T2Space M] [CompactSpace M]

/-- **The kernel of `(d⁺, δ)` on one-forms consists of the harmonic one-forms.** -/
theorem selfDualPart_extDeriv_eq_zero_and_codiff_eq_zero_iff
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    selfDualPart g o (extDeriv (𝓡 4) a) = 0 ∧ codiff g o 0 a = 0 ↔
      a ∈ harmonicForms g o 1 := by
  refine ⟨fun h => mem_harmonicForms_succ_iff.2
    ⟨ha, extDeriv_eq_zero_of_selfDualPart g o ha h.1, h.2⟩, fun h => ?_⟩
  exact ⟨by rw [h.2.1, map_zero], codiff_eq_zero_of_mem_harmonicForms h⟩

/-- **The self-dual forms orthogonal to every `d⁺a` are the closed ones.** -/
theorem forall_formInner_selfDualPart_extDeriv_eq_zero_iff
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 4) β)
    (hs : IsSelfDual g o β) :
    (∀ a, IsSmoothForm (𝓡 4) a → formInner g o β (selfDualPart g o (extDeriv (𝓡 4) a)) = 0) ↔
      β ∈ closedSelfDualForms g o := by
  refine ⟨fun h => (mem_closedSelfDualForms_iff g o).2
    ⟨hβ, hs, (mem_harmonicForms_of_forall_formInner hβ hs h).2.1⟩, fun h a ha => ?_⟩
  have hd := ((mem_closedSelfDualForms_iff g o).1 h).2.2
  rw [formInner_selfDualPart_right hβ ha.extDeriv, show hodgeStar g o 2 β = β from hs,
    formInner_harmonic_extDeriv (mem_harmonicForms_of_hodgeStar_eq rfl hβ hd hs) ha]
  simp

/-- **On a connected manifold the functions orthogonal to every `δa` are the constants.** -/
theorem forall_formInner_codiff_eq_zero_iff [PreconnectedSpace M]
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 4) η) :
    (∀ a, IsSmoothForm (𝓡 4) a → formInner g o η (codiff g o 0 a) = 0) ↔
      ∀ x y, η x ![] = η y ![] := by
  refine ⟨fun h => eq_of_extDeriv_eq_zero hη (eq_zero_of_formInner_self (g := g) (o := o)
    hη.extDeriv ?_), fun h a ha => ?_⟩
  · rw [formInner_extDeriv_left hη hη.extDeriv]
    exact h _ hη.extDeriv
  · rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · rw [show η = 0 from funext fun x => isEmptyElim x, formInner_zero_left]
    · have hc : η = fun x : M => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace (𝓡 4) x) (Fin 0) (η x₀ ![]) := by
        rw [eq_constOfIsEmpty η]
        funext x
        exact congrArg _ (h x x₀)
      rw [← formInner_extDeriv_left hη ha, hc, extDeriv_constOfIsEmpty_const, formInner_zero_left]

variable (g o) in
/-- **Every self-dual form is a closed one plus the self-dual part of an exact form.** -/
theorem exists_closedSelfDual_add_selfDualPart_extDeriv
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 4) β)
    (hs : IsSelfDual g o β) :
    ∃ η ∈ closedSelfDualForms g o, ∃ a, IsSmoothForm (𝓡 4) a ∧
      β = η + selfDualPart g o (extDeriv (𝓡 4) a) := by
  obtain ⟨h, hh, e, ⟨⟨α, hα⟩, rfl⟩, γ, hγ, hsum⟩ := exists_hodge_decomposition g o hβ
  have hγ' : IsSmoothForm (𝓡 4) (hodgeStar g o 1 γ) := hγ.hodgeStar 1
  refine ⟨_, selfDualPart_mem_closedSelfDualForms hh,
    α + (-1 : ℝ) ^ (4 * 2 + 1) • hodgeStar g o 1 γ, hα.add (hγ'.const_smul _), ?_⟩
  have hc : selfDualPart g o (codiff g o 2 γ) =
      selfDualPart g o (extDeriv (𝓡 4) ((-1 : ℝ) ^ (4 * 2 + 1) • hodgeStar g o 1 γ)) := by
    rw [codiff, map_smul, selfDualPart_hodgeStar, extDeriv_smul, map_smul]
  conv_lhs => rw [← selfDualPart_eq_of_isSelfDual hs, hsum]
  rw [extDeriv_add hα (hγ'.const_smul _), map_add, map_add, map_add, hc, add_assoc]
  rfl

end Manifold

end
