/-
The signature of a closed four-manifold by self-dual and anti-self-dual harmonic forms.
-/
import Canon.Lemmas.Manifold.CechDeRham.Signature
import Canon.Lemmas.Manifold.HodgeDecomposition.Decomposition
import Canon.Lemmas.Manifold.SelfDualForms.Positive

/-!
# Harmonic two-forms and the signature

On a closed oriented Riemannian four-manifold the star is an involution of the harmonic two-forms,
and its eigenspaces are the closed self-dual and the closed anti-self-dual forms.  By the Hodge
decomposition they span the closed two-forms modulo exact ones, and the wedge pairing is positive
on the first and negative on the second, so the signature is the difference of their dimensions.

## Main definition

* `Manifold.closedAntiSelfDualForms g o`: the smooth closed anti-self-dual two-forms.

## Main results

* `Manifold.closedSelfDualForms_sup_closedAntiSelfDualForms`: they span the harmonic two-forms.
* `Manifold.finrank_harmonicForms_two`: the dimensions add up.
* `Manifold.exists_selfDual_add_antiSelfDual_add_exact`: every closed two-form decomposes.
* `Manifold.signature_eq_finrank_closedSelfDualForms_sub`: the signature.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x))
  (o : Orientation (𝓡 4) M)

/-- The smooth closed anti-self-dual two-forms. -/
def closedAntiSelfDualForms :
    Submodule ℝ ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (LinearMap.ker (extDerivLinear (𝓡 4) M 2)).map (smoothForms (𝓡 4) M 2).subtype ⊓
    LinearMap.ker (hodgeStar g o (k := 2) 2 + LinearMap.id)

theorem mem_closedAntiSelfDualForms_iff
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} :
    η ∈ closedAntiSelfDualForms g o ↔
      IsSmoothForm (𝓡 4) η ∧ IsAntiSelfDual g o η ∧ extDeriv (𝓡 4) η = 0 := by
  refine ⟨fun ⟨⟨z, hz, h⟩, hη⟩ => ?_, fun ⟨hs, hη, hd⟩ =>
    ⟨⟨⟨η, hs⟩, LinearMap.mem_ker.2 hd, rfl⟩, add_eq_zero_iff_eq_neg.2 hη⟩⟩
  subst h
  exact ⟨z.2, add_eq_zero_iff_eq_neg.1 (LinearMap.mem_ker.1 hη), LinearMap.mem_ker.1 hz⟩

/-- A closed self-dual two-form is harmonic. -/
theorem closedSelfDualForms_le_harmonicForms :
    closedSelfDualForms g o ≤ harmonicForms g o 2 := fun η hη => by
  obtain ⟨hs, hsd, hd⟩ := (mem_closedSelfDualForms_iff g o).1 hη
  exact mem_harmonicForms_of_hodgeStar_eq rfl hs hd hsd

/-- A closed anti-self-dual two-form is harmonic. -/
theorem closedAntiSelfDualForms_le_harmonicForms :
    closedAntiSelfDualForms g o ≤ harmonicForms g o 2 := fun η hη => by
  obtain ⟨hs, hasd, hd⟩ := (mem_closedAntiSelfDualForms_iff g o).1 hη
  refine ⟨hs, hd, ?_⟩
  have h : extDeriv (𝓡 4) (hodgeStar g o 2 η) = 0 := by
    rw [hasd, ← neg_one_smul ℝ η, extDeriv_smul, hd, smul_zero]
  exact h

/-- A two-form both self-dual and anti-self-dual vanishes. -/
theorem disjoint_closedSelfDualForms_closedAntiSelfDualForms :
    Disjoint (closedSelfDualForms g o) (closedAntiSelfDualForms g o) := by
  refine Submodule.disjoint_def.2 fun η hp hn => ?_
  have h := ((mem_closedSelfDualForms_iff g o).1 hp).2.1.symm.trans
    ((mem_closedAntiSelfDualForms_iff g o).1 hn).2.1
  have h2 : (2 : ℝ) • η = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **The harmonic two-forms are spanned by the closed self-dual and anti-self-dual forms.** -/
theorem closedSelfDualForms_sup_closedAntiSelfDualForms :
    closedSelfDualForms g o ⊔ closedAntiSelfDualForms g o = harmonicForms g o 2 := by
  refine le_antisymm (sup_le (closedSelfDualForms_le_harmonicForms g o)
    (closedAntiSelfDualForms_le_harmonicForms g o)) fun η hη => ?_
  obtain ⟨hs, hd, hd'⟩ := hη
  replace hd' : extDeriv (𝓡 4) (hodgeStar g o 2 η) = 0 := hd'
  have hss : hodgeStar g o 2 (hodgeStar g o (k := 2) 2 η) = η :=
    hodgeStar_hodgeStar_two_form_four g o finrank_euclideanSpace_fin η
  have hs' : IsSmoothForm (𝓡 4) (hodgeStar g o 2 η) := hs.hodgeStar 2
  refine Submodule.mem_sup.2 ⟨selfDualPart g o η, ?_, η - selfDualPart g o η, ?_,
    add_sub_cancel _ _⟩
  · refine (mem_closedSelfDualForms_iff g o).2 ⟨(hs.add hs').const_smul _, ?_, ?_⟩
    · simp only [IsSelfDual, selfDualPart, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_smul, map_add, hss]
      rw [add_comm]
    · simp only [selfDualPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        extDeriv_smul, extDeriv_add hs hs', hd, hd', add_zero, smul_zero]
  · have he : η - selfDualPart g o η = (2 : ℝ)⁻¹ • (η + (-1 : ℝ) • hodgeStar g o 2 η) := by
      simp only [selfDualPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
      module
    rw [he]
    refine (mem_closedAntiSelfDualForms_iff g o).2
      ⟨(hs.add (hs'.const_smul _)).const_smul _, ?_, ?_⟩
    · simp only [IsAntiSelfDual, map_smul, map_add, hss]
      module
    · rw [extDeriv_smul, extDeriv_add hs (hs'.const_smul _), extDeriv_smul, hd, hd', smul_zero,
        add_zero, smul_zero]

variable [T2Space M] [CompactSpace M]

/-- The closed self-dual forms of a closed manifold have finite dimension. -/
theorem finiteDimensional_closedSelfDualForms :
    FiniteDimensional ℝ (closedSelfDualForms g o) :=
  have := finiteDimensional_harmonicForms g o 2
  Submodule.finiteDimensional_of_le (closedSelfDualForms_le_harmonicForms g o)

/-- The closed anti-self-dual forms of a closed manifold have finite dimension. -/
theorem finiteDimensional_closedAntiSelfDualForms :
    FiniteDimensional ℝ (closedAntiSelfDualForms g o) :=
  have := finiteDimensional_harmonicForms g o 2
  Submodule.finiteDimensional_of_le (closedAntiSelfDualForms_le_harmonicForms g o)

/-- The dimension of the harmonic two-forms is the sum of those of the two eigenspaces. -/
theorem finrank_harmonicForms_two :
    finrank ℝ (harmonicForms g o 2) =
      finrank ℝ (closedSelfDualForms g o) + finrank ℝ (closedAntiSelfDualForms g o) := by
  have := finiteDimensional_closedSelfDualForms g o
  have := finiteDimensional_closedAntiSelfDualForms g o
  rw [← closedSelfDualForms_sup_closedAntiSelfDualForms g o,
    ← Submodule.finrank_sup_add_finrank_inf_eq,
    (disjoint_closedSelfDualForms_closedAntiSelfDualForms g o).eq_bot, finrank_bot, add_zero]

/-- **A closed two-form is the sum of a closed self-dual, a closed anti-self-dual and an exact
form.** -/
theorem exists_selfDual_add_antiSelfDual_add_exact
    {α : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hs : IsSmoothForm (𝓡 4) α)
    (hd : extDeriv (𝓡 4) α = 0) :
    ∃ a ∈ closedSelfDualForms g o, ∃ b ∈ closedAntiSelfDualForms g o,
      ∃ γ, IsSmoothForm (𝓡 4) γ ∧ α = a + b + extDeriv (𝓡 4) γ := by
  obtain ⟨h, hh, e, he, rfl⟩ := exists_harmonic_add_exact g o hs hd
  rw [← closedSelfDualForms_sup_closedAntiSelfDualForms g o, Submodule.mem_sup] at hh
  obtain ⟨a, ha, b, hb, rfl⟩ := hh
  obtain ⟨γ, rfl⟩ := he
  exact ⟨a, ha, b, hb, γ.1, γ.2, rfl⟩

/-- **The signature of a closed oriented four-manifold is the number of independent closed
self-dual two-forms less the number of independent closed anti-self-dual ones.** -/
theorem signature_eq_finrank_closedSelfDualForms_sub {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    [IsManifold (𝓡 4) 1 X]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡 4) x))
    (o : Orientation (𝓡 4) X) :
    signature 1 o = (finrank ℝ (closedSelfDualForms g o) : ℤ) -
      finrank ℝ (closedAntiSelfDualForms g o) := by
  have := finiteDimensional_closedSelfDualForms g o
  have := finiteDimensional_closedAntiSelfDualForms g o
  refine CechDeRham.signature_eq_finrank_sub_finrank o _ _ ?_ ?_ ?_ ?_
    fun α hs hd => exists_selfDual_add_antiSelfDual_add_exact g o hs hd
  · exact fun α hα => ⟨((mem_closedSelfDualForms_iff g o).1 hα).1,
      ((mem_closedSelfDualForms_iff g o).1 hα).2.2⟩
  · exact fun α hα => ⟨((mem_closedAntiSelfDualForms_iff g o).1 hα).1,
      ((mem_closedAntiSelfDualForms_iff g o).1 hα).2.2⟩
  · intro α hα h0
    obtain ⟨hs, hsd, -⟩ := (mem_closedSelfDualForms_iff g o).1 hα
    exact integral_wedgeForms_self_pos g o hs hsd h0
  · intro α hα h0
    obtain ⟨hs, hasd, -⟩ := (mem_closedAntiSelfDualForms_iff g o).1 hα
    exact integral_wedgeForms_self_neg g o hs hasd h0

end Manifold
