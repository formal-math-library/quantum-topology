import Canon.Lemmas.Manifold.FlatTorusTwoForm
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Manifold.HodgeStar.Sanity
import Canon.Manifold.SelfDual

/-!
# Tests for self-dual two-forms

In dimension four the self-dual part is the projection onto self-dual forms along anti-self-dual
ones, a two-form is self-dual exactly when in an oriented orthonormal basis it takes equal values
on the pairs `01, 23`, on `02, 31` and on `03, 12`, and a change of orientation exchanges the two
kinds.  On the flat four-torus, a compact example, `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` is self-dual and
`dx₀ ∧ dx₁` is neither; in dimension three only zero is self-dual.
-/

namespace Manifold

open Module
open scoped Manifold ContDiff Bundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Orientation I M}
  {β γ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V}

/-- Outside dimension four only zero is self-dual or anti-self-dual. -/
theorem isSelfDual_iff_eq_zero_of_ne (h : finrank ℝ E ≠ 4) :
    (IsSelfDual g o β ↔ β = 0) ∧ (IsAntiSelfDual g o β ↔ β = 0) := by
  have h2 : hodgeStar g o 2 β = 0 := hodgeStar_of_ne g o (by omega) β
  simp only [IsSelfDual, IsAntiSelfDual, h2, zero_eq_neg]
  exact ⟨eq_comm, trivial⟩

/-- Reversing the orientation exchanges self-dual and anti-self-dual forms. -/
theorem isSelfDual_neg_orientation_iff :
    (IsSelfDual g (-o) β ↔ IsAntiSelfDual g o β) ∧
      (IsAntiSelfDual g (-o) β ↔ IsSelfDual g o β) := by
  simp only [IsSelfDual, IsAntiSelfDual, hodgeStar_neg_orientation, neg_eq_iff_eq_neg, neg_neg,
    and_self]

/-- A form which is self-dual and anti-self-dual is zero. -/
theorem IsSelfDual.eq_zero_of_isAntiSelfDual (h : IsSelfDual g o β)
    (h' : IsAntiSelfDual g o β) : β = 0 := by
  have h2 : β + β = 0 := eq_neg_iff_add_eq_zero.mp (h.symm.trans h')
  rw [← two_smul ℝ β] at h2
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- A self-dual form is its own self-dual part. -/
theorem IsSelfDual.selfDualPart_eq (h : IsSelfDual g o β) : selfDualPart g o β = β := by
  simp only [selfDualPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [h, ← two_smul ℝ β, smul_smul]
  norm_num

/-- The self-dual part of an anti-self-dual form is zero. -/
theorem IsAntiSelfDual.selfDualPart_eq_zero (h : IsAntiSelfDual g o β) :
    selfDualPart g o β = 0 := by
  simp only [selfDualPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [h, add_neg_cancel, smul_zero]

variable (h4 : finrank ℝ E = 4)

include h4 in
/-- In dimension four the self-dual part is self-dual, the rest is anti-self-dual, and the part
is the only self-dual form with that property. -/
theorem existsUnique_selfDual_decomposition :
    IsSelfDual g o (selfDualPart g o β) ∧ IsAntiSelfDual g o (β - selfDualPart g o β) ∧
      ∀ γ, IsSelfDual g o γ → IsAntiSelfDual g o (β - γ) → γ = selfDualPart g o β := by
  have hh := hodgeStar_hodgeStar_two_form_four g o h4 β
  refine ⟨?_, ?_, fun γ hγ hγ' => ?_⟩
  · simp only [IsSelfDual, selfDualPart, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, hh]
    rw [add_comm]
  · simp only [IsAntiSelfDual, selfDualPart, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, map_sub, hh]
    module
  · have e : selfDualPart g o β = selfDualPart g o γ + selfDualPart g o (β - γ) := by
      rw [← map_add]
      congr 1
      abel
    rw [e, hγ.selfDualPart_eq, hγ'.selfDualPart_eq_zero, add_zero]

include h4 in
/-- In a positively oriented orthonormal basis a form is self-dual at a point exactly when its
values on the pairs `01`, `02`, `03` are those on `23`, `31`, `12`. -/
theorem IsSelfDual.apply_eq (h : IsSelfDual g o β) (x : M)
    (B : Basis (Fin 4) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (ho : (B.reindex (finCongr h4.symm)).orientation = o.toFun x) :
    β x ![B 0, B 1] = β x ![B 2, B 3] ∧ β x ![B 0, B 2] = β x ![B 3, B 1] ∧
      β x ![B 0, B 3] = β x ![B 1, B 2] :=
  (hodgeStar_two_form_eq_self_iff g o h4 B hB ho β).mp (congrFun h x)

include h4 in
/-- The value of the self-dual part on the first two vectors of a positively oriented orthonormal
basis is the mean of the values of the form on the pairs `01` and `23`. -/
theorem selfDualPart_apply (x : M) (B : Basis (Fin 4) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (ho : (B.reindex (finCongr h4.symm)).orientation = o.toFun x) :
    selfDualPart g o β x ![B 0, B 1] = (2 : ℝ)⁻¹ • (β x ![B 0, B 1] + β x ![B 2, B 3]) := by
  obtain ⟨⟨-, a2⟩, -⟩ := hodgeStar_two_form_four_values g o h4 B hB ho β
  rw [← a2]
  rfl

end General

/-! ### The flat four-torus -/

namespace FlatTorus

/-- On the flat four-torus `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` is self-dual and nonzero. -/
theorem isSelfDual_coordTwoForm_add :
    IsSelfDual (metric 4) (orientation 4) (coordTwoForm 0 1 + coordTwoForm 2 3) ∧
      coordTwoForm 0 1 + coordTwoForm 2 3 ≠ 0 := by
  obtain ⟨h, h'⟩ := hodgeStar_coordTwoForm
  refine ⟨?_, fun e => coordTwoForm_ne.2 (eq_neg_of_add_eq_zero_right e)⟩
  rw [IsSelfDual, map_add, h, h', add_comm]

/-- On the flat four-torus `dx₀ ∧ dx₁ - dx₂ ∧ dx₃` is anti-self-dual and nonzero. -/
theorem isAntiSelfDual_coordTwoForm_sub :
    IsAntiSelfDual (metric 4) (orientation 4) (coordTwoForm 0 1 - coordTwoForm 2 3) ∧
      coordTwoForm 0 1 - coordTwoForm 2 3 ≠ 0 := by
  obtain ⟨h, h'⟩ := hodgeStar_coordTwoForm
  refine ⟨?_, fun e => coordTwoForm_ne.1 (sub_eq_zero.mp e).symm⟩
  rw [IsAntiSelfDual, map_sub, h, h', neg_sub]

/-- On the flat four-torus `dx₀ ∧ dx₁` is neither self-dual nor anti-self-dual. -/
theorem not_isSelfDual_coordTwoForm :
    ¬IsSelfDual (metric 4) (orientation 4) (coordTwoForm 0 1) ∧
      ¬IsAntiSelfDual (metric 4) (orientation 4) (coordTwoForm 0 1) := by
  obtain ⟨h, -⟩ := hodgeStar_coordTwoForm
  exact ⟨fun e => coordTwoForm_ne.1 (h.symm.trans e), fun e => coordTwoForm_ne.2 (h.symm.trans e)⟩

/-- On the flat four-torus the self-dual part of `dx₀ ∧ dx₁` is half of
`dx₀ ∧ dx₁ + dx₂ ∧ dx₃`. -/
theorem selfDualPart_coordTwoForm :
    selfDualPart (metric 4) (orientation 4) (coordTwoForm 0 1) =
      (2 : ℝ)⁻¹ • (coordTwoForm 0 1 + coordTwoForm 2 3) := by
  rw [← hodgeStar_coordTwoForm.1]
  rfl

end FlatTorus

end Manifold
