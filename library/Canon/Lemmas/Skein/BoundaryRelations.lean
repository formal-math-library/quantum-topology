/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# The boundary relations of stated skeins

The stated skein module is the largest quotient of the module of stated skeins without boundary
relations in which these relations hold.

## Main results

* `Skein.CoarseStatedSkein.existsUnique_comp_ofTangleSkein_iff`

See more: Lê, *Triangular decomposition of skein algebras*, Remark 2.1.
-/

open scoped Manifold ContDiff

namespace Skein.CoarseStatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (r : Rˣ)
  {N : Type*} [AddCommGroup N] [Module R N]

/-- **The stated skein module is the quotient by the boundary relations**: a linear map `φ` of the
module without these relations comes from the stated skein module, and from one map only, exactly
if trivial arcs and exchanged states have the values that the boundary relations ask for. -/
theorem existsUnique_comp_ofTangleSkein_iff (φ : CoarseStatedSkein o R (r ^ 2) →ₗ[R] N) :
    (∃! ψ : StatedSkein o R r →ₗ[R] N, ψ ∘ₗ StatedSkein.ofTangleSkein o R r = φ) ↔
      (∀ T T', StatedTangle.IsTrivialArcUnion o 1 (-1) T T' →
        φ (mk o R (r ^ 2) T') = ((r⁻¹ : Rˣ) : R) • φ (mk o R (r ^ 2) T)) ∧
      (∀ μ T T', StatedTangle.IsTrivialArcUnion o μ μ T T' → φ (mk o R (r ^ 2) T') = 0) ∧
      ∀ T₁ T₂ T₃, StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ →
        φ (mk o R (r ^ 2) T₁) = ((r ^ 4 : Rˣ) : R) • φ (mk o R (r ^ 2) T₂) +
          ((r⁻¹ : Rˣ) : R) • φ (mk o R (r ^ 2) T₃) := by
  constructor
  · rintro ⟨ψ, rfl, -⟩
    refine ⟨fun T T' h => ?_, fun μ T T' h => ?_, fun T₁ T₂ T₃ h => ?_⟩
    · exact (congrArg ψ (StatedSkein.mk_trivialArc h)).trans (map_smul ψ _ _)
    · refine (congrArg ψ (StatedSkein.mk_trivialArc_eq_zero (T := T) ?_)).trans (map_zero ψ)
      rcases Int.units_eq_one_or μ with rfl | rfl
      exacts [.inl h, .inr h]
    · refine (congrArg ψ (StatedSkein.mk_stateExchange h)).trans ?_
      rw [map_add, map_smul, map_smul]
      rfl
  · rintro ⟨h₁, h₂, h₃⟩
    let p : (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) →ₗ[R] CoarseStatedSkein o R (r ^ 2) :=
      (TangleSkein.relSubmodule o (I.boundary S) ℤˣ R (r ^ 2)).mkQ
    have hp : statedSkeinSubmodule o R r ≤ LinearMap.ker (φ ∘ₗ p) := by
      refine Submodule.span_le.2 ?_
      rintro x (((hx | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩)
      · have hx' : p x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)
        exact (congrArg φ hx').trans (map_zero φ)
      · refine (φ ∘ₗ p).map_sub _ _ |>.trans (sub_eq_zero.2 ?_)
        exact (h₁ T T' h).trans ((φ ∘ₗ p).map_smul _ _).symm
      · exact h.elim (h₂ 1 T T') (h₂ (-1) T T')
      · have key (x y z : StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) (a b : R) :
            (φ ∘ₗ p) (x - a • y - b • z) = φ (p x) - (a • φ (p y) + b • φ (p z)) := by
          simp [sub_sub]
        exact (key _ _ _ _ _).trans (sub_eq_zero.2 (h₃ T₁ T₂ T₃ h))
    refine ⟨(statedSkeinSubmodule o R r).liftQ _ hp, LinearMap.ext fun x => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rfl
    · refine LinearMap.ext fun x => ?_
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      exact LinearMap.congr_fun hψ (p y)

end Skein.CoarseStatedSkein
