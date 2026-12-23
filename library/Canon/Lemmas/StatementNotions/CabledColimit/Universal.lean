/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.CabledColimit.Quotient

/-!
# The universal property of the colimit of the cables

The homologies of the cables `L(k⁺, k⁻)` with `k⁺ - k⁻ = α` form a directed system: the parallels
are permuted, and dotted annuli add a pair of them.

## Main result

* `Supplements.existsUnique_cabledColimit_hom`: the cabled Khovanov homology is its colimit.
-/

open scoped Manifold
open Metric Lasagna StatementNotions StatementNotions.CabledColimit

noncomputable section

namespace Supplements

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {α : Fin m → ℤ} {k : Type} [Field k]
  {K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}}

/-- **The cabled Khovanov homology is the colimit of the cables.**  Permutations of the parallels
and dotted annuli keep the classes `mk`, and compatible linear maps from the homologies of all
cables are one linear map on the classes. -/
theorem existsUnique_cabledColimit_hom :
    ((∀ (c : Multiplicity α) σ f, IsStrandPermutation K T σ f → ∀ d v,
        (mk c.1 c.2 d (f d v) : CabledColimit K T α) = mk c.1 c.2 d v) ∧
      ∀ (c : Multiplicity α) i φ, IsPairInsertion K T i φ → ∀ d v,
        (mk _ (c.addPair i).2 _ (φ d v) : CabledColimit K T α) = mk c.1 c.2 d v) ∧
    ∀ {M : Type*} [AddCommGroup M] [Module k M]
      (g : ∀ (c : Multiplicity α) (d : ℤ × ℤ), K.1.space (cable T c.1) d →ₗ[k] M),
      (∀ (c : Multiplicity α) σ f, IsStrandPermutation K T σ f → ∀ d v, g c d (f d v) = g c d v) →
      (∀ (c : Multiplicity α) i φ, IsPairInsertion K T i φ → ∀ d v,
        g (c.addPair i) _ (φ d v) = g c d v) →
      ∃! G : CabledColimit K T α →ₗ[k] M, ∀ c d v, G (mk c.1 c.2 d v) = g c d v := by
  refine ⟨⟨fun c σ f hf d v => (mk_eq_mk_of_relator rfl (.inl ⟨c, σ, f, hf, d, v, rfl⟩)).symm,
    fun c i φ hφ d v => (mk_eq_mk_of_relator (c' := c.addPair i) (v' := φ d v)
      (shiftedDegree_addPair c.1 d i).symm (.inr ⟨c, i, φ, hφ, d, v, rfl⟩)).symm⟩,
    fun {M} _ _ g h₁ h₂ => ?_⟩
  obtain ⟨e, he⟩ := exists_cabledColimit_equiv_quotient (K := K) (T := T) (α := α)
  let S : CableSum K.1 T α →ₗ[k] M := DirectSum.toModule k _ M fun q => g q.1 q.2
  have hS : ∀ c d v, S (cableClass K.1 T c d v) = g c d v := fun c d v =>
    DirectSum.toModule_lof (φ := fun q : Multiplicity α × (ℤ × ℤ) => g q.1 q.2) k (c, d) v
  have hR : Submodule.span k (relators K.1 T α (fun _ => IsStrandPermutation K T)
      fun _ => IsPairInsertion K T) ≤ LinearMap.ker S := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨c, σ, f, hf, d, v, rfl⟩ | ⟨c, i, φ, hφ, d, v, rfl⟩)
    · exact (map_sub S _ _).trans (sub_eq_zero.2 ((hS c d v).trans
        ((h₁ c σ f hf d v).symm.trans (hS c d _).symm)))
    · exact (map_sub S _ _).trans (sub_eq_zero.2 ((hS c d v).trans
        ((h₂ c i φ hφ d v).symm.trans (hS (c.addPair i) _ _).symm)))
  refine ⟨(Submodule.liftQ _ S hR).comp e.toLinearMap, fun c d v =>
    (congrArg (Submodule.liftQ _ S hR) (he c.1 c.2 d v)).trans (hS c d v), fun G hG => ?_⟩
  have h : G.comp e.symm.toLinearMap = Submodule.liftQ _ S hR :=
    Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun q => LinearMap.ext fun v =>
      (congrArg G ((e.symm_apply_eq).2 (he q.1.1 q.1.2 q.2 v).symm)).trans
        ((hG q.1 q.2 v).trans (hS q.1 q.2 v).symm))
  rw [← h, LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_toLinearMap, LinearMap.comp_id]

end Supplements

end
