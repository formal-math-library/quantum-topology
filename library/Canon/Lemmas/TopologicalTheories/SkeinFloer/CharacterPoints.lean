/-
A character ring of dimension at most the number of characters is reduced.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ReducedFiniteCharacters
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Algebraic.LinearIndependent

/-!
# Counting the points of the character scheme

The characters of a group are the complex points of its character scheme. Distinct points of an
algebra are linearly independent functionals, so a finite dimensional character ring whose dimension
is at most the number of characters has its points as a basis of the dual, and so no nilpotent.

## Main results

* `FarTopology.SkeinFloer.characterPointsEquiv`: the bijection.
* `FarTopology.SkeinFloer.isReduced_of_finrank_le_ncard`: the criterion.
-/

open CharacterVariety

namespace FarTopology.SkeinFloer

variable {G : Type*} [Group G]

/-- The points of the character scheme are the characters. -/
noncomputable def characterPointsEquiv :
    (CharRing ℂ G →ₐ[ℂ] ℂ) ≃ characterSet G :=
  Equiv.ofBijective
    (fun p => ⟨fun g => p (CharRing.tr ℂ G g), by
      obtain ⟨ρ, rfl⟩ := exists_charPoint_eq p
      exact ⟨ρ, funext fun g => (charPoint_tr ρ g).symm⟩⟩)
    ⟨fun p p' h => by
      refine AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ G) ?_
      rintro _ ⟨g, rfl⟩
      exact congrFun (congrArg Subtype.val h) g,
    fun ⟨_, ρ, rfl⟩ => ⟨charPoint ρ, Subtype.ext (funext (charPoint_tr ρ))⟩⟩

/-- There are as many points as characters. -/
theorem natCard_charRing_points :
    Nat.card (CharRing ℂ G →ₐ[ℂ] ℂ) = (characterSet G).ncard := by
  rw [Nat.card_congr characterPointsEquiv, Nat.card_coe_set_eq]

/-- **The criterion for reducedness.** -/
theorem isReduced_of_finrank_le_ncard [FiniteDimensional ℂ (CharRing ℂ G)]
    (h : Module.finrank ℂ (CharRing ℂ G) ≤ (characterSet G).ncard) :
    IsReduced (CharRing ℂ G) ∧ Finite (CharRing ℂ G →ₐ[ℂ] ℂ) := by
  have hli := linearIndependent_algHom_toLinearMap ℂ (CharRing ℂ G) ℂ
  have hfin : Finite (CharRing ℂ G →ₐ[ℂ] ℂ) := hli.finite
  have := Fintype.ofFinite (CharRing ℂ G →ₐ[ℂ] ℂ)
  rw [← natCard_charRing_points, Nat.card_eq_fintype_card] at h
  have hspan : Submodule.span ℂ (Set.range
      (AlgHom.toLinearMap : (CharRing ℂ G →ₐ[ℂ] ℂ) → CharRing ℂ G →ₗ[ℂ] ℂ)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hle := hli.fintype_card_le_finrank
    rw [finrank_span_eq_card hli, Subspace.dual_finrank_eq] at *
    omega
  refine ⟨⟨fun a ha => ?_⟩, hfin⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℂ a).1 fun φ => ?_
  have hφ : φ ∈ Submodule.span ℂ (Set.range
      (AlgHom.toLinearMap : (CharRing ℂ G →ₐ[ℂ] ℂ) → CharRing ℂ G →ₗ[ℂ] ℂ)) :=
    hspan ▸ Submodule.mem_top
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact (ha.map p).eq_zero
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

end FarTopology.SkeinFloer
