/-
A relative cocycle from local primitives on two open sets.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Relative cocycles from local primitives

Let two open sets `A` and `B` cover a space and let `S` be a subset.  One-cochains `α` and `β`
with `δα = 0` on `S ∩ A`, `δβ = 0` on `S ∩ B` and `δα = δβ` on `A ∩ B` are the local primitives of
a two-cocycle relative to `S`.

## Main results

* `AlgebraicTopology.exists_relativeCocycle_of_primitives`.
-/

open Set

noncomputable section

namespace AlgebraicTopology

universe u v w

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {K : Type v} [AddCommGroup K] [Module R K] {S A B : Set X}

/-- **A relative cocycle from local primitives.**  Two one-cochains with closed difference on
`A ∩ B`, the one closed on `S ∩ A` and the other on `S ∩ B`, are the local primitives on `A` and on
`B` of a cocycle relative to `S`. -/
theorem exists_relativeCocycle_of_primitives (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) {α β : singularCochain X K 1}
    (hα : IsVanishingOn (singularCoboundary R X K 1 α) (S ∩ A))
    (hβ : IsVanishingOn (singularCoboundary R X K 1 β) (S ∩ B))
    (hγ : IsVanishingOn (singularCoboundary R X K 1 (α - β)) (A ∩ B)) :
    ∃ φ : relativeCocycles R X K S (1 + 1),
      IsVanishingOn (φ.1 - singularCoboundary R X K 1 α) A ∧
      IsVanishingOn (φ.1 - singularCoboundary R X K 1 β) B := by
  classical
  -- a cochain which is `δα` on `A` and `δβ` on `B`
  let φ₀ : singularCochain X K (1 + 1) := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ A then singularCoboundary R X K 1 α σ
    else singularCoboundary R X K 1 β σ
  have hφA : IsVanishingOn (φ₀ - singularCoboundary R X K 1 α) A := fun σ hσ => by
    show φ₀ σ - _ = 0
    rw [show φ₀ σ = _ from if_pos hσ, sub_self]
  have hφB : IsVanishingOn (φ₀ - singularCoboundary R X K 1 β) B := fun σ hσ => by
    show φ₀ σ - _ = 0
    by_cases h : ∀ t, SingularSimplex.toMap σ t ∈ A
    · rw [show φ₀ σ = _ from if_pos h, ← Pi.sub_apply, ← map_sub]
      exact hγ σ fun t => ⟨h t, hσ t⟩
    · rw [show φ₀ σ = _ from if_neg h, sub_self]
  have hd : ∀ (T : Set X) (θ : singularCochain X K 1),
      IsVanishingOn (φ₀ - singularCoboundary R X K 1 θ) T →
        IsVanishingOn (singularCoboundary R X K (1 + 1) φ₀) T := fun T θ h => by
    have h1 := h.singularCoboundary R
    rwa [map_sub, singularCoboundary_sq_apply, sub_zero] at h1
  obtain ⟨Ψ, hΨd, hΨA, hΨB⟩ :=
    exists_isVanishingOn_coboundary_union hA hB φ₀ (hd A α hφA) (hd B β hφB)
  rw [hAB, isVanishingOn_univ_iff] at hΨd
  have hΨA' : IsVanishingOn (Ψ - singularCoboundary R X K 1 α) A := by
    rw [← sub_add_sub_cancel Ψ φ₀]
    exact hΨA.add hφA
  have hΨB' : IsVanishingOn (Ψ - singularCoboundary R X K 1 β) B := by
    rw [← sub_add_sub_cancel Ψ φ₀]
    exact hΨB.add hφB
  -- remove what is left of it on `S`
  have hSA : IsVanishingOn Ψ (S ∩ A) := by
    rw [← sub_add_cancel Ψ (singularCoboundary R X K 1 α)]
    exact (hΨA'.mono inter_subset_right).add hα
  have hSB : IsVanishingOn Ψ (S ∩ B) := by
    rw [← sub_add_cancel Ψ (singularCoboundary R X K 1 β)]
    exact (hΨB'.mono inter_subset_right).add hβ
  have hcov : S ∩ A ∪ S ∩ B = S := by rw [← inter_union_distrib_left, hAB, inter_univ]
  have hopen : ∀ T : Set X, IsOpen T →
      IsOpen (Subtype.val ⁻¹' (S ∩ T) : Set ↥(S ∩ A ∪ S ∩ B)) := fun T hT => by
    rw [show (Subtype.val ⁻¹' (S ∩ T) : Set ↥(S ∩ A ∪ S ∩ B)) = Subtype.val ⁻¹' T from
      Set.ext fun x => and_iff_right (hcov.le x.2)]
    exact hT.preimage continuous_subtype_val
  obtain ⟨ζ, hζA, hζB, hζ⟩ := exists_isVanishingOn_sub_coboundary_union_of_isOpen_preimage
    (R := R) (hopen A hA) (hopen B hB) Ψ hSA hSB (by
      rw [hΨd]
      exact isVanishingOn_zero _ _)
  rw [hcov] at hζ
  let ζ' : singularCochain X K 1 := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ S then ζ σ else 0
  have hT : ∀ T : Set X, IsVanishingOn ζ (S ∩ T) → IsVanishingOn ζ' T := fun T h σ hσ => by
    by_cases hS : ∀ t, SingularSimplex.toMap σ t ∈ S
    · rw [show ζ' σ = ζ σ from if_pos hS]
      exact h σ fun t => ⟨hS t, hσ t⟩
    · exact if_neg hS
  have hζ' : IsVanishingOn (ζ' - ζ) S := fun σ hσ => by
    show ζ' σ - ζ σ = 0
    rw [show ζ' σ = ζ σ from if_pos hσ, sub_self]
  have hrel : Ψ - singularCoboundary R X K 1 ζ' ∈ relativeCocycles R X K S (1 + 1) := by
    refine ⟨mem_relativeCochains_iff_forall.2 ?_, mem_singularCocycles_iff.2 ?_⟩
    · rw [show Ψ - singularCoboundary R X K 1 ζ' = Ψ - singularCoboundary R X K 1 ζ -
        singularCoboundary R X K 1 (ζ' - ζ) by rw [map_sub]; abel]
      exact hζ.sub (hζ'.singularCoboundary R)
    · rw [map_sub, hΨd, singularCoboundary_sq_apply, sub_zero]
  refine ⟨⟨_, hrel⟩, ?_, ?_⟩
  · rw [sub_right_comm]
    exact hΨA'.sub ((hT A hζA).singularCoboundary R)
  · rw [sub_right_comm]
    exact hΨB'.sub ((hT B hζB).singularCoboundary R)

end AlgebraicTopology

end
