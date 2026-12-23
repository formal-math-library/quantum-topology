/-
Squeezing a collar of the boundary of a compact manifold.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.CollarRestriction

/-!
# Squeezing a collar

A compact topological manifold with boundary has a deformation which fixes the boundary, does not
increase the height in a collar, and carries the lower half of the collar to the boundary.

## Main definitions

* `TopManifold.IsCollarSqueeze Y ρ G`: the deformation `G` squeezes the heights `ρ ≤ 1 / 2` to `Y`.

## Main results

* `TopManifold.exists_isCollarSqueeze`.
-/

open Set Topology
open scoped unitInterval

namespace TopManifold

/-- The deformation `G` of the space fixes the set `Y`, on which the height `ρ` vanishes, does not
increase the height, and ends with the part of height at most one half in `Y`. -/
structure IsCollarSqueeze {X : Type*} [TopologicalSpace X] (Y : Set X) (ρ : C(X, ℝ))
    (G : C(I × X, X)) : Prop where
  /-- The height is not negative. -/
  nonneg : ∀ x, 0 ≤ ρ x
  /-- The height vanishes on the set. -/
  eq_zero : ∀ x ∈ Y, ρ x = 0
  /-- The deformation starts at the identity. -/
  start : ∀ x, G (0, x) = x
  /-- The deformation fixes the set. -/
  fixed : ∀ s, ∀ x ∈ Y, G (s, x) = x
  /-- The deformation does not increase the height. -/
  height_le : ∀ s x, ρ (G (s, x)) ≤ ρ x
  /-- The deformation ends with the lower half of the collar in the set. -/
  end_mem : ∀ x, ρ x ≤ 1 / 2 → G (1, x) ∈ Y

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- The height in a collar extends to the space by the height one. -/
theorem exists_collarHeight {Y : Set X} {k : C(Y × I, X)} (hk : IsClosedEmbedding k)
    (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) :
    ∃ ρ : C(X, ℝ), (∀ p, ρ (k p) = p.2) ∧ ∀ x ∉ range k, ρ x = 1 := by
  classical
  set F : X → ℝ := Function.extend k (fun p => (p.2 : ℝ)) fun _ => 1 with hF
  have hFk : ∀ p, F (k p) = p.2 := hk.injective.extend_apply _ _
  have hFout : ∀ x ∉ range k, F x = 1 := fun x hx => Function.extend_apply' _ _ _ hx
  have h1 : ContinuousOn F (range k) := by
    rw [← image_univ, hk.isInducing.continuousOn_image_iff, continuousOn_univ]
    exact (continuous_subtype_val.comp continuous_snd).congr fun p => (hFk p).symm
  have h2 : ContinuousOn F (k '' {p | (p.2 : ℝ) < 1})ᶜ := by
    refine (continuousOn_const (c := (1 : ℝ))).congr fun x hx => ?_
    by_cases hxr : x ∈ range k
    · obtain ⟨p, rfl⟩ := hxr
      exact (hFk p).trans (le_antisymm p.2.2.2 (not_lt.1 fun h => hx ⟨p, h, rfl⟩))
    · exact hFout x hxr
  refine ⟨⟨F, continuousOn_univ.1 ((h1.union_of_isClosed h2 hk.isClosed_range
    hop.isClosed_compl).mono fun x _ => ?_)⟩, hFk, hFout⟩
  exact (em (x ∈ k '' {p | (p.2 : ℝ) < 1})).imp (fun h => image_subset_range _ _ h) id

/-- **A compact manifold has a deformation squeezing a collar to the boundary.** -/
theorem exists_isCollarSqueeze [CompactSpace X] (hX : IsTopologicalManifold n X) :
    ∃ (ρ : C(X, ℝ)) (G : C(I × X, X)), IsCollarSqueeze (boundary n X) ρ G := by
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_boundaryCollar hX
  obtain ⟨ρ, hρk, hρ⟩ := exists_collarHeight hk hop
  let φ : C(I × I, I) := ⟨fun p => ⟨max 0 (p.1 - p.2 * (1 - p.1)), le_max_left _ _,
    max_le zero_le_one (by nlinarith [p.1.2.2, p.2.2.1])⟩, by fun_prop⟩
  have hφ : ∀ {τ s τ' : I}, max 0 ((τ : ℝ) - s * (1 - τ)) = τ' → φ (τ, s) = τ' :=
    fun h => Subtype.ext h
  obtain ⟨G, hGk, hG⟩ := exists_collarPush_map hk hop φ fun s => hφ (by simp)
  refine ⟨ρ, G.comp ⟨Prod.swap, continuous_swap⟩, fun x => ?_, fun x hx => ?_, fun x => ?_,
    fun s x hx => ?_, fun s x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ range k
    · obtain ⟨p, rfl⟩ := hx
      exact (hρk p).symm ▸ p.2.2.1
    · exact (hρ x hx).symm ▸ zero_le_one
  · exact (congrArg ρ (hk0 ⟨x, hx⟩)).symm.trans (hρk (⟨x, hx⟩, 0))
  · show G (x, 0) = x
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      rw [hGk, hφ (τ' := τ) (by simpa using τ.2.1)]
    · exact hG x hx 0
  · show G (x, s) = x
    have h1 := hGk ⟨x, hx⟩ 0 s
    rwa [hφ (τ' := 0) (by simpa using s.2.1), hk0] at h1
  · show ρ (G (x, s)) ≤ ρ x
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      rw [hGk, hρk, hρk]
      exact max_le τ.2.1 (by nlinarith [τ.2.2, s.2.1])
    · rw [hG x hx]
  · show G (x, 1) ∈ boundary n X
    by_cases hxk : x ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hxk
      rw [hρk] at hx
      rw [hGk, hφ (τ' := 0) (max_eq_left (by
        show (τ : ℝ) - 1 * (1 - τ) ≤ 0
        linarith [show (τ : ℝ) ≤ 1 / 2 from hx])), hk0]
      exact q.2
    · rw [hρ x hxk] at hx
      norm_num at hx

end TopManifold
