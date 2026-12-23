/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonStrip.Standing
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Lemmas.Skein.Wall.Lengthwise

/-!
# Standing triples of the strip under an interior diffeotopy

An interior diffeotopy of the thickened strip moves a stated tangle through an isotopy, and it
carries parametrisations of the members of a skein triple which are standing upward in a ball to
parametrisations which are standing upward in the image of the ball.

## Main statements

* `Skein.Bigon.isotopicB_ofParam_comp_diffeotopy`: the stated tangle of a parametrisation is
  isotopic to the stated tangle of its image under an interior diffeotopy.
* `Skein.Bigon.IsStandingTriple.comp_diffeotopy`: a standing triple is carried to a standing
  triple.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

namespace Skein

namespace Bigon

/-- The stated tangle of a parametrisation of a tangle of the strip is isotopic to the stated
tangle of its image under an interior diffeotopy of the thickened strip. -/
theorem isotopicB_ofParam_comp_diffeotopy
    {Θ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hΘ : IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Θ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (σ : Fin m → Bool → ℤˣ) :
    (StatedTangle.ofParam hc σ).IsotopicB
      (StatedTangle.ofParam (hc.comp_diffeotopy hΘ ⟨zero_le_one, le_rfl⟩) σ) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨n, m, fun u i => Θ u ∘ c i, fun u j => Θ u ∘ a j, σ,
    hΘ.isSmoothBandDeformation_comp hc.1, fun u hu => hc.comp_diffeotopy hΘ hu, ?_, rfl⟩
  refine Prod.ext ?_ ?_
  · show bandSystemSet c a = bandSystemSet (fun i => Θ 0 ∘ c i) (fun j => Θ 0 ∘ a j)
    rw [TangleStack.bandSystemSet_comp, hΘ.zero, image_id]
  · show bandEnds a σ = bandEnds (fun j => Θ 0 ∘ a j) σ
    rw [hc.bandEnds_comp_diffeotopy hΘ h01]

/-- An interior diffeotopy of the thickened strip carries parametrisations of the members of a
skein triple which are standing upward in the ball `φ` to parametrisations which are standing
upward in the ball `Θ 1 ∘ φ`. -/
theorem IsStandingTriple.comp_diffeotopy
    {Θ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hΘ : IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Θ)
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {n m : Fin 3 → ℕ} {c : ∀ k, Fin (n k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : ∀ k, Fin (m k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : ∀ k, Fin (m k) → Bool → ℤˣ}
    (hc : ∀ k, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c k) (a k))
    (h : IsStandingTriple φ c a σ) :
    IsStandingTriple (Θ 1 ∘ φ) (fun k i => Θ 1 ∘ c k i) (fun k j => Θ 1 ∘ a k j) σ := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinj : Function.Injective (Θ 1) := hΘ.injective 1 h11
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  -- the image of the ball, and membership in it
  have hball : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), (Θ 1 ∘ φ) '' A = Θ 1 '' (φ '' A) :=
    fun A => image_comp _ _ _
  have hmem : ∀ y, Θ 1 y ∈ (Θ 1 ∘ φ) '' standardBall ↔ y ∈ φ '' standardBall := fun y => by
    rw [hball, hinj.mem_set_image]
  -- the bands and the cores of the image
  have helim : ∀ k (x : Fin (n k) ⊕ Fin (m k)) (p : ℝ × ℝ),
      Sum.elim (fun i => Θ 1 ∘ c k i) (fun j => Θ 1 ∘ a k j) x p =
        Θ 1 (Sum.elim (c k) (a k) x p) := by
    intro k x p
    cases x <;> rfl
  have hcore : ∀ k (x : Fin (n k) ⊕ Fin (m k)) (s : ℝ),
      core (fun i => Θ 1 ∘ c k i) (fun j => Θ 1 ∘ a k j) x s = Θ 1 (core (c k) (a k) x s) :=
    fun k x s => core_comp (Θ 1) (c k) (a k) x s
  refine ⟨fun k => ?_, ?_, ?_, fun k x s hs t ht hmem' t' ht' => ?_,
    fun k l x s hs hnot hbd => ?_, fun k x s hs hin => ?_, fun k => ?_, fun k => ?_⟩
  · rw [TangleStack.bandSystemSet_comp, hball, hball, ← image_inter hinj, h1 k]
  · rcases h2 with ⟨i, t₀, v, e, hv, he, hh⟩ | ⟨j, t₀, v, e, hv, he, hh⟩
    · exact Or.inl ⟨i, t₀, v, e, hv, he, fun t ht s hs => congrArg (Θ 1) (hh t ht s hs)⟩
    · exact Or.inr ⟨j, t₀, v, e, hv, he, fun t ht s hs =>
        ⟨(hh t ht s hs).1, (hh t ht s hs).2.1, congrArg (Θ 1) (hh t ht s hs).2.2⟩⟩
  · rcases h3 with ⟨i, t₀, v, e, hv, he, hh⟩ | ⟨j, t₀, v, e, hv, he, hh⟩
    · exact Or.inl ⟨i, t₀, v, e, hv, he, fun t ht s hs => congrArg (Θ 1) (hh t ht s hs)⟩
    · exact Or.inr ⟨j, t₀, v, e, hv, he, fun t ht s hs =>
        ⟨(hh t ht s hs).1, (hh t ht s hs).2.1, congrArg (Θ 1) (hh t ht s hs).2.2⟩⟩
  · rw [helim, hmem] at hmem' ⊢
    exact h4 k x s hs t ht hmem' t' ht'
  · rw [hcore] at hnot hbd
    rw [hmem] at hnot
    refine (h5 k l x s hs hnot fun hX => hbd ?_).comp_left (Θ 1)
    have hb : core (c k) (a k) x s ∈
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨hX, mem_univ _⟩
    have hb' := (hΘ.apply_mem_boundary_iff h11).2 hb
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb'
    exact hb'.1
  · rw [hcore, hmem] at hin
    obtain ⟨q, hq, hq2, hqt⟩ := h6 k x s hs hin
    refine ⟨q, hq, hq2, fun t ht => ?_⟩
    rw [helim, hqt t ht]
    rfl
  · rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp, hball,
      ← image_sdiff hinj, ← image_sdiff hinj, h7 k]
  · rw [(hc 0).bandEnds_comp_diffeotopy hΘ h11 (σ 0), (hc k).bandEnds_comp_diffeotopy hΘ h11 (σ k)]
    exact h8 k

end Bigon

end Skein
