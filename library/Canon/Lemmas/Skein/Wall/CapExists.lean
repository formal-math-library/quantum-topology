/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.Wall.CapSurgery
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# The tangle with a cap in place of two strands at the boundary

In the picture of an exchange of states at the boundary (`Skein.StatedTangle.IsStateExchange`)
the third tangle is the first one with the two standard strands replaced by the standard cap,
the two ends of the strands, with their states, being dropped.  This file shows that this third
tangle exists: a stated tangle which in a chart at the boundary is the two standard strands
gives, by the surgery at the cap, a stated tangle with the standard cap there, with the same
bands outside the half-ball of the chart and the states of the other ends.

## Main statements

* `Skein.StatedTangle.exists_endCap_of_endStrands`: the tangle with the cap exists.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.StatedTangle

open KRel RibbonSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- **The tangle with a cap in place of two strands exists.**  Let the stated tangle `T` be,
inside the image of the standard half-ball under the chart `ψ` at the boundary and the change of
heights `f`, the two standard strands, and let `e` be the state of its other ends: the state of
`T` is `e` with two labels on the ends of the strands, and no point of `e` lies in the
half-ball.  Then there is a stated tangle with the bands of `T` outside the half-ball, the
standard cap inside it, and the state `e`. -/
theorem exists_endCap_of_endStrands [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {L : Type*} {T : StatedTangle I (I.boundary S) L}
    {e : L → Set (S × ℝ)}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall))
    (he : ∃ μ ν : L, T.1.2 =
      addEnds e (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν)
    (hout : ∀ l, Disjoint (e l) (Prod.map ψ f '' standardHalfBall)) :
    ∃ C : StatedTangle I (I.boundary S) L,
      C.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
      C.1.2 = e := by
  obtain ⟨μ, ν, he⟩ := he
  obtain ⟨n, m, c, a, σ, ju, jl, eu, el, μu, μl, h, rfl⟩ :=
    exists_param_standard_strands hψ hf hT
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hη : ∀ η : Bool, (if η then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro η
    cases η <;> simp
  obtain ⟨q, hq, hq', hq0, hq1⟩ := exists_capParam (div_pos hμu hμ)
    ((div_le_one hμ).2 (by linarith)) (div_pos hμl hμ) ((div_le_one hμ).2 (by linarith))
  -- the set of the new tangle
  have hcap : Prod.map ψ f '' (endCap ∩ standardHalfBall) ⊆ Prod.map ψ f '' standardHalfBall :=
    image_mono inter_subset_right
  have h₃ : (bandSystemSet c a \ Prod.map ψ f '' standardHalfBall ∪
      Prod.map ψ f '' (endCap ∩ standardHalfBall)) ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall) := by
    ext y
    constructor
    · rintro ⟨hy | hy, hyB⟩
      · exact absurd hyB hy.2
      · exact hy
    · exact fun hy => ⟨Or.inr hy, hcap hy⟩
  have hdiff : bandSystemSet c a \ Prod.map ψ f '' standardHalfBall =
      (bandSystemSet c a \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (endCap ∩ standardHalfBall)) \ Prod.map ψ f '' standardHalfBall := by
    ext y
    constructor
    · exact fun hy => ⟨Or.inl hy, hy.2⟩
    · rintro ⟨hy | hy, hyB⟩
      · exact hy
      · exact absurd (hcap hy) hyB
  obtain ⟨n₃, m₃, c₃, a₃, hp₃, hset, hend, hend', -, -, -⟩ :=
    h.exists_isTangleParam_of_isPieceSystem hq' hq0 hq1
      (h.isPieceSystem_capPieceMap hq hq' hq0 hq1)
      (h.iUnion_image_capPieceMap hq hq' hq0 hq1 h₃ hdiff)
  choose J₀ N₀ hJu hJl hJ using hend
  refine ⟨ofParam hp₃ fun j η => σ (J₀ j η) (N₀ j η), hset, ?_⟩
  -- the two ends of the strands
  have hUeq : ∀ s ∈ Icc (-1 : ℝ) 1,
      a ju (if eu then 1 else 0, s) = upperStrand ψ f (0, s) := by
    intro s hs
    have h1 := h.upper 0 ⟨le_rfl, by positivity⟩ s hs
    rw [mul_zero] at h1
    rw [← h1]
    cases eu <;> simp
  have hLeq : ∀ s ∈ Icc (-1 : ℝ) 1,
      a jl (if el then 1 else 0, s) = lowerStrand ψ f (0, s) := by
    intro s hs
    have h1 := h.lower 0 ⟨le_rfl, by positivity⟩ s hs
    rw [mul_zero] at h1
    rw [← h1]
    cases el <;> simp
  have hU : ∀ s ∈ Icc (-1 : ℝ) 1,
      a ju (if eu then 1 else 0, s) ∈ Prod.map ψ f '' upperEnd := by
    intro s hs
    rw [image_upperEnd_eq_upperStrand]
    exact ⟨s, hs, (hUeq s hs).symm⟩
  have hL : ∀ s ∈ Icc (-1 : ℝ) 1,
      a jl (if el then 1 else 0, s) ∈ Prod.map ψ f '' lowerEnd := by
    intro s hs
    rw [image_lowerEnd_eq_lowerStrand]
    exact ⟨s, hs, (hLeq s hs).symm⟩
  have hU' : ∀ y ∈ Prod.map ψ f '' upperEnd, ∃ s ∈ Icc (-1 : ℝ) 1,
      a ju (if eu then 1 else 0, s) = y := by
    intro y hy
    rw [image_upperEnd_eq_upperStrand] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    exact ⟨s, hs, hUeq s hs⟩
  have hL' : ∀ y ∈ Prod.map ψ f '' lowerEnd, ∃ s ∈ Icc (-1 : ℝ) 1,
      a jl (if el then 1 else 0, s) = y := by
    intro y hy
    rw [image_lowerEnd_eq_lowerStrand] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    exact ⟨s, hs, hLeq s hs⟩
  -- two ends of rectangles with a common point are equal
  have huniq : ∀ (j₁ j₀ : Fin m) (η₁ η₀ : Bool) (s₁ s₀ : ℝ), s₁ ∈ Icc (-1 : ℝ) 1 →
      s₀ ∈ Icc (-1 : ℝ) 1 →
      a j₁ (if η₁ then 1 else 0, s₁) = a j₀ (if η₀ then 1 else 0, s₀) → (j₁, η₁) = (j₀, η₀) := by
    intro j₁ j₀ η₁ η₀ s₁ s₀ hs₁ hs₀ heq
    obtain ⟨rfl, hpp⟩ := h.param.1.2.2.2.1 j₁ j₀ _ ⟨hη η₁, hs₁⟩ _ ⟨hη η₀, hs₀⟩ heq
    have h1 := congrArg Prod.fst hpp
    cases η₁ <;> cases η₀ <;> simp at h1 ⊢
  have hstate : ∀ l, bandEnds a σ l =
      e l ∪ {p | p ∈ Prod.map ψ f '' upperEnd ∧ μ = l} ∪
        {p | p ∈ Prod.map ψ f '' lowerEnd ∧ ν = l} := fun l => congrFun he l
  -- the states
  funext l
  ext y
  constructor
  · have hforth : ∀ (j : Fin m₃) (η : Bool), ∀ s ∈ Icc (-1 : ℝ) 1,
        σ (J₀ j η) (N₀ j η) = l → a₃ j (if η then 1 else 0, s) ∈ e l := by
      intro j η s hs h1
      rw [hJ j η s hs]
      have h2 : a (J₀ j η) (if N₀ j η then 1 else 0, s) ∈ bandEnds a σ l := by
        cases hN : N₀ j η
        · rw [hN] at h1
          exact ⟨J₀ j η, s, hs, Or.inl ⟨h1, by simp⟩⟩
        · rw [hN] at h1
          exact ⟨J₀ j η, s, hs, Or.inr ⟨h1, by simp⟩⟩
      rw [hstate l] at h2
      rcases h2 with (h2 | ⟨h2, -⟩) | ⟨h2, -⟩
      · exact h2
      · obtain ⟨s', hs', h3⟩ := hU' _ h2
        exact absurd (huniq _ _ _ _ _ _ hs hs' h3.symm) (hJu j η)
      · obtain ⟨s', hs', h3⟩ := hL' _ h2
        exact absurd (huniq _ _ _ _ _ _ hs hs' h3.symm) (hJl j η)
    rintro ⟨j, s, hs, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · simpa using hforth j false s hs h1
    · simpa using hforth j true s hs h1
  · intro hy
    have hback : ∀ (j₀ : Fin m) (η₀ : Bool), ∀ s ∈ Icc (-1 : ℝ) 1, σ j₀ η₀ = l →
        a j₀ (if η₀ then 1 else 0, s) ∈ e l →
        a j₀ (if η₀ then 1 else 0, s) ∈ bandEnds a₃ (fun j η => σ (J₀ j η) (N₀ j η)) l := by
      intro j₀ η₀ s hs h1 hmem
      have hne1 : (j₀, η₀) ≠ (ju, eu) := by
        rintro heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact disjoint_left.1 (hout l) hmem
          (image_mono upperEnd_subset_standardHalfBall (hU s hs))
      have hne2 : (j₀, η₀) ≠ (jl, el) := by
        rintro heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact disjoint_left.1 (hout l) hmem
          (image_mono lowerEnd_subset_standardHalfBall (hL s hs))
      obtain ⟨j, η, hj⟩ := hend' j₀ η₀ hne1 hne2
      have h2 := huniq (J₀ j η) j₀ (N₀ j η) η₀ 0 0 h0 h0 (by rw [← hJ j η 0 h0, hj 0 h0])
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      rw [← hj s hs]
      have h5 : σ (J₀ j η) (N₀ j η) = l := by rw [h3, h4]; exact h1
      cases η
      · exact ⟨j, s, hs, Or.inl ⟨h5, by simp⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨h5, by simp⟩⟩
    have hy' : y ∈ bandEnds a σ l := by
      rw [hstate l]
      exact Or.inl (Or.inl hy)
    obtain ⟨j₀, s, hs, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := hy'
    · simpa using hback j₀ false s hs h1 (by simpa using hy)
    · simpa using hback j₀ true s hs h1 (by simpa using hy)

end Skein.StatedTangle
