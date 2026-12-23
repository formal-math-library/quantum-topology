/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonPictureAlign
import Canon.Lemmas.Skein.BigonStrip.Clear
import Canon.Lemmas.Skein.BigonStrip.FreeLine

/-!
# A ball of the thickened strip in affine position, with a free column

An oriented coordinate ball `φ` of the thickened strip `([0, 1] × ℝ) × ℝ` of the bigon is moved
by one interior diffeotopy to a ball which is affine on the standard cube, in the upright
position (`Skein.Bigon.IsAffineBall`), in such a way that finitely many given arcs, moved along,
pass over the middle of the new ball only with their pieces inside the ball.

The diffeotopy is the composition of two.  The first makes the ball affine
(`Skein.Bigon.exists_diffeotopy_isAffineBall`).  The shadows of the moved arcs are a null set
of the strip, so some vertical line as close to the axis of the cube as we like is free of the
arcs (`Skein.Bigon.exists_free_line`); the second diffeotopy is the identity between the levels
of the top and the bottom face of the cube and widens a free column round this line, above and
below the cube, to the column over a square which contains the middle of the cube
(`Skein.Bigon.exists_diffeotopy_clear`).

## Main results

* `Skein.Bigon.exists_diffeotopy_affine`: the affine position with a free column.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Bigon

open BallStandard GaussLinking

/-- **The affine chart of a ball and finitely many arcs.**  Let `φ` be an oriented
coordinate ball of the thickened strip and `γ j` finitely many smooth arcs (the cores of the
bands of the tangles of a skein triple) which do not meet the top and the bottom face of the
ball.  Some interior diffeotopy of the thickened strip ends at a map `Θ 1` such that `Θ 1 ∘ φ`
is an oriented coordinate ball, affine on the standard cube in the upright position, and every
point of the moved arcs over the square of half side `5 ρ / 2` round the centre of the new ball
comes from the ball. -/
theorem exists_diffeotopy_affine {φ : E3 → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    {ι : Type*} [Finite ι] {γ : ι → ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (γ j) (Icc 0 1))
    (hface : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ standardBall, γ j s = φ q → |q 2| < 3) :
    ∃ (Θ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (x₀ y₀ h₀ ρ : ℝ),
      IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Θ ∧
      IsOrientedBall (thickenedOrientation orientation) (Θ 1 ∘ φ) ∧
      IsAffineBall x₀ y₀ h₀ ρ (Θ 1 ∘ φ) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, |((Θ 1 (γ j s)).1.1 : ℝ) - x₀| ≤ 5 / 2 * ρ →
        |(Θ 1 (γ j s)).1.2 - y₀| ≤ 5 / 2 * ρ → γ j s ∈ φ '' standardBall := by
  -- the ball is made affine
  obtain ⟨ΘA, x₀, y₀, h₀, ρ, hΘA, hpresA, hρ, hform⟩ := exists_diffeotopy_isAffineBall hφ
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinjA : Function.Injective (ΘA 1) := hΘA.injective 1 h11
  have hballA : IsOrientedBall (thickenedOrientation orientation) (ΘA 1 ∘ φ) :=
    hφ.comp (hΘA.contMDiff_apply 1) hinjA hpresA
  -- the affine cube keeps a distance from the two walls
  obtain ⟨ξ, hξ0, -, hξ⟩ := exists_ball_margin hballA
  have hx0 : 6 * ρ < x₀ := by
    have hq : ∀ k, |(!₂[-3, -3, 0] : E3) k| ≤ 3 := fun k => by
      fin_cases k <;> simp
    have h1 := (hform _ hq).1
    have h2 := (hξ _ ⟨_, hq, rfl⟩).1
    rw [h1] at h2
    simp at h2
    linarith
  have hx1 : x₀ + 6 * ρ < 1 := by
    have hq : ∀ k, |(!₂[3, 3, 0] : E3) k| ≤ 3 := fun k => by
      fin_cases k <;> simp
    have h1 := (hform _ hq).1
    have h2 := (hξ _ ⟨_, hq, rfl⟩).2
    rw [h1] at h2
    simp at h2
    linarith
  -- the moved arcs
  obtain ⟨K, hK⟩ : ∃ K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ),
      K = ⋃ j, (fun s => ΘA 1 (γ j s)) '' Icc 0 1 := ⟨_, rfl⟩
  have hmemK : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ΘA 1 (γ j s) ∈ K := fun j s hs => by
    rw [hK]
    exact mem_iUnion.2 ⟨j, s, hs, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    exact isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn
      ((hΘA.contMDiff_apply 1).continuous.comp_continuousOn (hγ j).continuousOn)
  -- a point over the square of half side `3 ρ` between the levels of the faces is in the cube
  have hcube : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - x₀| ≤ 3 * ρ →
      |p.1.2 - y₀| ≤ 3 * ρ → |p.2 - h₀| ≤ 3 * ρ →
      ∃ q ∈ standardBall, ΘA 1 (φ q) = p ∧ q 2 = (p.2 - h₀) / ρ := by
    intro p h1 h2 h3
    obtain ⟨q, hqdef⟩ : ∃ q : E3, q = !₂[(((p.1.1 : ℝ) - x₀) - (p.1.2 - y₀)) / (2 * ρ),
        (((p.1.1 : ℝ) - x₀) + (p.1.2 - y₀)) / (2 * ρ), (p.2 - h₀) / ρ] := ⟨_, rfl⟩
    have hq0 : q 0 = (((p.1.1 : ℝ) - x₀) - (p.1.2 - y₀)) / (2 * ρ) := by rw [hqdef]; rfl
    have hq1 : q 1 = (((p.1.1 : ℝ) - x₀) + (p.1.2 - y₀)) / (2 * ρ) := by rw [hqdef]; rfl
    have hq2 : q 2 = (p.2 - h₀) / ρ := by rw [hqdef]; rfl
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    obtain ⟨c1, c2⟩ := abs_le.1 h3
    have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
    have hq : ∀ k, |q k| ≤ 3 := by
      intro k
      fin_cases k
      · show |q 0| ≤ 3
        rw [hq0, abs_div, abs_of_pos h2ρ, div_le_iff₀ h2ρ, abs_le]
        constructor <;> linarith
      · show |q 1| ≤ 3
        rw [hq1, abs_div, abs_of_pos h2ρ, div_le_iff₀ h2ρ, abs_le]
        constructor <;> linarith
      · show |q 2| ≤ 3
        rw [hq2, abs_div, abs_of_pos hρ, div_le_iff₀ hρ, abs_le]
        constructor <;> linarith
    obtain ⟨e1, e2, e3⟩ := hform q hq
    refine ⟨q, hq, ?_, hq2⟩
    refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
    · show ((ΘA 1 (φ q)).1.1 : ℝ) = p.1.1
      have e1' : ((ΘA 1 (φ q)).1.1 : ℝ) = x₀ + ρ * (q 0 + q 1) := e1
      rw [e1', hq0, hq1]
      field_simp
      ring
    · show (ΘA 1 (φ q)).1.2 = p.1.2
      have e2' : (ΘA 1 (φ q)).1.2 = y₀ + ρ * (q 1 - q 0) := e2
      rw [e2', hq0, hq1]
      field_simp
      ring
    · show (ΘA 1 (φ q)).2 = p.2
      have e3' : (ΘA 1 (φ q)).2 = h₀ + ρ * q 2 := e3
      rw [e3', hq2]
      field_simp
      ring
  -- the arcs do not meet the top and the bottom face of the cube
  have hfaces : ∀ p ∈ K, |(p.1.1 : ℝ) - x₀| ≤ 3 * ρ → |p.1.2 - y₀| ≤ 3 * ρ →
      |p.2 - h₀| ≠ 3 * ρ := by
    intro p hp h1 h2 h3
    rw [hK] at hp
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, hqp, hq2⟩ := hcube _ h1 h2 h3.le
    have h4 := hface j s hs q hq (hinjA hqp.symm)
    rw [hq2, abs_div, h3, abs_of_pos hρ, mul_div_assoc, div_self hρ.ne', mul_one] at h4
    exact lt_irrefl _ h4
  -- free vertical lines near the axis of the cube
  have hthin : ∀ ε > 0, ∃ x y : ℝ, |x - x₀| < ε ∧ |y - y₀| < ε ∧
      ∀ p ∈ K, ¬ ((p.1.1 : ℝ) = x ∧ p.1.2 = y) := by
    intro ε hε
    obtain ⟨x, y, hx, hy, hfree⟩ := exists_free_line (γ := fun j s => ΘA 1 (γ j s))
      (fun j => (hΘA.contMDiff_apply 1).comp_contMDiffOn (hγ j)) x₀ y₀ hε
    refine ⟨x, y, hx, hy, fun p hp => ?_⟩
    rw [hK] at hp
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact hfree j s hs
  -- the column is cleared above and below the cube
  obtain ⟨ΘC, hΘC, hpresC, hslab, hclear⟩ := exists_diffeotopy_clear hρ hx0 hx1 hKc hfaces hthin
  have hinjC : Function.Injective (ΘC 1) := hΘC.injective 1 h11
  have hfix : ∀ q ∈ standardBall, ΘC 1 (ΘA 1 (φ q)) = ΘA 1 (φ q) := by
    intro q hq
    refine hslab _ ?_
    have e3 : (ΘA 1 (φ q)).2 = h₀ + ρ * q 2 := (hform q hq).2.2
    rw [e3, add_sub_cancel_left, abs_mul, abs_of_pos hρ, mul_comm]
    exact mul_le_mul_of_nonneg_right (hq 2) hρ.le
  refine ⟨fun u => ΘC u ∘ ΘA u, x₀, y₀, h₀, ρ, hΘC.comp hΘA, ?_, ⟨hρ, fun q hq => ?_⟩,
    fun j s hs h1 h2 => ?_⟩
  · exact hballA.comp (hΘC.contMDiff_apply 1) hinjC hpresC
  · show ((ΘC 1 (ΘA 1 (φ q))).1.1 : ℝ) = _ ∧ (ΘC 1 (ΘA 1 (φ q))).1.2 = _ ∧
      (ΘC 1 (ΘA 1 (φ q))).2 = _
    rw [hfix q hq]
    exact hform q hq
  · have h1' : |((ΘC 1 (ΘA 1 (γ j s))).1.1 : ℝ) - x₀| ≤ 5 / 2 * ρ := h1
    have h2' : |(ΘC 1 (ΘA 1 (γ j s))).1.2 - y₀| ≤ 5 / 2 * ρ := h2
    have h52 : 5 / 2 * ρ ≤ 3 * ρ := by linarith
    have hh := hclear _ (hmemK j s hs) (h1'.trans h52) (h2'.trans h52)
    rw [hslab _ hh] at h1' h2'
    obtain ⟨q, hq, hqp, -⟩ := hcube _ (h1'.trans h52) (h2'.trans h52) hh
    exact ⟨q, hq, hinjA hqp⟩

end Skein.Bigon
