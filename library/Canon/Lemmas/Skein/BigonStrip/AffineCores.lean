/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonPictureAffine
import Canon.Lemmas.Skein.Wall.Basic

/-!
# An affine ball beside the cores of tangles of the strip

The interior diffeotopy which makes an oriented coordinate ball of the thickened strip affine,
with a free column beside finitely many smooth arcs (`Skein.Bigon.exists_diffeotopy_affine`),
applied to the cores of finitely many parametrisations of tangles: the cores of the rectangles
are arcs on `[0, 1]`, and every point of a closed core is the point of a parameter of `[0, 1]`.

## Main statement

* `Skein.Bigon.exists_diffeotopy_affine_cores`: an interior diffeotopy makes a ball affine, with
  a free column beside the cores of finitely many parametrisations of tangles.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

namespace Skein

namespace Bigon

/-- An interior diffeotopy of the thickened strip makes an oriented coordinate ball affine, with
a free column, beside the cores of finitely many parametrisations of tangles: let `φ` be an
oriented coordinate ball and `(c k, a k)` finitely many parametrisations of tangles of the strip
whose cores do not meet the top and the bottom face of the ball.  Some interior diffeotopy ends
at a map `Θ 1` such that `Θ 1 ∘ φ` is an oriented ball, affine on the standard cube, and every
point of the moved cores over the square of half side `5 ρ / 2` round the centre comes from the
ball. -/
theorem exists_diffeotopy_affine_cores {ι : Type*} [Finite ι] {n m : ι → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : ∀ k, Fin (m k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hc : ∀ k, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c k) (a k))
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    (hface : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ q ∈ standardBall,
      core (c k) (a k) x s = φ q → |q 2| < 3) :
    ∃ (Θ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (x₀ y₀ h₀ ρ : ℝ),
      IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Θ ∧
      IsOrientedBall (thickenedOrientation orientation) (Θ 1 ∘ φ) ∧
      IsAffineBall x₀ y₀ h₀ ρ (Θ 1 ∘ φ) ∧
      ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        |((Θ 1 (core (c k) (a k) x s)).1.1 : ℝ) - x₀| ≤ 5 / 2 * ρ →
        |(Θ 1 (core (c k) (a k) x s)).1.2 - y₀| ≤ 5 / 2 * ρ →
        core (c k) (a k) x s ∈ φ '' standardBall := by
  -- the arcs: the cores of all components, each on `[0, 1]`
  set γ : (Σ k, Fin (n k) ⊕ Fin (m k)) → ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
    fun j s => core (c j.1) (a j.1) j.2 s with hγdef
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun u : ℝ => ((u, 0) : ℝ × ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (γ j)
      (Icc 0 1) := by
    rintro ⟨k, i | j⟩
    · exact (((hc k).1.1.1 i).comp h2).contMDiffOn
    · exact ((hc k).1.2.1 j).comp h2.contMDiffOn fun t ht => ⟨ht, by constructor <;> norm_num⟩
  -- every parameter of a core gives the point of a parameter in `[0, 1]`
  have hred : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∃ s' ∈ Icc (0 : ℝ) 1,
      core (c k) (a k) x s = core (c k) (a k) x s' := by
    rintro k (i | j) s hs
    · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
      have hper : Function.Periodic (fun s : ℝ => c k i (s, 0)) 1 :=
        fun s => (hc k).1.1.2.1 i s 0
      have h := hper.int_mul ⌊s⌋ (Int.fract s)
      rw [mul_one, Int.fract_add_floor] at h
      exact h
    · exact ⟨s, hs, rfl⟩
  obtain ⟨Θ, x₀, y₀, h₀, ρ, hΘ, hball, haff, hcol⟩ := exists_diffeotopy_affine hφ hγ
    (fun j s hs q hq hjq => hface j.1 j.2 s (by
      obtain ⟨k, i | j⟩ := j
      · exact mem_univ s
      · exact hs) q hq hjq)
  refine ⟨Θ, x₀, y₀, h₀, ρ, hΘ, hball, haff, fun k x s hs h1 h2 => ?_⟩
  obtain ⟨s', hs', heq⟩ := hred k x s hs
  rw [heq] at h1 h2 ⊢
  exact hcol ⟨k, x⟩ s' hs' h1 h2

end Bigon

end Skein
