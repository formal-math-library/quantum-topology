/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Lift
import Canon.Lemmas.Skein.Cut.Segments

/-!
# The preimage of a transverse tangle under a cut map

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`).  The bands of a
tangle of `S × ℝ` that crosses `W × ℝ` vertically and transversally are divided at their
crossings into a system of bands cut along the wall (`Skein.exists_isCutBandSystem`), and such a
system lifts to `S₁ × ℝ` (`Skein.IsCutMap.exists_isTangleParam_of_isCutBandSystem`).  Together:
the preimage of the tangle under `(z, h) ↦ (j z, h)` is a tangle of `S₁ × ℝ`, with a
parametrisation whose bands are the pieces of the bands of the given parametrisation.

## Main statement

* `Skein.IsCutMap.exists_isTangleParam_preimage`: the parametrisation of the preimage, with its
  relation to the parametrisation downstairs.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The preimage of a transverse tangle is a tangle.**  Let `j : S₁ → S` cut the surface `S`
along the wall `W`, and let the bands `cl`, `a` of a tangle of `S × ℝ` cross `W × ℝ` vertically
and transversally, two boundary points of `S₁` in one boundary component having the same image
whenever both images lie under the tangle at one height.  Then the preimage of the tangle under
`(z, h) ↦ (j z, h)` is swept out by the bands `cl₁`, `a₁` of a tangle of `S₁ × ℝ`:

* every closed band `cl₁ i₁` covers a closed band `cl i`, parameter by parameter;
* every rectangle `a₁ k` covers a piece of a band `b` downstairs, between two parameters
  `u < v` along the band, run through at constant speed: `b` is a closed band, or a rectangle
  `a j` and then `0 ≤ u` and `v ≤ 1`;
* an end of a rectangle `a₁ k` that goes to the boundary of `S` covers an end of a rectangle
  `a j'`. -/
theorem IsCutMap.exists_isTangleParam_preimage [T2Space S₁] {j : S₁ → S} {W : Set S}
    (hj : IsCutMap j W) {n m : ℕ} {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a j) p)
    (hh : ∀ x x' : S₁, x' ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x → ∀ t : ℝ,
      (j x, t) ∈ bandSystemSet cl a → (j x', t) ∈ bandSystemSet cl a → j x = j x') :
    ∃ (n₁ m₁ : ℕ) (cl₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ) (a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) cl₁ a₁ ∧
      bandSystemSet cl₁ a₁ = Prod.map j id ⁻¹' bandSystemSet cl a ∧
      (∀ i₁, ∃ i, ∀ s t, |t| ≤ 1 → Prod.map j id (cl₁ i₁ (s, t)) = cl i (s, t)) ∧
      (∀ k, ∃ (b : ℝ × ℝ → S × ℝ) (u v : ℝ),
        ((∃ i, b = cl i) ∨ ∃ j, b = a j ∧ 0 ≤ u ∧ v ≤ 1) ∧ u < v ∧
        ∀ p ∈ bandRect, Prod.map j id (a₁ k p) = b (u + p.1 * (v - u), p.2)) ∧
      ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), j (a₁ k (t, 0)).1 ∈ (𝓡∂ 2).boundary S →
        ∃ j', ∃ t' ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
          Prod.map j id (a₁ k (t, s)) = a j' (t', s) := by
  obtain ⟨n', m', c, A, hA, hset, hc, hAb, hAe⟩ :=
    exists_isCutBandSystem hj.isClosed_wall hj.disjoint_wall_boundary h hcl ha
  obtain ⟨c₁, a₁, h₁, hset₁, hc₁, ha₁⟩ :=
    hj.exists_isTangleParam_of_isCutBandSystem hA (by rw [hset]; exact hh)
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    intro t ht s hs
    refine ⟨?_, hs⟩
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨n', m', c₁, a₁, h₁, by rw [hset₁, hset], fun i₁ => ?_, fun k => ?_, fun k t ht hb => ?_⟩
  · obtain ⟨i, hi⟩ := hc i₁
    exact ⟨i, fun s t ht => by rw [hc₁ i₁ s t ht, hi]⟩
  · obtain ⟨b, u, v, hb, huv, hbA⟩ := hAb k
    exact ⟨b, u, v, hb, huv, fun p hp => by rw [ha₁ k p hp, hbA p hp]⟩
  · have h1 : (A k (t, 0)).1 ∈ (𝓡∂ 2).boundary S := by
      rw [← ha₁ k (t, 0) (h01 t ht 0 h0)]
      exact hb
    obtain ⟨j', t', ht', hj'⟩ := hAe k t ht h1
    exact ⟨j', t', ht', fun s hs => by rw [ha₁ k (t, s) (h01 t ht s hs), hj' s hs]⟩

end Skein
