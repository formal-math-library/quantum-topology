/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.TangleLift
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Vertical bands over curves are vertically transverse to the arcs they cross transversally

Let `γ i` be curves of a surface whose vertical bands of half-width `1`, with the heights
`g ∘ γ i` for a function `g` on the surface, parametrise a stated tangle without ends.  If the
curves cross the subsets `c k` of the surface transversally, and the values of `g` at two
different points of the curves on one `c k` differ by more than `2`, then the tangle is
vertically transverse to all the `c k` at once: its bands are vertical everywhere, and two
points of the bands over one `c k` with the same height lie over the same point.

## Main statements

* `Skein.isJointlyVerticallyTransverse_verticalBand`: the tangle is vertically transverse to
  the family.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- **Vertical bands are vertically transverse.**  The stated tangle of the vertical bands of
half-width `1` over curves `γ i` which cross the sets `c k` transversally, with heights
`g ∘ γ i` which differ by more than `2` at two different points of the curves on one `c k`, is
vertically transverse to all the `c k` at once. -/
theorem isJointlyVerticallyTransverse_verticalBand {ι : Type*} {c : ι → Set S} {n : ℕ}
    {γ : Fin n → ℝ → S} {g : S → ℝ}
    (h : IsTangleParam I (I.boundary S)
      (fun i => verticalBand (γ i) (g ∘ γ i) 1) (fun j : Fin 0 => j.elim0))
    (htr : ∀ i t k, γ i t ∈ c k → IsTransverseAtB I (c k) (γ i) t)
    (hsep : ∀ k, ∀ p ∈ (⋃ i, range (γ i)) ∩ c k, ∀ q ∈ (⋃ i, range (γ i)) ∩ c k,
      p ≠ q → 2 < |g p - g q|) :
    (StatedTangle.ofParam h fun j _ => j.elim0 :
      StatedSurfaceTangle I S).IsJointlyVerticallyTransverse c := by
  refine ⟨n, 0, _, _, _, h, rfl, fun k => ⟨fun i p _ hp => ⟨fun s _ => rfl, ?_, ?_⟩,
    fun j => j.elim0, ?_⟩⟩
  · intro s _ s' _ hss'
    show g (γ i p.1) + 1 * s < g (γ i p.1) + 1 * s'
    linarith
  · exact htr i p.1 k hp
  · intro p hp q hq hpc hqc hpq
    rw [StatedTangle.ofParam_val, bandSystemSet_fin_zero_right] at hp hq
    obtain ⟨i, t, s, hs, rfl⟩ := hp
    obtain ⟨i', t', s', hs', rfl⟩ := hq
    have hpc' : γ i t ∈ c k := hpc
    have hqc' : γ i' t' ∈ c k := hqc
    have hpq' : g (γ i t) + 1 * s = g (γ i' t') + 1 * s' := hpq
    have hbase : γ i t = γ i' t' := by
      by_contra hne
      have h2 := hsep k (γ i t) ⟨mem_iUnion.2 ⟨i, t, rfl⟩, hpc'⟩ (γ i' t')
        ⟨mem_iUnion.2 ⟨i', t', rfl⟩, hqc'⟩ hne
      have h3 : g (γ i t) - g (γ i' t') = s' - s := by linarith
      rw [h3] at h2
      rw [abs_le] at hs hs'
      have h4 : |s' - s| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
      linarith
    refine Prod.ext hbase ?_
    exact hpq

end Skein
