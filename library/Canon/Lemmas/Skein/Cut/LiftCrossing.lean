/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.TangleLift

/-!
# Vertical crossings of a band which covers a band

Let `q : S₁ → S` be a smooth map of surfaces and `c` a subset of `S` over which `q` identifies
no two points.  A tangle of `S × ℝ` which is cut along the seam of `q` is lifted to `S₁ × ℝ`
band by band: every band `b'` of the lift covers a band `b` of the tangle, up to a change of the
variable along the band.  This file shows that a vertical and transversal crossing of `c × ℝ` by
`b` gives a vertical and transversal crossing of the preimage of `c` by `b'`, and that distinct
heights over `c` give distinct heights over the preimage.  So a lift of a tangle which is
vertically transverse to `c` is vertically transverse to the preimage of `c`, as soon as its
bands cover the bands of the tangle.

## Main results

* `Skein.IsVerticalCrossing.of_prodMap_comp_eq`: the crossing of the covering band.
* `Skein.StatedTangle.eq_of_snd_eq_of_fst_eq_preimage`: distinct heights over the preimage.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁]

/-- **A band which covers a vertical crossing has a vertical crossing.**  Let `q : S₁ → S` be a
smooth map, `c` a subset of `S` over which `q` identifies no two points, and `b'` a band of
`S₁ × ℝ` which near the parameter `p'` covers the band `b` of `S × ℝ` up to a change `ρ` of the
first variable with nonzero derivative.  If `b` crosses `c × ℝ` vertically and transversally at
the parameter below `p'`, and the point of `b'` at `p'` lies over the preimage of `c`, then `b'`
crosses the preimage of `c` vertically and transversally at `p'`. -/
theorem IsVerticalCrossing.of_prodMap_comp_eq {q : S₁ → S} (hq : ContMDiff I I ∞ q) {c : Set S}
    (hinj : ∀ x y, q x = q y → q x ∈ c → x = y) {b : ℝ × ℝ → S × ℝ} {b' : ℝ × ℝ → S₁ × ℝ}
    {p' : ℝ × ℝ} (hp' : p'.2 ∈ Icc (-1 : ℝ) 1) (hmem : (b' p').1 ∈ q ⁻¹' c) {ρ : ℝ → ℝ} {m : ℝ}
    (hρ : HasDerivAt ρ m p'.1) (hm : m ≠ 0)
    (hcov : ∀ᶠ t in 𝓝 p'.1, ∀ s ∈ Icc (-1 : ℝ) 1, Prod.map q id (b' (t, s)) = b (ρ t, s))
    (h : IsVerticalCrossing I c b (ρ p'.1, p'.2)) : IsVerticalCrossing I (q ⁻¹' c) b' p' := by
  have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, Prod.map q id (b' (p'.1, s)) = b (ρ p'.1, s) :=
    hcov.self_of_nhds
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, q (b' (p'.1, s)).1 = (b (ρ p'.1, s)).1 := fun s hs =>
    congrArg Prod.fst (h0 s hs)
  have h2 : ∀ s ∈ Icc (-1 : ℝ) 1, (b' (p'.1, s)).2 = (b (ρ p'.1, s)).2 := fun s hs =>
    congrArg Prod.snd (h0 s hs)
  have hbp : q (b' p').1 = (b (ρ p'.1, p'.2)).1 := h1 p'.2 hp'
  have hfst : ∀ s ∈ Icc (-1 : ℝ) 1, q (b' (p'.1, s)).1 = q (b' p').1 := fun s hs => by
    rw [h1 s hs, hbp]
    exact h.1 s hs
  refine ⟨fun s hs => hinj _ _ (hfst s hs) ?_, h.2.1.congr fun s hs => (h2 s hs).symm, ?_⟩
  · rw [hfst s hs]
    exact hmem
  · obtain ⟨U, hU, φ, hφ, hcU, d, hd, hderiv⟩ := h.2.2
    refine ⟨q ⁻¹' U, ?_, φ ∘ q, hφ.comp hq.contMDiffOn (mapsTo_preimage q U), ?_, d * m,
      mul_ne_zero hd hm, ?_⟩
    · refine hq.continuous.continuousAt.preimage_mem_nhds ?_
      simp only
      rw [hbp]
      exact hU
    · ext z
      have hz : q z ∈ c ∩ U ↔ q z ∈ {z ∈ U | φ z = 0} := by rw [hcU]
      exact ⟨fun hz' => ⟨hz'.2, (hz.1 ⟨hz'.1, hz'.2⟩).2⟩,
        fun hz' => ⟨(hz.2 ⟨hz'.1, hz'.2⟩).1, hz'.1⟩⟩
    · have hcomp : HasDerivAt ((φ ∘ fun t => (b (t, p'.2)).1) ∘ ρ) (d * m) p'.1 :=
        HasDerivAt.comp p'.1 hderiv hρ
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hcov] with t ht
      exact congrArg φ (congrArg Prod.fst (ht p'.2 hp'))

/-- **Distinct heights over a preimage.**  Let the bands of the stated tangle `T₁` of `S₁ × ℝ`
be the preimage of the bands of the stated tangle `T` of `S × ℝ` under a map `q : S₁ → S`, and
let `c` be a subset of `S` over which `q` identifies no two points.  If the points of `T` over
`c` have distinct heights, so have the points of `T₁` over the preimage of `c`. -/
theorem StatedTangle.eq_of_snd_eq_of_fst_eq_preimage {X : Set S} {X₁ : Set S₁} {L : Type*}
    {q : S₁ → S} {c : Set S} (hinj : ∀ x y, q x = q y → q x ∈ c → x = y)
    {T : StatedTangle I X L} {T₁ : StatedTangle I X₁ L}
    (hB : T₁.1.1 = Prod.map q id ⁻¹' T.1.1)
    (hd : ∀ x ∈ T.1.1, ∀ y ∈ T.1.1, x.1 ∈ c → y.1 ∈ c → x.2 = y.2 → x = y) :
    ∀ x ∈ T₁.1.1, ∀ y ∈ T₁.1.1, x.1 ∈ q ⁻¹' c → y.1 ∈ q ⁻¹' c → x.2 = y.2 → x = y := by
  intro x hx y hy hxc hyc hxy
  rw [hB] at hx hy
  have h := hd _ hx _ hy hxc hyc hxy
  exact Prod.ext (hinj _ _ (congrArg Prod.fst h) hxc) hxy

end Skein
