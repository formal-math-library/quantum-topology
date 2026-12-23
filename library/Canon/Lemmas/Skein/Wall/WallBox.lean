/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Lemmas.Skein.Wall.TransverseParam

/-!
# Straightened boxes of a band at a wall, and thinned systems of bands

To put a parametrisation of a tangle in vertical position at a wall, the part of each band over
the wall is first moved into vertical lines by a map of the thickened surface, the bands are
then thinned, and the lengthwise variable is sheared.  This file fixes the two notions which the
steps of this construction share.

## Main definitions

* `Skein.KRel.IsWallBox I W Θ b s τ δ t₀`: on the box `[s - δ, s + δ] × [-t₀, t₀]` of parameters
  the points of the band `b` over the wall `W` form the graph `s₁ = τ t`, and the map `Θ` carries
  this trace into the vertical line through the core point `b (s, 0)`, upwards, the lengthwise
  curves of `Θ ∘ b` crossing the wall transversally there.
* `Skein.KRel.IsWallWindows I W c a κ k s₀ δ τ`: the parameters of the system of bands `(c, a)`
  whose points lie over the wall form finitely many curves `s = τ x t`, one in each of finitely
  many disjoint windows `|s - s₀ x| ≤ δ x`, along which the bands are vertical; the shear of
  the lengthwise variable which makes these curves transversals is then small.
* `Skein.KRel.thinSet r c a`: the set swept out by the bands of the system `(c, a)` when the
  transversal at a parameter is shortened by the factor which the function `r` takes at its core
  point.

## Main results

* `Skein.KRel.IsWallBox.shrink`: a straightened box may be made narrower, at the cost of a
  smaller range of the transverse variable.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable (I) in
/-- The box `[s - δ, s + δ] × [-t₀, t₀]` of parameters of the band `b` is *straightened at the
wall* over `W` by the map `Θ`: the parameters of the box whose points lie over `W` form the
graph `s₁ = τ t` of a smooth function with `τ 0 = s`, which stays inside the box; the map `Θ`
fixes the core point `b (s, 0)` and carries the trace `t ↦ b (τ t, t)` into the vertical line
through it, with increasing heights; and the lengthwise curves of the band `Θ ∘ b` cross `W`
transversally at the points of the trace. -/
structure IsWallBox (W : Set S) (Θ : S × ℝ → S × ℝ) (b : ℝ × ℝ → S × ℝ) (s : ℝ) (τ : ℝ → ℝ)
    (δ t₀ : ℝ) : Prop where
  /-- The box has positive half-width. -/
  pos_width : 0 < δ
  /-- The box has positive half-height. -/
  pos_height : 0 < t₀
  /-- The box lies in the strip of the band. -/
  height_le_one : t₀ ≤ 1
  /-- The trace function is smooth. -/
  contDiff : ContDiff ℝ ∞ τ
  /-- The trace passes through the centre of the box. -/
  apply_zero : τ 0 = s
  /-- The trace stays inside the box. -/
  mem_Ioo : ∀ t ∈ Icc (-t₀) t₀, τ t ∈ Ioo (s - δ) (s + δ)
  /-- The parameters of the box over the wall are those of the trace. -/
  mem_wall_iff : ∀ s₁ ∈ Icc (s - δ) (s + δ), ∀ t ∈ Icc (-t₀) t₀, ((b (s₁, t)).1 ∈ W ↔ s₁ = τ t)
  /-- The map fixes the core point. -/
  apply_core : Θ (b (s, 0)) = b (s, 0)
  /-- The image of the trace lies over the shadow of the core point. -/
  fst_trace : ∀ t ∈ Icc (-t₀) t₀, (Θ (b (τ t, t))).1 = (b (s, 0)).1
  /-- The lengthwise curves of the image of the band cross the wall transversally. -/
  transverse : ∀ t ∈ Icc (-t₀) t₀, IsTransverseAtB I W (fun s₁ => (Θ (b (s₁, t))).1) (τ t)
  /-- The heights increase along the image of the trace. -/
  strictMonoOn : StrictMonoOn (fun t => (Θ (b (τ t, t))).2) (Icc (-t₀) t₀)

/-- **A straightened box may be made narrower.**  For every smaller half-width there is a
half-height for which the smaller box is straightened, with the same trace function. -/
theorem IsWallBox.shrink {W : Set S} {Θ : S × ℝ → S × ℝ} {b : ℝ × ℝ → S × ℝ} {s : ℝ} {τ : ℝ → ℝ}
    {δ t₀ : ℝ} (h : IsWallBox I W Θ b s τ δ t₀) {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    ∃ t₁, 0 < t₁ ∧ t₁ ≤ t₀ ∧ IsWallBox I W Θ b s τ δ' t₁ := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), τ t ∈ Ioo (s - δ') (s + δ') := by
    refine h.contDiff.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
    rw [h.apply_zero]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht₁ : 0 < min t₀ (ε / 2) := lt_min h.pos_height (by positivity)
  have hsub : Icc (-min t₀ (ε / 2)) (min t₀ (ε / 2)) ⊆ Icc (-t₀) t₀ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsub' : Icc (s - δ') (s + δ') ⊆ Icc (s - δ) (s + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨min t₀ (ε / 2), ht₁, min_le_left _ _, hδ', ht₁, (min_le_left _ _).trans h.height_le_one,
    h.contDiff, h.apply_zero, fun t ht => hball ?_,
    fun s₁ hs₁ t ht => h.mem_wall_iff s₁ (hsub' hs₁) t (hsub ht), h.apply_core,
    fun t ht => h.fst_trace t (hsub ht), fun t ht => h.transverse t (hsub ht),
    h.strictMonoOn.mono hsub⟩
  rw [Real.dist_eq, sub_zero]
  have h1 : |t| ≤ min t₀ (ε / 2) := abs_le.2 ⟨ht.1, ht.2⟩
  have h2 : min t₀ (ε / 2) ≤ ε / 2 := min_le_right _ _
  linarith

variable (I) in
/-- *Windows at the wall* of a system of bands `(c, a)`: finitely many windows
`|s - s₀ x| ≤ δ x` of the lengthwise variable, on the bands `k x`, pairwise disjoint modulo the
period on each band, with smooth functions `τ x` of the transverse variable, close to the
centres of the windows with respect to their widths (`|τ x t - s₀ x| < κ δ x`), such that

* the parameters of the window `x` whose points lie over the wall `W` are those of the curve
  `s = τ x t`, `-1 ≤ t ≤ 1`;
* along this curve the band lies over one point of the surface, with increasing heights, and
  its lengthwise curves cross `W` transversally;
* every parameter of the bands whose point lies over `W` is in a window, up to the period of
  the closed bands;
* two different points of the bands over one connected component of `W` have different
  heights. -/
structure IsWallWindows (W : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) {Ξ : Type*} (κ : ℝ) (k : Ξ → Fin n ⊕ Fin m) (s₀ δ : Ξ → ℝ)
    (τ : Ξ → ℝ → ℝ) : Prop where
  /-- The windows have positive half-width. -/
  pos : ∀ x, 0 < δ x
  /-- The windows are shorter than the period. -/
  lt_half : ∀ x, δ x < 1 / 2
  /-- The windows consist of interior parameters. -/
  subset : ∀ x, Icc (s₀ x - δ x) (s₀ x + δ x) ⊆ interior (coreDom (n := n) (m := m) (k x))
  /-- The windows on one band are pairwise disjoint modulo the period. -/
  disjoint : ∀ x y, x ≠ y → k x = k y → ∀ z : ℤ, δ x + δ y < |s₀ x - s₀ y - z|
  /-- The trace functions are smooth. -/
  contDiff : ∀ x, ContDiff ℝ ∞ (τ x)
  /-- The traces are close to the centres of the windows. -/
  small : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, |τ x t - s₀ x| < κ * δ x
  /-- The parameters of a window over the wall are those of its trace. -/
  mem_wall_iff : ∀ x, ∀ s ∈ Icc (s₀ x - δ x) (s₀ x + δ x), ∀ t ∈ Icc (-1 : ℝ) 1,
    ((Sum.elim c a (k x) (s, t)).1 ∈ W ↔ s = τ x t)
  /-- A trace lies over one point of the surface. -/
  fst_eq : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
    (Sum.elim c a (k x) (τ x t, t)).1 = (Sum.elim c a (k x) (τ x t', t')).1
  /-- The heights increase along a trace. -/
  strictMonoOn : ∀ x, StrictMonoOn (fun t => (Sum.elim c a (k x) (τ x t, t)).2) (Icc (-1) 1)
  /-- The lengthwise curves cross the wall transversally on the traces. -/
  transverse : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
    IsTransverseAtB I W (fun s => (Sum.elim c a (k x) (s, t)).1) (τ x t)
  /-- Every parameter over the wall is in a window, up to the period. -/
  exists_window : ∀ k', ∀ s ∈ coreDom (n := n) (m := m) k', ∀ t ∈ Icc (-1 : ℝ) 1,
    (Sum.elim c a k' (s, t)).1 ∈ W → ∃ x, k x = k' ∧ ∃ z : ℤ, |s - s₀ x - z| < δ x
  /-- Points of the bands over one component of the wall have distinct heights. -/
  eq_of_snd_eq : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ W → q.1 ∈ W →
    connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q

/-- The set swept out by the bands of the system `(c, a)` thinned by the function `r` of the
core point: the transversal at the parameter `s` of the component `x` is run through on
`[-r p, r p]` only, where `p` is the core point of the parameter. -/
def thinSet {n m : ℕ} (r : S × ℝ → ℝ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    Set (S × ℝ) :=
  {y | ∃ (x : Fin n ⊕ Fin m) (s t : ℝ), s ∈ coreDom (n := n) (m := m) x ∧ t ∈ Icc (-1 : ℝ) 1 ∧
    y = Sum.elim c a x (s, r (core c a x s) * t)}

end Skein.KRel
