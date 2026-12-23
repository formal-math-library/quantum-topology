/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.Defs
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension
import Canon.Lemmas.Skein.Wall.Position

/-!
# Lengthwise windows of a system of bands

A *lengthwise window* of a band `Sum.elim c a k` of a system of bands is the band run through at
constant speed from a parameter `τ`: the map `(x, t) ↦ Sum.elim c a k (τ + ε * x, t)`.  The
strips along which the bands of a tangle leave a crossing are such windows, and so are the pieces
into which the bands are cut by a surgery.  This file collects what a window inherits from its
system of bands.

## Main results

* `Skein.IsBandSystem.elim_eq_iff`: two points of the bands coincide exactly when they have the
  same transversal variable and their lengthwise parameters are the same point of the system.
* `Skein.IsBandSystem.elim_mem_boundary_iff`: a point of a band is a boundary point exactly on
  the two ends of the bands with ends.
* `Skein.IsBandSystem.contMDiffOn_window`, `Skein.IsBandSystem.injective_mfderivWithin_window`:
  a window is smooth and, at nonzero speed, immersed.
* `Skein.IsBandSystem.exists_extension_window`: at an interior parameter of its band a window
  extends smoothly beyond the long edges.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KRel

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}

/-! ### The change of parameters of a window -/

/-- The change of parameters of a lengthwise window: the lengthwise variable is run through at
speed `ε` from `τ`, the transversal variable is kept. -/
def windowMap (τ ε : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (τ + ε * q.1, q.2)

theorem contDiff_windowMap (τ ε : ℝ) : ContDiff ℝ ∞ (windowMap τ ε) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd

theorem hasFDerivAt_windowMap (τ ε : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (windowMap τ ε)
      ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
  ((hasFDerivAt_fst.const_mul ε).const_add τ).prodMk hasFDerivAt_snd

theorem injective_fderiv_windowMap {ε : ℝ} (hε : ε ≠ 0) :
    Injective ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  intro x y hxy
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxy
  have e1' : ε * x.1 = ε * y.1 := e1
  exact Prod.ext (mul_left_cancel₀ hε e1') e2

/-- A closed rectangle with sides of positive length has unique differentials. -/
theorem uniqueMDiffWithinAt_rect {u v : ℝ} (h0 : u < v) {z : ℝ × ℝ}
    (hz : z ∈ Icc u v ×ˢ Icc (-1 : ℝ) 1) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc u v ×ˢ Icc (-1 : ℝ) 1) z :=
  (((uniqueDiffOn_Icc h0).prod (uniqueDiffOn_Icc (by norm_num))) z hz).uniqueMDiffWithinAt

/-! ### The points of the bands -/

/-- Two points of the bands of a system coincide exactly when they have the same transversal
variable and their lengthwise parameters are the same point of the system. -/
theorem IsBandSystem.elim_eq_iff (h : IsBandSystem J c a) {k k' : Fin n ⊕ Fin m}
    {s s' t t' : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hs' : s' ∈ coreDom (n := n) (m := m) k') (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) :
    Sum.elim c a k (s, t) = Sum.elim c a k' (s', t') ↔ SameParam k k' s s' ∧ t = t' := by
  have hta : |t| ≤ 1 := abs_le.2 ht
  have hta' : |t'| ≤ 1 := abs_le.2 ht'
  rcases k with i | j <;> rcases k' with i' | j'
  · -- two closed bands
    simp only [Sum.elim_inl]
    constructor
    · intro heq
      obtain ⟨hi, htt, z, hz⟩ := h.1.2.2.2.1 i i' s t s' t' hta hta' heq
      exact ⟨⟨by rw [hi], Or.inr ⟨rfl, z, hz⟩⟩, htt⟩
    · rintro ⟨⟨hk, hss⟩, rfl⟩
      obtain rfl : i = i' := Sum.inl_injective hk
      rcases hss with rfl | ⟨-, z, rfl⟩
      · rfl
      · exact (apply_add_int_of_periodic (h.1.2.1 i) z s t).symm
  · -- a closed band and a band with ends are disjoint
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro heq
      exact absurd (mem_iUnion.2 ⟨j', (s', t'), ⟨hs', ht'⟩, rfl⟩ : a j' (s', t') ∈ arcBandSet a)
        (disjoint_left.1 h.2.2.2.2.2 ⟨i, s, t, hta, heq⟩)
    · rintro ⟨⟨hk, -⟩, -⟩
      exact absurd hk (by simp)
  · simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro heq
      exact absurd (mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht⟩, rfl⟩ : a j (s, t) ∈ arcBandSet a)
        (disjoint_left.1 h.2.2.2.2.2 ⟨i', s', t', hta', heq.symm⟩)
    · rintro ⟨⟨hk, -⟩, -⟩
      exact absurd hk (by simp)
  · -- two bands with ends
    simp only [Sum.elim_inr]
    constructor
    · intro heq
      obtain ⟨hj, hp⟩ := h.2.2.2.1 j j' (s, t) ⟨hs, ht⟩ (s', t') ⟨hs', ht'⟩ heq
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hp
      exact ⟨⟨by rw [hj], Or.inl e1⟩, e2⟩
    · rintro ⟨⟨hk, hss⟩, rfl⟩
      obtain rfl : j = j' := Sum.inr_injective hk
      rcases hss with rfl | ⟨hl, -⟩
      · rfl
      · exact absurd hl (by simp)

/-- A point of a band lies on the boundary exactly when it lies on an end of a band with
ends. -/
theorem IsBandSystem.elim_mem_boundary_iff (h : IsBandSystem J c a)
    {k : Fin n ⊕ Fin m} {s t : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    Sum.elim c a k (s, t) ∈ J.boundary M ↔ ∃ j, k = Sum.inr j ∧ (s = 0 ∨ s = 1) := by
  rcases k with i | j
  · have hint : J.IsInteriorPoint (c i (s, t)) := h.1.2.2.2.2 i s t (abs_le.2 ht)
    constructor
    · intro hb
      exact absurd hb ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint)
    · rintro ⟨j, hk, -⟩
      exact absurd hk (by simp)
  · constructor
    · intro hb
      exact ⟨j, rfl, (h.2.2.2.2.1 j (s, t) ⟨hs, ht⟩).1 hb⟩
    · rintro ⟨j', hk, h01⟩
      exact (h.2.2.2.2.1 j (s, t) ⟨hs, ht⟩).2 h01

/-! ### Windows -/

/-- A lengthwise window of a band, run through at constant speed, is smooth. -/
theorem IsBandSystem.contMDiffOn_window (h : IsBandSystem J c a)
    (k : Fin n ⊕ Fin m) (τ ε : ℝ) {u v : ℝ}
    (huv : ∀ x ∈ Icc u v, τ + ε * x ∈ coreDom (n := n) (m := m) k) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun q : ℝ × ℝ => Sum.elim c a k (τ + ε * q.1, q.2))
      (Icc u v ×ˢ Icc (-1) 1) := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (windowMap τ ε) :=
    (contDiff_windowMap τ ε).contMDiff
  rcases k with i | j
  · exact ((h.1.1 i).comp hφ).contMDiffOn
  · exact (h.2.1 j).comp hφ.contMDiffOn fun q hq => ⟨huv q.1 hq.1, hq.2⟩

/-- A lengthwise window of a band, run through at constant nonzero speed, is immersed. -/
theorem IsBandSystem.injective_mfderivWithin_window (h : IsBandSystem J c a)
    (k : Fin n ⊕ Fin m) (τ : ℝ) {ε : ℝ} (hε : ε ≠ 0) {u v : ℝ} (h0 : u < v)
    (huv : ∀ x ∈ Icc u v, τ + ε * x ∈ coreDom (n := n) (m := m) k) :
    ∀ z ∈ Icc u v ×ˢ Icc (-1 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J
      (fun q : ℝ × ℝ => Sum.elim c a k (τ + ε * q.1, q.2)) (Icc u v ×ˢ Icc (-1) 1) z) := by
  intro z hz
  have hu := uniqueMDiffWithinAt_rect h0 hz
  have hφd := hasFDerivAt_windowMap τ ε z
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (windowMap τ ε) z :=
    hφd.differentiableAt.mdifferentiableAt
  have hAd : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (windowMap τ ε)
      (Icc u v ×ˢ Icc (-1 : ℝ) 1) z =
      (ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [mfderivWithin_eq_mfderiv hu hA, mfderiv_eq_fderiv]
    exact hφd.fderiv
  rcases k with i | j
  · -- a closed band: a smooth map of the plane
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (c i) (windowMap τ ε z) :=
      (h.1.1 i).mdifferentiableAt (by simp)
    change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (c i ∘ windowMap τ ε)
      (Icc u v ×ˢ Icc (-1 : ℝ) 1) z)
    rw [mfderivWithin_eq_mfderiv hu (hg.comp z hA), mfderiv_comp z hg hA, mfderiv_eq_fderiv,
      hφd.fderiv]
    exact (h.1.2.2.1 i _ _ (abs_le.2 hz.2)).comp (injective_fderiv_windowMap hε)
  · -- a band with ends: a smooth map of the rectangle
    have hmem : MapsTo (windowMap τ ε) (Icc u v ×ˢ Icc (-1 : ℝ) 1) bandRect :=
      fun q hq => ⟨huv q.1 hq.1, hq.2⟩
    have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J (a j) bandRect (windowMap τ ε z) :=
      (h.2.1 j).mdifferentiableOn (by simp) _ (hmem hz)
    change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (a j ∘ windowMap τ ε)
      (Icc u v ×ˢ Icc (-1 : ℝ) 1) z)
    rw [mfderivWithin_comp z hg hA.mdifferentiableWithinAt hmem hu, hAd]
    exact (h.2.2.1 j _ (hmem hz)).comp (injective_fderiv_windowMap hε)

/-- At an interior parameter of its band, a lengthwise window extends smoothly beyond the long
edges, as soon as the bands with ends do so at the points of the rectangle which are not on the
two ends.  Closed bands are smooth maps of the plane, so nothing is asked of them. -/
theorem IsBandSystem.exists_extension_window_of (h : IsBandSystem J c a)
    (hext : ∀ (j : Fin m) (x t : ℝ), x ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 →
      J.IsInteriorPoint (a j (x, t)) →
      ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ R' O ∧
        ∀ q ∈ O, |q.2| ≤ 1 → a j q = R' q)
    (k : Fin n ⊕ Fin m) (τ : ℝ) {ε : ℝ} {x t : ℝ}
    (hx : τ + ε * x ∈ interior (coreDom (n := n) (m := m) k)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ R' O ∧
      ∀ q ∈ O, |q.2| ≤ 1 → Sum.elim c a k (τ + ε * q.1, q.2) = R' q := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (windowMap τ ε) :=
    (contDiff_windowMap τ ε).contMDiff
  rcases k with i | j
  · exact ⟨univ, Filter.univ_mem, fun q => c i (windowMap τ ε q), ((h.1.1 i).comp hφ).contMDiffOn,
      fun q _ _ => rfl⟩
  · have hx' : τ + ε * x ∈ Ioo (0 : ℝ) 1 := by
      have : interior (coreDom (n := n) (m := m) (Sum.inr j)) = Ioo (0 : ℝ) 1 := interior_Icc
      rwa [this] at hx
    have hint : J.IsInteriorPoint (a j (τ + ε * x, t)) := by
      rw [J.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      rcases (h.2.2.2.2.1 j (τ + ε * x, t) ⟨Ioo_subset_Icc_self hx', ht⟩).1 hb with h1 | h1
      · exact hx'.1.ne' h1
      · exact hx'.2.ne h1
    obtain ⟨O, hO, R', hR', heq⟩ := hext j (τ + ε * x) t hx' ht hint
    refine ⟨windowMap τ ε ⁻¹' O, (contDiff_windowMap τ ε).continuous.continuousAt hO,
      R' ∘ windowMap τ ε, hR'.comp hφ.contMDiffOn fun q hq => hq, fun q hq hq2 => ?_⟩
    exact heq (windowMap τ ε q) hq hq2

/-- At an interior parameter of its band, a lengthwise window extends smoothly beyond the long
edges.  Closed bands are smooth maps of the plane; a band with ends is extended by Seeley's
theorem in a chart (`Skein.RibbonSurgery.exists_extension_of_contMDiffOn_rect`). -/
theorem IsBandSystem.exists_extension_window [FiniteDimensional ℝ E'] [IsManifold J ∞ M]
    (h : IsBandSystem J c a) (k : Fin n ⊕ Fin m) (τ : ℝ) {ε : ℝ} (_hε : ε ≠ 0) {x t : ℝ}
    (hx : τ + ε * x ∈ interior (coreDom (n := n) (m := m) k)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ R' O ∧
      ∀ q ∈ O, |q.2| ≤ 1 → Sum.elim c a k (τ + ε * q.1, q.2) = R' q :=
  h.exists_extension_window_of
    (fun j _ _ hx ht hint =>
      RibbonSurgery.exists_extension_of_contMDiffOn_rect (h.2.1 j) hx ht hint) k τ hx ht

end Skein
