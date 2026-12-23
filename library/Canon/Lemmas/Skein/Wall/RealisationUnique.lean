/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Hybrid
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.WallIsotopy
import Canon.Lemmas.Skein.Wall.WallEquiv
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Fibred.PeriodicPartition
import Canon.Lemmas.Skein.Wall.RealisationGood
import Canon.Lemmas.Skein.Wall.TransverseParam

/-!
# Two vertical realisations of one germ of a tangle

A vertical realisation of a germ of a tangle (`Skein.KRel.IsVerticalRealisation`) is the stated
tangle of thin bands about the cores of the germ, with a framing in the class of the germ,
which cross the wall `W × ℝ` vertically and transversally, with distinct heights over each
connected component of `W`.  Two vertical realisations of one germ differ by a homotopy of
framings `(C, A)`, a family of germs with constant cores.  Along it the transversals at a wall
point may turn about the core, so it is not a wall isotopy.

Here the comparison of the two realisations is reduced to one wall point:

* The homotopy is *frozen* near the wall points: in the hybrid
  `(s, t) ↦ C (L k s) k (s, t)` the time `L k s` depends on the parameter of the core, and it
  is constant near every wall parameter.  Near the wall points a frozen hybrid is one of the two
  realisations, so its thin bands cross the wall vertically
  (`Skein.KRel.isWallVertical_thinBand_of_frozen`,
  `Skein.KRel.IsTangleGermFamily.exists_pos_forall_isWallVertical_hybrid`).
* The first realisation is joined by a wall isotopy to the hybrid which is the first
  realisation near all wall points and the second one elsewhere.
* The hybrid is then released at one wall point at a time: each step is a homotopy of framings
  which moves the bands only along a short arc of one core with one wall point, over the unit
  disc of a wall chart.

## Main results

* `Skein.KRel.isWallIsotopic_thinBand_of_isWallVertical`: thinning bands which cross the wall
  vertically (`Skein.KRel.IsWallVertical`) is a wall isotopy.
* `Skein.KRel.IsCoreTransverse.exists_wallZones`: the short arcs, the bump functions and the
  zones about the wall points of transverse cores.
* `Skein.KRel.IsVerticalRealisation.wallEquiv_of`: two vertical realisations of one germ are
  equivalent under the moves of the wall presentation, as soon as the two ends of a homotopy of
  framings which moves the bands along one short arc with one wall point are.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n m : ℕ}

/-! ### Bands which cross the wall vertically -/

omit [IsManifold I ∞ S] in
/-- **Vertical crossings of a band made thinner near a parameter.**  If, for the parameters `s`
of the core near `p.1`, the transversals of the band `b'` are those of the band `b` run through
more slowly, by a factor `0 < r ≤ 1`, a vertical crossing of `b` at the corresponding point is a
vertical crossing of `b'`. -/
theorem _root_.Skein.IsVerticalCrossing.of_forall_eq_scale {W : Set S} {b b' : ℝ × ℝ → S × ℝ}
    {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {U : Set ℝ} (hU : U ∈ 𝓝 p.1)
    (hb : ∀ s ∈ U, ∀ t, b' (s, t) = b (s, r * t))
    (h : IsVerticalCrossing I W b (p.1, r * p.2)) : IsVerticalCrossing I W b' p := by
  have hp1 : p.1 ∈ U := mem_of_mem_nhds hU
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, r * t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun t ht => ?_, fun t ht t' ht' htt => ?_, ?_⟩
  · rw [hb p.1 hp1 t, show b' p = b' (p.1, p.2) from rfl, hb p.1 hp1 p.2]
    exact h1 (r * t) (hmem t ht)
  · change (b' (p.1, t)).2 < (b' (p.1, t')).2
    rw [hb p.1 hp1 t, hb p.1 hp1 t']
    exact h2 (hmem t ht) (hmem t' ht') (mul_lt_mul_of_pos_left htt hr)
  · obtain ⟨V, hV, φ, hφ, hWV, d, hd, hder⟩ := h3
    have hpt : (b' (p.1, p.2)).1 = (b (p.1, r * p.2)).1 := by rw [hb p.1 hp1 p.2]
    refine ⟨V, by simpa only [hpt] using hV, φ, hφ, hWV, d, hd, ?_⟩
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [hU] with s hs
    simp only [Function.comp_apply, hb s hs p.2]

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The points of bands made thinner by a factor `0 < r ≤ 1` are points of the bands. -/
theorem bandSystemSet_thinBand_subset {M : Type*} {c : Fin n → ℝ × ℝ → M}
    {a : Fin m → ℝ × ℝ → M} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    bandSystemSet (thinBand r c) (thinBand r a) ⊆ bandSystemSet c a := by
  have hmem : ∀ t : ℝ, |t| ≤ 1 → |r * t| ≤ 1 := fun t ht => by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le ht).trans hr1
  rintro x (⟨i, s, t, ht, rfl⟩ | hx)
  · exact Or.inl ⟨i, s, r * t, hmem t ht, (thinBand_apply r c i s t).symm⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, rfl⟩ := hj
    refine Or.inr (mem_iUnion.2 ⟨j, (q.1, r * q.2), ⟨hq.1, abs_le.1 (hmem q.2 (abs_le.2 hq.2))⟩,
      ?_⟩)
    exact (thinBand_apply r a j q.1 q.2).symm

omit [IsManifold I ∞ S] in
/-- Bands which cross the wall vertically, made thinner by a factor `0 < r ≤ 1`, cross the wall
vertically. -/
theorem IsWallVertical.thinBand {W : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsWallVertical I W c a) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsWallVertical I W (thinBand r c) (thinBand r a) := by
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, r * t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  refine ⟨fun i p hp hW => ?_, fun j p hp hW => ?_, fun p hp q hq => ?_⟩
  · have hW' : (c i (p.1, r * p.2)).1 ∈ W := by
      rwa [← thinBand_apply r c i p.1 p.2]
    exact IsVerticalCrossing.of_forall_eq_scale hr hr1 univ_mem
      (fun s _ t => thinBand_apply r c i s t) (h.1 i (p.1, r * p.2) (hmem _ hp) hW')
  · have hW' : (a j (p.1, r * p.2)).1 ∈ W := by
      rwa [← thinBand_apply r a j p.1 p.2]
    exact IsVerticalCrossing.of_forall_eq_scale hr hr1 univ_mem
      (fun s _ t => thinBand_apply r a j s t) (h.2.1 j (p.1, r * p.2) ⟨hp.1, hmem _ hp.2⟩ hW')
  · exact h.2.2 p (bandSystemSet_thinBand_subset hr hr1 hp) q
      (bandSystemSet_thinBand_subset hr hr1 hq)

/-- **Thinning is a wall isotopy.**  A stated tangle whose bands cross the wall vertically is
joined by a wall isotopy to the stated tangle of its bands made thinner by a factor
`0 < r ≤ 1`. -/
theorem isWallIsotopic_thinBand_of_isWallVertical {W : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hP : IsTangleParam I (I.boundary S) c a)
    (hv : IsWallVertical I W c a) (σ : Fin m → Bool → ℤˣ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {T T' : StatedSurfaceTangle I S} (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hT' : T'.1 = (bandSystemSet (thinBand r c) (thinBand r a), bandEnds (thinBand r a) σ)) :
    StatedTangle.IsWallIsotopic W T T' := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, widthPath r p.1 * p.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_widthPath r).comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
  have hfun : ∀ {M : Type _} {k : ℕ} (b : Fin k → ℝ × ℝ → M) (i : Fin k),
      (fun p : ℝ × ℝ × ℝ => Skein.thinBand (widthPath r p.1) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, widthPath r p.1 * p.2.2) := by
    intro M k b i
    funext p
    simp [Skein.thinBand, widthAffine]
  refine ⟨n, m, fun u => Skein.thinBand (widthPath r u) c,
    fun u => Skein.thinBand (widthPath r u) a, σ, ⟨fun i => ?_, fun j => ?_⟩, fun u _ => ?_, ?_, ?_⟩
  · rw [hfun c i]
    exact (hP.1.1.1 i).comp hφ.contMDiff
  · rw [hfun a j]
    refine (hP.1.2.1 j).comp hφ.contMDiff.contMDiffOn ?_
    rintro ⟨u, t, s⟩ ⟨-, hp⟩
    have := widthAffine_mem_bandRect (widthPath_pos hr hr1 u) (widthPath_le_one hr1 u) hp
    rwa [widthAffine_apply, zero_add] at this
  · have hv' := hv.thinBand (widthPath_pos hr hr1 u) (widthPath_le_one hr1 u)
    exact ⟨hP.thinBand (widthPath_pos hr hr1 u) (widthPath_le_one hr1 u), hv'.1, hv'.2.1, hv'.2.2⟩
  · simp only [hT, widthPath_zero, thinBand_one]
  · simp only [hT', widthPath_one]

/-! ### Bands read through the components -/

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The thin bands of the component `k`. -/
theorem elim_thinBand_apply {M : Type*} (w : ℝ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M)
    (k : Fin n ⊕ Fin m) (s t : ℝ) :
    Sum.elim (thinBand w c) (thinBand w a) k (s, t) = Sum.elim c a k (s, w * t) := by
  rcases k with i | j
  · exact thinBand_apply w c i s t
  · exact thinBand_apply w a j s t

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The points of a system of bands are the points of its components at the parameters of the
cores and the transversal parameters in `[-1, 1]`. -/
theorem mem_bandSystemSet_iff_elim {M : Type*} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    {x : M} : x ∈ bandSystemSet c a ↔ ∃ k, ∃ s ∈ coreDom (n := n) (m := m) k,
      ∃ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a k (s, t) = x := by
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | hx)
    · exact ⟨Sum.inl i, s, mem_univ _, t, abs_le.1 ht, rfl⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact ⟨Sum.inr j, q.1, hq.1, q.2, hq.2, rfl⟩
  · rintro ⟨i | j, s, hs, t, ht, rfl⟩
    · exact Or.inl ⟨i, s, t, abs_le.2 ht, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht⟩, rfl⟩)

omit [IsManifold I ∞ S] in
/-- The vertical crossings of bands which cross the wall vertically, read through the
components. -/
theorem IsWallVertical.isVerticalCrossing_elim {W : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsWallVertical I W c a) (k : Fin n ⊕ Fin m) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ coreDom (n := n) (m := m) k) (hp2 : p.2 ∈ Icc (-1 : ℝ) 1)
    (hW : (Sum.elim c a k p).1 ∈ W) : IsVerticalCrossing I W (Sum.elim c a k) p := by
  rcases k with i | j
  · exact h.1 i p hp2 hW
  · exact h.2.1 j p ⟨hp1, hp2⟩ hW

omit [IsManifold I ∞ S] in
/-- Bands all of whose components have vertical crossings at their points over the wall, with
distinct heights over each component of the wall, cross the wall vertically. -/
theorem isWallVertical_of_elim {W : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : ∀ (k : Fin n ⊕ Fin m) (p : ℝ × ℝ), p.1 ∈ coreDom (n := n) (m := m) k →
      p.2 ∈ Icc (-1 : ℝ) 1 → (Sum.elim c a k p).1 ∈ W → IsVerticalCrossing I W (Sum.elim c a k) p)
    (h3 : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q) :
    IsWallVertical I W c a :=
  ⟨fun i p hp hW => h (Sum.inl i) p (mem_univ _) hp hW,
    fun j p hp hW => h (Sum.inr j) p hp.1 hp.2 hW, h3⟩

/-! ### Bands which are frozen near the wall -/

omit [IsManifold I ∞ S] in
/-- **Bands frozen near the wall.**  Let `(c₁, a₁)` and `(c₂, a₂)` be two systems of maps with
the same cores whose thin bands, of the widths `w₁` and `w₂`, cross the wall vertically.  Let
`(c', a')` be a third system with the same cores which, near every parameter of a core whose
transversal of half-length `w ≤ w₁, w₂` meets `W × ℝ`, coincides with `(c₁, a₁)` or with
`(c₂, a₂)`.  If the transversals of half-length `w` at the wall points of the two given systems
stay within `η` of the height of the core, and wall points of the cores over one component of
the wall whose heights differ by less than `2 η` are the same point, then the thin bands of
width `w` of `(c', a')` cross the wall vertically. -/
theorem isWallVertical_thinBand_of_frozen {W : Set S} {c₁ c₂ c' : Fin n → ℝ × ℝ → S × ℝ}
    {a₁ a₂ a' : Fin m → ℝ × ℝ → S × ℝ} {w₁ w₂ w η : ℝ} (hw : 0 < w) (hw₁ : w ≤ w₁)
    (hw₂ : w ≤ w₂) (hv₁ : IsWallVertical I W (thinBand w₁ c₁) (thinBand w₁ a₁))
    (hv₂ : IsWallVertical I W (thinBand w₂ c₂) (thinBand w₂ a₂))
    (hper : ∀ i s t, c' i (s + 1, t) = c' i (s, t)) (hs₁ : SameCores c' c₁ a' a₁)
    (hfroz : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t : ℝ, |t| ≤ w →
      (Sum.elim c' a' k (s, t)).1 ∈ W → ∃ U ∈ 𝓝 s,
        (∀ s' ∈ U, ∀ t', Sum.elim c' a' k (s', t') = Sum.elim c₁ a₁ k (s', t')) ∨
        (∀ s' ∈ U, ∀ t', Sum.elim c' a' k (s', t') = Sum.elim c₂ a₂ k (s', t')))
    (hη₁ : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c₁ a₁ k s).1 ∈ W → ∀ t : ℝ, |t| ≤ w →
      |(Sum.elim c₁ a₁ k (s, t)).2 - (core c₁ a₁ k s).2| < η)
    (hη₂ : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c₁ a₁ k s).1 ∈ W → ∀ t : ℝ, |t| ≤ w →
      |(Sum.elim c₂ a₂ k (s, t)).2 - (core c₁ a₁ k s).2| < η)
    (hsep : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core c₁ a₁ k s).1 ∈ W → (core c₁ a₁ k' s').1 ∈ W →
      connectedComponentIn W (core c₁ a₁ k s).1 = connectedComponentIn W (core c₁ a₁ k' s').1 →
      |(core c₁ a₁ k s).2 - (core c₁ a₁ k' s').2| < 2 * η → SameParam k k' s s') :
    IsWallVertical I W (thinBand w c') (thinBand w a') := by
  have hw₁0 : 0 < w₁ := hw.trans_le hw₁
  have hw₂0 : 0 < w₂ := hw.trans_le hw₂
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
  have hcore : ∀ k s, Sum.elim c' a' k (s, 0) = core c' a' k s := by
    rintro (i | j) s <;> rfl
  -- the vertical crossings
  have hvc : ∀ (k : Fin n ⊕ Fin m) (p : ℝ × ℝ), p.1 ∈ coreDom (n := n) (m := m) k →
      p.2 ∈ Icc (-1 : ℝ) 1 → (Sum.elim (thinBand w c') (thinBand w a') k p).1 ∈ W →
      IsVerticalCrossing I W (Sum.elim (thinBand w c') (thinBand w a') k) p := by
    intro k p hp1 hp2 hW
    have hW' : (Sum.elim c' a' k (p.1, w * p.2)).1 ∈ W := by
      rwa [← elim_thinBand_apply w c' a' k p.1 p.2]
    obtain ⟨U, hU, hcase⟩ := hfroz k p.1 hp1 (w * p.2) (habs _ hp2) hW'
    have hp1U : p.1 ∈ U := mem_of_mem_nhds hU
    -- the same argument for the two systems
    have key : ∀ {c₀ : Fin n → ℝ × ℝ → S × ℝ} {a₀ : Fin m → ℝ × ℝ → S × ℝ} {w₀ : ℝ}, 0 < w₀ →
        w ≤ w₀ → IsWallVertical I W (thinBand w₀ c₀) (thinBand w₀ a₀) →
        (∀ s' ∈ U, ∀ t', Sum.elim c' a' k (s', t') = Sum.elim c₀ a₀ k (s', t')) →
        IsVerticalCrossing I W (Sum.elim (thinBand w c') (thinBand w a') k) p := by
      intro c₀ a₀ w₀ hw₀ hle hv₀ heq
      have hr : 0 < w / w₀ := div_pos hw hw₀
      have hr1 : w / w₀ ≤ 1 := (div_le_one hw₀).2 hle
      have hmul : ∀ t : ℝ, w₀ * (w / w₀ * t) = w * t := fun t => by
        field_simp
      have hmem : w / w₀ * p.2 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by nlinarith [hp2.1, hp2.2], by nlinarith [hp2.1, hp2.2]⟩
      refine IsVerticalCrossing.of_forall_eq_scale
        (b := Sum.elim (thinBand w₀ c₀) (thinBand w₀ a₀) k) hr hr1 hU (fun s hs t => ?_) ?_
      · rw [elim_thinBand_apply, elim_thinBand_apply, hmul, heq s hs]
      · refine hv₀.isVerticalCrossing_elim k hp1 hmem ?_
        rw [elim_thinBand_apply, hmul, ← heq p.1 hp1U]
        exact hW'
    rcases hcase with heq | heq
    · exact key hw₁0 hw₁ hv₁ heq
    · exact key hw₂0 hw₂ hv₂ heq
  refine isWallVertical_of_elim hvc fun p hp q hq hpW hqW hcomp hh => ?_
  obtain ⟨k, s, hs, t, ht, rfl⟩ := mem_bandSystemSet_iff_elim.1 hp
  obtain ⟨k', s', hs', t', ht', rfl⟩ := mem_bandSystemSet_iff_elim.1 hq
  have hvp := hvc k (s, t) hs ht hpW
  have hvq := hvc k' (s', t') hs' ht' hqW
  -- the base points are the base points of the cores
  have hbase : ∀ {k : Fin n ⊕ Fin m} {s t : ℝ}, s ∈ coreDom (n := n) (m := m) k →
      IsVerticalCrossing I W (Sum.elim (thinBand w c') (thinBand w a') k) (s, t) →
      (Sum.elim (thinBand w c') (thinBand w a') k (s, t)).1 = (core c₁ a₁ k s).1 := by
    intro k s t hs hv
    have h0 := hv.1 0 ⟨by norm_num, by norm_num⟩
    rw [← h0, elim_thinBand_apply, mul_zero, hcore, hs₁ k s hs]
  have hbp := hbase hs hvp
  have hbq := hbase hs' hvq
  rw [hbp] at hpW hcomp
  rw [hbq] at hqW hcomp
  -- the heights are near the heights of the cores
  have hheight : ∀ {k : Fin n ⊕ Fin m} {s t : ℝ}, s ∈ coreDom (n := n) (m := m) k →
      t ∈ Icc (-1 : ℝ) 1 → (core c₁ a₁ k s).1 ∈ W →
      (Sum.elim c' a' k (s, w * t)).1 ∈ W →
      |(Sum.elim (thinBand w c') (thinBand w a') k (s, t)).2 - (core c₁ a₁ k s).2| < η := by
    intro k s t hs ht hsW hW'
    obtain ⟨U, hU, hcase⟩ := hfroz k s hs (w * t) (habs _ ht) hW'
    have hsU : s ∈ U := mem_of_mem_nhds hU
    rw [elim_thinBand_apply]
    rcases hcase with heq | heq
    · rw [heq s hsU]
      exact hη₁ k s hs hsW (w * t) (habs _ ht)
    · rw [heq s hsU]
      exact hη₂ k s hs hsW (w * t) (habs _ ht)
  have hWp' : (Sum.elim c' a' k (s, w * t)).1 ∈ W := by
    rw [← elim_thinBand_apply w c' a' k s t, hbp]
    exact hpW
  have hWq' : (Sum.elim c' a' k' (s', w * t')).1 ∈ W := by
    rw [← elim_thinBand_apply w c' a' k' s' t', hbq]
    exact hqW
  have h1 := hheight hs ht hpW hWp'
  have h2 := hheight hs' ht' hqW hWq'
  have hlt : |(core c₁ a₁ k s).2 - (core c₁ a₁ k' s').2| < 2 * η := by
    rw [hh] at h1
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨rfl, hss⟩ := hsep k k' s hs s' hs' hpW hqW hcomp hlt
  -- the two points lie on one transversal
  have hsame : Sum.elim (thinBand w c') (thinBand w a') k (s', t') =
      Sum.elim (thinBand w c') (thinBand w a') k (s, t') := by
    rcases hss with rfl | ⟨hk, z, rfl⟩
    · rfl
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      simp only [Sum.elim_inl, thinBand_apply]
      exact apply_add_int_of_periodic (hper i) z s (w * t')
  rw [hsame] at hh ⊢
  have hinj := hvp.2.1.injOn ht ht' hh
  rw [hinj]

/-! ### The wall points of transverse cores -/

section WallPoints

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {W X : Set S}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **Wall points of transverse cores are isolated.**  A wall point of cores transverse to the
wall is the only wall point on a short arc of its core about it, which lies in the interior of
the parameters of the core and over the unit disc of a wall chart. -/
theorem IsCoreTransverse.exists_pos_forall_eq_of_mem_wall (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W) (hg : IsTangleGerm I X c a) (h : IsCoreTransverse o W c a)
    {k : Fin n ⊕ Fin m} {s₀ : ℝ} (hs₀ : s₀ ∈ coreDom (n := n) (m := m) k)
    (hW₀ : (core c a k s₀).1 ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k) ∧
      (∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k s).1 ∈ W → s = s₀) ∧
      ∃ e ψ, IsWallChart o W e ψ ∧
        ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k s).1 ∈ e.symm '' Metric.ball 0 1 := by
  have hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, ψ, hψ, hxe, -⟩ := exists_isWallChart hE o hW hx univ_mem
    exact ⟨e, ψ, hψ, hxe⟩
  obtain ⟨e, ψ, hψ, hxe, hex, -⟩ := exists_isWallChart hE o hW hW₀ univ_mem
  have hopen : IsOpen (e.symm '' Metric.ball 0 1) :=
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by
      rw [OpenPartialHomeomorph.symm_source, hψ.isFibreChart.target_eq]
      exact subset_univ _)
  have hmem : (core c a k s₀).1 ∈ e.symm '' Metric.ball 0 1 :=
    ⟨0, Metric.mem_ball_self one_pos, by rw [← hex, e.left_inv hxe]⟩
  have h1 : ∀ᶠ s in 𝓝 s₀, s ∈ interior (coreDom (n := n) (m := m) k) :=
    isOpen_interior.mem_nhds (hψ.mem_interior_coreDom hg hs₀ hxe)
  have h2 : ∀ᶠ s in 𝓝 s₀, s ≠ s₀ → (core c a k s).1 ∉ W :=
    eventually_nhdsWithin_iff.1 (h.eventually_notMem_wall hchart hg hs₀ hW₀)
  have h3 : ∀ᶠ s in 𝓝 s₀, (core c a k s).1 ∈ e.symm '' Metric.ball 0 1 :=
    (continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs₀ hxe)).eventually
      (hopen.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
  have hmemball : ∀ s ∈ Icc (s₀ - ε / 2) (s₀ + ε / 2), s ∈ Metric.ball s₀ ε := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨ε / 2, half_pos hε, fun s hs => (hball s (hmemball s hs)).1, fun s hs hsW => ?_, e, ψ,
    hψ, fun s hs => (hball s (hmemball s hs)).2.2⟩
  by_contra hne
  exact (hball s (hmemball s hs)).2.1 hne hsW

/-- **Zones about the wall points.**  Let the cores of a germ of a tangle be transverse to the
wall.  Every wall parameter `p` (a component and a parameter of its core at a wall point) has
a short arc of its core about it, as in `IsCoreTransverse.exists_pos_forall_eq_of_mem_wall`; a
smooth function `μ p` of the parameter of the core, of period `1`, which vanishes outside the
translates of this arc; and an open set `U p` of parameters about it, invariant under the
integers, on which `μ p = 1` and `μ q = 0` for the other wall parameters `q` of the same
component. -/
theorem IsCoreTransverse.exists_wallZones (hE : Module.finrank ℝ E = 2) (hW : IsWallCurve I W)
    (hg : IsTangleGerm I X c a) (h : IsCoreTransverse o W c a) :
    ∃ (δ : (Fin n ⊕ Fin m) × ℝ → ℝ) (μ : (Fin n ⊕ Fin m) × ℝ → ℝ → ℝ)
      (U : (Fin n ⊕ Fin m) × ℝ → Set ℝ), ∀ p ∈ wallParams W c a,
      (0 < δ p ∧ Icc (p.2 - δ p) (p.2 + δ p) ⊆ interior (coreDom (n := n) (m := m) p.1) ∧
        (∀ s ∈ Icc (p.2 - δ p) (p.2 + δ p), (core c a p.1 s).1 ∈ W → s = p.2) ∧
        ∃ e ψ, IsWallChart o W e ψ ∧
          ∀ s ∈ Icc (p.2 - δ p) (p.2 + δ p), (core c a p.1 s).1 ∈ e.symm '' Metric.ball 0 1) ∧
      (ContDiff ℝ ∞ (μ p) ∧ (∀ s, μ p (s + 1) = μ p s) ∧
        ∀ s, μ p s ≠ 0 → ∃ z : ℤ, s - z ∈ Ioo (p.2 - δ p) (p.2 + δ p)) ∧
      IsOpen (U p) ∧ p.2 ∈ U p ∧ (∀ s ∈ U p, ∀ z : ℤ, s + z ∈ U p) ∧
      ∀ s ∈ U p, μ p s = 1 ∧ ∀ q ∈ wallParams W c a, q ≠ p → q.1 = p.1 → μ q s = 0 := by
  have hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, ψ, hψ, hxe, -⟩ := exists_isWallChart hE o hW hx univ_mem
    exact ⟨e, ψ, hψ, hxe⟩
  have hfin : (wallParams W c a).Finite := h.finite_wallParams hW.isClosed hchart hg
  have hδ : ∀ p ∈ wallParams W c a, ∃ δ : ℝ, 0 < δ ∧
      Icc (p.2 - δ) (p.2 + δ) ⊆ interior (coreDom (n := n) (m := m) p.1) ∧
      (∀ s ∈ Icc (p.2 - δ) (p.2 + δ), (core c a p.1 s).1 ∈ W → s = p.2) ∧
      ∃ e ψ, IsWallChart o W e ψ ∧
        ∀ s ∈ Icc (p.2 - δ) (p.2 + δ), (core c a p.1 s).1 ∈ e.symm '' Metric.ball 0 1 :=
    fun p hp => h.exists_pos_forall_eq_of_mem_wall hE hW hg (mem_coreDom_of_mem_wallParams hp)
      hp.2.2
  choose! δ hδ0 hδint hδone hδchart using hδ
  -- the translates of the arcs
  set G : (Fin n ⊕ Fin m) × ℝ → Set ℝ :=
    fun p => {s | ∃ z : ℤ, s - z ∈ Ioo (p.2 - δ p) (p.2 + δ p)} with hGdef
  have hGopen : ∀ p, IsOpen (G p) := fun p => by
    have hG : G p = ⋃ z : ℤ, (fun s : ℝ => s - z) ⁻¹' Ioo (p.2 - δ p) (p.2 + δ p) := by
      ext s
      simp only [hGdef, mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [hG]
    exact isOpen_iUnion fun z => isOpen_Ioo.preimage (continuous_id.sub continuous_const)
  have hGper : ∀ p s, s + 1 ∈ G p ↔ s ∈ G p := fun p s => by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z - 1, ?_⟩
      have he : s - ((z - 1 : ℤ) : ℝ) = s + 1 - z := by
        push_cast
        ring
      rwa [he]
    · rintro ⟨z, hz⟩
      refine ⟨z + 1, ?_⟩
      have he : s + 1 - ((z + 1 : ℤ) : ℝ) = s - z := by
        push_cast
        ring
      rwa [he]
  have hbump : ∀ p ∈ wallParams W c a, ∃ (μ : ℝ → ℝ) (F : Set ℝ), ContDiff ℝ ∞ μ ∧
      (∀ s, μ (s + 1) = μ s) ∧ (∀ᶠ s in 𝓝 p.2, μ s = 1) ∧ IsClosed F ∧ F ⊆ G p ∧
      ∀ s, s ∉ F → μ s = 0 := fun p hp => by
    obtain ⟨μ, F, h1, h2, -, h4, h5, -, h7, h8⟩ :=
      Skein.Fibred.exists_periodic_bump (hGopen p) (s₀ := p.2)
        ⟨0, by simp [hδ0 p hp]⟩ (hGper p)
    exact ⟨μ, F, h1, h2, h4, h5, h7, h8⟩
  choose! μ F hμsmooth hμper hμone hFclosed hFG hμzero using hbump
  -- the functions have period `1`, hence every integer is a period
  have hμint : ∀ p ∈ wallParams W c a, ∀ (z : ℤ) (s : ℝ), μ p (s - z) = μ p s := fun p hp z s => by
    have hper : Function.Periodic (μ p) 1 := hμper p hp
    simpa using (hper.int_mul z).sub_eq s
  -- another wall parameter of the same component is not on the translates of the arc
  have hnot : ∀ p ∈ wallParams W c a, ∀ q ∈ wallParams W c a, q ≠ p → q.1 = p.1 → p.2 ∉ G q := by
    rintro ⟨k, s⟩ hp ⟨k', s'⟩ hq hne hk ⟨z, hz⟩
    obtain rfl : k' = k := hk
    have hzI := Ioo_subset_Icc_self hz
    have hint := hδint _ hq hzI
    have hs01 : s ∈ Icc (0 : ℝ) 1 := hp.1
    have hs01' : s' ∈ Icc (0 : ℝ) 1 := hq.1
    -- the translate is the same point of the tangle
    have hsp : SameParam k' k' (s - z) s := by
      rcases k' with i | j
      · exact ⟨rfl, Or.inr ⟨rfl, z, by ring⟩⟩
      · have hint' : s - z ∈ Ioo (0 : ℝ) 1 := by
          rwa [coreDom_inr, interior_Icc] at hint
        have h1 : (z : ℝ) < 1 := by linarith [hint'.1, hs01.2]
        have h2 : (-1 : ℝ) < z := by linarith [hint'.2, hs01.1]
        have h1' : z < 1 := by exact_mod_cast h1
        have h2' : -1 < z := by exact_mod_cast h2
        obtain rfl : z = 0 := by omega
        exact ⟨rfl, Or.inl (by simp)⟩
    have hwall : (core c a k' (s - z)).1 ∈ W := by
      rw [SameParam.core_eq hg hsp]
      exact hp.2.2
    have heq : s - z = s' := hδone _ hq _ hzI hwall
    have hz0 : z = 0 := by
      have hlt : (z : ℝ) < 1 ∧ (-1 : ℝ) < z := by
        rcases k' with i | j
        · have h1 : s < 1 := hp.2.1 rfl
          have h2 : s' < 1 := hq.2.1 rfl
          constructor <;> linarith [hs01.1, hs01'.1]
        · have hint' : s - z ∈ Ioo (0 : ℝ) 1 := by
            rwa [coreDom_inr, interior_Icc] at hint
          constructor <;> linarith [hint'.1, hint'.2, hs01.1, hs01.2]
      have h1' : z < 1 := by exact_mod_cast hlt.1
      have h2' : -1 < z := by exact_mod_cast hlt.2
      omega
    subst hz0
    refine hne ?_
    rw [← heq]
    simp
  refine ⟨δ, μ, fun p => {s | ∀ᶠ s' in 𝓝 s, μ p s' = 1 ∧
    ∀ q ∈ wallParams W c a, q ≠ p → q.1 = p.1 → μ q s' = 0}, fun p hp =>
    ⟨⟨hδ0 p hp, hδint p hp, hδone p hp, hδchart p hp⟩, ⟨hμsmooth p hp, hμper p hp, fun s hs => ?_⟩,
      isOpen_setOfPred_eventually_nhds, ?_, fun s hs z => ?_, fun s hs => hs.self_of_nhds⟩⟩
  · by_contra hno
    exact hs (hμzero p hp s fun hF => hno (hFG p hp hF))
  · refine (hμone p hp).and ((eventually_all_finite hfin).2 fun q hq => ?_)
    by_cases hqp : q ≠ p ∧ q.1 = p.1
    · have hout : p.2 ∉ F q := fun hF => hnot p hp q hq hqp.1 hqp.2 (hFG q hq hF)
      filter_upwards [(hFclosed q hq).isOpen_compl.mem_nhds hout] with s hs _ _
      exact hμzero q hq s hs
    · exact Eventually.of_forall fun s h1 h2 => absurd ⟨h1, h2⟩ hqp
  · have ht : Tendsto (fun x : ℝ => x - z) (𝓝 (s + z)) (𝓝 s) := by
      have hc : Continuous fun x : ℝ => x - (z : ℝ) := continuous_id.sub continuous_const
      simpa using hc.tendsto (s + z)
    filter_upwards [ht.eventually hs] with x hx
    refine ⟨by rw [← hμint p hp z x]; exact hx.1, fun q hq hqp hqk => ?_⟩
    rw [← hμint q hq z x]
    exact hx.2 q hq hqp hqk

end WallPoints

/-! ### Hybrids which are frozen near the wall -/

section Frozen

variable {W X : Set S}

omit [IsManifold I ∞ S] in
/-- The transversals of a germ of a tangle are continuous. -/
theorem IsTangleGerm.continuous_elim_transversal {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) : Continuous fun t : ℝ => Sum.elim c a k (s, t) := by
  rcases k with i | j
  · exact (hg.closed.1 i).continuous.comp (continuous_const.prodMk continuous_id)
  · exact (hg.contMDiffOn j).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun t => ⟨hs, mem_univ _⟩

omit [IsManifold I ∞ S] in
/-- **Hybrids frozen on zones about the wall points cross the wall vertically.**  Let `(C, A)`
be a family of germs of tangles with constant cores whose two ends have thin bands, of the
widths `w₁` and `w₂`, crossing the wall vertically, and let every wall parameter `p` of the
cores have an open set `U p` of parameters about it, invariant under the integers.  Then, for
all small widths `w`, the thin bands of every hybrid of the family, whose time `L k s` depends
on the parameter `s` of the core `k` and is constantly `0` or constantly `1` on each zone
`U p`, cross the wall vertically. -/
theorem IsTangleGermFamily.exists_pos_forall_isWallVertical_hybrid (hW : IsClosed W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, SameCores (C u) (C 0) (A u) (A 0))
    (hheights : HasDistinctWallHeights W (C 0) (A 0))
    (hfin : (wallParams W (C 0) (A 0)).Finite) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hv₁ : IsWallVertical I W (thinBand w₁ (C 0)) (thinBand w₁ (A 0)))
    (hv₂ : IsWallVertical I W (thinBand w₂ (C 1)) (thinBand w₂ (A 1)))
    {U : (Fin n ⊕ Fin m) × ℝ → Set ℝ}
    (hU : ∀ p ∈ wallParams W (C 0) (A 0), IsOpen (U p) ∧ p.2 ∈ U p ∧
      ∀ s ∈ U p, ∀ z : ℤ, s + z ∈ U p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → ∀ L : Fin n ⊕ Fin m → ℝ → ℝ,
      (∀ i s, L (Sum.inl i) (s + 1) = L (Sum.inl i) s) →
      (∀ p ∈ wallParams W (C 0) (A 0),
        (∀ s ∈ U p, L p.1 s = 0) ∨ (∀ s ∈ U p, L p.1 s = 1)) →
      IsWallVertical I W (thinBand w fun i q => C (Fibred.step (L (Sum.inl i) q.1)) i q)
        (thinBand w fun j q => A (Fibred.step (L (Sum.inr j) q.1)) j q) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hg₁ := hG.isTangleGerm h0
  have hg₂ := hG.isTangleGerm h1
  -- parameters which are the same point of the tangle
  have helim : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (k : Fin n ⊕ Fin m) (s s' : ℝ), SameParam k k s' s →
      ∀ t, Sum.elim (C u) (A u) k (s', t) = Sum.elim (C u) (A u) k (s, t) := by
    rintro u hu k s s' ⟨-, rfl | ⟨hk, z, rfl⟩⟩ t
    · rfl
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      exact (apply_add_int_of_periodic ((hG.isTangleGerm hu).closed.2.1 i) z s' t).symm
  have hred : ∀ (k : Fin n ⊕ Fin m), ∀ s ∈ coreDom (n := n) (m := m) k,
      ∃ s' ∈ Icc (0 : ℝ) 1, (k.isLeft → s' < 1) ∧ SameParam k k s' s := by
    rintro (i | j) s hs
    · exact ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        fun _ => Int.fract_lt_one s, rfl, Or.inr ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩⟩
    · exact ⟨s, hs, fun hk => absurd hk (by simp), SameParam.rfl⟩
  have hzone : ∀ p ∈ wallParams W (C 0) (A 0), ∀ s s' : ℝ, SameParam p.1 p.1 s' s →
      s' ∈ U p → s ∈ U p := by
    rintro p hp s s' ⟨-, rfl | ⟨-, z, rfl⟩⟩ hs'
    · exact hs'
    · exact (hU p hp).2.2 s' hs' z
  -- the reduced parameter of a wall point is a wall parameter
  have hwp : ∀ (k : Fin n ⊕ Fin m), ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C 0) (A 0) k s).1 ∈ W → ∃ p ∈ wallParams W (C 0) (A 0), p.1 = k ∧
        SameParam k k p.2 s := by
    intro k s hs hsW
    obtain ⟨s', hs', hlt, hsp⟩ := hred k s hs
    exact ⟨(k, s'), ⟨hs', hlt, by rw [SameParam.core_eq hg₁ hsp]; exact hsW⟩, rfl, hsp⟩
  -- the parameters away from the zones
  set K : Fin n ⊕ Fin m → Set ℝ := fun k =>
    Icc (0 : ℝ) 1 ∩ ⋂ p ∈ wallParams W (C 0) (A 0), ⋂ (_ : p.1 = k), (U p)ᶜ with hKdef
  have hKc : ∀ k, IsCompact (K k) := fun k =>
    isCompact_Icc.inter_right (isClosed_biInter fun p hp => isClosed_iInter fun _ =>
      (hU p hp).1.isClosed_compl)
  have hKdom : ∀ k, K k ⊆ coreDom (n := n) (m := m) k := fun k s hs =>
    Icc_subset_coreDom k hs.1
  have hKW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ K k, (core (C u) (A u) k s).1 ∉ W := by
    intro u hu k s hs hsW
    rw [hcore u hu k s (hKdom k hs)] at hsW
    obtain ⟨p, hp, rfl, hsp⟩ := hwp k s (hKdom k hs) hsW
    have hsU : s ∈ U p := hzone p hp s p.2 hsp (hU p hp).2.1
    have hs2 := hs.2
    simp only [mem_iInter, mem_compl_iff] at hs2
    exact hs2 p hp rfl hsU
  obtain ⟨ε₃, hε₃, hoff⟩ := hG.exists_pos_forall_notMem_wall hW hKc hKdom hKW
  have hclaim : ∀ (k : Fin n ⊕ Fin m), ∀ s ∈ coreDom (n := n) (m := m) k,
      (∃ p ∈ wallParams W (C 0) (A 0), p.1 = k ∧ s ∈ U p) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ ε₃ → (Sum.elim (C u) (A u) k (s, t)).1 ∉ W := by
    intro k s hs
    obtain ⟨s', hs', -, hsp⟩ := hred k s hs
    by_cases hK : s' ∈ K k
    · right
      intro u hu t ht
      rw [← helim u hu k s s' hsp t]
      exact hoff u hu k s' hK t ht
    · left
      simp only [hKdef, mem_inter_iff, hs', true_and, mem_iInter, mem_compl_iff, not_forall,
        not_not] at hK
      obtain ⟨p, hp, rfl, hsU⟩ := hK
      exact ⟨p, hp, rfl, hzone p hp s s' hsp hsU⟩
  -- the heights of the wall points are apart
  set P := hfin.toFinset with hPdef
  have hP : ∀ x, x ∈ P ↔ x ∈ wallParams W (C 0) (A 0) := fun x => hfin.mem_toFinset
  set hgt : (Fin n ⊕ Fin m) × ℝ → ℝ := fun p => (core (C 0) (A 0) p.1 p.2).2 with hhgt
  obtain ⟨η, hη, hηsep⟩ : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ P, ∀ q ∈ P, hgt p ≠ hgt q →
      2 * η ≤ |hgt p - hgt q| := by
    rcases ((P ×ˢ P).filter fun x => hgt x.1 ≠ hgt x.2).eq_empty_or_nonempty with hem | hne
    · refine ⟨1, one_pos, fun p hp q hq hpq => ?_⟩
      have : (p, q) ∈ (P ×ˢ P).filter fun x => hgt x.1 ≠ hgt x.2 :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
      rw [hem] at this
      exact absurd this (Finset.notMem_empty _)
    · obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image _ (fun x => |hgt x.1 - hgt x.2|) hne
      refine ⟨|hgt x₀.1 - hgt x₀.2| / 2,
        half_pos (abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hx₀).2)), fun p hp q hq hpq => ?_⟩
      have := hmin (p, q) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩)
      linarith
  -- the transversals at the wall points stay near the heights of the cores
  have hε₄ : ∀ p ∈ P, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε →
      |(Sum.elim (C 0) (A 0) p.1 (p.2, t)).2 - hgt p| < η ∧
      |(Sum.elim (C 1) (A 1) p.1 (p.2, t)).2 - hgt p| < η := by
    intro p hp
    have hpd : p.2 ∈ coreDom (n := n) (m := m) p.1 :=
      mem_coreDom_of_mem_wallParams ((hP p).1 hp)
    have hc₁ : Continuous fun t : ℝ => (Sum.elim (C 0) (A 0) p.1 (p.2, t)).2 :=
      continuous_snd.comp (hg₁.continuous_elim_transversal hpd)
    have hc₂ : Continuous fun t : ℝ => (Sum.elim (C 1) (A 1) p.1 (p.2, t)).2 :=
      continuous_snd.comp (hg₂.continuous_elim_transversal hpd)
    have hval₁ : (Sum.elim (C 0) (A 0) p.1 (p.2, 0)).2 = hgt p := by
      rcases p with ⟨i | j, s⟩ <;> rfl
    have hval₂ : (Sum.elim (C 1) (A 1) p.1 (p.2, 0)).2 = hgt p := by
      change _ = (core (C 0) (A 0) p.1 p.2).2
      rw [← hcore 1 h1 p.1 p.2 hpd]
      rcases p with ⟨i | j, s⟩ <;> rfl
    obtain ⟨d₁, hd₁, hb₁⟩ := Metric.continuous_iff.1 hc₁ 0 η hη
    obtain ⟨d₂, hd₂, hb₂⟩ := Metric.continuous_iff.1 hc₂ 0 η hη
    refine ⟨min d₁ d₂ / 2, half_pos (lt_min hd₁ hd₂), fun t ht => ⟨?_, ?_⟩⟩
    · have := hb₁ t (by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt ht (by linarith [min_le_left d₁ d₂]))
      rwa [Real.dist_eq, hval₁] at this
    · have := hb₂ t (by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt ht (by linarith [min_le_right d₁ d₂]))
      rwa [Real.dist_eq, hval₂] at this
  choose! ε₄ hε₄pos hε₄b using hε₄
  obtain ⟨ε₅, hε₅, hε₅le⟩ : ∃ ε₅ : ℝ, 0 < ε₅ ∧ ∀ p ∈ P, ε₅ ≤ ε₄ p := by
    rcases P.eq_empty_or_nonempty with hem | hne
    · exact ⟨1, one_pos, fun p hp => by rw [hem] at hp; exact absurd hp (Finset.notMem_empty _)⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P ε₄ hne
      exact ⟨ε₄ p₀, hε₄pos p₀ hp₀, hmin⟩
  -- the heights of the transversals at all wall points
  have hηall : ∀ u ∈ ({0, 1} : Set ℝ), ∀ (k : Fin n ⊕ Fin m),
      ∀ s ∈ coreDom (n := n) (m := m) k, (core (C 0) (A 0) k s).1 ∈ W → ∀ t : ℝ, |t| ≤ ε₅ →
      |(Sum.elim (C u) (A u) k (s, t)).2 - (core (C 0) (A 0) k s).2| < η := by
    intro u hu k s hs hsW t ht
    obtain ⟨p, hp, rfl, hsp⟩ := hwp k s hs hsW
    have hu01 : u ∈ Icc (0 : ℝ) 1 := by
      rcases hu with rfl | rfl
      · exact h0
      · exact h1
    rw [← helim u hu01 p.1 s p.2 hsp t, ← SameParam.core_eq hg₁ hsp]
    have hb := hε₄b p ((hP p).2 hp) t (ht.trans (hε₅le p ((hP p).2 hp)))
    rcases hu with rfl | rfl
    · exact hb.1
    · exact hb.2
  refine ⟨min (min w₁ w₂) (min ε₃ ε₅), lt_min (lt_min hw₁ hw₂) (lt_min hε₃ hε₅),
    fun w hw hwle L hLper hL => ?_⟩
  have hww₁ : w ≤ w₁ := hwle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hww₂ : w ≤ w₂ := hwle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwε₃ : w ≤ ε₃ := hwle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwε₅ : w ≤ ε₅ := hwle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have key : ∀ (k : Fin n ⊕ Fin m) (s t : ℝ),
      Sum.elim (fun i q => C (Fibred.step (L (Sum.inl i) q.1)) i q)
        (fun j q => A (Fibred.step (L (Sum.inr j) q.1)) j q) k (s, t) =
      Sum.elim (C (Fibred.step (L k s))) (A (Fibred.step (L k s))) k (s, t) := by
    rintro (i | j) s t <;> rfl
  refine isWallVertical_thinBand_of_frozen (η := η) hw hww₁ hww₂ hv₁ hv₂ (fun i s t => ?_)
    (fun k s hs => ?_) (fun k s hs t ht hsW => ?_)
    (fun k s hs hsW t ht => hηall 0 (Or.inl rfl) k s hs hsW t (ht.trans hwε₅))
    (fun k s hs hsW t ht => hηall 1 (Or.inr rfl) k s hs hsW t (ht.trans hwε₅))
    (fun k k' s hs s' hs' hsW hsW' hcomp hlt => ?_)
  · change C (Fibred.step (L (Sum.inl i) (s + 1))) i (s + 1, t) =
      C (Fibred.step (L (Sum.inl i) s)) i (s, t)
    rw [hLper i s]
    exact (hG.isTangleGerm (Fibred.step_mem_Icc _)).closed.2.1 i s t
  · have := hcore _ (Fibred.step_mem_Icc (L k s)) k s hs
    rw [← this]
    rcases k with i | j <;> rfl
  · rw [key] at hsW
    rcases hclaim k s hs with ⟨p, hp, rfl, hsU⟩ | hno
    · refine ⟨U p, (hU p hp).1.mem_nhds hsU, ?_⟩
      rcases hL p hp with hz | ho
      · left
        intro s' hs' t'
        rw [key, hz s' hs', Fibred.step_eq_zero (by norm_num)]
      · right
        intro s' hs' t'
        rw [key, ho s' hs', Fibred.step_eq_one (by norm_num)]
    · exact absurd hsW (hno _ (Fibred.step_mem_Icc _) t (ht.trans hwε₃))
  · obtain ⟨p, hp, rfl, hsp⟩ := hwp k s hs hsW
    obtain ⟨q, hq, rfl, hsq⟩ := hwp k' s' hs' hsW'
    have e₁ : (core (C 0) (A 0) p.1 s).2 = hgt p := by rw [← SameParam.core_eq hg₁ hsp]
    have e₂ : (core (C 0) (A 0) q.1 s').2 = hgt q := by rw [← SameParam.core_eq hg₁ hsq]
    refine hheights p.1 q.1 s hs s' hs' hsW hsW' hcomp ?_
    rw [e₁, e₂] at hlt ⊢
    by_contra hne
    exact absurd (hηsep p ((hP p).2 hp) q ((hP q).2 hq) hne) (not_le.2 hlt)

end Frozen

/-! ### Two vertical realisations of one germ -/

section Unique

variable [FiniteDimensional ℝ E] [T2Space S]

/-- **Uniqueness, from the twist through the wall.**  Two vertical realisations of one
germ of a tangle are equivalent under the moves of the wall presentation, as soon as this holds
for the thin bands of the two ends of every homotopy of framings which moves the bands only
along one short arc of one core, over the unit disc of a wall chart and with at most one wall
point (`hlocal`).

The homotopy of framings between the two realisations is first frozen near all the wall points
of the cores, by hybrids: a wall isotopy.  It is then released at one wall point at a time. -/
theorem IsVerticalRealisation.wallEquiv_of (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    (hlocal : ∀ {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
      {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}, IsWallChart o W e ψ →
      ∀ {G : ℝ → Fin n → ℝ × ℝ → S × ℝ} {B : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) G B →
      (∀ u ∈ Icc (0 : ℝ) 1, SameCores (G u) (G 0) (B u) (B 0)) →
      IsCoreGood o W (G 0) (B 0) →
      ∀ {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ},
      Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k₀) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        (¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s') →
        ∀ t, Sum.elim (G u) (B u) k (s, t) = Sum.elim (G 0) (B 0) k (s, t)) →
      (∀ s ∈ Icc s₁ s₂, (core (G 0) (B 0) k₀ s).1 ∈ e.symm '' Metric.ball 0 1) →
      (∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂, (core (G 0) (B 0) k₀ s).1 ∈ W →
        (core (G 0) (B 0) k₀ s').1 ∈ W → s = s') →
      ∀ {w : ℝ}, 0 < w →
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsTangleParam I (I.boundary S) (thinBand w (G u)) (thinBand w (B u))) →
      (∀ u ∈ ({0, 1} : Set ℝ), IsWallVertical I W (thinBand w (G u)) (thinBand w (B u))) →
      ∀ (σ : Fin m → Bool → ℤˣ) {T T' : StatedSurfaceTangle I S},
      T.1 = (bandSystemSet (thinBand w (G 0)) (thinBand w (B 0)),
        bandEnds (thinBand w (B 0)) σ) →
      T'.1 = (bandSystemSet (thinBand w (G 1)) (thinBand w (B 1)),
        bandEnds (thinBand w (B 1)) σ) →
      WallEquiv o W T T')
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ}
    {T T' : StatedSurfaceTangle I S} (hT : IsVerticalRealisation I W c a σ T)
    (hT' : IsVerticalRealisation I W c a σ T') : WallEquiv o W T T' := by
  classical
  obtain ⟨c₁, a₁, w₁, hw₁, hF₁, hP₁, hT₁, hv₁a, hv₁b, hv₁c⟩ := hT
  obtain ⟨c₂, a₂, w₂, hw₂, hF₂, hP₂, hT₂, hv₂a, hv₂b, hv₂c⟩ := hT'
  have hv₁ : IsWallVertical I W (thinBand w₁ c₁) (thinBand w₁ a₁) :=
    ⟨hv₁a, hv₁b, by simpa only [hT₁] using hv₁c⟩
  have hv₂ : IsWallVertical I W (thinBand w₂ c₂) (thinBand w₂ a₂) :=
    ⟨hv₂a, hv₂b, by simpa only [hT₂] using hv₂c⟩
  -- the homotopy of framings from the first realisation to the second
  obtain ⟨C, A, hG, rfl, rfl, rfl, rfl, hcore⟩ := hF₁.symm.trans hF₂
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hg₁ := hG.isTangleGerm h0
  have hgood₁ : IsCoreGood o W (C 0) (A 0) := hg₁.isCoreGood_of_thinBand o hv₁
  have hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, ψ, hψ, hxe, -⟩ := exists_isWallChart hE o hW hx univ_mem
    exact ⟨e, ψ, hψ, hxe⟩
  have hfin : (wallParams W (C 0) (A 0)).Finite :=
    hgood₁.1.finite_wallParams hW.isClosed hchart hg₁
  -- the zones about the wall points, and the hybrids frozen on them
  obtain ⟨δ, μ, U, hZ⟩ := hgood₁.1.exists_wallZones hE hW hg₁
  obtain ⟨εV, hεV, hvertV⟩ := hG.exists_pos_forall_isWallVertical_hybrid hW.isClosed hcore
    hgood₁.2 hfin hw₁ hw₂ hv₁ hv₂ (U := U)
    fun p hp => ⟨(hZ p hp).2.2.1, (hZ p hp).2.2.2.1, (hZ p hp).2.2.2.2.1⟩
  set P := hfin.toFinset with hPdef
  have hP : ∀ x, x ∈ P ↔ x ∈ wallParams W (C 0) (A 0) := fun x => hfin.mem_toFinset
  set hc : (Fin n ⊕ Fin m → ℝ → ℝ) → Fin n → ℝ × ℝ → S × ℝ :=
    fun L i q => C (Fibred.step (L (Sum.inl i) q.1)) i q with hhc
  set ha : (Fin n ⊕ Fin m → ℝ → ℝ) → Fin m → ℝ × ℝ → S × ℝ :=
    fun L j q => A (Fibred.step (L (Sum.inr j) q.1)) j q with hha
  have hkey : ∀ (L : Fin n ⊕ Fin m → ℝ → ℝ) (k : Fin n ⊕ Fin m) (s t : ℝ),
      Sum.elim (hc L) (ha L) k (s, t) =
        Sum.elim (C (Fibred.step (L k s))) (A (Fibred.step (L k s))) k (s, t) := by
    rintro L (i | j) s t <;> rfl
  have hhyb0 : ∀ L : Fin n ⊕ Fin m → ℝ → ℝ, (∀ k s, L k s = 0) → hc L = C 0 ∧ ha L = A 0 := by
    intro L hL
    constructor
    · funext i q
      simp only [hhc, hL, Fibred.step_eq_zero (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    · funext j q
      simp only [hha, hL, Fibred.step_eq_zero (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  have hhyb1 : ∀ L : Fin n ⊕ Fin m → ℝ → ℝ, (∀ k s, L k s = 1) → hc L = C 1 ∧ ha L = A 1 := by
    intro L hL
    constructor
    · funext i q
      simp only [hhc, hL, Fibred.step_eq_one (show (3 : ℝ) / 4 ≤ 1 by norm_num)]
    · funext j q
      simp only [hha, hL, Fibred.step_eq_one (show (3 : ℝ) / 4 ≤ 1 by norm_num)]
  set Tset : ℝ → (Fin n ⊕ Fin m → ℝ → ℝ) → Set (S × ℝ) × (ℤˣ → Set (S × ℝ)) :=
    fun w L => (bandSystemSet (thinBand w (hc L)) (thinBand w (ha L)),
      bandEnds (thinBand w (ha L)) σ) with hTset
  -- hybrids of the homotopy
  have hfamily : ∀ Λ : ℝ → Fin n ⊕ Fin m → ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ fun x : ℝ × ℝ => Λ x.1 k x.2) → (∀ v k s, Λ v k (s + 1) = Λ v k s) →
      IsTangleGermFamily I (I.boundary S) (fun v => hc (Λ v)) (fun v => ha (Λ v)) ∧
        ∀ v, SameCores (hc (Λ v)) (C 0) (ha (Λ v)) (A 0) := fun Λ hΛ hΛper =>
    hG.isTangleGermFamily_hybrid_step hcore (Lc := fun v i s => Λ v (Sum.inl i) s)
      (La := fun v j s => Λ v (Sum.inr j) s) (fun i => hΛ (Sum.inl i))
      (fun v i s => hΛper v (Sum.inl i) s) fun j => hΛ (Sum.inr j)
  have hvert : ∀ w : ℝ, 0 < w → w ≤ εV → ∀ L : Fin n ⊕ Fin m → ℝ → ℝ,
      (∀ k s, L k (s + 1) = L k s) →
      (∀ p ∈ wallParams W (C 0) (A 0), (∀ s ∈ U p, L p.1 s = 0) ∨ (∀ s ∈ U p, L p.1 s = 1)) →
      IsWallVertical I W (thinBand w (hc L)) (thinBand w (ha L)) := fun w hw hwle L hLper hL =>
    hvertV w hw hwle L (fun i s => hLper (Sum.inl i) s) hL
  -- the profiles: `0` near the wall points of `B`, `1` near the others
  set Lp : Finset ((Fin n ⊕ Fin m) × ℝ) → Fin n ⊕ Fin m → ℝ → ℝ :=
    fun B k s => ∏ p ∈ B, (1 - if p.1 = k then μ p s else 0) with hLpdef
  have hLpsmooth : ∀ B ⊆ P, ∀ k, ContDiff ℝ ∞ (Lp B k) := fun B hB k => by
    refine contDiff_prod fun p hp => contDiff_const.sub ?_
    by_cases hk : p.1 = k
    · simpa only [hk, if_true] using (hZ p ((hP p).1 (hB hp))).2.1.1
    · simpa only [hk, if_false] using contDiff_const
  have hLpper : ∀ B ⊆ P, ∀ k s, Lp B k (s + 1) = Lp B k s := fun B hB k s => by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(hZ p ((hP p).1 (hB hp))).2.1.2.1 s]
  have hLpzone : ∀ B ⊆ P, ∀ p ∈ wallParams W (C 0) (A 0), ∀ s ∈ U p,
      Lp B p.1 s = if p ∈ B then 0 else 1 := by
    intro B hB p hp s hs
    obtain ⟨hμ1, hμ0⟩ := (hZ p hp).2.2.2.2.2 s hs
    by_cases hpB : p ∈ B
    · rw [if_pos hpB]
      exact Finset.prod_eq_zero hpB (by rw [if_pos rfl, hμ1, sub_self])
    · rw [if_neg hpB]
      refine Finset.prod_eq_one fun q hq => ?_
      by_cases hk : q.1 = p.1
      · rw [if_pos hk, hμ0 q ((hP q).1 (hB hq)) (fun h => hpB (h ▸ hq)) hk, sub_zero]
      · rw [if_neg hk, sub_zero]
  have hLpconst : ∀ B ⊆ P, ∀ p ∈ wallParams W (C 0) (A 0),
      (∀ s ∈ U p, Lp B p.1 s = 0) ∨ (∀ s ∈ U p, Lp B p.1 s = 1) := by
    intro B hB p hp
    by_cases hpB : p ∈ B
    · exact Or.inl fun s hs => by rw [hLpzone B hB p hp s hs, if_pos hpB]
    · exact Or.inr fun s hs => by rw [hLpzone B hB p hp s hs, if_neg hpB]
  -- the homotopy released at the wall points of `B`, one at a time
  have hchain : ∀ B : Finset ((Fin n ⊕ Fin m) × ℝ), B ⊆ P → ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w →
      w ≤ ε → ∀ T₀ T₁ : StatedSurfaceTangle I S, T₀.1 = Tset w (Lp ∅) → T₁.1 = Tset w (Lp B) →
      WallEquiv o W T₀ T₁ := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, one_pos, fun w _ _ T₀ T₁ e₀ e₁ => by
        rw [show T₀ = T₁ from Subtype.ext (e₀.trans e₁.symm)]
        exact WallEquiv.refl o W T₁⟩
    | insert q B hqB ih =>
      intro hsub
      have hBP : B ⊆ P := (Finset.subset_insert q B).trans hsub
      have hq : q ∈ wallParams W (C 0) (A 0) := (hP q).1 (hsub (Finset.mem_insert_self q B))
      obtain ⟨εB, hεB, ihB⟩ := ih hBP
      obtain ⟨⟨hδ0, hδint, hδone, e, ψ, hψ, hδdisc⟩, ⟨hμs, hμper, hμsupp⟩, -⟩ := hZ q hq
      -- the homotopy of framings released at `q`
      set Λ : ℝ → Fin n ⊕ Fin m → ℝ → ℝ :=
        fun v k s => Lp B k s * (1 - v * if q.1 = k then μ q s else 0) with hΛ
      have hΛ0 : Λ 0 = Lp B := by
        funext k s
        simp only [hΛ, zero_mul, sub_zero, mul_one]
      have hΛ1 : Λ 1 = Lp (insert q B) := by
        funext k s
        have hins : Lp (insert q B) k s = (1 - if q.1 = k then μ q s else 0) * Lp B k s :=
          Finset.prod_insert hqB
        rw [hins, mul_comm]
        simp only [hΛ, one_mul]
      have hΛsmooth : ∀ k, ContDiff ℝ ∞ fun x : ℝ × ℝ => Λ x.1 k x.2 := fun k => by
        refine ((hLpsmooth B hBP k).comp contDiff_snd).mul
          (contDiff_const.sub (contDiff_fst.mul ?_))
        by_cases hk : q.1 = k
        · simp only [hk, if_true]
          exact hμs.comp contDiff_snd
        · simp only [hk, if_false]
          exact contDiff_const
      have hΛper : ∀ v k s, Λ v k (s + 1) = Λ v k s := fun v k s => by
        simp only [hΛ, hLpper B hBP k s, hμper s]
      obtain ⟨hGs, hsame⟩ := hfamily Λ hΛsmooth hΛper
      obtain ⟨εs, hεs, hpars⟩ := hGs.exists_pos_forall_isTangleParam_thinBand
      refine ⟨min (min εB εs) εV, lt_min (lt_min hεB hεs) hεV, fun w hw hwle T₀ T₁ e₀ e₁ => ?_⟩
      have hwB : w ≤ εB := hwle.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hws : w ≤ εs := hwle.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hwV : w ≤ εV := hwle.trans (min_le_right _ _)
      -- the stated tangle between the two steps
      have hpar0 := hpars 0 h0 w hw hws
      have em : (StatedTangle.ofParam hpar0 σ).1 = Tset w (Lp B) := by
        rw [StatedTangle.ofParam_val, hΛ0]
      refine (ihB w hw hwB T₀ _ e₀ em).trans ?_
      refine hlocal hψ hGs (fun u _ => (hsame u).trans (hsame 0).symm)
        (IsCoreGood.of_sameCores_on hg₁ hgood₁ (hsame 0)) (k₀ := q.1) (s₁ := q.2 - δ q)
        (s₂ := q.2 + δ q) hδint ?_ ?_ ?_ hw (fun u hu => hpars u hu w hw hws) ?_ σ
        (StatedTangle.ofParam_val hpar0 σ) ?_
      · -- stationary off the arc
        intro u _ k s hs hno t
        have hzero : (if q.1 = k then μ q s else 0) = 0 := by
          by_contra hne
          have hk : q.1 = k := by
            by_contra hk
            exact hne (if_neg hk)
          rw [if_pos hk] at hne
          obtain ⟨z, hz⟩ := hμsupp s hne
          subst hk
          refine hno ⟨s - z, Ioo_subset_Icc_self hz, rfl, ?_⟩
          have hint := hδint (Ioo_subset_Icc_self hz)
          rcases hq1 : q.1 with i | j
          · exact Or.inr ⟨rfl, -z, by push_cast; ring⟩
          · left
            rw [hq1, coreDom_inr, interior_Icc] at hint
            rw [hq1, coreDom_inr] at hs
            have h1' : (z : ℝ) < 1 := by linarith [hint.1, hs.2]
            have h2' : (-1 : ℝ) < z := by linarith [hint.2, hs.1]
            have h3 : z < 1 := by exact_mod_cast h1'
            have h4 : -1 < z := by exact_mod_cast h2'
            obtain rfl : z = 0 := by omega
            simp
        have hΛu : Λ u k s = Λ 0 k s := by
          simp only [hΛ, hzero, mul_zero, sub_zero]
        rw [hkey, hkey, hΛu]
      · -- over the disc of the wall chart
        intro s hs
        rw [hsame 0 q.1 s (interior_subset (hδint hs))]
        exact hδdisc s hs
      · -- one wall point
        intro s hs s' hs' hsW hsW'
        rw [hsame 0 q.1 s (interior_subset (hδint hs))] at hsW
        rw [hsame 0 q.1 s' (interior_subset (hδint hs'))] at hsW'
        rw [hδone s hs hsW, hδone s' hs' hsW']
      · -- the two ends cross the wall vertically
        rintro u (rfl | rfl)
        · rw [hΛ0]
          exact hvert w hw hwV (Lp B) (hLpper B hBP) (hLpconst B hBP)
        · rw [hΛ1]
          exact hvert w hw hwV (Lp (insert q B)) (hLpper _ hsub) (hLpconst _ hsub)
      · rw [hΛ1]
        exact e₁
  obtain ⟨εc, hεc, hchainP⟩ := hchain P subset_rfl
  -- the homotopy of framings frozen near the wall points: a wall isotopy
  set Λf : ℝ → Fin n ⊕ Fin m → ℝ → ℝ := fun v k s => v * Lp P k s with hΛf
  have hΛf0 : Λf 0 = fun _ _ => 0 := by
    funext k s
    simp only [hΛf, zero_mul]
  have hΛf1 : Λf 1 = Lp P := by
    funext k s
    simp only [hΛf, one_mul]
  obtain ⟨hGf, -⟩ := hfamily Λf
    (fun k => contDiff_fst.mul ((hLpsmooth P subset_rfl k).comp contDiff_snd))
    (fun v k s => congrArg (v * ·) (hLpper P subset_rfl k s))
  obtain ⟨εf, hεf, hparf⟩ := hGf.exists_pos_forall_isTangleParam_thinBand
  -- the common width
  obtain ⟨w, hw, hww₁, hww₂, hwV, hwf, hwc⟩ :
      ∃ w : ℝ, 0 < w ∧ w ≤ w₁ ∧ w ≤ w₂ ∧ w ≤ εV ∧ w ≤ εf ∧ w ≤ εc :=
    ⟨min (min w₁ w₂) (min εV (min εf εc)), lt_min (lt_min hw₁ hw₂) (lt_min hεV (lt_min hεf hεc)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hthin : ∀ {M : Type _} {k : ℕ} (b : Fin k → ℝ × ℝ → M) (w₀ : ℝ), w₀ ≠ 0 →
      thinBand (w / w₀) (thinBand w₀ b) = thinBand w b := by
    intro M k b w₀ hw₀
    funext i p
    obtain ⟨s, t⟩ := p
    rw [thinBand_apply, thinBand_apply, thinBand_apply, ← mul_assoc, mul_div_cancel₀ w hw₀]
  have hparf0 := hparf 0 h0 w hw hwf
  have hparf1 := hparf 1 h1 w hw hwf
  have ea : (StatedTangle.ofParam hparf0 σ).1 =
      (bandSystemSet (thinBand w (C 0)) (thinBand w (A 0)), bandEnds (thinBand w (A 0)) σ) := by
    rw [StatedTangle.ofParam_val, hΛf0, (hhyb0 _ fun _ _ => rfl).1, (hhyb0 _ fun _ _ => rfl).2]
  have eb : (StatedTangle.ofParam hparf1 σ).1 = Tset w (Lp P) := by
    rw [StatedTangle.ofParam_val, hΛf1]
  have hvertf : ∀ v ∈ Icc (0 : ℝ) 1,
      IsWallVertical I W (thinBand w (hc (Λf v))) (thinBand w (ha (Λf v))) := fun v _ =>
    hvert w hw hwV (Λf v) (fun k s => congrArg (v * ·) (hLpper P subset_rfl k s))
      fun p hp => Or.inl fun s hs => by
        simp only [hΛf]
        rw [hLpzone P subset_rfl p hp s hs, if_pos ((hP p).2 hp), mul_zero]
  -- from the first realisation to the thin bands of its germ
  have e1 : WallEquiv o W T (StatedTangle.ofParam hparf0 σ) :=
    wallEquiv_of_isWallIsotopic o (isWallIsotopic_thinBand_of_isWallVertical hP₁ hv₁ σ
      (div_pos hw hw₁) ((div_le_one hw₁).2 hww₁) hT₁ (by
        rw [ea, hthin _ w₁ hw₁.ne', hthin _ w₁ hw₁.ne']))
  -- along the frozen homotopy
  have e2 : WallEquiv o W (StatedTangle.ofParam hparf0 σ) (StatedTangle.ofParam hparf1 σ) :=
    wallEquiv_of_isWallIsotopic o (isWallIsotopic_thinBand hGf
      (fun v hv => hparf v hv w hw hwf) (fun v hv => hvertf v hv) σ)
  -- the thin bands of the germ of the second realisation, and the released homotopy
  have hpar₂ : IsTangleParam I (I.boundary S) (thinBand w (C 1)) (thinBand w (A 1)) := by
    have := hP₂.thinBand (div_pos hw hw₂) ((div_le_one hw₂).2 hww₂)
    rwa [hthin _ w₂ hw₂.ne', hthin _ w₂ hw₂.ne'] at this
  have hLp0 : Lp ∅ = fun _ _ => 1 := by
    funext k s
    simp only [hLpdef, Finset.prod_empty]
  have ec : (StatedTangle.ofParam hpar₂ σ).1 = Tset w (Lp ∅) := by
    rw [StatedTangle.ofParam_val, hLp0, hTset]
    simp only [(hhyb1 _ fun _ _ => rfl).1, (hhyb1 _ fun _ _ => rfl).2]
  have e3 : WallEquiv o W (StatedTangle.ofParam hpar₂ σ) (StatedTangle.ofParam hparf1 σ) :=
    hchainP w hw hwc _ _ ec eb
  have e4 : WallEquiv o W T' (StatedTangle.ofParam hpar₂ σ) :=
    wallEquiv_of_isWallIsotopic o (isWallIsotopic_thinBand_of_isWallVertical hP₂ hv₂ σ
      (div_pos hw hw₂) ((div_le_one hw₂).2 hww₂) hT₂ (by
        rw [StatedTangle.ofParam_val, hthin _ w₂ hw₂.ne', hthin _ w₂ hw₂.ne']))
  exact e1.trans (e2.trans (e3.symm.trans e4.symm))

end Unique

end Skein.KRel
