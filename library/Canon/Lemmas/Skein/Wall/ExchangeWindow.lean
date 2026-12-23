/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CoreCrossing
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Lemmas.Skein.Wall.ReparamParam
import Canon.Lemmas.Skein.Wall.StepsLemmas
import Canon.Lemmas.Skein.Wall.WallGap
import Canon.Lemmas.Skein.Wall.WallSlide

/-!
# Windows of parameters around a wall point

Tools for changing the framing of a germ of a tangle near a wall point of one of its cores.

A wall point of a core which crosses the wall transversally has a *window*: a closed interval of
interior parameters of the core over which the core runs over the domain of a wall chart, its
shadow is immersed, and it has no other wall point.  If the framing is changed inside such a
window, so that the band becomes the vertical band over the core along an arc through the wall
point, the thin bands of the new framing still cross the wall vertically and transversally, for
all small widths: on the arc they are vertical, on the rest of the window they do not reach the
wall, and elsewhere they are the thin bands of the given framing.

## Main results

* `Skein.KRel.IsCoreTransverse.exists_pos_forall_mem_Icc`: the window of a wall point.
* `Skein.KRel.IsWallChart.deriv_chart_core_ne_zero_of_sameCores`: the shadow of the core is
  immersed along the window, in every wall chart with the same domain whose first coordinate is
  a multiple of the first coordinate of the given chart.
* `Skein.KRel.IsTangleGerm.exists_pos_forall_notMem_wall`: the band near a compact part of a
  core off the wall is off the wall.
* `Skein.KRel.isVerticalCrossing_congr`, `Skein.KRel.isVerticalCrossing_of_add_int`: crossing
  the wall vertically is a property of the band near a transversal, and does not depend on the
  parameter modulo the period.
* `Skein.KRel.exists_pos_forall_isVerticalCrossing_of_vertical_arc`: a framing made vertical
  along an arc through the wall crosses the wall vertically.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-! ### Parameters modulo the period -/

/-- A real number has an integer translate in the interval `[a, b]`, or no number near it has
one. -/
theorem exists_int_add_mem_Icc_or_eventually (a b s : ℝ) :
    (∃ z : ℤ, s + (z : ℝ) ∈ Icc a b) ∨ ∀ᶠ s' in 𝓝 s, ∀ z : ℤ, s' + (z : ℝ) ∉ Icc a b := by
  by_cases h : s - ⌊s - a⌋ ≤ b
  · refine Or.inl ⟨-⌊s - a⌋, ?_, ?_⟩
    · have := Int.floor_le (s - a)
      push_cast
      linarith
    · push_cast
      linarith
  · refine Or.inr ?_
    have h1 : s < a + 1 + ⌊s - a⌋ := by
      have := Int.lt_floor_add_one (s - a)
      linarith
    have h2 : b + ⌊s - a⌋ < s := by linarith [not_le.1 h]
    filter_upwards [Ioo_mem_nhds h2 h1] with s' hs' z hz
    rcases lt_trichotomy z (-⌊s - a⌋) with hlt | rfl | hgt
    · have h3 : (z : ℝ) ≤ -⌊s - a⌋ - 1 := by
        have h4 : z ≤ -⌊s - a⌋ - 1 := by omega
        exact_mod_cast h4
      linarith [hz.1, hs'.2]
    · have h3 := hz.2
      push_cast at h3
      linarith [hs'.1]
    · have h3 : (-⌊s - a⌋ + 1 : ℝ) ≤ z := by
        have h4 : -⌊s - a⌋ + 1 ≤ z := by omega
        exact_mod_cast h4
      linarith [hz.2, hs'.1]

/-! ### Vertical crossings -/

/-- Crossing the wall vertically and transversally at a parameter depends only on the band near
the transversal through the parameter. -/
theorem isVerticalCrossing_congr {W : Set S} {b b' : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (h : IsVerticalCrossing I W b p) (heq : ∀ᶠ s in 𝓝 p.1, ∀ t, b' (s, t) = b (s, t)) :
    IsVerticalCrossing I W b' p := by
  obtain ⟨h1, h2, U, hU, φ, hφ, hWU, d, hd, hder⟩ := h
  have hp : ∀ t, b' (p.1, t) = b (p.1, t) := heq.self_of_nhds
  have hpp : b' p = b p := hp p.2
  refine ⟨fun s hs => ?_, ?_, U, ?_, φ, hφ, hWU, d, hd, ?_⟩
  · rw [hp, hpp]
    exact h1 s hs
  · exact h2.congr fun s _ => by simp only [hp]
  · show U ∈ 𝓝 (b' (p.1, p.2)).1
    rw [hp]
    exact hU
  · refine hder.congr_of_eventuallyEq ?_
    filter_upwards [heq] with s hs
    simp only [Function.comp_apply, hs]

/-- A band with period `1` along the band which crosses the wall vertically and transversally
at an integer translate of a parameter does so at the parameter. -/
theorem isVerticalCrossing_of_add_int {W : Set S} {b : ℝ × ℝ → S × ℝ}
    (hper : ∀ s t, b (s + 1, t) = b (s, t)) {s t : ℝ} (z : ℤ)
    (h : IsVerticalCrossing I W b (s + z, t)) : IsVerticalCrossing I W b (s, t) := by
  have hb : (fun q : ℝ × ℝ => b (q.1 + z, q.2)) = b :=
    funext fun q => apply_add_int_of_periodic hper z q.1 q.2
  have h' := isVerticalCrossing_comp_fst (I := I) (W := W) (b := b)
    (r := fun s' : ℝ => s' + z) (p := (s, t)) (by fun_prop) (by simp) h
  rwa [hb] at h'

/-! ### The bands near the cores off the wall -/

/-- **No wall points near the cores off the wall.**  If the points of the core of a component
of a germ of a tangle at the parameters of a compact set are off a closed wall, the points of
the band near these points of the core are off the wall. -/
theorem IsTangleGerm.exists_pos_forall_notMem_wall {X W : Set S}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (hW : IsClosed W) {k : Fin n ⊕ Fin m} {K : Set ℝ} (hK : IsCompact K)
    (hKd : K ⊆ coreDom (n := n) (m := m) k) (hoff : ∀ s ∈ K, (core c a k s).1 ∉ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ K, ∀ t : ℝ, |t| ≤ δ → (Sum.elim c a k (s, t)).1 ∉ W := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ => (Sum.elim c a k q).1) (K ×ˢ Icc (-1 : ℝ) 1) := by
    rcases k with i | j
    · exact (continuous_fst.comp (hg.closed.1 i).continuous).continuousOn
    · exact continuous_fst.comp_continuousOn ((hg.contMDiffOn j).continuousOn.mono
        (prod_mono hKd (subset_univ _)))
  have hA : IsCompact ((K ×ˢ Icc (-1 : ℝ) 1) ∩
      (fun q : ℝ × ℝ => (Sum.elim c a k q).1) ⁻¹' W) :=
    (hK.prod isCompact_Icc).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (hK.isClosed.prod isClosed_Icc) hW) inter_subset_left
  rcases ((K ×ˢ Icc (-1 : ℝ) 1) ∩
      (fun q : ℝ × ℝ => (Sum.elim c a k q).1) ⁻¹' W).eq_empty_or_nonempty with hem | hne
  · refine ⟨1, one_pos, fun s hs t ht hmem => ?_⟩
    have h1 : ((s, t) : ℝ × ℝ) ∈ (K ×ˢ Icc (-1 : ℝ) 1) ∩
        (fun q : ℝ × ℝ => (Sum.elim c a k q).1) ⁻¹' W := ⟨⟨hs, abs_le.1 ht⟩, hmem⟩
    rw [hem] at h1
    exact h1
  · obtain ⟨q₀, hq₀, hmin⟩ := hA.exists_isMinOn hne
      (continuous_abs.comp continuous_snd).continuousOn
    have hpos : 0 < |q₀.2| := by
      refine abs_pos.2 fun h0 => hoff q₀.1 hq₀.1.1 ?_
      have h1 : (Sum.elim c a k q₀).1 ∈ W := hq₀.2
      rw [core_eq_elim, ← h0]
      exact h1
    have hle : |q₀.2| ≤ 1 := abs_le.2 hq₀.1.2
    refine ⟨|q₀.2| / 2, half_pos hpos, fun s hs t ht hmem => ?_⟩
    have h1 : ((s, t) : ℝ × ℝ) ∈ (K ×ˢ Icc (-1 : ℝ) 1) ∩
        (fun q : ℝ × ℝ => (Sum.elim c a k q).1) ⁻¹' W :=
      ⟨⟨hs, abs_le.1 (ht.trans (by linarith))⟩, hmem⟩
    have h2 : |q₀.2| ≤ |t| := hmin h1
    linarith

/-! ### Windows of parameters around a wall point -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
  {e e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **A window around a wall point.**  Around a wall point of a core of a germ of a tangle whose
cores cross the wall transversally there is a closed interval of interior parameters of the
core over which the core runs over the domain of a given wall chart containing the point, the
first coordinate of its shadow in the chart has nonzero derivative, and the core has no other
wall point. -/
theorem IsCoreTransverse.exists_pos_forall_mem_Icc
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) (hg : IsTangleGerm I X c a)
    (htr : IsCoreTransverse o W c a) (hψ : IsWallChart o W e ψ) {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (hs : s₀ ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s₀).1 ∈ e.source)
    (hw : (core c a k s₀).1 ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      s ∈ interior (coreDom (n := n) (m := m) k) ∧ (core c a k s).1 ∈ e.source ∧
      deriv (fun s' => e (core c a k s').1 0) s ≠ 0 ∧ ((core c a k s).1 ∈ W → s = s₀) := by
  have hint := hψ.mem_interior_coreDom hg hs hsrc
  have h0 : e (core c a k s₀).1 0 = 0 := (hψ.mem_wall_iff _ hsrc).1 hw
  have h1 : ∀ᶠ s in 𝓝 s₀, s ∈ interior (coreDom (n := n) (m := m) k) :=
    isOpen_interior.mem_nhds hint
  have h2 : ∀ᶠ s in 𝓝 s₀, (core c a k s).1 ∈ e.source :=
    (continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs hsrc)).eventually
      (e.open_source.mem_nhds hsrc)
  have h3 : ∀ᶠ s in 𝓝 s₀, deriv (fun s' => e (core c a k s').1 0) s ≠ 0 := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => deriv (fun s' => e (core c a k s').1 0) q.2)
        ((0 : ℝ), s₀) :=
      hψ.continuousAt_deriv_chart_core_family hg.isTangleGermFamily_const k (u := 0) hint hsrc
    have hc' : ContinuousAt (fun s => deriv (fun s' => e (core c a k s').1 0) s) s₀ :=
      ContinuousAt.comp (f := fun s : ℝ => ((0 : ℝ), s)) hc
        (continuous_const.prodMk continuous_id).continuousAt
    exact hc'.eventually_ne (htr e ψ hψ k s₀ hs hsrc h0)
  have h4 : ∀ᶠ s in 𝓝 s₀, (core c a k s).1 ∈ W → s = s₀ := by
    have h5 := htr.eventually_notMem_wall hchart hg hs hw
    rw [eventually_nhdsWithin_iff] at h5
    filter_upwards [h5] with s hs' hW'
    by_contra hne
    exact hs' hne hW'
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.nhds_basis_closedBall.eventually_iff.1 (h1.and (h2.and (h3.and h4)))
  refine ⟨δ, hδ, fun s hs' => hball ?_⟩
  rw [Real.closedBall_eq_Icc]
  exact hs'

/-- If the first coordinate of a wall chart is a nonzero multiple of the first coordinate of a
second chart with the same domain, the shadow in the wall chart of a core of a germ of a tangle
has nonzero velocity where the first coordinate of the shadow in the second chart, of a germ
with the same cores, has nonzero derivative. -/
theorem IsWallChart.deriv_chart_core_ne_zero_of_sameCores (hψ : IsWallChart o W e ψ)
    (hg' : IsTangleGerm I X c' a') (hc : SameCores c' c a' a) (hsrc_eq : e.source = e₀.source)
    {lam : ℝ} (hlam : lam ≠ 0) (hcoord : ∀ x ∈ e₀.source, e x 0 = lam * e₀ x 0)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core c a k s).1 ∈ e₀.source)
    (hd : deriv (fun s' => e₀ (core c a k s').1 0) s ≠ 0) :
    deriv (fun s' => e (core c' a' k s').1) s ≠ 0 := by
  have hs' : s ∈ coreDom (n := n) (m := m) k := interior_subset hs
  have hsrc' : (core c' a' k s).1 ∈ e.source := by
    rw [hc k s hs', hsrc_eq]
    exact hsrc
  have hdiff := hψ.differentiableAt_chart_core hg' hs' hsrc'
  have hev : (fun s' => lam * e₀ (core c a k s').1 0) =ᶠ[𝓝 s]
      fun s' => e (core c' a' k s').1 0 := by
    filter_upwards [hc.eventuallyEq hs, (continuous_fst.continuousAt.comp
      (hψ.continuousAt_core hg' hs' hsrc')).eventually (e.open_source.mem_nhds hsrc')]
      with s' h1 h2
    have h3 : (core c' a' k s').1 ∈ e₀.source := hsrc_eq ▸ h2
    rw [← h1]
    exact (hcoord _ h3).symm
  intro h0
  have h1 : HasDerivAt (fun s' => e (core c' a' k s').1 0)
      ((deriv (fun s' => e (core c' a' k s').1) s) 0) s :=
    (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt
  have h2 : HasDerivAt (fun s' => lam * e₀ (core c a k s').1 0)
      (lam * deriv (fun s' => e₀ (core c a k s').1 0) s) s :=
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.const_mul lam
  have h3 := (h1.congr_of_eventuallyEq hev).unique h2
  rw [h0] at h3
  rcases mul_eq_zero.1 h3.symm with h | h
  exacts [hlam h, hd h]

/-! ### A framing made vertical along an arc -/

/-- **A framing made vertical along an arc through the wall crosses the wall vertically.**
Let `(c₀, a₀)` be a framing whose thin bands of all small widths cross the wall vertically and
transversally, and `(c, a)` a germ of a tangle with cores transverse to the wall which is
`(c₀, a₀)` outside a window `(s₁, s₂)` of interior parameters of the component `k` and is the
vertical band over the core for the parameters of the arc `[α, β]` of the window, all the wall
points of the core in the window being interior points of the arc.  Then the thin bands of
`(c, a)` of all small widths cross the wall vertically and transversally. -/
theorem exists_pos_forall_isVerticalCrossing_of_vertical_arc
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) (hW : IsClosed W)
    {c₀ : Fin n → ℝ × ℝ → S × ℝ} {a₀ : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) (htr : IsCoreTransverse o W c a)
    {k : Fin n ⊕ Fin m} {s₁ α β s₂ : ℝ} (h1 : s₁ ≤ α) (hαβ : α ≤ β) (h2 : β ≤ s₂)
    (hdom : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k))
    (hwall : ∀ s ∈ Icc s₁ s₂, (core c a k s).1 ∈ W → s ∈ Ioo α β)
    {w₁ : ℝ} (hw₁ : 0 < w₁)
    (hv : ∀ s ∈ Icc α β, ∀ t : ℝ, |t| ≤ w₁ →
      Sum.elim c a k (s, t) = ((core c a k s).1, (core c a k s).2 + t))
    (hfix : ∀ (k' : Fin n ⊕ Fin m) (s : ℝ), (k' ≠ k ∨ ∀ z : ℤ, s + (z : ℝ) ∉ Ioo s₁ s₂) →
      ∀ t, Sum.elim c a k' (s, t) = Sum.elim c₀ a₀ k' (s, t))
    {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hvc : ∀ w : ℝ, 0 < w → w ≤ w₀ →
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c₀ i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c₀ i) p) ∧
      ∀ j, ∀ p ∈ bandRect, (thinBand w a₀ j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a₀ j) p) :
    ∃ w' : ℝ, 0 < w' ∧ ∀ w : ℝ, 0 < w → w ≤ w' →
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c i) p) ∧
      ∀ j, ∀ p ∈ bandRect, (thinBand w a j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a j) p := by
  have hsub : Icc s₁ α ∪ Icc β s₂ ⊆ Icc s₁ s₂ :=
    union_subset (Icc_subset_Icc_right (hαβ.trans h2)) (Icc_subset_Icc_left (h1.trans hαβ))
  -- near the core over the window, outside the arc, the band is off the wall
  obtain ⟨δ, hδ, hoff⟩ := hg.exists_pos_forall_notMem_wall hW (k := k)
    (K := Icc s₁ α ∪ Icc β s₂) (isCompact_Icc.union isCompact_Icc)
    (fun s hs => interior_subset (hdom (hsub hs))) (by
      intro s hs hsW
      have h3 := hwall s (hsub hs) hsW
      rcases hs with h | h
      · exact absurd h3.1 (not_lt.2 h.2)
      · exact absurd h3.2 (not_lt.2 h.1))
  -- the thin bands of the two framings, for all the components together
  set B : ℝ → Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ :=
    fun w k' q => Sum.elim c a k' (q.1, w * q.2) with hB
  set B₀ : ℝ → Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ :=
    fun w k' q => Sum.elim c₀ a₀ k' (q.1, w * q.2) with hB₀
  have hBi : ∀ w i, thinBand w c i = B w (Sum.inl i) := fun w i =>
    funext fun q => thinBand_apply w c i q.1 q.2
  have hBj : ∀ w j, thinBand w a j = B w (Sum.inr j) := fun w j =>
    funext fun q => thinBand_apply w a j q.1 q.2
  have hBi₀ : ∀ w i, thinBand w c₀ i = B₀ w (Sum.inl i) := fun w i =>
    funext fun q => thinBand_apply w c₀ i q.1 q.2
  have hBj₀ : ∀ w j, thinBand w a₀ j = B₀ w (Sum.inr j) := fun w j =>
    funext fun q => thinBand_apply w a₀ j q.1 q.2
  have key : ∀ w : ℝ, 0 < w → w ≤ min w₀ (min w₁ δ) → ∀ (k' : Fin n ⊕ Fin m) (p : ℝ × ℝ),
      p.1 ∈ coreDom (n := n) (m := m) k' → p.2 ∈ Icc (-1 : ℝ) 1 → (B w k' p).1 ∈ W →
      IsVerticalCrossing I W (B w k') p := by
    intro w hw hwle k' p hp1 hp2 hpW
    have hww₀ : w ≤ w₀ := hwle.trans (min_le_left _ _)
    have hww₁ : w ≤ w₁ := hwle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hwδ : w ≤ δ := hwle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ w := fun t ht => by
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
    -- the thin bands of the first framing cross the wall vertically
    have hold : ∀ (k' : Fin n ⊕ Fin m) (p : ℝ × ℝ), p.1 ∈ coreDom (n := n) (m := m) k' →
        p.2 ∈ Icc (-1 : ℝ) 1 → (B₀ w k' p).1 ∈ W → IsVerticalCrossing I W (B₀ w k') p := by
      rintro (i | j) p hp1 hp2 hpW
      · rw [← hBi₀] at hpW ⊢
        exact (hvc w hw hww₀).1 i p hp2 hpW
      · rw [← hBj₀] at hpW ⊢
        exact (hvc w hw hww₀).2 j p ⟨hp1, hp2⟩ hpW
    by_cases hk : k' = k
    swap
    · -- another component: the framing has not changed
      have hBB : B w k' = B₀ w k' := funext fun q => hfix k' q.1 (Or.inl hk) _
      rw [hBB] at hpW ⊢
      exact hold k' p hp1 hp2 hpW
    subst hk
    rcases exists_int_add_mem_Icc_or_eventually s₁ s₂ p.1 with ⟨z, hz⟩ | hev
    swap
    · -- away from the window the framing has not changed near the transversal
      have hevB : ∀ᶠ s in 𝓝 p.1, ∀ t, B w k' (s, t) = B₀ w k' (s, t) := by
        filter_upwards [hev] with s hs t
        exact hfix k' s (Or.inr fun z hz => hs z (Ioo_subset_Icc_self hz)) _
      have hpp : B w k' p = B₀ w k' p := hevB.self_of_nhds p.2
      rw [hpp] at hpW
      exact isVerticalCrossing_congr (hold k' p hp1 hp2 hpW) hevB
    -- a parameter of the window, up to the period
    have hred : (B w k' (p.1 + z, p.2)).1 ∈ W ∧
        (IsVerticalCrossing I W (B w k') (p.1 + z, p.2) → IsVerticalCrossing I W (B w k') p) := by
      rcases k' with i | j
      · have hper : ∀ s t, B w (Sum.inl i) (s + 1, t) = B w (Sum.inl i) (s, t) := fun s t =>
          hg.closed.2.1 i s (w * t)
        refine ⟨?_, isVerticalCrossing_of_add_int hper z⟩
        rw [apply_add_int_of_periodic hper z p.1 p.2]
        exact hpW
      · have hz0 : z = 0 := by
          have h3 : p.1 + (z : ℝ) ∈ Ioo (0 : ℝ) 1 := by
            have h4 := hdom hz
            rwa [coreDom_inr, interior_Icc] at h4
          have h4 : p.1 ∈ Icc (0 : ℝ) 1 := hp1
          have h5 : ((-1 : ℤ) : ℝ) < z := by
            push_cast
            linarith [h3.1, h4.2]
          have h6 : (z : ℝ) < ((1 : ℤ) : ℝ) := by
            push_cast
            linarith [h3.2, h4.1]
          have h7 : -1 < z := by exact_mod_cast h5
          have h8 : z < 1 := by exact_mod_cast h6
          omega
        subst hz0
        simp only [Int.cast_zero, add_zero]
        exact ⟨hpW, id⟩
    obtain ⟨hpW', hback⟩ := hred
    apply hback
    have hs : p.1 + (z : ℝ) ∈ coreDom (n := n) (m := m) k' := interior_subset (hdom hz)
    generalize p.1 + (z : ℝ) = s at hz hpW' hs ⊢
    by_cases hin : s ∈ Ioo α β
    swap
    · -- outside the arc the band is off the wall
      exfalso
      have hK : s ∈ Icc s₁ α ∪ Icc β s₂ := by
        by_cases h : s ≤ α
        · exact Or.inl ⟨hz.1, h⟩
        · exact Or.inr ⟨not_lt.1 fun h' => hin ⟨not_le.1 h, h'⟩, hz.2⟩
      exact hoff s hK (w * p.2) ((habs p.2 hp2).trans hwδ) hpW'
    -- on the arc the band is vertical
    have hvert : ∀ s' ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1,
        B w k' (s', t) = ((core c a k' s').1, (core c a k' s').2 + w * t) :=
      fun s' hs' t ht => hv s' hs' (w * t) ((habs t ht).trans hww₁)
    have hin' : s ∈ Icc α β := Ioo_subset_Icc_self hin
    have hsW : (core c a k' s).1 ∈ W := by
      rw [hvert s hin' p.2 hp2] at hpW'
      exact hpW'
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · show (B w k' (s, t)).1 = (B w k' (s, p.2)).1
      rw [hvert s hin' t ht, hvert s hin' p.2 hp2]
    · intro t ht t' ht' htt'
      show (B w k' (s, t)).2 < (B w k' (s, t')).2
      rw [hvert s hin' t ht, hvert s hin' t' ht']
      exact (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left htt' hw)
    · refine htr.isTransverseAtB hchart hs hsW ?_
      filter_upwards [Icc_mem_nhds hin.1 hin.2] with s' hs'
      show (B w k' (s', p.2)).1 = _
      rw [hvert s' hs' p.2 hp2]
  refine ⟨min w₀ (min w₁ δ), lt_min hw₀ (lt_min hw₁ hδ), fun w hw hwle =>
    ⟨fun i p hp2 hpW => ?_, fun j p hp hpW => ?_⟩⟩
  · rw [hBi] at hpW ⊢
    exact key w hw hwle (Sum.inl i) p (mem_univ _) hp2 hpW
  · rw [hBj] at hpW ⊢
    exact key w hw hwle (Sum.inr j) p hp.1 hp.2 hpW

end Skein.KRel
