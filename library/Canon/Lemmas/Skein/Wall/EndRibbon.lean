/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ArcOff
import Canon.Lemmas.Skein.Wall.StandardPicture
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# End windows of a boundary tangle replaced by ribbons of a chart at the boundary

Let `(c, a)` be a parametrisation of a boundary tangle of a surface, `ψ` a chart at the boundary
and `f` a change of heights.  An *end window* is a piece of an arc which leaves one of its ends:
the points `a j (fromEnd e τ, s)` at the distance `τ ≤ w` from the end `e`.  Suppose that some
end windows are vertical ribbons over plane curves in the chart,
`a (j k) (fromEnd (e k) τ, s) = halfChart ψ f ((X₀ k τ, Y₀ k τ), Z₀ k τ + s / 4)`.  This file
replaces them by other such ribbons which agree with the old ones near the far ends of the
windows: no inverse of the chart is needed, since the new rectangles are given in the
parameters of the windows.

## Main definitions

* `Skein.KRel.curveRibbon X Y Z`: the vertical ribbon over a plane curve, in coordinates.
* `Skein.KRel.replaceEndWindows j e w F a`: the rectangles `a` with the end windows replaced by
  the maps `F k`.
* `Skein.KRel.IsEndRibbonSystem`: the hypotheses under which the replaced rectangles form a
  parametrisation of a boundary tangle.

## Main results

* `Skein.KRel.contMDiffOn_replaceEndWindows`: the replaced rectangles depend smoothly on a
  parameter of the new ribbons and the point together.
* `Skein.KRel.IsEndRibbonSystem.isTangleParam`: the replaced rectangles are a parametrisation
  of a boundary tangle.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-! ### Ribbons over plane curves -/

/-- The vertical ribbon of half-width `1/4` over the plane curve `τ ↦ (X τ, Y τ)` with the middle
heights `Z τ`, in the coordinates `((x₀, x₁), h)`: the point `(τ, s)` goes to
`((X τ, Y τ), Z τ + s / 4)`. -/
def curveRibbon (X Y Z : ℝ → ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((X p.1, Y p.1), Z p.1 + p.2 / 4)

/-- The distance from an end is a smooth function of the parameter. -/
theorem contDiff_fromEnd (e : Bool) : ContDiff ℝ ∞ (fromEnd e) := by
  cases e
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- The distance from an end has a constant nonzero derivative. -/
theorem exists_hasDerivAt_fromEnd (e : Bool) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t, HasDerivAt (fromEnd e) σ t := by
  cases e
  · exact ⟨1, one_ne_zero, fun t => hasDerivAt_id t⟩
  · refine ⟨-1, by norm_num, fun t => ?_⟩
    have h : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    exact h

/-- The distance from an end of a parameter of the unit interval lies in the unit interval. -/
theorem fromEnd_nonneg (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ fromEnd e t :=
  (fromEnd_mem_Icc e ht).1

/-- The distances of a parameter from the two ends add up to `1`. -/
theorem fromEnd_add_fromEnd_not (e : Bool) (t : ℝ) : fromEnd e t + fromEnd (!e) t = 1 := by
  cases e <;> simp

/-- A ribbon over a plane curve, read in the parameters of an end window, has injective
derivative where the plane curve has nonzero velocity. -/
theorem injective_fderiv_curveRibbon_fromEnd {X Y Z : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (e : Bool) (p : ℝ × ℝ)
    (h : deriv X (fromEnd e p.1) ≠ 0 ∨ deriv Y (fromEnd e p.1) ≠ 0) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => curveRibbon X Y Z (fromEnd e q.1, q.2)) p) := by
  obtain ⟨σ, hσ, hder⟩ := exists_hasDerivAt_fromEnd e
  set τ := fromEnd e p.1 with hτ
  have hτd : HasFDerivAt (fun q : ℝ × ℝ => fromEnd e q.1)
      (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hder p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have hd : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasFDerivAt (fun q : ℝ × ℝ => g (fromEnd e q.1))
      (deriv g τ • (σ • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := fun hg =>
    ((hg.differentiable (by simp) τ).hasDerivAt).comp_hasFDerivAt p hτd
  have hs : HasFDerivAt (fun q : ℝ × ℝ => q.2 / 4)
      ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_snd (p := p)).const_mul (4 : ℝ)⁻¹
  have hγ : HasFDerivAt (fun q : ℝ × ℝ => curveRibbon X Y Z (fromEnd e q.1, q.2))
      (((deriv X τ • (σ • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (deriv Y τ • (σ • ContinuousLinearMap.fst ℝ ℝ ℝ))).prod
        (deriv Z τ • (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hd hX).prodMk (hd hY)).prodMk ((hd hZ).add hs)
  rw [hγ.fderiv]
  have hker : ∀ v : ℝ × ℝ, deriv X τ * (σ * v.1) = 0 →
      deriv Y τ * (σ * v.1) = 0 →
      deriv Z τ * (σ * v.1) + (4 : ℝ)⁻¹ * v.2 = 0 → v = 0 := by
    intro v h1 h2 h3
    have hv1 : v.1 = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h)).resolve_left
          (hσ)
      · exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h)).resolve_left
          (hσ)
    have hv2 : v.2 = 0 := by
      rw [hv1] at h3
      linarith
    exact Prod.ext hv1 hv2
  intro u v huv
  have h0 := sub_eq_zero.2 huv
  rw [← map_sub] at h0
  have h1 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) h0
  have h2 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) h0
  have h3 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) h0
  exact sub_eq_zero.1 (hker (u - v) (by simpa using h1) (by simpa using h2) (by simpa using h3))

/-! ### The replacement -/

open Classical in
/-- The rectangles `a` with end windows replaced: for a parameter `p` of the rectangle `j'` at a
distance at most `w k` from the end `e k` of a window `k` on this rectangle (`j k = j'`), the
value is `F k` at this distance and the transversal variable of `p`; elsewhere it is `a j' p`. -/
def replaceEndWindows {ι : Type*} (j : ι → Fin m) (e : ι → Bool) (w : ι → ℝ)
    (F : ι → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (j' : Fin m) (p : ℝ × ℝ) : S × ℝ :=
  if h : p ∈ bandRect ∧ ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k then
    F h.2.choose (fromEnd (e h.2.choose) p.1, p.2)
  else a j' p

/-- The hypotheses of the replacement of end windows.  For `k : ι` the rectangle `j k` of the
parametrisation `(c, a)` leaves its end `e k` along the ribbon `(X₀ k, Y₀ k, Z₀ k)` of the chart
`ψ × f` as far as the distance `w k`.  The new ribbons `(X k, Y k, Z k)` agree with the old ones
from the distance `v k` on, start on the boundary face and leave it at once, are immersed, lie
in the box of the chart, are pairwise disjoint and embedded, sweep only points of the tangle
that lie in the windows, and their ends have pairwise different heights, which no other end of
the tangle over the boundary component of the chart has. -/
structure IsEndRibbonSystem (I : ModelWithCorners ℝ E H) (ψ : EuclideanHalfSpace 2 → S)
    (f : ℝ → ℝ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) {ι : Type*}
    (j : ι → Fin m) (e : ι → Bool) (w v : ι → ℝ) (X₀ Y₀ Z₀ X Y Z : ι → ℝ → ℝ) : Prop where
  /-- Different windows leave different ends. -/
  injective : Injective fun k => (j k, e k)
  /-- The moving part of a window is a proper part of it, and a window does not reach the other
  end of its rectangle. -/
  lt : ∀ k, 0 ≤ v k ∧ v k < w k ∧ w k < 1
  /-- Two windows on one rectangle are disjoint. -/
  sep : ∀ k k', k ≠ k' → j k = j k' → w k + w k' < 1
  /-- The windows are the old ribbons. -/
  window : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ s ∈ Icc (-1 : ℝ) 1,
    a (j k) (fromEnd (e k) τ, s) = halfChart ψ f (curveRibbon (X₀ k) (Y₀ k) (Z₀ k) (τ, s))
  /-- The new ribbons are smooth. -/
  contDiff : ∀ k, ContDiff ℝ ∞ (X k) ∧ ContDiff ℝ ∞ (Y k) ∧ ContDiff ℝ ∞ (Z k)
  /-- The new ribbons are the old ones on the fixed parts of the windows. -/
  fixed : ∀ k, ∀ τ ∈ Icc (v k) (w k), X k τ = X₀ k τ ∧ Y k τ = Y₀ k τ ∧ Z k τ = Z₀ k τ
  /-- The new ribbons start on the boundary face. -/
  fst_zero : ∀ k, X k 0 = 0
  /-- The new ribbons leave the boundary face at once. -/
  fst_pos : ∀ k, ∀ τ ∈ Ioc (0 : ℝ) (w k), 0 < X k τ
  /-- The plane curves of the new ribbons are immersed. -/
  immersed : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (w k), deriv (X k) τ ≠ 0 ∨ deriv (Y k) τ ≠ 0
  /-- The new ribbons lie in the box of the chart. -/
  mem_halfBox : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ s ∈ Icc (-1 : ℝ) 1,
    curveRibbon (X k) (Y k) (Z k) (τ, s) ∈ halfBox
  /-- The new ribbons are embedded and pairwise disjoint: over one point of the plane the middle
  heights of two of their points differ by more than `1/2`. -/
  embedded : ∀ k k', ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ τ' ∈ Icc (0 : ℝ) (w k'), X k τ = X k' τ' →
    Y k τ = Y k' τ' → |Z k τ - Z k' τ'| ≤ 1 / 2 → k = k' ∧ τ = τ'
  /-- A point of the tangle on a new ribbon is a point of a window. -/
  free : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ s ∈ Icc (-1 : ℝ) 1,
    halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (τ, s)) ∈ bandSystemSet c a →
    ∃ k' τ' s', τ' ∈ Icc (0 : ℝ) (w k') ∧ s' ∈ Icc (-1 : ℝ) 1 ∧
      halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (τ, s)) = a (j k') (fromEnd (e k') τ', s')
  /-- The ends of the new ribbons have pairwise different heights. -/
  end_height : ∀ k k', |Z k 0 - Z k' 0| ≤ 1 / 2 → k = k'
  /-- A boundary point of the tangle over the boundary component of the chart at a height of an
  end of a new ribbon is a point of the end of a window. -/
  height_free : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ bandSystemSet c a,
    y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
    connectedComponentIn (I.boundary S) y.1 = connectedComponentIn (I.boundary S) (ψ 0) →
    y.2 = f (Z k 0 + s / 4) → ∃ k', ∃ s' ∈ Icc (-1 : ℝ) 1, y = a (j k') (fromEnd (e k') 0, s')

section Generic

variable {ι : Type*} {j : ι → Fin m} {e : ι → Bool} {w v : ι → ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The replaced rectangle off the windows. -/
theorem replaceEndWindows_of_not (j : ι → Fin m) (e : ι → Bool) (w : ι → ℝ)
    (F : ι → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) {j' : Fin m} {p : ℝ × ℝ}
    (hp : ¬(p ∈ bandRect ∧ ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k)) :
    replaceEndWindows j e w F a j' p = a j' p := by
  rw [replaceEndWindows, dif_neg hp]

variable (hje : Injective fun k => (j k, e k))
  (hsep : ∀ k k', k ≠ k' → j k = j k' → w k + w k' < 1)

include hje hsep

/-- A parameter of a rectangle lies in at most one window. -/
theorem eq_of_fromEnd_le {k k' : ι} {t : ℝ} (hjk : j k = j k') (hk : fromEnd (e k) t ≤ w k)
    (hk' : fromEnd (e k') t ≤ w k') : k = k' := by
  by_contra hne
  have hee : e k ≠ e k' := fun hee => hne (hje (Prod.ext hjk hee))
  have hnot : e k' = !e k := by
    cases hk1 : e k <;> cases hk2 : e k' <;> simp_all
  have hsum := fromEnd_add_fromEnd_not (e k) t
  rw [← hnot] at hsum
  linarith [hsep k k' hne hjk]

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The replaced rectangle on a window. -/
theorem replaceEndWindows_apply (F : ι → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) {k : ι}
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (hk : fromEnd (e k) p.1 ≤ w k) :
    replaceEndWindows j e w F a (j k) p = F k (fromEnd (e k) p.1, p.2) := by
  have hex : p ∈ bandRect ∧ ∃ k', j k' = j k ∧ fromEnd (e k') p.1 ≤ w k' := ⟨hp, k, rfl, hk⟩
  rw [replaceEndWindows, dif_pos hex]
  have hc := hex.2.choose_spec
  rw [eq_of_fromEnd_le hje hsep hc.1 hc.2 hk]

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The replaced rectangle on a window, in the parameters of the window. -/
theorem replaceEndWindows_window (F : ι → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (k : ι)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (w k)) (hw : w k ≤ 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    replaceEndWindows j e w F a (j k) (fromEnd (e k) τ, s) = F k (τ, s) := by
  have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hw⟩
  have hp : ((fromEnd (e k) τ, s) : ℝ × ℝ) ∈ bandRect := ⟨fromEnd_mem_Icc (e k) hτ1, hs⟩
  have hk : fromEnd (e k) (fromEnd (e k) τ) ≤ w k := by
    rw [fromEnd_fromEnd]
    exact hτ.2
  have := replaceEndWindows_apply hje hsep F a (p := (fromEnd (e k) τ, s)) hp hk
  rw [this]
  simp only [fromEnd_fromEnd]

/-- **Smoothness of the replacement.**  Let the maps `F u k`, read in the parameters of the
windows, depend smoothly on a parameter `u` and the point of the window together, up to the far
ends of the windows, and let them be the old rectangles on the fixed parts `v k ≤ τ ≤ w k` of
the windows.  Then the replaced rectangles depend smoothly on `u` and the point together. -/
theorem contMDiffOn_replaceEndWindows [Finite ι] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (hvw : ∀ k, v k < w k) {F : P → ι → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (j' : Fin m)
    (hF : ∀ k, ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : P × ℝ × ℝ => F z.1 k (fromEnd (e k) z.2.1, z.2.2))
      (univ ×ˢ (bandRect ∩ {q | fromEnd (e k) q.1 < w k})))
    (hfix : ∀ u k, ∀ q ∈ bandRect, v k ≤ fromEnd (e k) q.1 → fromEnd (e k) q.1 ≤ w k →
      F u k (fromEnd (e k) q.1, q.2) = a (j k) q)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a j') bandRect) :
    ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : P × ℝ × ℝ => replaceEndWindows j e w (F z.1) a j' z.2) (univ ×ˢ bandRect) := by
  rintro ⟨u₀, p₀⟩ ⟨-, hp₀⟩
  have hp₀ : p₀ ∈ bandRect := hp₀
  have hcτ : ∀ k, Continuous fun z : P × ℝ × ℝ => fromEnd (e k) z.2.1 := fun k =>
    (contDiff_fromEnd (e k)).continuous.comp (continuous_fst.comp continuous_snd)
  by_cases hcase : ∃ k, j k = j' ∧ fromEnd (e k) p₀.1 < w k
  · -- inside a window: the ribbon
    obtain ⟨k, rfl, hk⟩ := hcase
    set U : Set (P × ℝ × ℝ) := {z | fromEnd (e k) z.2.1 < w k} with hU
    have hUo : IsOpen U := isOpen_lt (hcτ k) continuous_const
    have hset : (univ : Set P) ×ˢ (bandRect ∩ {q | fromEnd (e k) q.1 < w k}) =
        (univ ×ˢ bandRect) ∩ U := by
      ext z
      simp only [mem_prod, mem_univ, true_and, mem_inter_iff, mem_ofPred_eq, hU]
    have h1 := hF k (u₀, p₀) ⟨mem_univ _, hp₀, hk⟩
    rw [hset] at h1
    refine (contMDiffWithinAt_inter (hUo.mem_nhds hk)).1 (h1.congr (fun z hz => ?_) ?_)
    · exact replaceEndWindows_apply hje hsep _ a hz.1.2 (le_of_lt hz.2)
    · exact replaceEndWindows_apply hje hsep _ a hp₀ hk.le
  · -- off the moving parts: the old rectangle
    push Not at hcase
    set V : Set (P × ℝ × ℝ) := ⋂ k, {z | j k = j' → v k < fromEnd (e k) z.2.1} with hV
    have hVo : IsOpen V := by
      refine isOpen_iInter_of_finite fun k => ?_
      by_cases hk : j k = j'
      · simpa [hk] using isOpen_lt continuous_const (hcτ k)
      · simp [hk]
    have hz₀ : ((u₀, p₀) : P × ℝ × ℝ) ∈ V :=
      mem_iInter.2 fun k hk => lt_of_lt_of_le (hvw k) (hcase k hk)
    have h1 : ContMDiffWithinAt 𝓘(ℝ, P × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : P × ℝ × ℝ => a j' z.2) ((univ ×ˢ bandRect) ∩ V) (u₀, p₀) :=
      (ha.comp (contDiff_snd (𝕜 := ℝ) (E := P) (F := ℝ × ℝ) (n := ∞)).contMDiff.contMDiffOn
        fun z (hz : z ∈ ((univ : Set P) ×ˢ bandRect) ∩ V) => hz.1.2) (u₀, p₀)
        ⟨⟨mem_univ _, hp₀⟩, hz₀⟩
    have hval : ∀ z ∈ (univ ×ˢ bandRect) ∩ V,
        replaceEndWindows j e w (F z.1) a j' z.2 = a j' z.2 := by
      rintro z ⟨⟨-, hzR⟩, hzV⟩
      by_cases hwin : ∃ k, j k = j' ∧ fromEnd (e k) z.2.1 ≤ w k
      · obtain ⟨k, rfl, hk⟩ := hwin
        rw [replaceEndWindows_apply hje hsep _ a hzR hk]
        exact hfix z.1 k z.2 hzR (mem_iInter.1 hzV k rfl).le hk
      · exact replaceEndWindows_of_not j e w _ a fun h => hwin h.2
    exact (contMDiffWithinAt_inter (hVo.mem_nhds hz₀)).1
      (h1.congr hval (hval _ ⟨⟨mem_univ _, hp₀⟩, hz₀⟩))

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Replacing the windows by themselves changes nothing. -/
theorem replaceEndWindows_eq_self {F : ι → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hF : ∀ k, ∀ q ∈ bandRect, fromEnd (e k) q.1 ≤ w k →
      F k (fromEnd (e k) q.1, q.2) = a (j k) q) :
    replaceEndWindows j e w F a = a := by
  funext j' p
  by_cases hwin : p ∈ bandRect ∧ ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k
  · obtain ⟨hpR, k, rfl, hk⟩ := hwin
    rw [replaceEndWindows_apply hje hsep F a hpR hk]
    exact hF k p hpR hk
  · exact replaceEndWindows_of_not j e w F a hwin

end Generic

/-! ### Ribbons of a chart at the boundary as windows -/

/-- The ribbons of a jointly smooth family of plane curves and heights, read in the parameters
of an end window, depend smoothly on the parameter of the family and the point together, on a
set where they lie in the closed half-plane. -/
theorem contMDiffOn_halfChart_curveRibbon_fromEnd {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ) (hf : ContDiff ℝ ∞ f) {X Y Z : P → ℝ → ℝ}
    (hX : ContDiff ℝ ∞ fun q : P × ℝ => X q.1 q.2)
    (hY : ContDiff ℝ ∞ fun q : P × ℝ => Y q.1 q.2)
    (hZ : ContDiff ℝ ∞ fun q : P × ℝ => Z q.1 q.2) (e : Bool) {s : Set (P × ℝ × ℝ)}
    (hs : ∀ z ∈ s, 0 ≤ X z.1 (fromEnd e z.2.1)) :
    ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : P × ℝ × ℝ =>
        halfChart ψ f (curveRibbon (X z.1) (Y z.1) (Z z.1) (fromEnd e z.2.1, z.2.2))) s := by
  have hτ : ContDiff ℝ ∞ fun z : P × ℝ × ℝ => ((z.1, fromEnd e z.2.1) : P × ℝ) :=
    contDiff_fst.prodMk ((contDiff_fromEnd e).comp (contDiff_fst.comp contDiff_snd))
  have hγ : ContDiff ℝ ∞ fun z : P × ℝ × ℝ =>
      curveRibbon (X z.1) (Y z.1) (Z z.1) (fromEnd e z.2.1, z.2.2) :=
    ((hX.comp hτ).prodMk (hY.comp hτ)).prodMk
      ((hZ.comp hτ).add ((contDiff_snd.comp contDiff_snd).div_const 4))
  have hmaps : MapsTo (fun z : P × ℝ × ℝ =>
      curveRibbon (X z.1) (Y z.1) (Z z.1) (fromEnd e z.2.1, z.2.2)) s halfZone :=
    fun z hz => hs z hz
  exact (contMDiff_prodMap_chart hψ hf).comp_contMDiffOn
    (contMDiffOn_halfZonePt.comp hγ.contMDiff.contMDiffOn hmaps)

namespace IsEndRibbonSystem

variable {ι : Type*} {j : ι → Fin m} {e : ι → Bool} {w v : ι → ℝ}
  {X₀ Y₀ Z₀ X Y Z : ι → ℝ → ℝ} (h : IsEndRibbonSystem I ψ f c a j e w v X₀ Y₀ Z₀ X Y Z)

include h

/-- On the fixed part of a window the new ribbon is the old rectangle. -/
theorem apply_fixed (k : ι) {q : ℝ × ℝ} (hq : q ∈ bandRect) (hv : v k ≤ fromEnd (e k) q.1)
    (hw : fromEnd (e k) q.1 ≤ w k) :
    halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (fromEnd (e k) q.1, q.2)) = a (j k) q := by
  have hτ : fromEnd (e k) q.1 ∈ Icc (0 : ℝ) (w k) := ⟨fromEnd_nonneg (e k) hq.1, hw⟩
  have h1 := h.window k _ hτ q.2 hq.2
  rw [fromEnd_fromEnd] at h1
  obtain ⟨hx, hy, hz⟩ := h.fixed k _ ⟨hv, hw⟩
  rw [h1, curveRibbon, curveRibbon, hx, hy, hz]

/-- Off the moving parts of the windows the replaced rectangles are the old ones. -/
theorem replaceEndWindows_eq {j' : Fin m} {p : ℝ × ℝ}
    (hp : ∀ k, j k = j' → fromEnd (e k) p.1 ∉ Icc (0 : ℝ) (v k)) :
    replaceEndWindows j e w (fun k => halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k)) a j' p =
      a j' p := by
  by_cases hwin : p ∈ bandRect ∧ ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k
  · obtain ⟨hpR, k, rfl, hk⟩ := hwin
    rw [replaceEndWindows_apply h.injective h.sep _ a hpR hk]
    have h0 := fromEnd_nonneg (e k) hpR.1
    have hv : v k ≤ fromEnd (e k) p.1 := by
      by_contra hlt
      exact hp k rfl ⟨h0, (not_le.1 hlt).le⟩
    exact h.apply_fixed k hpR hv hk
  · exact replaceEndWindows_of_not j e w _ a hwin

/-- The new ribbons lie in the closed half-plane. -/
theorem fst_nonneg (k : ι) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (w k)) : 0 ≤ X k τ := by
  rcases hτ.1.eq_or_lt with h0 | h0
  · rw [← h0, h.fst_zero k]
  · exact (h.fst_pos k τ ⟨h0, hτ.2⟩).le

/-- A point of a new ribbon is over the boundary line exactly at its end. -/
theorem fst_nonpos_iff (k : ι) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (w k)) : X k τ ≤ 0 ↔ τ = 0 := by
  constructor
  · intro hle
    by_contra hne
    exact absurd (h.fst_pos k τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne), hτ.2⟩) (not_lt.2 hle)
  · rintro rfl
    exact (h.fst_zero k).le

section Param

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S}

/-- The replaced rectangles are smooth on the rectangle. -/
theorem contMDiffOn_replaceEndWindows [Finite ι] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hp : IsTangleParam I (I.boundary S) c a) (j' : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (replaceEndWindows j e w (fun k => halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k)) a j')
      bandRect := by
  have hF : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ × ℝ =>
        (halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k)) (fromEnd (e k) z.2.1, z.2.2))
      (univ ×ˢ (bandRect ∩ {q | fromEnd (e k) q.1 < w k})) := fun k =>
    contMDiffOn_halfChart_curveRibbon_fromEnd hψ.1 hf.1 (X := fun _ => X k)
      (Y := fun _ => Y k) (Z := fun _ => Z k) ((h.contDiff k).1.comp contDiff_snd)
      ((h.contDiff k).2.1.comp contDiff_snd) ((h.contDiff k).2.2.comp contDiff_snd) (e k)
      (fun z hz => h.fst_nonneg k ⟨fromEnd_nonneg (e k) hz.2.1.1, hz.2.2.le⟩)
  have h1 := Skein.KRel.contMDiffOn_replaceEndWindows (I := I) h.injective h.sep (P := ℝ)
    (fun k => (h.lt k).2.1) (F := fun _ k => halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k))
    (a := a) j' hF (fun _ k q hq hv hw => h.apply_fixed k hq hv hw) (hp.1.2.1 j')
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun q : ℝ × ℝ => ((0 : ℝ), q)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact h1.comp h2.contMDiffOn (fun q hq => ⟨mem_univ _, hq⟩)

/-- The replaced rectangles are immersed. -/
theorem injective_mfderivWithin_replaceEndWindows [Finite ι] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hp : IsTangleParam I (I.boundary S) c a) (j' : Fin m) {p : ℝ × ℝ}
    (hpR : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (replaceEndWindows j e w (fun k => halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k)) a j')
      bandRect p) := by
  have hcτ : ∀ k, Continuous fun q : ℝ × ℝ => fromEnd (e k) q.1 := fun k =>
    (contDiff_fromEnd (e k)).continuous.comp continuous_fst
  by_cases hcase : ∃ k, j k = j' ∧ fromEnd (e k) p.1 < w k
  · -- inside a window: the ribbon is immersed
    obtain ⟨k, rfl, hk⟩ := hcase
    have hψd : ∀ x, Injective (mfderiv (𝓡∂ 2) I ψ x) := fun x => by
      obtain ⟨A, hA, -⟩ := hψ.2.1 x
      have hAe : ⇑A = ⇑(mfderiv (𝓡∂ 2) I ψ x) := funext hA
      rw [← hAe]
      exact A.injective
    set U : Set (ℝ × ℝ) := {q | fromEnd (e k) q.1 < w k} with hU
    have hUp : U ∈ 𝓝 p := (isOpen_lt (hcτ k) continuous_const).mem_nhds hk
    set γ : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q =>
      curveRibbon (X k) (Y k) (Z k) (fromEnd (e k) q.1, q.2) with hγdef
    have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => fromEnd (e k) q.1 :=
      (contDiff_fromEnd (e k)).comp contDiff_fst
    have hγ : ContDiff ℝ ∞ γ :=
      (((h.contDiff k).1.comp hτ).prodMk ((h.contDiff k).2.1.comp hτ)).prodMk
        (((h.contDiff k).2.2.comp hτ).add (contDiff_snd.div_const 4))
    have hmaps : MapsTo γ (bandRect ∩ U) halfZone := fun q hq =>
      h.fst_nonneg k ⟨fromEnd_nonneg (e k) hq.1.1, le_of_lt hq.2⟩
    have hu : UniqueDiffWithinAt ℝ (bandRect ∩ U) p := (uniqueDiffOn_bandRect p hpR).inter hUp
    have hd : Injective (fderivWithin ℝ γ (bandRect ∩ U) p) := by
      rw [(hγ.differentiable (by simp) p).fderivWithin hu]
      exact injective_fderiv_curveRibbon_fromEnd (h.contDiff k).1 (h.contDiff k).2.1
        (h.contDiff k).2.2 (e k) p (h.immersed k _ ⟨fromEnd_nonneg (e k) hpR.1, hk.le⟩)
    have hinj := injective_mfderivWithin_halfChart_comp hψ.1 hψd hf.1 hf.2 hγ.contDiffOn hmaps
      ⟨hpR, hk⟩ hu hd
    have heq : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (replaceEndWindows j e w (fun k => halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k)) a
          (j k)) bandRect p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => halfChart ψ f (γ q))
          (bandRect ∩ U) p := by
      rw [← mfderivWithin_inter hUp]
      exact mfderivWithin_congr_of_mem
        (fun q hq => replaceEndWindows_apply h.injective h.sep _ a hq.1 (le_of_lt hq.2))
        ⟨hpR, hk⟩
    rw [heq]
    exact hinj
  · -- off the moving parts: the old rectangle
    push Not at hcase
    set V : Set (ℝ × ℝ) := ⋂ k, {q | j k = j' → v k < fromEnd (e k) q.1} with hV
    have hVo : IsOpen V := by
      refine isOpen_iInter_of_finite fun k => ?_
      by_cases hk : j k = j'
      · simpa [hk] using isOpen_lt continuous_const (hcτ k)
      · simp [hk]
    have hpV : p ∈ V := mem_iInter.2 fun k hk => lt_of_lt_of_le (h.lt k).2.1 (hcase k hk)
    have hVp : V ∈ 𝓝 p := hVo.mem_nhds hpV
    have heq : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (replaceEndWindows j e w (fun k => halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k)) a j')
        bandRect p = mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j') bandRect p := by
      rw [← mfderivWithin_inter hVp, ← mfderivWithin_inter (f := a j') hVp]
      exact mfderivWithin_congr_of_mem
        (fun q hq => h.replaceEndWindows_eq fun k hk hmem =>
          absurd hmem.2 (not_le.2 (mem_iInter.1 hq.2 k hk)))
        ⟨hpR, hpV⟩
    rw [heq]
    exact hp.1.2.2.1 j' p hpR

omit h in
/-- A parameter at a distance less than `1` from an end is at the distance `0` exactly when it
is `0` or `1`. -/
theorem _root_.Skein.KRel.fromEnd_eq_zero_iff (e : Bool) {t : ℝ} (ht : fromEnd e t < 1) :
    fromEnd e t = 0 ↔ t = 0 ∨ t = 1 := by
  cases e
  · simp only [fromEnd_false] at ht ⊢
    exact ⟨fun h0 => Or.inl h0, fun h0 => h0.resolve_right ht.ne⟩
  · simp only [fromEnd_true] at ht ⊢
    constructor
    · intro h0
      exact Or.inr (by linarith)
    · rintro (h0 | h0)
      · rw [h0] at ht
        exact absurd ht (by norm_num)
      · rw [h0]
        norm_num

omit [IsManifold I ∞ S] in
/-- A point of an old rectangle which is a point of a window lies in this window. -/
theorem exists_window_of_eq (hp : IsTangleParam I (I.boundary S) c a) {j' : Fin m} {p : ℝ × ℝ}
    (hpR : p ∈ bandRect) {k' : ι} {τ' s' : ℝ} (hτ' : τ' ∈ Icc (0 : ℝ) (w k'))
    (hs' : s' ∈ Icc (-1 : ℝ) 1) (heq : a j' p = a (j k') (fromEnd (e k') τ', s')) :
    ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k := by
  have hR : ((fromEnd (e k') τ', s') : ℝ × ℝ) ∈ bandRect :=
    ⟨fromEnd_mem_Icc (e k') ⟨hτ'.1, hτ'.2.trans (h.lt k').2.2.le⟩, hs'⟩
  obtain ⟨hj, hpe⟩ := hp.1.2.2.2.1 j' (j k') p hpR _ hR heq
  refine ⟨k', hj.symm, ?_⟩
  rw [hpe, fromEnd_fromEnd]
  exact hτ'.2

omit [IsManifold I ∞ S] in
/-- A point of an old rectangle which lies on a new ribbon lies in a window. -/
theorem exists_window_of_eq_ribbon (hp : IsTangleParam I (I.boundary S) c a) {j' : Fin m}
    {p : ℝ × ℝ} (hpR : p ∈ bandRect) {k : ι} {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (w k))
    (hs : s ∈ Icc (-1 : ℝ) 1)
    (heq : a j' p = halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (τ, s))) :
    ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k := by
  have hmem : halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (τ, s)) ∈ bandSystemSet c a := by
    rw [← heq]
    exact Or.inr (mem_iUnion.2 ⟨j', p, hpR, rfl⟩)
  obtain ⟨k', τ', s', hτ', hs', heq'⟩ := h.free k τ hτ s hs hmem
  exact h.exists_window_of_eq hp hpR hτ' hs' (heq.trans heq')

/-- A point of a new ribbon is a boundary point exactly at the end of the ribbon. -/
theorem mem_boundary_iff (hψ : IsOrientedHalfDisc o ψ) (k : ι) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (w k)) (s : ℝ) :
    halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (τ, s)) ∈
      (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ τ = 0 := by
  rw [TangleStack.mem_boundary_prod_real_iff]
  change ψ (halfPlanePt (X k τ) (Y k τ)) ∈ I.boundary S ↔ τ = 0
  rw [hψ.2.2.2, halfPlanePt_val_zero, max_eq_right_iff, h.fst_nonpos_iff k hτ]

/-- **Replacement of end windows.**  Under the hypotheses `Skein.KRel.IsEndRibbonSystem` the
rectangles of a parametrisation of a boundary tangle with the end windows replaced by the new
ribbons parametrise a boundary tangle. -/
theorem isTangleParam [Finite ι] (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hp : IsTangleParam I (I.boundary S) c a) :
    IsTangleParam I (I.boundary S) c
      (replaceEndWindows j e w (fun k => halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k)) a) := by
  set a₁ := replaceEndWindows j e w (fun k => halfChart ψ f ∘ curveRibbon (X k) (Y k) (Z k)) a
    with ha₁
  have hfinj : Injective f := (strictMono_of_deriv_pos hf.2).injective
  -- the two descriptions of the replaced rectangles
  have hW : ∀ k p, p ∈ bandRect → fromEnd (e k) p.1 ≤ w k →
      a₁ (j k) p = halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (fromEnd (e k) p.1, p.2)) :=
    fun k p hpR hk => replaceEndWindows_apply h.injective h.sep _ a hpR hk
  have hN : ∀ j' p, (¬∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k) → a₁ j' p = a j' p :=
    fun j' p hnot => replaceEndWindows_of_not j e w _ a fun hh => hnot hh.2
  have hτmem : ∀ k p, p ∈ bandRect → fromEnd (e k) p.1 ≤ w k →
      fromEnd (e k) p.1 ∈ Icc (0 : ℝ) (w k) :=
    fun k p hpR hk => ⟨fromEnd_nonneg (e k) hpR.1, hk⟩
  have hend : ∀ k p, p ∈ bandRect → fromEnd (e k) p.1 ≤ w k →
      (fromEnd (e k) p.1 = 0 ↔ p.1 = 0 ∨ p.1 = 1) :=
    fun k p _ hk => fromEnd_eq_zero_iff (e k) (lt_of_le_of_lt hk (h.lt k).2.2)
  have hendR : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  refine ⟨⟨hp.1.1, fun j' => h.contMDiffOn_replaceEndWindows hψ hf hp j',
    fun j' p hpR => h.injective_mfderivWithin_replaceEndWindows hψ hf hp j' hpR, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · -- the rectangles are embedded and pairwise disjoint
    intro j₁ j₂ p hpR p' hpR' heq
    by_cases hw1 : ∃ k, j k = j₁ ∧ fromEnd (e k) p.1 ≤ w k
    · obtain ⟨k, rfl, hk⟩ := hw1
      rw [hW k p hpR hk] at heq
      by_cases hw2 : ∃ k, j k = j₂ ∧ fromEnd (e k) p'.1 ≤ w k
      · obtain ⟨k', rfl, hk'⟩ := hw2
        rw [hW k' p' hpR' hk'] at heq
        have hz := injOn_halfChart hψ.2.2.1 hf.2
          (h.mem_halfBox k _ (hτmem k p hpR hk) p.2 hpR.2)
          (h.mem_halfBox k' _ (hτmem k' p' hpR' hk') p'.2 hpR'.2) heq
        have hx : X k (fromEnd (e k) p.1) = X k' (fromEnd (e k') p'.1) :=
          congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hz
        have hy : Y k (fromEnd (e k) p.1) = Y k' (fromEnd (e k') p'.1) :=
          congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) hz
        have hzz : Z k (fromEnd (e k) p.1) + p.2 / 4 = Z k' (fromEnd (e k') p'.1) + p'.2 / 4 :=
          congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) hz
        have habs : |Z k (fromEnd (e k) p.1) - Z k' (fromEnd (e k') p'.1)| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith [hpR.2.1, hpR.2.2, hpR'.2.1, hpR'.2.2]
        obtain ⟨rfl, hττ⟩ := h.embedded k k' _ (hτmem k p hpR hk) _ (hτmem k' p' hpR' hk')
          hx hy habs
        refine ⟨rfl, Prod.ext ?_ ?_⟩
        · have := congrArg (fromEnd (e k)) hττ
          rwa [fromEnd_fromEnd, fromEnd_fromEnd] at this
        · rw [hττ] at hzz
          linarith
      · rw [hN j₂ p' hw2] at heq
        exact absurd (h.exists_window_of_eq_ribbon hp hpR' (hτmem k p hpR hk) hpR.2 heq.symm) hw2
    · rw [hN j₁ p hw1] at heq
      by_cases hw2 : ∃ k, j k = j₂ ∧ fromEnd (e k) p'.1 ≤ w k
      · obtain ⟨k', rfl, hk'⟩ := hw2
        rw [hW k' p' hpR' hk'] at heq
        exact absurd (h.exists_window_of_eq_ribbon hp hpR (hτmem k' p' hpR' hk') hpR'.2 heq) hw1
      · rw [hN j₂ p' hw2] at heq
        exact hp.1.2.2.2.1 j₁ j₂ p hpR p' hpR' heq
  · -- the rectangles meet the boundary exactly in their ends
    intro j' p hpR
    by_cases hw1 : ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k
    · obtain ⟨k, rfl, hk⟩ := hw1
      rw [hW k p hpR hk, h.mem_boundary_iff hψ k (hτmem k p hpR hk), hend k p hpR hk]
    · rw [hN j' p hw1]
      exact hp.1.2.2.2.2.1 j' p hpR
  · -- no annulus meets a rectangle
    refine Set.disjoint_left.2 fun x hxc hxa => ?_
    obtain ⟨j', hx⟩ := mem_iUnion.1 hxa
    obtain ⟨p, hpR, rfl⟩ := hx
    by_cases hw1 : ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k
    · obtain ⟨k, rfl, hk⟩ := hw1
      rw [hW k p hpR hk] at hxc
      obtain ⟨k', τ', s', hτ', hs', heq'⟩ :=
        h.free k _ (hτmem k p hpR hk) p.2 hpR.2 (Or.inl hxc)
      rw [heq'] at hxc
      exact Set.disjoint_left.1 hp.1.2.2.2.2.2 hxc (mem_iUnion.2 ⟨j k', _,
        ⟨fromEnd_mem_Icc (e k') ⟨hτ'.1, hτ'.2.trans (h.lt k').2.2.le⟩, hs'⟩, rfl⟩)
    · rw [hN j' p hw1] at hxc
      exact Set.disjoint_left.1 hp.1.2.2.2.2.2 hxc (mem_iUnion.2 ⟨j', p, hpR, rfl⟩)
  · -- the ends are vertical segments over the end locus
    intro j' t ht s hs
    have hpR := hendR t ht s hs
    have hpR0 := hendR t ht 0 ⟨by norm_num, by norm_num⟩
    by_cases hw1 : ∃ k, j k = j' ∧ fromEnd (e k) t ≤ w k
    · obtain ⟨k, rfl, hk⟩ := hw1
      have h0 : fromEnd (e k) t = 0 := (hend k (t, s) hpR hk).2 ht
      rw [hW k (t, s) hpR hk, hW k (t, 0) hpR0 hk]
      refine ⟨?_, rfl⟩
      have hb := (h.mem_boundary_iff hψ k (hτmem k (t, s) hpR hk) s).2 h0
      exact TangleStack.mem_boundary_prod_real_iff.1 hb
    · rw [hN j' (t, s) hw1, hN j' (t, 0) hw1]
      exact hp.2.1 j' t ht s hs
  · -- the ends run upwards
    intro j' t ht
    by_cases hw1 : ∃ k, j k = j' ∧ fromEnd (e k) t ≤ w k
    · obtain ⟨k, rfl, hk⟩ := hw1
      intro s hs s' hs' hss
      change (a₁ (j k) (t, s)).2 < (a₁ (j k) (t, s')).2
      rw [hW k (t, s) (hendR t ht s hs) hk, hW k (t, s') (hendR t ht s' hs') hk]
      exact strictMono_of_deriv_pos hf.2
        (show Z k (fromEnd (e k) t) + s / 4 < Z k (fromEnd (e k) t) + s' / 4 by linarith)
    · intro s hs s' hs' hss
      change (a₁ j' (t, s)).2 < (a₁ j' (t, s')).2
      rw [hN j' (t, s) hw1, hN j' (t, s') hw1]
      exact hp.2.2.1 j' t ht hs hs' hss
  · -- the boundary points over one component have different heights
    have hbdry : ∀ x ∈ bandSystemSet c a₁, x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
        (∃ k, ∃ s ∈ Icc (-1 : ℝ) 1,
          x = halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (0, s))) ∨
        (x ∈ bandSystemSet c a ∧ ∀ k', ∀ s' ∈ Icc (-1 : ℝ) 1,
          x ≠ a (j k') (fromEnd (e k') 0, s')) := by
      rintro x (hxc | hxa) hxb
      · refine Or.inr ⟨Or.inl hxc, fun k' s' hs' hx => ?_⟩
        rw [hx] at hxc
        exact Set.disjoint_left.1 hp.1.2.2.2.2.2 hxc (mem_iUnion.2 ⟨j k', _,
          ⟨fromEnd_mem_Icc (e k') ⟨le_rfl, zero_le_one⟩, hs'⟩, rfl⟩)
      · obtain ⟨j', hx⟩ := mem_iUnion.1 hxa
        obtain ⟨p, hpR, rfl⟩ := hx
        by_cases hw1 : ∃ k, j k = j' ∧ fromEnd (e k) p.1 ≤ w k
        · obtain ⟨k, rfl, hk⟩ := hw1
          rw [hW k p hpR hk] at hxb ⊢
          have h0 := (h.mem_boundary_iff hψ k (hτmem k p hpR hk) p.2).1 hxb
          exact Or.inl ⟨k, p.2, hpR.2, by rw [h0]⟩
        · rw [hN j' p hw1]
          refine Or.inr ⟨Or.inr (mem_iUnion.2 ⟨j', p, hpR, rfl⟩), fun k' s' hs' hx => ?_⟩
          exact hw1 (h.exists_window_of_eq hp hpR ⟨le_rfl, (h.lt k').1.trans (h.lt k').2.1.le⟩
            hs' hx)
    have hcomp : ∀ k s, connectedComponentIn (I.boundary S)
        (halfChart ψ f (curveRibbon (X k) (Y k) (Z k) (0, s))).1 =
        connectedComponentIn (I.boundary S) (ψ 0) := by
      intro k s
      change connectedComponentIn (I.boundary S) (ψ (halfPlanePt (X k 0) (Y k 0))) = _
      rw [h.fst_zero k]
      exact (connectedComponentIn_eq (hψ.mem_connectedComponentIn_boundary
        (x := halfPlanePt 0 (Y k 0)) (by rw [halfPlanePt_val_zero, max_self]))).symm
    intro x hx y hy hxb hyb hxy hh
    rcases hbdry x hx hxb with ⟨k, s, hs, rfl⟩ | ⟨hxo, hxn⟩
    · rcases hbdry y hy hyb with ⟨k', s', hs', rfl⟩ | ⟨hyo, hyn⟩
      · have hz : Z k 0 + s / 4 = Z k' 0 + s' / 4 := hfinj hh
        have habs : |Z k 0 - Z k' 0| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
        obtain rfl := h.end_height k k' habs
        have hss : s = s' := by linarith
        rw [hss]
      · obtain ⟨k', s', hs', hy'⟩ := h.height_free k s hs y hyo hyb
          (hxy.symm.trans (hcomp k s)) hh.symm
        exact absurd hy' (hyn k' s' hs')
    · rcases hbdry y hy hyb with ⟨k', s', hs', rfl⟩ | ⟨hyo, hyn⟩
      · obtain ⟨k, s, hs, hx'⟩ := h.height_free k' s' hs' x hxo hxb
          (hxy.trans (hcomp k' s')) hh
        exact absurd hx' (hxn k s hs)
      · exact hp.2.2.2 x hxo y hyo hxb hyb hxy hh

end Param

end IsEndRibbonSystem

end Skein.KRel
