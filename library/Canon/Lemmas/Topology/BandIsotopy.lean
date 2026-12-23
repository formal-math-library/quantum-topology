/-
A homeomorphism that keeps the cores of bands is isotopic to one that is linear in the bands.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.Collapse
import Canon.Topology.IsotopyClasses
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.UnitInterval

/-!
# Straightening a homeomorphism in bands by an isotopy

Let `c : B × ℝ → X` be an open band with core `c (b, 0)` in a compact space.  Collapsing the part
of height at most `s` onto the core is one to one elsewhere, so a homeomorphism that carries the
core onto itself is covered by one that carries the band of height `s` onto itself linearly.  At
`s = 0` it is the given one, at `s = 1` it is linear in the unit band and, outside, conjugate to
the given one.

## Main definitions

* `Topology.changeHeight c f`: the map that changes the height in the band `c` by `f`.

## Main results

* `Topology.exists_isotopicThrough_band`
-/

open Set Filter Function
open Topology unitInterval FurtherTheory.CutPieces
open Homeomorph (IsotopicThrough)

namespace Topology

/-- The map of the line that collapses the numbers of absolute value at most `s` to zero and fixes
those of absolute value at least `2 s`. -/
private noncomputable def slide (s t : ℝ) : ℝ :=
  max 0 (min t (2 * (t - s))) + min 0 (max t (2 * (t + s)))

/-- Moves a number `u` away from zero, by at most the distance of `w` from zero. -/
private noncomputable def lift (w u : ℝ) : ℝ :=
  u + (max 0 (min w 1 - |u| / 2) + min 0 (max w (-1) + |u| / 2))

private theorem continuous_slide : Continuous fun p : ℝ × ℝ => slide p.1 p.2 := by
  unfold slide
  fun_prop

private theorem continuous_lift : Continuous fun p : ℝ × ℝ => lift p.1 p.2 := by
  unfold lift
  fun_prop

private theorem slide_of_nonneg {s t : ℝ} (ht : 0 ≤ t) :
    slide s t = max 0 (min t (2 * (t - s))) := by
  rw [slide, min_eq_left (ht.trans (le_max_left _ _)), add_zero]

private theorem slide_neg (s t : ℝ) : slide s (-t) = -slide s t := by
  have h1 : max (-t) (2 * (-t + s)) = -min t (2 * (t - s)) := by
    rw [← max_neg_neg]; ring_nf
  have h2 : min (-t) (2 * (-t - s)) = -max t (2 * (t + s)) := by
    rw [← min_neg_neg]; ring_nf
  have h3 : ∀ x : ℝ, min 0 (-x) = -max 0 x := fun x => by rw [← min_neg_neg, neg_zero]
  have h4 : ∀ x : ℝ, max 0 (-x) = -min 0 x := fun x => by rw [← max_neg_neg, neg_zero]
  rw [slide, slide, h1, h2, h3, h4]
  ring

private theorem lift_neg (w u : ℝ) : lift (-w) (-u) = -lift w u := by
  have h1 : min (-w) 1 - |u| / 2 = -(max w (-1) + |u| / 2) := by
    rw [neg_add, ← min_neg_neg, neg_neg]; ring
  have h2 : max (-w) (-1) + |u| / 2 = -(min w 1 - |u| / 2) := by
    rw [neg_sub, sub_eq_add_neg, ← max_neg_neg]; ring
  have h3 : ∀ x : ℝ, min 0 (-x) = -max 0 x := fun x => by rw [← min_neg_neg, neg_zero]
  have h4 : ∀ x : ℝ, max 0 (-x) = -min 0 x := fun x => by rw [← max_neg_neg, neg_zero]
  rw [lift, lift, abs_neg, h1, h2, h3, h4]
  ring

private theorem lift_of_two_le {w u : ℝ} (hu : 2 ≤ |u|) : lift w u = u := by
  rw [lift, max_eq_left (by linarith [min_le_right w 1]),
    min_eq_left (by linarith [le_max_right w (-1)])]
  ring

private theorem lift_zero {w : ℝ} (hw : |w| ≤ 1) : lift w 0 = w := by
  rw [lift, min_eq_left (abs_le.1 hw).2, max_eq_left (abs_le.1 hw).1, abs_zero, zero_div, sub_zero,
    add_zero, max_add_min]
  ring

private theorem slide_of_abs_le {s t : ℝ} (h : |t| ≤ s) : slide s t = 0 := by
  have h1 := abs_le.1 h
  rw [slide, max_eq_left ((min_le_right _ _).trans (by linarith)),
    min_eq_left ((by linarith : (0 : ℝ) ≤ 2 * (t + s)).trans (le_max_right _ _)), add_zero]

private theorem slide_of_two_le {s t : ℝ} (hs : 0 ≤ s) (h : 2 * s ≤ |t|) : slide s t = t := by
  obtain ht | ht := le_total 0 t
  · rw [abs_of_nonneg ht] at h
    rw [slide_of_nonneg ht, min_eq_left (by linarith), max_eq_right ht]
  · rw [abs_of_nonpos ht] at h
    rw [← neg_neg t, slide_neg, slide_of_nonneg (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith)]

private theorem slide_one (t : ℝ) : slide 1 t = collapseLine t := by
  rw [slide, collapseLine]
  ring_nf

/-- Outside the collapsed interval the sign is kept, and sign and image determine the number. -/
private theorem slide_of_lt {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : s < t) :
    0 < slide s t ∧ lift s (slide s t) = t := by
  have h1 : slide s t = min t (2 * (t - s)) := by
    rw [slide_of_nonneg (hs.trans h.le), max_eq_right]
    exact le_min (hs.trans h.le) (by linarith)
  have h0 : 0 < slide s t := h1 ▸ lt_min (hs.trans_lt h) (by linarith)
  refine ⟨h0, ?_⟩
  rw [lift, abs_of_pos h0, min_eq_left hs1, max_eq_left (by linarith : -1 ≤ s),
    min_eq_left (by linarith : 0 ≤ s + slide s t / 2), add_zero, h1]
  obtain h2 | h2 := le_total t (2 * (t - s))
  · rw [min_eq_left h2, max_eq_left (by linarith), add_zero]
  · rw [min_eq_right h2, max_eq_right (by linarith)]
    ring

/-- Every positive number is the image of its lift. -/
private theorem slide_lift {s u : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hu : 0 < u) :
    s < lift s u ∧ slide s (lift s u) = u := by
  have h1 : lift s u = u + max 0 (s - u / 2) := by
    rw [lift, abs_of_pos hu, min_eq_left hs1, max_eq_left (by linarith : -1 ≤ s),
      min_eq_left (by linarith : 0 ≤ s + u / 2), add_zero]
  have h2 : s < lift s u := by
    rw [h1]
    linarith [le_max_right 0 (s - u / 2)]
  refine ⟨h2, ?_⟩
  rw [slide_of_nonneg (hs.trans h2.le), h1]
  obtain h3 | h3 := le_total 0 (s - u / 2)
  · rw [max_eq_right h3, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h3, add_zero, min_eq_left (by linarith), max_eq_right hu.le]

/-- Every number but zero is the image of its lift. -/
private theorem slide_lift_of_ne {s w u : ℝ} (hs1 : s ≤ 1) (hw : |w| = s) (hu : u ≠ 0)
    (hwu : 0 ≤ w * u) : slide s (lift w u) = u := by
  have hs : 0 ≤ s := hw ▸ abs_nonneg w
  rcases hu.lt_or_gt with h | h
  · have h1 : w = -s := by rw [← hw, abs_of_nonpos (nonpos_of_mul_nonneg_left hwu h), neg_neg]
    rw [h1, ← neg_neg u, lift_neg, slide_neg, (slide_lift hs hs1 (neg_pos.2 h)).2]
  · have h1 : w = s := by rw [← hw, abs_of_nonneg (nonneg_of_mul_nonneg_left hwu h)]
    rw [h1, (slide_lift hs hs1 h).2]

private theorem slide_eq_zero_iff {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    slide s t = 0 ↔ |t| ≤ s := by
  refine ⟨fun h => ?_, slide_of_abs_le⟩
  by_contra! h1
  rcases lt_abs.1 h1 with h2 | h2
  · exact (slide_of_lt hs hs1 h2).1.ne' h
  · refine (slide_of_lt hs hs1 h2).1.ne' ?_
    rw [slide_neg, h, neg_zero]

private theorem eq_of_slide_eq {s t t' : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : slide s t = slide s t')
    (h0 : slide s t ≠ 0) : t = t' := by
  have key : ∀ {t t' : ℝ}, slide s t = slide s t' → 0 < slide s t → t = t' := by
    have hpos : ∀ {t : ℝ}, 0 < slide s t → s < t := fun {t} ht => by
      have h1 : s < |t| := not_le.1 fun h => ht.ne' (slide_of_abs_le h)
      refine (lt_abs.1 h1).resolve_right fun h2 => ?_
      have h3 := (slide_of_lt hs hs1 h2).1
      rw [slide_neg] at h3
      linarith
    intro t t' h ht
    exact (slide_of_lt hs hs1 (hpos ht)).2.symm.trans
      ((congrArg (lift s) h).trans (slide_of_lt hs hs1 (hpos (h ▸ ht))).2)
  rcases h0.lt_or_gt with h1 | h1
  · exact neg_injective (key (by rw [slide_neg, slide_neg, h]) (by rw [slide_neg]; linarith))
  · exact key h h1

private theorem exists_slide_eq {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (u : ℝ) :
    ∃ t, slide s t = u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · exact ⟨-lift s (-u), by rw [slide_neg, (slide_lift hs hs1 (neg_pos.2 h)).2, neg_neg]⟩
  · exact ⟨0, slide_of_abs_le (by rwa [abs_zero])⟩
  · exact ⟨_, (slide_lift hs hs1 h).2⟩

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  {c : B × ℝ → X}

/-- The map that changes the height in the band `c` by `f` and fixes the points off the band. -/
noncomputable def changeHeight (c : B × ℝ → X) (f : ℝ → ℝ) : X → X :=
  Function.extend c (fun q => c (q.1, f q.2)) id

omit [TopologicalSpace B] [TopologicalSpace X] in
theorem changeHeight_apply (hc : Injective c) (f : ℝ → ℝ) (b : B) (t : ℝ) :
    changeHeight c f (c (b, t)) = c (b, f t) :=
  hc.extend_apply _ _ (b, t)

omit [TopologicalSpace B] [TopologicalSpace X] in
theorem changeHeight_of_notMem {f : ℝ → ℝ} {x : X} (hx : x ∉ range c) : changeHeight c f x = x :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩

omit [TopologicalSpace B] [TopologicalSpace X] in
private theorem exists_of_changeHeight_eq (hc : Injective c) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {x : X} {b : B} (h : changeHeight c (slide s) x = c (b, 0)) : ∃ t, |t| ≤ s ∧ c (b, t) = x := by
  by_cases hx : x ∈ range c
  · obtain ⟨⟨b', t⟩, rfl⟩ := hx
    rw [changeHeight_apply hc] at h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (hc h)
    exact ⟨t, (slide_eq_zero_iff hs hs1).1 h2, rfl⟩
  · rw [changeHeight_of_notMem hx] at h
    exact absurd ⟨_, h.symm⟩ hx

omit [TopologicalSpace B] [TopologicalSpace X] in
private theorem eq_of_changeHeight_eq (hc : Injective c) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {x y : X} (h : changeHeight c (slide s) x = changeHeight c (slide s) y)
    (hx0 : ∀ b, changeHeight c (slide s) x ≠ c (b, 0)) : x = y := by
  by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
  · obtain ⟨⟨b, t⟩, rfl⟩ := hx
    obtain ⟨⟨b', t'⟩, rfl⟩ := hy
    rw [changeHeight_apply hc] at hx0
    rw [changeHeight_apply hc, changeHeight_apply hc] at h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (hc h)
    rw [eq_of_slide_eq hs hs1 h2 fun h => hx0 b (by rw [h])]
  · obtain ⟨⟨b, t⟩, rfl⟩ := hx
    rw [changeHeight_apply hc, changeHeight_of_notMem hy] at h
    exact absurd ⟨_, h⟩ hy
  · obtain ⟨⟨b, t⟩, rfl⟩ := hy
    rw [changeHeight_apply hc, changeHeight_of_notMem hx] at h
    exact absurd ⟨_, h.symm⟩ hx
  · rwa [changeHeight_of_notMem hx, changeHeight_of_notMem hy] at h

omit [TopologicalSpace B] [TopologicalSpace X] in
private theorem exists_changeHeight_eq (hc : Injective c) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (y : X) : ∃ x, changeHeight c (slide s) x = y := by
  by_cases hy : y ∈ range c
  · obtain ⟨⟨b, u⟩, rfl⟩ := hy
    obtain ⟨t, rfl⟩ := exists_slide_eq hs hs1 u
    exact ⟨_, changeHeight_apply hc _ b t⟩
  · exact ⟨y, changeHeight_of_notMem hy⟩

variable [CompactSpace B] [T2Space X]

/-- The map depends continuously on the change of heights, if this fixes the heights of absolute
value at least two. -/
theorem continuous_changeHeight (hc : IsOpenEmbedding c) {f : A × ℝ → ℝ} (hf : Continuous f)
    (hf2 : ∀ a t, 2 ≤ |t| → f (a, t) = t) :
    Continuous fun q : A × X => changeHeight c (fun t => f (q.1, t)) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    refine ((IsOpenEmbedding.id (X := A)).prodMap hc).continuousAt_iff (x := (a, q)) |>.1 ?_
    refine (Continuous.congr ?_ fun w : A × B × ℝ =>
      (changeHeight_apply hc.injective (fun t => f (w.1, t)) w.2.1 w.2.2).symm).continuousAt
    exact hc.continuous.comp (continuous_snd.fst.prodMk
      (hf.comp (continuous_fst.prodMk continuous_snd.snd)))
  · have hK : IsClosed (c '' (univ ×ˢ Icc (-2) 2)) :=
      ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
    refine continuous_snd.continuousAt.congr (eventually_of_mem
      ((hK.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hx (image_subset_range _ _ h))
      fun w hw => ?_)
    by_cases hwc : w.2 ∈ range c
    · obtain ⟨⟨b, t⟩, hp⟩ := hwc
      show w.2 = changeHeight c (fun t => f (w.1, t)) w.2
      rw [← hp, changeHeight_apply hc.injective, hf2]
      by_contra! h
      exact hw ⟨(b, t), ⟨trivial, (abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, hp⟩
    · exact (changeHeight_of_notMem hwc).symm

omit [T2Space X] in
/-- A homeomorphism that keeps the core of a band carries the two sides of the core to the two
sides. -/
theorem exists_side (hc : IsOpenEmbedding c) (p : X ≃ₜ X) (e : B ≃ B)
    (hp : ∀ b, p (c (b, 0)) = c (e b, 0)) :
    ∃ (η : B → ℝ) (δ : ℝ), Continuous η ∧ (∀ b, η b = 1 ∨ η b = -1) ∧ 0 < δ ∧
      ∀ b t, t ≠ 0 → |t| < δ → ∃ b' u, p (c (b, t)) = c (b', u) ∧ 0 < η b * t * u := by
  obtain ⟨V, W, -, hW, hV, h0W, hVW⟩ := generalized_tube_lemma (s := (univ : Set B))
    (t := {(0 : ℝ)}) isCompact_univ isCompact_singleton
    (hc.isOpen_range.preimage (p.continuous.comp hc.continuous)) (by
      rintro ⟨b, t⟩ ⟨-, rfl⟩
      exact ⟨(e b, 0), (hp b).symm⟩)
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW 0 (h0W rfl)
  have hr : ∀ b t, |t| < δ → ∃ q, c q = p (c (b, t)) := fun b t ht =>
    hVW (⟨hV (mem_univ b), hδW (by simpa [Real.dist_eq] using ht)⟩ : (b, t) ∈ V ×ˢ W)
  -- the height after the homeomorphism
  let k : X → ℝ := Function.extend c Prod.snd 0
  have hk : ∀ q, k (c q) = q.2 := hc.injective.extend_apply _ _
  have hkc : ∀ q, ContinuousAt k (c q) := fun q =>
    hc.continuousAt_iff.1 (continuous_snd.continuousAt.congr (.of_forall fun q => (hk q).symm))
  let g : B × ℝ → ℝ := fun q => k (p (c q))
  have hg : ∀ b t, |t| < δ → ContinuousAt g (b, t) := fun b t ht => by
    obtain ⟨q, hq⟩ := hr b t ht
    exact ContinuousAt.comp (g := k) (hq ▸ hkc q) (p.continuous.comp hc.continuous).continuousAt
  have hgu : ∀ q q', c q' = p (c q) → g q = q'.2 := fun q q' h => by
    rw [← hk q', h]
  have hg0 : ∀ b t, t ≠ 0 → |t| < δ → g (b, t) ≠ 0 := fun b t h0 ht h => by
    obtain ⟨⟨b', u⟩, hq⟩ := hr b t ht
    obtain rfl : u = 0 := (hgu _ _ hq).symm.trans h
    rw [← e.apply_symm_apply b', ← hp] at hq
    exact h0 (congrArg Prod.snd (hc.injective (p.injective hq))).symm
  have hsame : ∀ b (J : Set ℝ), IsPreconnected J → (∀ t ∈ J, t ≠ 0 ∧ |t| < δ) → ∀ t ∈ J, ∀ t' ∈ J,
      0 < g (b, t) * g (b, t') := fun b J hJ hJδ t ht t' ht' => by
    have hJc : ContinuousOn (fun t => g (b, t)) J := fun t ht =>
      (ContinuousAt.comp (g := g) (f := fun t => (b, t)) (hg b t (hJδ t ht).2)
        (by fun_prop)).continuousWithinAt
    have hno : ∀ t ∈ J, ∀ t' ∈ J, g (b, t) < 0 → 0 < g (b, t') → False := fun t ht t' ht' h h' => by
      obtain ⟨x, hx, hx0⟩ := (hJ.image _ hJc).Icc_subset (mem_image_of_mem _ ht)
        (mem_image_of_mem _ ht') ⟨h.le, h'.le⟩
      exact hg0 b x (hJδ x hx).1 (hJδ x hx).2 hx0
    rcases (hg0 b t (hJδ t ht).1 (hJδ t ht).2).lt_or_gt with h | h <;>
      rcases (hg0 b t' (hJδ t' ht').1 (hJδ t' ht').2).lt_or_gt with h' | h'
    · exact mul_pos_of_neg_of_neg h h'
    · exact (hno t ht t' ht' h h').elim
    · exact (hno t' ht' t ht h' h).elim
    · exact mul_pos h h'
  have htrans : ∀ {x y z : ℝ}, 0 < x * y → 0 < y * z → 0 < x * z := fun {x y z} h h' =>
    pos_of_mul_pos_right (a := y * y) (by linarith [mul_pos h h']) (mul_self_nonneg y)
  have h2 : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
  have h2' : |-(δ / 2)| < δ := by rwa [abs_neg]
  have hδ2 : δ / 2 ≠ 0 := by positivity
  have hpos : ∀ b, ∀ t, 0 < t → t < δ → 0 < g (b, δ / 2) * g (b, t) := fun b t h0 ht =>
    hsame b (Ioo 0 δ) isPreconnected_Ioo
      (fun t ht => ⟨ht.1.ne', by rw [abs_of_pos ht.1]; exact ht.2⟩) _ ⟨by linarith, by linarith⟩ t
      ⟨h0, ht⟩
  have hneg : ∀ b, ∀ t, t < 0 → -δ < t → 0 < g (b, -(δ / 2)) * g (b, t) := fun b t h0 ht =>
    hsame b (Ioo (-δ) 0) isPreconnected_Ioo
      (fun t ht => ⟨ht.2.ne, by rw [abs_of_neg ht.2]; linarith [ht.1]⟩) _
      ⟨by linarith, by linarith⟩ t ⟨ht, h0⟩
  -- the two sides are not carried to the same side
  have hopp : ∀ b, g (b, -(δ / 2)) * g (b, δ / 2) < 0 := fun b => by
    by_contra! hle
    set a := g (b, δ / 2) with ha
    have ha0 : a ≠ 0 := hg0 b _ hδ2 h2
    have hN : ∀ᶠ q in 𝓝 (b, (0 : ℝ)), 0 ≤ a * g q := by
      have h3 : ∀ t, |t| < δ → 0 < a * g (b, t) → ∀ᶠ b' in 𝓝 b, 0 < a * g (b', t) :=
        fun t ht h => (continuousAt_const.mul (ContinuousAt.comp (g := g) (f := fun b => (b, t))
          (hg b t ht) (by fun_prop))).eventually_const_lt h
      have h4 : 0 < a * g (b, -(δ / 2)) := lt_of_le_of_ne (by rwa [mul_comm])
        (mul_ne_zero ha0 (hg0 b _ (neg_ne_zero.2 hδ2) h2')).symm
      have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δ :=
        (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hδ
      rw [nhds_prod_eq]
      filter_upwards [((h3 _ h2 (mul_self_pos.2 ha0)).and (h3 _ h2' h4)).prod_mk h5]
        with ⟨b', t⟩ ⟨⟨h6, h7⟩, ht⟩
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact (htrans h7 (hneg b' t h (abs_lt.1 ht).1)).le
      · rw [hgu _ (e b', 0) (hp b').symm, mul_zero]
      · exact (htrans h6 (hpos b' t h (abs_lt.1 ht).2)).le
    have hM : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ a * t := by
      have h3 : p '' (c '' {q | 0 ≤ a * g q}) ∈ 𝓝 (c (e b, 0)) :=
        hp b ▸ p.isOpenMap.image_mem_nhds (hc.isOpenMap.image_mem_nhds hN)
      have h4 : Continuous fun t => c (e b, t) := hc.continuous.comp (by fun_prop)
      filter_upwards [h4.continuousAt.preimage_mem_nhds h3]
      rintro t ⟨_, ⟨q, hq, rfl⟩, hqt⟩
      rwa [mem_ofPred_eq, hgu q _ hqt.symm] at hq
    have hM' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ a * (-a * t) :=
      (by fun_prop : Continuous fun t => -a * t).tendsto' 0 0 (mul_zero _) |>.eventually hM
    obtain ⟨t, h3, ht⟩ := ((hM'.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
    nlinarith [mul_pos (mul_self_pos.2 ha0) ht]
  refine ⟨fun b => (SignType.sign (g (b, δ / 2)) : ℝ), δ, ?_, fun b => ?_, hδ, fun b t h0 ht => ?_⟩
  · refine continuous_iff_continuousAt.2 fun b => ?_
    have h3 : ContinuousAt (fun b => g (b, δ / 2)) b :=
      ContinuousAt.comp (g := g) (f := fun b => (b, δ / 2)) (hg b _ h2) (by fun_prop)
    exact (continuous_of_discreteTopology (f := fun x : SignType => (x : ℝ))).continuousAt.comp
      (ContinuousAt.comp (g := SignType.sign) (f := fun b => g (b, δ / 2))
        (continuousAt_sign_of_ne_zero (hg0 b _ hδ2 h2)) h3)
  · rcases (hg0 b _ hδ2 h2).lt_or_gt with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  · obtain ⟨⟨b', u⟩, hq⟩ := hr b t ht
    refine ⟨b', u, hq.symm, ?_⟩
    have hu : g (b, t) = u := hgu _ _ hq
    have h3 : 0 < g (b, δ / 2) * (t * u) := by
      rw [← hu]
      rcases h0.lt_or_gt with h | h
      · have h4 := htrans (by linarith [hopp b] : 0 < -g (b, δ / 2) * g (b, -(δ / 2)))
          (hneg b t h (abs_lt.1 ht).1)
        nlinarith [mul_pos h4 (neg_pos.2 h)]
      · nlinarith [mul_pos (hpos b t h (abs_lt.1 ht).2) h]
    rw [← sign_mul_abs (g (b, δ / 2))] at h3
    rw [mul_assoc]
    exact pos_of_mul_pos_right (by linarith) (abs_nonneg (g (b, δ / 2)))

/-- **Straightening a homeomorphism in bands by an isotopy.**  A homeomorphism `p` of a compact
space that carries the core of a band onto itself is isotopic to one that is linear in the unit
band and covers `p` under the collapse of the unit band onto the core. -/
theorem exists_isotopicThrough_band [CompactSpace X] (hc : IsOpenEmbedding c) (p : X ≃ₜ X)
    (e : B ≃ B) (hp : ∀ b, p (c (b, 0)) = c (e b, 0)) :
    ∃ (p' : X ≃ₜ X) (η : B → ℝ), IsotopicThrough ⊤ p p' ∧ Continuous η ∧
      (∀ b, η b = 1 ∨ η b = -1) ∧ (∀ b t, |t| ≤ 1 → p' (c (b, t)) = c (e b, η b * t)) ∧
      ∀ x, changeHeight c collapseLine (p' x) = p (changeHeight c collapseLine x) := by
  obtain ⟨η, δ, hη, hη1, hδ, hside⟩ := exists_side hc p e hp
  have hηabs : ∀ b t, |η b * t| = |t| := fun b t => by
    rcases hη1 b with h | h <;> simp [h]
  have hη0 : ∀ b, η b ≠ 0 := fun b => by rcases hη1 b with h | h <;> simp [h]
  have hηsq : ∀ b, η b * η b = 1 := fun b => by rcases hη1 b with h | h <;> simp [h]
  set R : ℝ → X → X := fun s => changeHeight c (slide s)
  have hci := hc.injective
  have hRc : ∀ s b t, R s (c (b, t)) = c (b, slide s t) := fun s => changeHeight_apply hci _
  have hex : ∀ q : I × X, ∃ y, R q.1 y = p (R q.1 q.2) ∧
      ∀ (b : B) (t : ℝ), |t| ≤ (q.1 : ℝ) → c (b, t) = q.2 → y = c (e b, η b * t) := fun ⟨s, x⟩ => by
    by_cases h : ∃ (b : B) (t : ℝ), |t| ≤ (s : ℝ) ∧ c (b, t) = x
    · obtain ⟨b, t, ht, rfl⟩ := h
      refine ⟨c (e b, η b * t), ?_, fun b' t' _ h' => ?_⟩
      · rw [hRc, hRc, slide_of_abs_le ht, slide_of_abs_le ((hηabs b t).trans_le ht), hp]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hci h')
        rfl
    · obtain ⟨y, hy⟩ := exists_changeHeight_eq hci s.2.1 s.2.2 (p (R s x))
      exact ⟨y, hy, fun b t ht hx => (h ⟨b, t, ht, hx⟩).elim⟩
  choose F hF hFb using hex
  have hRcont : Continuous fun q : I × X => R q.1 q.2 :=
    continuous_changeHeight hc (f := fun q : I × ℝ => slide q.1 q.2)
      (continuous_slide.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      fun s t ht => slide_of_two_le s.2.1 (by linarith [s.2.2])
  have hLcont : Continuous fun q : ℝ × X => changeHeight c (lift q.1) q.2 :=
    continuous_changeHeight hc continuous_lift fun w u hu => lift_of_two_le hu
  have hcore : ∀ z, (∀ b, z ≠ c (b, 0)) → ∀ b, p z ≠ c (b, 0) := fun z hz b h => by
    rw [← e.apply_symm_apply b, ← hp] at h
    exact hz _ (p.injective h)
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun ⟨s₀, x₀⟩ => ?_
    by_cases h : ∃ (b : B) (t : ℝ), |t| ≤ (s₀ : ℝ) ∧ c (b, t) = x₀
    · obtain ⟨b₀, t₀, ht₀, rfl⟩ := h
      refine ((IsOpenEmbedding.id (X := I)).prodMap hc).continuousAt_iff (x := (s₀, b₀, t₀)) |>.1 ?_
      have h1 : Continuous fun w : I × B × ℝ => (w.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h2 : Continuous fun w : I × B × ℝ => slide w.1 w.2.2 :=
        continuous_slide.comp (h1.prodMk continuous_snd.snd)
      have hG : Continuous fun w : I × B × ℝ => changeHeight c
          (lift (η w.2.1 * max (-(w.1 : ℝ)) (min w.1 w.2.2))) (p (c (w.2.1, slide w.1 w.2.2))) :=
        hLcont.comp (((hη.comp continuous_snd.fst).mul
          (h1.neg.max (h1.min continuous_snd.snd))).prodMk
            (p.continuous.comp (hc.continuous.comp (continuous_snd.fst.prodMk h2))))
      refine hG.continuousAt.congr ?_
      have hev : ∀ᶠ w : I × B × ℝ in 𝓝 (s₀, b₀, t₀), |slide w.1 w.2.2| < δ := by
        refine h2.abs.continuousAt.eventually_lt_const ?_
        show |slide s₀ t₀| < δ
        rwa [slide_of_abs_le ht₀, abs_zero]
      filter_upwards [hev] with ⟨s, b, t⟩ hst
      show changeHeight c (lift (η b * max (-(s : ℝ)) (min s t))) (p (c (b, slide s t))) =
        F (s, c (b, t))
      by_cases ht : |t| ≤ (s : ℝ)
      · have h1 := abs_le.1 ht
        rw [hFb (s, c (b, t)) b t ht rfl, slide_of_abs_le ht, hp, changeHeight_apply hci,
          min_eq_right h1.2, max_eq_right h1.1, lift_zero ((hηabs b t).trans_le (ht.trans s.2.2))]
      · have h0 : slide s t ≠ 0 := fun h => ht ((slide_eq_zero_iff s.2.1 s.2.2).1 h)
        obtain ⟨b', u, hpu, hpos⟩ := hside b _ h0 hst
        have hu : u ≠ 0 := fun h => hpos.ne' (by rw [h, mul_zero])
        have hw : slide s (lift (η b * max (-(s : ℝ)) (min s t)) u) = u := by
          have hs := s.2.1
          rcases lt_abs.1 (not_le.1 ht) with h1 | h1
          · have h2 := (slide_of_lt hs s.2.2 h1).1
            rw [min_eq_left h1.le, max_eq_right (by linarith)]
            refine slide_lift_of_ne s.2.2 ((hηabs b s).trans (abs_of_nonneg hs)) hu ?_
            have h3 : 0 < η b * u := pos_of_mul_pos_right (by linarith) h2.le
            linarith [mul_nonneg hs h3.le]
          · have h2 := (slide_of_lt hs s.2.2 h1).1
            rw [slide_neg] at h2
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
            refine slide_lift_of_ne s.2.2
              ((hηabs b _).trans ((abs_neg _).trans (abs_of_nonneg hs))) hu ?_
            have h3 : 0 < -(η b * u) := pos_of_mul_pos_right (by linarith) h2.le
            linarith [mul_nonneg hs h3.le]
        rw [hpu, changeHeight_apply hci]
        refine eq_of_changeHeight_eq hci s.2.1 s.2.2 ?_ fun b'' h => ?_
        · refine Eq.trans ?_ (hF (s, c (b, t))).symm
          rw [changeHeight_apply hci, hw, ← hpu, hRc]
        · rw [changeHeight_apply hci, hw] at h
          exact hu (Prod.mk.inj (hci h)).2
    · -- off the band the collapse is one to one
      have hcl : IsClosedMap fun q : I × X => (q.1, R q.1 q.2) :=
        (continuous_fst.prodMk hRcont).isClosedMap
      have h0 : ∀ b, R s₀ x₀ ≠ c (b, 0) := fun b hb =>
        h ⟨b, exists_of_changeHeight_eq hci s₀.2.1 s₀.2.2 hb⟩
      have hle := hcl.comap_nhds_le (y := (s₀, p (R s₀ x₀)))
      have hfib : (fun q : I × X => (q.1, R q.1 q.2)) ⁻¹' {(s₀, p (R s₀ x₀))} =
          {(s₀, F (s₀, x₀))} := by
        refine eq_singleton_iff_unique_mem.2 ⟨Prod.ext rfl (hF (s₀, x₀)), fun ⟨s, y⟩ hy => ?_⟩
        obtain ⟨rfl, hy⟩ := Prod.mk.inj hy
        refine Prod.ext rfl (eq_of_changeHeight_eq hci s.2.1 s.2.2 (hy.trans (hF (s, x₀)).symm)
          fun b hb => hcore _ h0 b (hy.symm.trans hb))
      rw [hfib, nhdsSet_singleton] at hle
      have hT : Tendsto (fun q : I × X => (q.1, F q)) (𝓝 (s₀, x₀)) (𝓝 (s₀, F (s₀, x₀))) := by
        refine (tendsto_comap_iff.2 ?_).mono_right hle
        refine ((continuous_fst.prodMk (p.continuous.comp hRcont)).tendsto (s₀, x₀)).congr
          fun q => ?_
        exact congrArg (Prod.mk q.1) (hF q).symm
      exact (continuous_snd.tendsto _).comp hT
  have hFi : ∀ s, Injective fun x => F (s, x) := fun s x y hxy => by
    have h1 : R s x = R s y :=
      p.injective ((hF (s, x)).symm.trans ((congrArg (R s) hxy).trans (hF (s, y))))
    by_cases h : ∃ b, R s x = c (b, 0)
    · obtain ⟨b, hb⟩ := h
      obtain ⟨t, ht, rfl⟩ := exists_of_changeHeight_eq hci s.2.1 s.2.2 hb
      obtain ⟨t', ht', rfl⟩ := exists_of_changeHeight_eq hci s.2.1 s.2.2 (h1.symm.trans hb)
      have h2 : c (e b, η b * t) = c (e b, η b * t') :=
        (hFb (s, _) b t ht rfl).symm.trans (hxy.trans (hFb (s, _) b t' ht' rfl))
      rw [mul_left_cancel₀ (hη0 b) (Prod.mk.inj (hci h2)).2]
    · exact eq_of_changeHeight_eq hci s.2.1 s.2.2 h1 fun b hb => h ⟨b, hb⟩
  have hFs : ∀ s, Surjective fun x => F (s, x) := fun s y => by
    by_cases h : ∃ b, R s y = c (b, 0)
    · obtain ⟨b, hb⟩ := h
      obtain ⟨t, ht, rfl⟩ := exists_of_changeHeight_eq hci s.2.1 s.2.2 hb
      refine ⟨c (e.symm b, η (e.symm b) * t),
        (hFb (s, _) _ _ ((hηabs _ t).trans_le ht) rfl).trans ?_⟩
      rw [e.apply_symm_apply, ← mul_assoc, hηsq, one_mul]
    · obtain ⟨x, hx⟩ := exists_changeHeight_eq hci s.2.1 s.2.2 (p.symm (R s y))
      refine ⟨x, (eq_of_changeHeight_eq hci s.2.1 s.2.2 ?_ fun b hb => h ⟨b, hb⟩).symm⟩
      refine Eq.trans ?_ (hF (s, x)).symm
      exact (p.apply_symm_apply _).symm.trans (congrArg p hx.symm)
  have hF0 : ∀ x, F (0, x) = p x := fun x => by
    have h1 : ∀ x, R 0 x = x := fun x => by
      by_cases hx : x ∈ range c
      · obtain ⟨⟨b, t⟩, rfl⟩ := hx
        rw [hRc, slide_of_two_le le_rfl (by rw [mul_zero]; exact abs_nonneg t)]
      · exact changeHeight_of_notMem hx
    exact (h1 _).symm.trans ((hF (0, x)).trans (congrArg p (h1 x)))
  let E : I → X ≃ₜ X := fun s => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hFi s, hFs s⟩) (hFc.comp (.prodMk_right s))
  refine ⟨E 1, η, Homeomorph.isotopicThrough_iff.2 ⟨⟨F, hFc⟩, hF0, fun x => rfl,
    fun s => ⟨E s, Subgroup.mem_top _, fun x => rfl⟩⟩, hη, hη1,
    fun b t ht => hFb (1, _) b t ht rfl, fun x => ?_⟩
  have h1 : slide 1 = collapseLine := funext slide_one
  rw [← h1]
  exact hF (1, x)

end Topology
