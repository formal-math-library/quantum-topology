/-
The relative Kauffman skein module of the cylinder: the shape of stacks of straight links.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Levels
import Canon.Lemmas.Skein.BallExistence

/-!
# The shape of stacks of straight links

A straight link consists of a part away from the two lines of the framed points and of the
chords over the framed points near these lines.  This file describes such sets, and their stacks
and images under reparametrisations of the levels, by a part `X` and a set `Z` of levels: the
set is the union of `X` with the chords over the framed points at the levels of `[-1, 1]`
outside `Z`.

## Main definitions and results

* `Skein.RelKauffmanCylinder.lineSet ξ V`: the points of the chords over the framed points
  whose level lies in `V`.
* `Skein.RelKauffmanCylinder.stackSet_layered`: the stack of two sets of this shape.
* `Skein.RelKauffmanCylinder.levelMap_image_layered`: the image of a set of this shape under a
  reparametrisation of the levels.
* `Skein.RelKauffmanCylinder.straightSet_eq_lineSet`: the straight link is the set of all chords
  over the framed points.
* `Skein.RelKauffmanCylinder.IsStraightLink.exists_layered`: a straight link has this shape.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-! ## Framed points on the two lines -/

/-- A framed point that can be stacked lies on one of the lines `x = 0`, `y = ±1`. -/
theorem IsStackPts.eq_one_or (hξ : IsStackPts ξ) (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ξ i t 1 = 1 ∨ ξ i t 1 = -1 := by
  have h := hξ.side i t ht
  rw [hξ.line i t ht] at h
  have h1 : (ξ i t 1 - 1) * (ξ i t 1 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The coordinates of a point of a chord. -/
theorem chordPoint_apply (s : ℝ) (p : E3) :
    chordPoint s p 0 = p 0 ∧ chordPoint s p 1 = (1 - s) * p 1 ∧ chordPoint s p 2 = p 2 := by
  simp [chordPoint]

/-- The coordinates of a point of the upper copy. -/
theorem stackUp_apply (p : E3) :
    stackUp p 0 = p 0 / 2 ∧ stackUp p 1 = (p 1 + 1) / 2 ∧ stackUp p 2 = p 2 := by
  simp [stackUp]

/-- The coordinates of a point of the lower copy. -/
theorem stackDown_apply (p : E3) :
    stackDown p 0 = p 0 / 2 ∧ stackDown p 1 = (p 1 - 1) / 2 ∧ stackDown p 2 = p 2 := by
  simp [stackDown]

/-! ## The chords over the framed points -/

/-- The points of the plane `x = 0` at the heights of the framed points whose level, the second
coordinate, lies in `V`: the part at the levels `V` of the chords over the framed points. -/
def lineSet (ξ : Fin k → ℝ → E3) (V : Set ℝ) : Set E3 :=
  {p | p 0 = 0 ∧ p 1 ∈ V ∧ ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, p 2 = ξ i t 2}

/-- The chords at the levels of a union. -/
theorem lineSet_union (V V' : Set ℝ) : lineSet ξ (V ∪ V') = lineSet ξ V ∪ lineSet ξ V' := by
  ext p
  constructor
  · rintro ⟨h0, h1 | h1, h2⟩
    · exact Or.inl ⟨h0, h1, h2⟩
    · exact Or.inr ⟨h0, h1, h2⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨h0, Or.inl h1, h2⟩
    · exact ⟨h0, Or.inr h1, h2⟩

/-- The image of the chords at the levels `V` under a map that keeps the plane `x = 0` and the
heights and acts on the levels of this plane by `f`. -/
theorem image_lineSet {F : E3 → E3} {f : ℝ → ℝ} (h0 : ∀ p : E3, p 0 = 0 → F p 0 = 0)
    (h1 : ∀ p : E3, p 0 = 0 → F p 1 = f (p 1)) (h2 : ∀ p : E3, F p 2 = p 2) (V : Set ℝ) :
    F '' lineSet ξ V = lineSet ξ (f '' V) := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp0, hp1, hp2⟩, rfl⟩
    exact ⟨h0 p hp0, ⟨p 1, hp1, (h1 p hp0).symm⟩, by rw [h2]; exact hp2⟩
  · rintro ⟨hq0, ⟨v, hv, hq1⟩, hq2⟩
    refine ⟨!₂[0, v, q 2], ⟨by simp, by simpa using hv, by simpa using hq2⟩, ?_⟩
    ext i
    fin_cases i
    · simpa [hq0] using h0 !₂[0, v, q 2] (by simp)
    · simpa [hq1] using h1 !₂[0, v, q 2] (by simp)
    · simpa using h2 !₂[0, v, q 2]

/-- The upper copy of the chords. -/
theorem stackUp_image_lineSet (V : Set ℝ) :
    stackUp '' lineSet ξ V = lineSet ξ ((fun v => (v + 1) / 2) '' V) :=
  image_lineSet (fun p hp => by simp [stackUp, hp]) (fun p _ => by simp [stackUp])
    (fun p => by simp [stackUp]) V

/-- The lower copy of the chords. -/
theorem stackDown_image_lineSet (V : Set ℝ) :
    stackDown '' lineSet ξ V = lineSet ξ ((fun v => (v - 1) / 2) '' V) :=
  image_lineSet (fun p hp => by simp [stackDown, hp]) (fun p _ => by simp [stackDown])
    (fun p => by simp [stackDown]) V

/-- The chords under a reparametrisation of the levels. -/
theorem levelMap_image_lineSet (β : ℝ → ℝ) (V : Set ℝ) :
    levelMap β '' lineSet ξ V = lineSet ξ (β '' V) :=
  image_lineSet (fun p hp => by simp [levelMap, hp]) (fun p _ => by simp [levelMap])
    (fun p => by simp [levelMap]) V

/-! ## Sets with straight ends -/

/-- The levels of the two halves: the levels of the upper copy outside the image of `Z₁`
together with those of the lower copy outside the image of `Z₂` are the levels outside both
images, when `Z₁` and `Z₂` avoid the levels `-1` and `1`. -/
theorem image_diff_union_image_diff {Z₁ Z₂ : Set ℝ} (h₁ : Z₁ ⊆ Ioo (-1 : ℝ) 1)
    (h₂ : Z₂ ⊆ Ioo (-1 : ℝ) 1) :
    (fun v : ℝ => (v + 1) / 2) '' (Icc (-1) 1 \ Z₁) ∪
        (fun v : ℝ => (v - 1) / 2) '' (Icc (-1) 1 \ Z₂) =
      Icc (-1) 1 \ ((fun v : ℝ => (v + 1) / 2) '' Z₁ ∪ (fun v : ℝ => (v - 1) / 2) '' Z₂) := by
  ext w
  constructor
  · rintro (⟨v, ⟨hv, hvZ⟩, rfl⟩ | ⟨v, ⟨hv, hvZ⟩, rfl⟩)
    · refine ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
      rintro (⟨v', hv', e⟩ | ⟨v', hv', e⟩)
      · have : v' = v := by
          simp only at e
          linarith
        exact hvZ (this ▸ hv')
      · have := (h₂ hv').2
        simp only at e
        linarith [hv.1]
    · refine ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
      rintro (⟨v', hv', e⟩ | ⟨v', hv', e⟩)
      · have := (h₁ hv').1
        simp only at e
        linarith [hv.2]
      · have : v' = v := by
          simp only at e
          linarith
        exact hvZ (this ▸ hv')
  · rintro ⟨hw, hwZ⟩
    rcases le_total 0 w with h | h
    · refine Or.inl ⟨2 * w - 1, ⟨⟨by linarith, by linarith [hw.2]⟩, fun hZ => ?_⟩, by
        simp only
        ring⟩
      exact hwZ (Or.inl ⟨2 * w - 1, hZ, by simp only; ring⟩)
    · refine Or.inr ⟨2 * w + 1, ⟨⟨by linarith [hw.1], by linarith⟩, fun hZ => ?_⟩, by
        simp only
        ring⟩
      exact hwZ (Or.inr ⟨2 * w + 1, hZ, by simp only; ring⟩)

/-- **The stack of two sets with straight ends.**  If each of two sets is the union of a part
`Xᵢ` with the chords over the framed points at the levels outside `Zᵢ`, and the sets `Zᵢ` avoid
the levels `-1` and `1`, then their stack is the union of the stack of the parts with the chords
at the levels outside the two copies of the sets `Zᵢ`. -/
theorem stackSet_layered (X₁ X₂ : Set E3) {Z₁ Z₂ : Set ℝ} (h₁ : Z₁ ⊆ Ioo (-1 : ℝ) 1)
    (h₂ : Z₂ ⊆ Ioo (-1 : ℝ) 1) :
    stackSet (X₁ ∪ lineSet ξ (Icc (-1) 1 \ Z₁)) (X₂ ∪ lineSet ξ (Icc (-1) 1 \ Z₂)) =
      stackSet X₁ X₂ ∪ lineSet ξ (Icc (-1) 1 \
        ((fun v : ℝ => (v + 1) / 2) '' Z₁ ∪ (fun v : ℝ => (v - 1) / 2) '' Z₂)) := by
  rw [← image_diff_union_image_diff h₁ h₂, lineSet_union, ← stackUp_image_lineSet,
    ← stackDown_image_lineSet]
  simp only [stackSet, image_union]
  exact union_union_union_comm _ _ _ _

/-- **The image of a set with straight ends under a reparametrisation of the levels.**  Let `β`
be continuous and strictly increasing with `β (-1) = -1` and `β 1 = 1`.  If the reparametrisation
by `β` carries the part `X` onto `X'` and `β` carries the set `Z` of levels of `[-1, 1]` onto
`Z'`, it carries the union of `X` with the chords at the levels outside `Z` onto the union of
`X'` with the chords at the levels outside `Z'`. -/
theorem levelMap_image_layered {β : ℝ → ℝ} (hc : Continuous β) (hmono : StrictMono β)
    (hm : β (-1) = -1) (hp : β 1 = 1) {X X' : Set E3} {Z Z' : Set ℝ}
    (hX : levelMap β '' X = X') (hZ : β '' Z = Z') :
    levelMap β '' (X ∪ lineSet ξ (Icc (-1) 1 \ Z)) = X' ∪ lineSet ξ (Icc (-1) 1 \ Z') := by
  have hI : β '' Icc (-1) 1 = Icc (-1) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨hm ▸ hmono.monotone hw.1, hp ▸ hmono.monotone hw.2⟩
    · have := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
      rwa [hm, hp] at this
  rw [image_union, hX, levelMap_image_lineSet, image_sdiff hmono.injective, hI, hZ]

/-! ## The straight link -/

/-- The straight link of framed points that can be stacked consists of all chords over the
framed points. -/
theorem straightSet_eq_lineSet (hξ : IsStackPts ξ) : straightSet ξ = lineSet ξ (Icc (-1) 1) := by
  ext p
  constructor
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    obtain ⟨a0, a1, a2⟩ := chordPoint_apply s (ξ i t)
    refine ⟨by rw [a0, hξ.line i t ht], ?_, i, t, ht, a2⟩
    rw [a1]
    rcases hξ.eq_one_or i ht with h | h
    · rw [h]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rw [h]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨hp0, hp1, i, t, ht, hp2⟩
    rcases hξ.eq_one_or i ht with h | h
    · refine ⟨i, t, ht, 1 - p 1, ⟨by linarith [hp1.2], by linarith [hp1.1]⟩, ?_⟩
      ext j
      fin_cases j
      · simp [chordPoint, hp0, hξ.line i t ht]
      · simp [chordPoint, h]
      · simp [chordPoint, hp2]
    · refine ⟨i, t, ht, 1 + p 1, ⟨by linarith [hp1.1], by linarith [hp1.2]⟩, ?_⟩
      ext j
      fin_cases j
      · simp [chordPoint, hp0, hξ.line i t ht]
      · simp [chordPoint, h]
      · simp [chordPoint, hp2]

/-! ## Straight links -/

/-- A point of the chord over a framed point, in coordinates. -/
theorem chordPoint_eq_of_line (hξ : IsStackPts ξ) (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (s : ℝ) : chordPoint s (ξ i t) = !₂[0, (1 - s) * ξ i t 1, ξ i t 2] := by
  ext j
  fin_cases j
  · simp [chordPoint, hξ.line i t ht]
  · simp [chordPoint]
  · simp [chordPoint]

/-- **A straight link is straight near the two lines.**  A straight link of framed points that
can be stacked consists, for every `e < 1` close enough to `1`, of its points at the levels
between `-e` and `e` and of the chords over the framed points at the other levels. -/
theorem _root_.Skein.IsStraightLink.exists_layered (hξ : IsStackPts ξ) {d : ℝ} (hd : 0 < d)
    {L : Set E3} (hL : IsStraightLink ξ d L) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ < 1 ∧ ∀ e, e₀ ≤ e → e < 1 →
      L = {p | p ∈ L ∧ |p 1| < e} ∪ lineSet ξ (Icc (-1) 1 \ Ioo (-e) e) := by
  obtain ⟨n, m, b, a, hpar, hs, rfl⟩ := hL
  obtain ⟨hb, hbi, hsm, -, -, -, hN, hend, hall⟩ := hpar
  set d' : ℝ := min d (1 / 2) with hd'
  have hd'0 : 0 < d' := lt_min hd (by norm_num)
  have hd'1 : d' ≤ 1 / 2 := min_le_right _ _
  have hd'd : d' ≤ d := min_le_left _ _
  -- the part of the link away from the ends of the rectangles is compact
  set K : Set E3 := bandSet b ∪ ⋃ j, a j '' (Icc d' (1 - d') ×ˢ Icc (-1 : ℝ) 1) with hK
  have hKc : IsCompact K := by
    refine IsCompact.union ?_ (isCompact_iUnion fun j => ?_)
    · rw [bandSet_eq_iUnion]
      exact isCompact_iUnion fun i => hb.isCompact_band i
    · refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
      exact ((contMDiffOn_iff_contDiffOn.1 (hsm j)).continuousOn).mono
        (prod_mono (Icc_subset_Icc hd'0.le (by linarith)) subset_rfl)
  have hKi : ∀ p ∈ K, |p 1| < 1 := by
    intro p hp
    have hint : p ∈ interior cyl := by
      rcases hp with ⟨i, s, t, ht, rfl⟩ | hp
      · exact hbi i s t ht
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hj
        have hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, hq2⟩
        refine mem_interior_of_notMem_regionBoundary (hN j q hq).1 fun h => ?_
        rcases (hN j q hq).2.1 h with h0 | h1
        · linarith [hq1.1]
        · linarith [hq1.2]
    have := sq_add_sq_lt_one_of_mem_interior_cyl hint
    exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 0)]) zero_le_one |>.trans_le (by simp)
  obtain ⟨M, hM0, hM1, hMK⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ p ∈ K, |p 1| ≤ M := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, zero_lt_one, fun p hp => by rw [h] at hp; exact absurd hp (notMem_empty p)⟩
    · have hcont : ContinuousOn (fun p : E3 => |p 1|) K := by fun_prop
      obtain ⟨p₀, hp₀, hmax⟩ := hKc.exists_isMaxOn h hcont
      exact ⟨|p₀ 1|, abs_nonneg _, hKi p₀ hp₀, fun p hp => hmax hp⟩
  refine ⟨max (1 - d') ((1 + M) / 2), lt_max_of_lt_left (by linarith),
    max_lt (by linarith) (by linarith), fun e he0 he1 => ?_⟩
  have he0' : 1 - d' ≤ e := (le_max_left _ _).trans he0
  have heM : M < e := by
    have := (le_max_right (1 - d') ((1 + M) / 2)).trans he0
    linarith
  have hepos : 0 < e := by linarith
  apply Subset.antisymm
  · intro p hp
    by_cases hlt : |p 1| < e
    · exact Or.inl ⟨hp, hlt⟩
    · rw [not_lt] at hlt
      right
      have hpK : p ∉ K := fun h => by linarith [hMK p h]
      have hnot : p 1 ∉ Ioo (-e) e := fun h => by
        have := abs_lt.2 h
        linarith
      rcases hp with hp | ⟨j, s, t, hs0, hs1, ht, rfl⟩
      · exact absurd (Or.inl hp) hpK
      · have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
        obtain ⟨i, i', he⟩ := hend j
        have hsd : s < d' ∨ 1 - d' < s := by
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          exact hpK (Or.inr (mem_iUnion.2 ⟨j, (s, t), ⟨⟨hcon.1, hcon.2⟩, ht'⟩, rfl⟩))
        rcases hsd with hsd | hsd
        · have ht2 : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
          have e1 : a j (s, t) = !₂[0, (1 - s) * ξ i (-t) 1, ξ i (-t) 2] := by
            rw [(hs j s ⟨hs0, by linarith⟩ t ht').1, (he t ht').1, chordPoint_eq_of_line hξ i ht2]
          rw [e1] at hnot ⊢
          refine ⟨by simp, ⟨?_, by simpa using hnot⟩, i, -t, ht2, by simp⟩
          rcases hξ.eq_one_or i ht2 with h | h
          · simp only [h]
            constructor <;> simp <;> linarith
          · simp only [h]
            constructor <;> simp <;> linarith
        · have e1 : a j (s, t) = !₂[0, (1 - (1 - s)) * ξ i' t 1, ξ i' t 2] := by
            have h2 := (hs j (1 - s) ⟨by linarith, by linarith⟩ t ht').2
            rw [sub_sub_cancel] at h2
            rw [h2, (he t ht').2, chordPoint_eq_of_line hξ i' ht']
          rw [e1] at hnot ⊢
          refine ⟨by simp, ⟨?_, by simpa using hnot⟩, i', t, ht', by simp⟩
          rcases hξ.eq_one_or i' ht' with h | h
          · simp only [h]
            constructor <;> simp <;> linarith
          · simp only [h]
            constructor <;> simp <;> linarith
  · rintro p (hp | ⟨hp0, ⟨hp1, hpe⟩, i, t, ht, hp2⟩)
    · exact hp.1
    · -- the framed point on the side of `p`
      have hv : e ≤ |p 1| := by
        by_contra hcon
        exact hpe (abs_lt.1 (not_le.1 hcon))
      obtain ⟨i₁, t₁, ht₁, hq⟩ : ∃ i₁, ∃ t₁ ∈ Icc (-1 : ℝ) 1,
          |p 1| * ξ i₁ t₁ 1 = p 1 ∧ ξ i₁ t₁ 2 = p 2 := by
        have hsign : p 1 = |p 1| ∨ p 1 = -|p 1| := by
          rcases abs_cases (p 1) with h | h
          · exact Or.inl h.1.symm
          · exact Or.inr (by linarith [h.1])
        obtain ⟨i', hi'⟩ := hξ.mirror i
        have ht2 : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hm := hi' (-t) ht2
        rw [neg_neg, chordPoint_eq_of_line hξ i ht] at hm
        have hm1 : ξ i' (-t) 1 = -ξ i t 1 := by
          rw [hm]
          simp
          ring
        have hm2 : ξ i' (-t) 2 = ξ i t 2 := by
          rw [hm]
          simp
        rcases hξ.eq_one_or i ht with h | h <;> rcases hsign with h' | h'
        · exact ⟨i, t, ht, by rw [h]; linarith, hp2.symm⟩
        · exact ⟨i', -t, ht2, by rw [hm1, h]; linarith, by rw [hm2, hp2]⟩
        · exact ⟨i', -t, ht2, by rw [hm1, h]; linarith, by rw [hm2, hp2]⟩
        · exact ⟨i, t, ht, by rw [h]; linarith, hp2.symm⟩
      have hpq : p = chordPoint (1 - |p 1|) (ξ i₁ t₁) := by
        rw [chordPoint_eq_of_line hξ i₁ ht₁]
        ext j
        fin_cases j
        · simpa using hp0
        · simpa using hq.1.symm
        · simpa using hq.2.symm
      have hsI : 1 - |p 1| ∈ Icc (0 : ℝ) d := by
        have := abs_le.2 hp1
        exact ⟨by linarith, by linarith⟩
      have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have ht₁' : -t₁ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
      obtain ⟨j, hj⟩ := hall i₁
      obtain ⟨i, i', he⟩ := hend j
      right
      rcases hj with hj | hj
      · have hi : i = i₁ := by
          have h1 := (he 0 h00).1
          rw [neg_zero, hj] at h1
          exact (hξ.framed.2.2.1 i₁ i 0 h00 0 h00 h1).1.symm
        subst hi
        refine ⟨j, 1 - |p 1|, -t₁, hsI.1, by linarith [hsI.2, hd'd, hd'1, he0', hv], ?_, ?_⟩
        · rw [abs_neg]
          exact abs_le.2 ht₁
        · rw [(hs j _ hsI (-t₁) ht₁').1, (he (-t₁) ht₁').1, neg_neg]
          exact hpq.symm
      · have hi : i' = i₁ := by
          have h1 := (he 0 h00).2
          rw [hj] at h1
          exact (hξ.framed.2.2.1 i₁ i' 0 h00 0 h00 h1).1.symm
        subst hi
        refine ⟨j, 1 - (1 - |p 1|), t₁, by linarith [hsI.2, hd'd, hd'1, he0', hv],
          by linarith [hsI.1], abs_le.2 ht₁, ?_⟩
        rw [(hs j _ hsI t₁ ht₁).2, (he t₁ ht₁).2]
        exact hpq.symm

end RelKauffmanCylinder

end Skein
