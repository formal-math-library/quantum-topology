/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BoundaryGluing.ThirdsCore

/-!
# Cutting glued bands into thirds

Bands over a disc whose sides are glued in thirds (`Surface.IsBandGluing`) become a disc with
embedded bands when every band is cut into three thirds along its length.  For a band that is
not glued the two end thirds are added to the disc, as flaps, and the middle third is a band.
For a glued band `j` the middle third is a flap, glued to the disc along its side `s = 0`, and
the first third of the band `j` and the last third of the band `σ j`, glued along their sides
`s = 0`, form one band.  The disc with its flaps is `Surface.IsBandGluing.thirdsCore`
(`Canon/Lemmas/Surface/BoundaryGluing/ThirdsCore.lean`); this file contains the new bands.

## Main definitions

* `Surface.glueHalves`: two maps of the unit square that agree on the side `s = 0`, as one map
  of the unit square.
* `Surface.IsBandGluing.cutBand`: the new bands.

## Main statements

* `Surface.IsBandGluing.injective_cutBand`, `Surface.IsBandGluing.disjoint_range_cutBand`,
  `Surface.IsBandGluing.range_cutBand_inter_thirdsCore`: the new bands are embedded, pairwise
  disjoint, and meet the disc with flaps in their sides `t = 0` and `t = 1`.
* `Surface.IsBandGluing.thirdsCore_union_iUnion_range_cutBand`: the disc with flaps and the new
  bands cover the disc and the old bands.
* `Surface.IsBandGluing.thirds_of_notMem`, `Surface.IsBandGluing.thirds_of_mem`: the thirds of
  the lines `s = const` of the old bands lie in the disc with flaps or are lines `s = const` of
  the new bands.
-/

open Set Function

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-! ### Two squares glued along a side -/

section GlueHalves

/-- The map `u ↦ max 0 (2 u - 1)` of the unit interval. -/
def upperHalf : C(unitInterval, unitInterval) :=
  ⟨fun u => ⟨max 0 (2 * (u : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [u.2.2])⟩,
    by fun_prop⟩

/-- The map `u ↦ max 0 (1 - 2 u)` of the unit interval. -/
def lowerHalf : C(unitInterval, unitInterval) :=
  ⟨fun u => ⟨max 0 (1 - 2 * (u : ℝ)), le_max_left _ _, max_le zero_le_one (by linarith [u.2.1])⟩,
    by fun_prop⟩

/-- The value of `upperHalf` at `u` is `max 0 (2 u - 1)`. -/
theorem coe_upperHalf (u : unitInterval) :
    ((upperHalf u : unitInterval) : ℝ) = max 0 (2 * (u : ℝ) - 1) := rfl

/-- The value of `lowerHalf` at `u` is `max 0 (1 - 2 u)`. -/
theorem coe_lowerHalf (u : unitInterval) :
    ((lowerHalf u : unitInterval) : ℝ) = max 0 (1 - 2 * (u : ℝ)) := rfl

/-- The map `upperHalf` is zero on the lower half `u ≤ 1 / 2` of the unit interval. -/
theorem upperHalf_of_le {u : unitInterval} (hu : (u : ℝ) ≤ 1 / 2) : upperHalf u = 0 :=
  Subtype.ext (by rw [coe_upperHalf]; exact max_eq_left (by linarith))

/-- The map `lowerHalf` is zero on the upper half `1 / 2 ≤ u` of the unit interval. -/
theorem lowerHalf_of_ge {u : unitInterval} (hu : 1 / 2 ≤ (u : ℝ)) : lowerHalf u = 0 :=
  Subtype.ext (by rw [coe_lowerHalf]; exact max_eq_left (by linarith))

/-- The point `(1 + s) / 2` of the upper half of the unit interval. -/
def halfPlus (s : unitInterval) : unitInterval :=
  ⟨(1 + s) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

/-- The point `(1 - s) / 2` of the lower half of the unit interval. -/
def halfMinus (s : unitInterval) : unitInterval :=
  ⟨(1 - s) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

/-- The value of `halfPlus` at `s` is `(1 + s) / 2`. -/
theorem coe_halfPlus (s : unitInterval) : ((halfPlus s : unitInterval) : ℝ) = (1 + s) / 2 := rfl

/-- The value of `halfMinus` at `s` is `(1 - s) / 2`. -/
theorem coe_halfMinus (s : unitInterval) : ((halfMinus s : unitInterval) : ℝ) = (1 - s) / 2 := rfl

/-- The map `upperHalf` takes the point `(1 + s) / 2` back to `s`. -/
theorem upperHalf_halfPlus (s : unitInterval) : upperHalf (halfPlus s) = s :=
  Subtype.ext (by
    rw [coe_upperHalf, coe_halfPlus]
    exact (max_eq_right (by linarith [s.2.1])).trans (by ring))

/-- The map `lowerHalf` takes the point `(1 - s) / 2` back to `s`. -/
theorem lowerHalf_halfMinus (s : unitInterval) : lowerHalf (halfMinus s) = s :=
  Subtype.ext (by
    rw [coe_lowerHalf, coe_halfMinus]
    exact (max_eq_right (by linarith [s.2.1])).trans (by ring))

/-- On the upper half `1 / 2 ≤ u` of the unit interval `halfPlus` undoes `upperHalf`. -/
theorem halfPlus_upperHalf {u : unitInterval} (hu : 1 / 2 ≤ (u : ℝ)) : halfPlus (upperHalf u) = u :=
  Subtype.ext (by rw [coe_halfPlus, coe_upperHalf, max_eq_right (by linarith)]; ring)

/-- On the lower half `u ≤ 1 / 2` of the unit interval `halfMinus` undoes `lowerHalf`. -/
theorem halfMinus_lowerHalf {u : unitInterval} (hu : (u : ℝ) ≤ 1 / 2) :
    halfMinus (lowerHalf u) = u :=
  Subtype.ext (by rw [coe_halfMinus, coe_lowerHalf, max_eq_right (by linarith)]; ring)

/-- Two maps `hp`, `hm` of the unit square which agree on the side `s = 0`, as one map of the
unit square: the half `u ≥ 1 / 2` is mapped by `hp`, with `s = 2 u - 1`, and the half
`u ≤ 1 / 2` by `hm`, with `s = 1 - 2 u`. -/
def glueHalves (hp hm : C(unitInterval × unitInterval, X)) (h : ∀ v, hp (0, v) = hm (0, v)) :
    C(unitInterval × unitInterval, X) where
  toFun p := if (p.1 : ℝ) ≤ 1 / 2 then hm (lowerHalf p.1, p.2) else hp (upperHalf p.1, p.2)
  continuous_toFun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    intro p hp'
    rw [lowerHalf_of_ge hp'.ge, upperHalf_of_le hp'.le, h]

variable (hp hm : C(unitInterval × unitInterval, X)) (h : ∀ v, hp (0, v) = hm (0, v))

/-- On the half `u ≤ 1 / 2` of the unit square the glued map is `hm`, with `s = 1 - 2 u`. -/
theorem glueHalves_of_le {p : unitInterval × unitInterval} (hu : (p.1 : ℝ) ≤ 1 / 2) :
    glueHalves hp hm h p = hm (lowerHalf p.1, p.2) :=
  if_pos hu

/-- On the half `1 / 2 ≤ u` of the unit square the glued map is `hp`, with `s = 2 u - 1`. -/
theorem glueHalves_of_ge {p : unitInterval × unitInterval} (hu : 1 / 2 ≤ (p.1 : ℝ)) :
    glueHalves hp hm h p = hp (upperHalf p.1, p.2) := by
  rcases hu.eq_or_lt with hu | hu
  · rw [glueHalves_of_le hp hm h hu.symm.le, lowerHalf_of_ge hu.le, upperHalf_of_le hu.symm.le, h]
  · exact if_neg (not_le.2 hu)

/-- At the point `((1 + s) / 2, v)` the glued map is `hp (s, v)`. -/
theorem glueHalves_halfPlus (s v : unitInterval) :
    glueHalves hp hm h (halfPlus s, v) = hp (s, v) := by
  rw [glueHalves_of_ge hp hm h (by show 1 / 2 ≤ (1 + (s : ℝ)) / 2; linarith [s.2.1]),
    upperHalf_halfPlus]

/-- At the point `((1 - s) / 2, v)` the glued map is `hm (s, v)`. -/
theorem glueHalves_halfMinus (s v : unitInterval) :
    glueHalves hp hm h (halfMinus s, v) = hm (s, v) := by
  rw [glueHalves_of_le hp hm h (by show (1 - (s : ℝ)) / 2 ≤ 1 / 2; linarith [s.2.1]),
    lowerHalf_halfMinus]

/-- Every point of the glued square comes from one of the two halves. -/
theorem exists_glueHalves_eq (p : unitInterval × unitInterval) :
    (∃ s, p.1 = halfPlus s ∧ glueHalves hp hm h p = hp (s, p.2)) ∨
      ∃ s, p.1 = halfMinus s ∧ glueHalves hp hm h p = hm (s, p.2) := by
  rcases le_total (p.1 : ℝ) (1 / 2) with hu | hu
  · exact Or.inr ⟨lowerHalf p.1, (halfMinus_lowerHalf hu).symm, glueHalves_of_le hp hm h hu⟩
  · exact Or.inl ⟨upperHalf p.1, (halfPlus_upperHalf hu).symm, glueHalves_of_ge hp hm h hu⟩

/-- The image of the glued map is the union of the images of the two maps. -/
theorem range_glueHalves : range (glueHalves hp hm h) = range hp ∪ range hm := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rcases exists_glueHalves_eq hp hm h p with ⟨s, -, e⟩ | ⟨s, -, e⟩
    · exact Or.inl ⟨_, e.symm⟩
    · exact Or.inr ⟨_, e.symm⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨(halfPlus p.1, p.2), glueHalves_halfPlus hp hm h _ _⟩
    · exact ⟨(halfMinus p.1, p.2), glueHalves_halfMinus hp hm h _ _⟩

/-- The map `halfPlus` is injective. -/
theorem halfPlus_injective : Injective halfPlus := fun s s' e =>
  Subtype.ext (by
    have := congrArg Subtype.val e
    rw [coe_halfPlus, coe_halfPlus] at this
    linarith)

/-- The map `halfMinus` is injective. -/
theorem halfMinus_injective : Injective halfMinus := fun s s' e =>
  Subtype.ext (by
    have := congrArg Subtype.val e
    rw [coe_halfMinus, coe_halfMinus] at this
    linarith)

/-- A point of the upper half is a point of the lower half only at `1 / 2`: `halfPlus s` is
`halfMinus s'` exactly when `s` and `s'` are zero. -/
theorem halfPlus_eq_halfMinus_iff {s s' : unitInterval} :
    halfPlus s = halfMinus s' ↔ s = 0 ∧ s' = 0 := by
  constructor
  · intro e
    have := congrArg Subtype.val e
    rw [coe_halfPlus, coe_halfMinus] at this
    exact ⟨Subtype.ext (by show (s : ℝ) = 0; linarith [s.2.1, s'.2.1]),
      Subtype.ext (by show (s' : ℝ) = 0; linarith [s.2.1, s'.2.1])⟩
  · rintro ⟨rfl, rfl⟩
    exact Subtype.ext (by rw [coe_halfPlus, coe_halfMinus]; simp)

/-- The glued square is embedded when the two halves are embedded and meet only along the
glued side, point by point. -/
theorem injective_glueHalves (hpi : Injective hp) (hmi : Injective hm)
    (hc : ∀ p p', hp p = hm p' → p.1 = 0 ∧ p'.1 = 0 ∧ p.2 = p'.2) :
    Injective (glueHalves hp hm h) := by
  intro p p' e
  rcases exists_glueHalves_eq hp hm h p with ⟨s, hs, e1⟩ | ⟨s, hs, e1⟩ <;>
    rcases exists_glueHalves_eq hp hm h p' with ⟨s', hs', e2⟩ | ⟨s', hs', e2⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hpi (e1.symm.trans (e.trans e2)))
    simp only at h1 h2
    exact Prod.ext (by rw [hs, hs', h1]) h2
  · obtain ⟨h1, h2, h3⟩ := hc _ _ (e1.symm.trans (e.trans e2))
    simp only at h1 h2 h3
    exact Prod.ext (by rw [hs, hs']; exact halfPlus_eq_halfMinus_iff.2 ⟨h1, h2⟩) h3
  · obtain ⟨h1, h2, h3⟩ := hc _ _ (e2.symm.trans (e.symm.trans e1))
    simp only at h1 h2 h3
    exact Prod.ext (by rw [hs, hs']; exact (halfPlus_eq_halfMinus_iff.2 ⟨h1, h2⟩).symm) h3.symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hmi (e1.symm.trans (e.trans e2)))
    simp only at h1 h2
    exact Prod.ext (by rw [hs, hs', h1]) h2

end GlueHalves

/-! ### Thirds of the unit interval -/

section Third

/-- The first third of the unit interval: the point `v` goes to `v / 3`. -/
theorem coe_subInterval_three_zero (v : unitInterval) :
    ((subInterval 3 0 (by norm_num) v : unitInterval) : ℝ) = v / 3 := by
  rw [coe_subInterval]
  push_cast
  ring

/-- The middle third of the unit interval: the point `v` goes to `(1 + v) / 3`. -/
theorem coe_subInterval_three_one (v : unitInterval) :
    ((subInterval 3 1 (by norm_num) v : unitInterval) : ℝ) = (1 + v) / 3 := by
  rw [coe_subInterval]
  push_cast
  ring

/-- The last third of the unit interval: the point `v` goes to `(2 + v) / 3`. -/
theorem coe_subInterval_three_two (v : unitInterval) :
    ((subInterval 3 2 (by norm_num) v : unitInterval) : ℝ) = (2 + v) / 3 := by
  rw [coe_subInterval]
  push_cast
  exact rfl

/-- A point of the `a`-th third of the unit interval is a value of `subInterval 3 a`. -/
theorem exists_subInterval_three_eq {a : ℕ} (ha : a < 3) {t : unitInterval} (h1 : (a : ℝ) ≤ 3 * t)
    (h2 : 3 * (t : ℝ) ≤ a + 1) : ∃ v : unitInterval, subInterval 3 a ha v = t :=
  ⟨⟨3 * t - a, by constructor <;> linarith⟩, Subtype.ext (by
    rw [coe_subInterval]
    push_cast
    ring)⟩

/-- The `a`-th third of the unit square, along the second coordinate. -/
def thirdSquare (a : ℕ) (ha : a < 3) :
    C(unitInterval × unitInterval, unitInterval × unitInterval) :=
  ⟨fun p => (p.1, subInterval 3 a ha p.2), by fun_prop⟩

/-- The `a`-th third of the unit square keeps the first coordinate and takes the second into the
`a`-th third of the unit interval. -/
theorem thirdSquare_apply (a : ℕ) (ha : a < 3) (p : unitInterval × unitInterval) :
    thirdSquare a ha p = (p.1, subInterval 3 a ha p.2) := rfl

/-- The `a`-th third of the unit square is injective. -/
theorem thirdSquare_injective (a : ℕ) (ha : a < 3) : Injective (thirdSquare a ha) := by
  intro p p' e
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  exact Prod.ext h1 (subInterval_injective 3 a ha h2)

end Third

/-! ### The disc with flaps and the new bands -/

section Thirds

variable {J : Type*} {D₀ : Set X} {b : J → C(unitInterval × unitInterval, X)} {G : Set J}
  {σ : J → J}

namespace IsBandGluing

/-- Two points of the bands coincide when they are the same point of the same band, or when
they are glued: then both bands are glued, each is the partner of the other, the points lie on
the sides `s = 0`, and their heights differ by `2 / 3`. -/
theorem eq_or_link (h : IsBandGluing D₀ b G σ) {j j' : J} {p p' : unitInterval × unitInterval}
    (e : b j p = b j' p') :
    (j = j' ∧ p = p') ∨ (j ∈ G ∧ j' ∈ G ∧ j' = σ j ∧ j = σ j' ∧ p.1 = 0 ∧ p'.1 = 0 ∧
      ((p'.2 : ℝ) = p.2 + 2 / 3 ∨ (p.2 : ℝ) = p'.2 + 2 / 3)) := by
  rcases (h.apply_eq_apply_iff j j' p p').1 e with h1 | ⟨hj, rfl, h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hj, h.mapsTo j hj, rfl, (h.involutive j hj).symm, h1, h2, h3⟩

/-- A band that is not glued is embedded. -/
theorem injective_of_notMem (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∉ G) :
    Injective (b j) := fun p p' e => by
  rcases h.eq_or_link e with h1 | h1
  · exact h1.2
  · exact absurd h1.1 hj

/-- The points of the bands in the disc with flaps. -/
theorem apply_mem_thirdsCore_iff (h : IsBandGluing D₀ b G σ) (j : J)
    (p : unitInterval × unitInterval) :
    b j p ∈ thirdsCore D₀ b G ↔
      (j ∉ G ∧ ((p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ))) ∨
        (j ∈ G ∧ (p.2 = 0 ∨ p.2 = 1 ∨ (1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3))) := by
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  constructor
  · rintro ((hx | hx) | hx)
    · rcases (h.apply_mem_iff j p).1 hx with e | e | ⟨hj, -, e⟩
      · by_cases hj : j ∈ G
        · exact Or.inr ⟨hj, Or.inl e⟩
        · exact Or.inl ⟨hj, Or.inl (by rw [e]; norm_num)⟩
      · by_cases hj : j ∈ G
        · exact Or.inr ⟨hj, Or.inr (Or.inl e)⟩
        · exact Or.inl ⟨hj, Or.inr (by rw [e]; norm_num)⟩
      · exact Or.inr ⟨hj, Or.inr (Or.inr e)⟩
    · obtain ⟨j', hj', p', hp', e⟩ : ∃ j' ∈ G, ∃ p' : unitInterval × unitInterval,
          (1 / 3 ≤ (p'.2 : ℝ) ∧ (p'.2 : ℝ) ≤ 2 / 3) ∧ b j' p' = b j p := by
        simpa only [mem_iUnion, mem_image, mem_ofPred_eq, exists_prop] using hx
      rcases h.eq_or_link e with ⟨rfl, rfl⟩ | ⟨-, hj, -, -, -, -, e'⟩
      · exact Or.inr ⟨hj', Or.inr (Or.inr hp')⟩
      · refine Or.inr ⟨hj, ?_⟩
        rcases e' with e' | e'
        · exact Or.inr (Or.inl (Subtype.ext (by show (p.2 : ℝ) = 1; linarith)))
        · exact Or.inl (Subtype.ext (by show (p.2 : ℝ) = 0; linarith))
    · obtain ⟨j', hj', p', hp', e⟩ : ∃ j' ∈ Gᶜ, ∃ p' : unitInterval × unitInterval,
          ((p'.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p'.2 : ℝ)) ∧ b j' p' = b j p := by
        simpa only [mem_iUnion, mem_image, mem_ofPred_eq, exists_prop] using hx
      rcases h.eq_or_link e with ⟨rfl, rfl⟩ | ⟨hj, -⟩
      · exact Or.inl ⟨hj', hp'⟩
      · exact absurd hj hj'
  · rintro (⟨hj, hp⟩ | ⟨hj, hp | hp | hp⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hj, p, hp, rfl⟩)
    · exact Or.inl (Or.inl ((h.apply_mem_iff j p).2 (Or.inl hp)))
    · exact Or.inl (Or.inl ((h.apply_mem_iff j p).2 (Or.inr (Or.inl hp))))
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, p, hp, rfl⟩))

/-- The first third of the side `s = 0` of a glued band is the last third of the side `s = 0` of
its partner. -/
theorem apply_third_eq (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∈ G) (v : unitInterval) :
    (b j).comp (thirdSquare 0 (by norm_num)) (0, v) =
      (b (σ j)).comp (thirdSquare 2 (by norm_num)) (0, v) :=
  (h.apply_eq_apply_iff j (σ j) _ _).2 (Or.inr ⟨hj, rfl, rfl, rfl, Or.inl (by
    show ((subInterval 3 2 (by norm_num) v : unitInterval) : ℝ) =
      (subInterval 3 0 (by norm_num) v : unitInterval) + 2 / 3
    rw [coe_subInterval_three_two, coe_subInterval_three_zero]
    ring)⟩)

/-- The bands after the cut into thirds: the middle third of a band that is not glued; for a
glued band `j`, the first third of the band `j` and the last third of the band `σ j`, glued along
their sides `s = 0`. -/
def cutBand (h : IsBandGluing D₀ b G σ) (j : J) : C(unitInterval × unitInterval, X) :=
  haveI := Classical.propDecidable (j ∈ G)
  if hj : j ∈ G then
    glueHalves ((b j).comp (thirdSquare 0 (by norm_num)))
      ((b (σ j)).comp (thirdSquare 2 (by norm_num))) (h.apply_third_eq hj)
  else (b j).comp (thirdSquare 1 (by norm_num))

/-- The new band of a band that is not glued is the middle third of that band. -/
theorem cutBand_of_notMem (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∉ G)
    (p : unitInterval × unitInterval) :
    h.cutBand j p = b j (p.1, subInterval 3 1 (by norm_num) p.2) := by
  rw [cutBand, dif_neg hj]
  rfl

/-- On the half `1 / 2 ≤ u` the new band of a glued band `j` is the first third of the band `j`. -/
theorem cutBand_halfPlus (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∈ G) (s v : unitInterval) :
    h.cutBand j (halfPlus s, v) = b j (s, subInterval 3 0 (by norm_num) v) := by
  rw [cutBand, dif_pos hj, glueHalves_halfPlus]
  rfl

/-- On the half `u ≤ 1 / 2` the new band of a glued band `j` is the last third of the band `σ j`. -/
theorem cutBand_halfMinus (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∈ G) (s v : unitInterval) :
    h.cutBand j (halfMinus s, v) = b (σ j) (s, subInterval 3 2 (by norm_num) v) := by
  rw [cutBand, dif_pos hj, glueHalves_halfMinus]
  rfl

/-- A point of a new band of a glued band lies in the first third of the band or in the last
third of its partner. -/
theorem exists_cutBand_eq (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∈ G)
    (p : unitInterval × unitInterval) :
    (∃ s, p.1 = halfPlus s ∧ h.cutBand j p = b j (s, subInterval 3 0 (by norm_num) p.2)) ∨
      ∃ s, p.1 = halfMinus s ∧
        h.cutBand j p = b (σ j) (s, subInterval 3 2 (by norm_num) p.2) := by
  rw [cutBand, dif_pos hj]
  exact exists_glueHalves_eq _ _ _ p

/-- The points of the new bands in the disc with flaps are those of their sides `t = 0` and
`t = 1`. -/
theorem cutBand_mem_thirdsCore_iff (h : IsBandGluing D₀ b G σ) (j : J)
    (p : unitInterval × unitInterval) :
    h.cutBand j p ∈ thirdsCore D₀ b G ↔ p.2 = 0 ∨ p.2 = 1 := by
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  have e0 : p.2 = 0 ↔ (p.2 : ℝ) = 0 := Subtype.ext_iff
  have e1 : p.2 = 1 ↔ (p.2 : ℝ) = 1 := Subtype.ext_iff
  by_cases hj : j ∈ G
  · rcases h.exists_cutBand_eq hj p with ⟨s, -, e⟩ | ⟨s, -, e⟩
    · rw [e, h.apply_mem_thirdsCore_iff, e0, e1]
      simp only [Subtype.ext_iff, coe_subInterval_three_zero, hj, not_true_eq_false, false_and,
        true_and, false_or, Set.Icc.coe_zero, Set.Icc.coe_one]
      constructor
      · rintro (e' | e' | ⟨e', -⟩)
        · exact Or.inl (by linarith)
        · exact absurd e' (by linarith)
        · exact Or.inr (by linarith)
      · rintro (e' | e')
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inr ⟨div_le_div_of_nonneg_right e'.ge (by norm_num), by linarith⟩)
    · rw [e, h.apply_mem_thirdsCore_iff, e0, e1]
      simp only [Subtype.ext_iff, coe_subInterval_three_two, h.mapsTo j hj, not_true_eq_false,
        false_and, true_and, false_or, Set.Icc.coe_zero, Set.Icc.coe_one]
      constructor
      · rintro (e' | e' | ⟨-, e'⟩)
        · exact absurd e' (by linarith)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (e' | e')
        · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
        · exact Or.inr (Or.inl (by linarith))
  · rw [h.cutBand_of_notMem hj, h.apply_mem_thirdsCore_iff, e0, e1]
    simp only [coe_subInterval_three_one, hj, not_false_eq_true, true_and, false_and, or_false]
    constructor
    · rintro (e' | e')
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (e' | e')
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

/-- The new bands meet the disc with flaps in their sides `t = 0` and `t = 1`. -/
theorem range_cutBand_inter_thirdsCore (h : IsBandGluing D₀ b G σ) (j : J) :
    range (h.cutBand j) ∩ thirdsCore D₀ b G = h.cutBand j '' {p | p.2 = 0 ∨ p.2 = 1} := by
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hx⟩
    exact ⟨p, (h.cutBand_mem_thirdsCore_iff j p).1 hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, rfl⟩, (h.cutBand_mem_thirdsCore_iff j p).2 hp⟩

/-- The new bands are embedded. -/
theorem injective_cutBand (h : IsBandGluing D₀ b G σ) (j : J) : Injective (h.cutBand j) := by
  by_cases hj : j ∈ G
  · rw [cutBand, dif_pos hj]
    refine injective_glueHalves _ _ _ ?_ ?_ ?_
    · intro p p' e
      have h1 := p.2.2.2
      have h1' := p'.2.2.2
      have h0 := p.2.2.1
      have h0' := p'.2.2.1
      rcases h.eq_or_link e with ⟨-, e'⟩ | ⟨-, -, -, -, -, -, e'⟩
      · exact thirdSquare_injective _ _ e'
      · simp only [thirdSquare_apply, coe_subInterval_three_zero] at e'
        rcases e' with e' | e' <;> exact absurd e' (by linarith)
    · intro p p' e
      have h1 := p.2.2.2
      have h1' := p'.2.2.2
      have h0 := p.2.2.1
      have h0' := p'.2.2.1
      rcases h.eq_or_link e with ⟨-, e'⟩ | ⟨-, -, -, -, -, -, e'⟩
      · exact thirdSquare_injective _ _ e'
      · simp only [thirdSquare_apply, coe_subInterval_three_two] at e'
        rcases e' with e' | e' <;> exact absurd e' (by linarith)
    · intro p p' e
      have h1 := p.2.2.2
      have h1' := p'.2.2.2
      have h0 := p.2.2.1
      have h0' := p'.2.2.1
      rcases h.eq_or_link e with ⟨-, e'⟩ | ⟨-, -, -, -, e1, e2, e'⟩
      · have e'' := congrArg (fun z : unitInterval × unitInterval => (z.2 : ℝ)) e'
        simp only [thirdSquare_apply, coe_subInterval_three_zero,
          coe_subInterval_three_two] at e''
        exact absurd e'' (by linarith)
      · simp only [thirdSquare_apply, coe_subInterval_three_zero,
          coe_subInterval_three_two] at e'
        refine ⟨e1, e2, Subtype.ext ?_⟩
        rcases e' with e' | e'
        · linarith
        · exact absurd e' (by linarith)
  · have e : h.cutBand j = (b j).comp (thirdSquare 1 (by norm_num)) := by
      rw [cutBand, dif_neg hj]
    rw [e]
    exact (h.injective_of_notMem hj).comp (thirdSquare_injective _ _)

/-- A point of a new band is a point of one of its thirds. -/
theorem exists_eq_of_mem_range_cutBand (h : IsBandGluing D₀ b G σ) {j : J} {x : X}
    (hx : x ∈ range (h.cutBand j)) :
    ∃ (j₁ : J) (p₁ : unitInterval × unitInterval), b j₁ p₁ = x ∧
      ((j ∉ G ∧ j₁ = j ∧ 1 / 3 ≤ (p₁.2 : ℝ) ∧ (p₁.2 : ℝ) ≤ 2 / 3) ∨
        (j ∈ G ∧ j₁ = j ∧ (p₁.2 : ℝ) ≤ 1 / 3) ∨ (j ∈ G ∧ j₁ = σ j ∧ 2 / 3 ≤ (p₁.2 : ℝ))) := by
  obtain ⟨p, rfl⟩ := hx
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  by_cases hj : j ∈ G
  · rcases h.exists_cutBand_eq hj p with ⟨s, -, e⟩ | ⟨s, -, e⟩
    · exact ⟨j, _, e.symm, Or.inr (Or.inl ⟨hj, rfl, by
        rw [coe_subInterval_three_zero]; exact div_le_div_of_nonneg_right h1 (by norm_num)⟩)⟩
    · exact ⟨σ j, _, e.symm, Or.inr (Or.inr ⟨hj, rfl, by
        rw [coe_subInterval_three_two]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_right h0)
            (by norm_num)⟩)⟩
  · exact ⟨j, _, (h.cutBand_of_notMem hj p).symm, Or.inl ⟨hj, rfl, by
      rw [coe_subInterval_three_one]; constructor <;> linarith⟩⟩

/-- The new bands are pairwise disjoint. -/
theorem disjoint_range_cutBand (h : IsBandGluing D₀ b G σ) {j j' : J} (hjj' : j ≠ j') :
    Disjoint (range (h.cutBand j)) (range (h.cutBand j')) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨j₁, p₁, e₁, c₁⟩ := h.exists_eq_of_mem_range_cutBand hx
  obtain ⟨j₂, p₂, e₂, c₂⟩ := h.exists_eq_of_mem_range_cutBand hx'
  have h0 := p₁.2.2.1
  have h1 := p₁.2.2.2
  have h0' := p₂.2.2.1
  have h1' := p₂.2.2.2
  rcases h.eq_or_link (e₁.trans e₂.symm) with ⟨rfl, rfl⟩ | ⟨hj₁, hj₂, e12, e21, -, -, e'⟩
  · rcases c₁ with ⟨hj, rfl, a1, a2⟩ | ⟨hj, rfl, a1⟩ | ⟨hj, rfl, a1⟩ <;>
      rcases c₂ with ⟨hj', e, b1, b2⟩ | ⟨hj', e, b1⟩ | ⟨hj', e, b1⟩
    · exact hjj' e
    · exact hjj' e
    · exact hj (e ▸ h.mapsTo j' hj')
    · exact hjj' e
    · exact hjj' e
    · exact a1.not_gt (lt_of_lt_of_le (by norm_num) b1)
    · exact hj' (e ▸ h.mapsTo j hj)
    · exact a1.not_gt (b1.trans_lt (by norm_num))
    · exact hjj' (by rw [← h.involutive j hj, e, h.involutive j' hj'])
  · rcases c₁ with ⟨hj, rfl, a1, a2⟩ | ⟨hj, rfl, a1⟩ | ⟨hj, rfl, a1⟩ <;>
      rcases c₂ with ⟨hj', rfl, b1, b2⟩ | ⟨hj', rfl, b1⟩ | ⟨hj', rfl, b1⟩
    · exact hj hj₁
    · exact hj hj₁
    · exact hj hj₁
    · exact hj' hj₂
    · rcases e' with e' | e' <;> linarith
    · exact hjj' (by rw [← h.involutive _ hj, ← e12, h.involutive _ hj'])
    · exact hj' hj₂
    · exact hjj' (by rw [e12, h.involutive _ hj])
    · rcases e' with e' | e' <;> linarith

/-- The disc with flaps and the new bands cover the disc and the old bands. -/
theorem thirdsCore_union_iUnion_range_cutBand (h : IsBandGluing D₀ b G σ) :
    thirdsCore D₀ b G ∪ ⋃ j, range (h.cutBand j) = D₀ ∪ ⋃ j, range (b j) := by
  ext x
  constructor
  · rintro (((hx | hx) | hx) | hx)
    · exact Or.inl hx
    · obtain ⟨j, -, p, -, rfl⟩ : ∃ j ∈ G, ∃ p : unitInterval × unitInterval,
          (1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3) ∧ b j p = x := by
        simpa only [mem_iUnion, mem_image, mem_ofPred_eq, exists_prop] using hx
      exact Or.inr (mem_iUnion.2 ⟨j, p, rfl⟩)
    · obtain ⟨j, -, p, -, rfl⟩ : ∃ j ∈ Gᶜ, ∃ p : unitInterval × unitInterval,
          ((p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ)) ∧ b j p = x := by
        simpa only [mem_iUnion, mem_image, mem_ofPred_eq, exists_prop] using hx
      exact Or.inr (mem_iUnion.2 ⟨j, p, rfl⟩)
    · obtain ⟨j, hx⟩ := mem_iUnion.1 hx
      obtain ⟨j₁, p₁, rfl, -⟩ := h.exists_eq_of_mem_range_cutBand hx
      exact Or.inr (mem_iUnion.2 ⟨j₁, p₁, rfl⟩)
  · rintro (hx | hx)
    · exact Or.inl (Or.inl (Or.inl hx))
    · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
      have h0 := p.2.2.1
      have h1 := p.2.2.2
      by_cases hj : j ∈ G
      · rcases le_or_gt (p.2 : ℝ) (1 / 3) with ht | ht
        · obtain ⟨v, hv⟩ := exists_subInterval_three_eq (a := 0) (by norm_num) (t := p.2)
            (by push_cast; exact mul_nonneg (by norm_num) h0) (by push_cast; linarith)
          refine Or.inr (mem_iUnion.2 ⟨j, (halfPlus p.1, v), ?_⟩)
          rw [h.cutBand_halfPlus hj, hv]
        · rcases le_or_gt (p.2 : ℝ) (2 / 3) with ht' | ht'
          · exact Or.inl ((h.apply_mem_thirdsCore_iff j p).2
              (Or.inr ⟨hj, Or.inr (Or.inr ⟨ht.le, ht'⟩)⟩))
          · obtain ⟨v, hv⟩ := exists_subInterval_three_eq (a := 2) (by norm_num) (t := p.2)
              (by push_cast; linarith) (by push_cast; linarith)
            refine Or.inr (mem_iUnion.2 ⟨σ j, (halfMinus p.1, v), ?_⟩)
            rw [h.cutBand_halfMinus (h.mapsTo j hj), hv, h.involutive j hj]
      · by_cases ht : (p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ)
        · exact Or.inl ((h.apply_mem_thirdsCore_iff j p).2 (Or.inl ⟨hj, ht⟩))
        · rw [not_or, not_le, not_le] at ht
          obtain ⟨v, hv⟩ := exists_subInterval_three_eq (a := 1) (by norm_num) (t := p.2)
            (by push_cast; linarith) (by push_cast; linarith)
          refine Or.inr (mem_iUnion.2 ⟨j, (p.1, v), ?_⟩)
          rw [h.cutBand_of_notMem hj, hv]

/-- The thirds of the lines `s = const` of a band that is not glued: the end thirds lie in the
disc with flaps, and the middle third is a line `s = const` of the new band. -/
theorem thirds_of_notMem (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∉ G) (s t : unitInterval) :
    b j (s, subInterval 3 0 (by norm_num) t) ∈ thirdsCore D₀ b G ∧
      b j (s, subInterval 3 1 (by norm_num) t) = h.cutBand j (s, t) ∧
      b j (s, subInterval 3 2 (by norm_num) t) ∈ thirdsCore D₀ b G := by
  have h0 := t.2.1
  have h1 := t.2.2
  refine ⟨(h.apply_mem_thirdsCore_iff j _).2 (Or.inl ⟨hj, Or.inl ?_⟩),
    (h.cutBand_of_notMem hj (s, t)).symm,
    (h.apply_mem_thirdsCore_iff j _).2 (Or.inl ⟨hj, Or.inr ?_⟩)⟩
  · rw [coe_subInterval_three_zero]
    linarith
  · rw [coe_subInterval_three_two]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right h0) (by norm_num)

/-- The thirds of the lines `s = const` of a glued band: the first third is a line `s = const`
of the new band of the band, the middle third lies in the disc with flaps, and the last third
is a line `s = const` of the new band of the partner. -/
theorem thirds_of_mem (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∈ G) (s t : unitInterval) :
    b j (s, subInterval 3 0 (by norm_num) t) = h.cutBand j (halfPlus s, t) ∧
      b j (s, subInterval 3 1 (by norm_num) t) ∈ thirdsCore D₀ b G ∧
      b j (s, subInterval 3 2 (by norm_num) t) = h.cutBand (σ j) (halfMinus s, t) := by
  have h0 := t.2.1
  have h1 := t.2.2
  refine ⟨(h.cutBand_halfPlus hj s t).symm,
    (h.apply_mem_thirdsCore_iff j _).2 (Or.inr ⟨hj, Or.inr (Or.inr ⟨?_, ?_⟩)⟩), ?_⟩
  · rw [coe_subInterval_three_one]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right h0) (by norm_num)
  · rw [coe_subInterval_three_one]
    linarith
  · rw [h.cutBand_halfMinus (h.mapsTo j hj), h.involutive j hj]

end IsBandGluing

end Thirds

end Surface
