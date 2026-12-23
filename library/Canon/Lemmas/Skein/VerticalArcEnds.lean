/-
The end points of a vertical arc.
-/
import Canon.Skein.VerticalArc
import Canon.Lemmas.Skein.VerticalArcParam

/-!
# The end points of a vertical arc

Basic facts about a stated tangle that is a vertical arc, `Skein.StatedTangle.IsVerticalArc`:
its two end points are points of the tangle on the ends with the two labels, they lie over
distinct points of the surface, and they are determined by the tangle up to reversing the arc.
When both end points lie over one connected component of the end locus, it is well defined which
of the two ends is the higher one.

## Main statements

* `Skein.StatedTangle.IsVerticalArc.left_mem`, `right_mem`, `left_mem_ends`, `right_mem_ends`:
  the end points belong to the tangle, on the ends with the given labels.
* `Skein.StatedTangle.IsVerticalArc.fst_ne`: the end points lie over distinct points.
* `Skein.StatedTangle.IsVerticalArc.mem_ends_iff`: the ends are the points of the tangle over
  the two end points.
* `Skein.StatedTangle.IsVerticalArc.eq_or_eq_swap`: the end points and labels are determined up
  to reversal.
* `Skein.StatedTangle.IsVerticalArc.lt_iff_lt`: the higher end is well defined.
* `Skein.StatedTangle.not_isVerticalArc_of_eq_empty`: a tangle without points is not a vertical
  arc.
-/

open scoped Manifold
open Set

namespace Skein.StatedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

namespace IsVerticalArc

variable {T : StatedTangle I X L} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L}

/-- The starting point of a vertical arc is a point of the tangle. -/
theorem left_mem (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁ ∈ T.1.1 := by
  obtain ⟨a, -, hT, -, -, -, rfl, -⟩ := h
  rw [hT, bandSystemSet_fin_zero_one]
  exact ⟨(0, 0), ⟨by simp, by simp⟩, rfl⟩

/-- The final point of a vertical arc is a point of the tangle. -/
theorem right_mem (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₂ ∈ T.1.1 := by
  obtain ⟨a, -, hT, -, -, -, -, rfl⟩ := h
  rw [hT, bandSystemSet_fin_zero_one]
  exact ⟨(1, 0), ⟨by simp, by simp⟩, rfl⟩

/-- The starting point of a vertical arc lies on the end with the first label. -/
theorem left_mem_ends (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁ ∈ T.1.2 ε₁ := by
  obtain ⟨a, -, hT, -, -, -, rfl, -⟩ := h
  rw [hT, mem_bandEnds_fin_one]
  exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩

/-- The final point of a vertical arc lies on the end with the second label. -/
theorem right_mem_ends (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₂ ∈ T.1.2 ε₂ := by
  obtain ⟨a, -, hT, -, -, -, -, rfl⟩ := h
  rw [hT, mem_bandEnds_fin_one]
  exact ⟨0, by simp, Or.inr ⟨rfl, rfl⟩⟩

/-- The two end points of a vertical arc lie over distinct points of the surface: the projection
of the arc is an embedded arc, not a closed curve. -/
theorem fst_ne (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁.1 ≠ p₂.1 := by
  obtain ⟨a, -, -, -, -, hinj, rfl, rfl⟩ := h
  intro e
  have := hinj (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e
  exact zero_ne_one this

/-- The points of the tangle over the first end point of a vertical arc are the points of the
end with the first label, those over the second end point are the points of the end with the
second label, and there are no other points on the ends: a point `q` lies on the ends with
label `l` exactly when it is a point of the tangle over an end point whose label is `l`. -/
theorem mem_ends_iff (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) (l : L) (q : S × ℝ) :
    q ∈ T.1.2 l ↔ q ∈ T.1.1 ∧ ((q.1 = p₁.1 ∧ ε₁ = l) ∨ (q.1 = p₂.1 ∧ ε₂ = l)) := by
  obtain ⟨a, -, hT, hv, -, hinj, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [hT, mem_bandEnds_fin_one, bandSystemSet_fin_zero_one]
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · exact ⟨⟨(0, s), ⟨h0, hs⟩, rfl⟩, Or.inl ⟨hv 0 h0 s hs, hl⟩⟩
    · exact ⟨⟨(1, s), ⟨h1, hs⟩, rfl⟩, Or.inr ⟨hv 1 h1 s hs, hl⟩⟩
  · rintro ⟨⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, ⟨e, hl⟩ | ⟨e, hl⟩⟩
    · have ht0 : t = 0 := hinj ht h0 ((hv t ht s hs).symm.trans e)
      subst ht0
      exact ⟨s, hs, Or.inl ⟨hl, rfl⟩⟩
    · have ht1 : t = 1 := hinj ht h1 ((hv t ht s hs).symm.trans e)
      subst ht1
      exact ⟨s, hs, Or.inr ⟨hl, rfl⟩⟩

/-- A vertical arc determines its two end points in the surface and their labels, up to
exchanging the two ends: two descriptions of one tangle as a vertical arc agree, or they are
reverse to each other. -/
theorem eq_or_eq_swap {q₁ q₂ : S × ℝ} {δ₁ δ₂ : L} (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h' : T.IsVerticalArc q₁ q₂ δ₁ δ₂) :
    (q₁.1 = p₁.1 ∧ q₂.1 = p₂.1 ∧ δ₁ = ε₁ ∧ δ₂ = ε₂) ∨
      (q₁.1 = p₂.1 ∧ q₂.1 = p₁.1 ∧ δ₁ = ε₂ ∧ δ₂ = ε₁) := by
  have hne := fst_ne h'
  have hne' := fst_ne h
  have e1 := ((mem_ends_iff h δ₁ q₁).1 (left_mem_ends h')).2
  have e2 := ((mem_ends_iff h δ₂ q₂).1 (right_mem_ends h')).2
  rcases e1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases e2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact absurd (a1.trans a2.symm) hne
  · exact Or.inl ⟨a1, a2, b1.symm, b2.symm⟩
  · exact Or.inr ⟨a1, a2, b1.symm, b2.symm⟩
  · exact absurd (a1.trans a2.symm) hne

/-- For a vertical arc with both end points over the same connected component of the end locus,
it is well defined which of the two ends is the higher one: a point of the tangle over the first
end point is lower than a point of the tangle over the second end point exactly when the first
end point is lower than the second. -/
theorem lt_iff_lt (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (hc : connectedComponentIn X p₁.1 = connectedComponentIn X p₂.1) {q₁ q₂ : S × ℝ}
    (hq₁ : q₁ ∈ T.1.1) (hq₂ : q₂ ∈ T.1.1) (e₁ : q₁.1 = p₁.1) (e₂ : q₂.1 = p₂.1) :
    q₁.2 < q₂.2 ↔ p₁.2 < p₂.2 := by
  have hne := fst_ne h
  obtain ⟨a, ha, hT, hv, -, hinj, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [hT, bandSystemSet_fin_zero_one] at hq₁ hq₂
  obtain ⟨⟨t₁, s₁⟩, ⟨ht₁, hs₁⟩, rfl⟩ := hq₁
  obtain ⟨⟨t₂, s₂⟩, ⟨ht₂, hs₂⟩, rfl⟩ := hq₂
  have e1 : t₁ = 0 := hinj ht₁ h0 ((hv t₁ ht₁ s₁ hs₁).symm.trans e₁)
  have e2 : t₂ = 1 := hinj ht₂ h1 ((hv t₂ ht₂ s₂ hs₂).symm.trans e₂)
  subst e1 e2
  -- the difference of heights along the segment from `(0, 0)` to `(s₁, s₂)` never vanishes
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, u * s ∈ Icc (-1 : ℝ) 1 := by
    intro u hu s hs
    constructor <;> nlinarith [hu.1, hu.2, hs.1, hs.2]
  let g : ℝ → ℝ := fun u => (a (0, u * s₁)).2 - (a (1, u * s₂)).2
  have hg : ContinuousOn g (Icc 0 1) := by
    have hcont : ContinuousOn a bandRect := (ha.1.2.1 0).continuousOn
    have c1 : ContinuousOn (fun u : ℝ => a (0, u * s₁)) (Icc 0 1) :=
      hcont.comp (by fun_prop) fun u hu => ⟨h0, hmem u hu s₁ hs₁⟩
    have c2 : ContinuousOn (fun u : ℝ => a (1, u * s₂)) (Icc 0 1) :=
      hcont.comp (by fun_prop) fun u hu => ⟨h1, hmem u hu s₂ hs₂⟩
    exact (continuous_snd.comp_continuousOn c1).sub (continuous_snd.comp_continuousOn c2)
  have hg0 : ∀ u ∈ Icc (0 : ℝ) 1, g u ≠ 0 := by
    intro u hu hgu
    have m1 := hmem u hu s₁ hs₁
    have m2 := hmem u hu s₂ hs₂
    have hB : ∀ p ∈ bandRect,
        a p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a := by
      intro p hp
      rw [bandSystemSet_fin_zero_one]
      exact ⟨p, hp, rfl⟩
    have key := ha.2.2.2 (a (0, u * s₁)) (hB _ ⟨h0, m1⟩) (a (1, u * s₂)) (hB _ ⟨h1, m2⟩)
      ((ha.1.2.2.2.2.1 0 _ ⟨h0, m1⟩).2 (Or.inl rfl))
      ((ha.1.2.2.2.2.1 0 _ ⟨h1, m2⟩).2 (Or.inr rfl))
      (by rw [hv 0 h0 _ m1, hv 1 h1 _ m2]; exact hc) (sub_eq_zero.1 hgu)
    apply hne
    rw [← hv 0 h0 _ m1, ← hv 1 h1 _ m2, key]
  have hg0' : g 0 = (a (0, 0)).2 - (a (1, 0)).2 := by simp [g]
  have hg1' : g 1 = (a (0, s₁)).2 - (a (1, s₂)).2 := by simp [g]
  rw [← sub_neg, ← sub_neg (a := (a (0, 0)).2), ← hg0', ← hg1']
  constructor
  · intro hlt
    by_contra hcon
    have hpos : 0 < g 0 := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm (hg0 0 h0))
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc' zero_le_one hg ⟨hlt.le, hpos.le⟩
    exact hg0 u hu hgu
  · intro hlt
    by_contra hcon
    have hpos : 0 < g 1 := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm (hg0 1 h1))
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc zero_le_one hg ⟨hlt.le, hpos.le⟩
    exact hg0 u hu hgu

end IsVerticalArc

/-- A tangle without points is not a vertical arc. -/
theorem not_isVerticalArc_of_eq_empty {T : StatedTangle I X L} (hT : T.1.1 = ∅) (p₁ p₂ : S × ℝ)
    (ε₁ ε₂ : L) : ¬ T.IsVerticalArc p₁ p₂ ε₁ ε₂ := by
  intro h
  have := h.left_mem
  rw [hT] at this
  exact this

end Skein.StatedTangle
