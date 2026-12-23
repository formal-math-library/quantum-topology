/-
Straight-line isotopies with free ends: two tangles in one box whose arcs end on the same faces
and whose convex combinations are all embedded are joined by the smooth family of these
combinations, and a free-end isotopy through tangles with no velocity parallel to the `y`-axis
lifts to the blackboard framings.
-/
import Canon.Lemmas.Tangle.DepthIsotopy
import Canon.Lemmas.Tangle.FramedIsotopy

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A convex combination of two points of the end lines of a box that lie on the same face lies
on the end lines. -/
theorem combo_mem_endLines {w h s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ endLines w h) (hq : q ∈ endLines w h) (hz : q.2.2 = p.2.2) :
    (1 - s) • p + s • q ∈ endLines w h := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, -⟩ := hq
  have hs' : (0 : ℝ) ≤ 1 - s := sub_nonneg.2 hs.2
  have hx := (convex_Ioo (0 : ℝ) w) (mem_Ioo.2 ⟨p1, p2⟩) (mem_Ioo.2 ⟨q1, q2⟩) hs' hs.1
    (sub_add_cancel _ _)
  simp only [smul_eq_mul, mem_Ioo] at hx
  refine ⟨hx.1, hx.2, ?_, ?_⟩
  · show (1 - s) * p.2.1 + s * q.2.1 = 0
    rw [p3, q3]
    ring
  · have e : ((1 - s) • p + s • q).2.2 = p.2.2 := by
      show (1 - s) * p.2.2 + s * q.2.2 = p.2.2
      rw [hz]
      ring
    rw [e]
    exact p4

/-- The tangle between two tangles `T` and `T'` of one box whose arcs begin on the same faces
and end on the same faces: every component is the convex combination, with weights `1 - s` and
`s`, of the corresponding components of `T` and `T'`, provided that these combinations have
nonvanishing velocities and no double points. -/
def interpolateFree (T T' : TangleB a c) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (h0 : ∀ i, (T'.arc i 0).2.2 = (T.arc i 0).2.2) (h1 : ∀ i, (T'.arc i 1).2.2 = (T.arc i 1).2.2)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hda : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - s) • deriv (T.arc i) t + s • deriv (T'.arc i) t ≠ 0)
    (hdc : ∀ j t, (1 - s) • deriv (T.circle j) t + s • deriv (T'.circle j) t ≠ 0)
    (hia : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - s) • T.arc i t + s • T'.arc i t = (1 - s) • T.arc i' t' + s • T'.arc i' t' →
        i = i' ∧ t = t')
    (hic : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      (1 - s) • T.circle j t + s • T'.circle j t =
        (1 - s) • T.circle j' t' + s • T'.circle j' t' → j = j' ∧ t = t')
    (hac : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t',
      (1 - s) • T.arc i t + s • T'.arc i t ≠ (1 - s) • T.circle j t' + s • T'.circle j t') :
    TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc := fun i t => (1 - s) • T.arc i t + s • T'.arc i t
  circle := fun j t => (1 - s) • T.circle j t + s • T'.circle j t
  arc_contDiff := fun i => ((T.arc_contDiff i).const_smul (1 - s)).add
    ((T'.arc_contDiff i).const_smul s)
  circle_contDiff := fun j => ((T.circle_contDiff j).const_smul (1 - s)).add
    ((T'.circle_contDiff j).const_smul s)
  circle_periodic := fun j t => by
    show (1 - s) • T.circle j (t + 1) + s • T'.circle j (t + 1) = _
    rw [T.circle_periodic j t, T'.circle_periodic j t]
  arc_deriv_ne_zero := fun i t ht => by
    rw [deriv_combo s t ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
      ((T'.arc_contDiff i).differentiable (by simp)).differentiableAt]
    exact hda i t ht
  circle_deriv_ne_zero := fun j t => by
    rw [deriv_combo s t ((T.circle_contDiff j).differentiable (by simp)).differentiableAt
      ((T'.circle_contDiff j).differentiable (by simp)).differentiableAt]
    exact hdc j t
  arc_injective := hia
  circle_injective := hic
  arc_ne_circle := hac
  arc_mem_openBox := fun i t ht =>
    combo_mem_openBox hs (T.arc_mem_openBox i t ht) (by
      rw [hw, hh]
      exact T'.arc_mem_openBox i t ht)
  circle_mem_openBox := fun j t =>
    combo_mem_openBox hs (T.circle_mem_openBox j t) (by
      rw [hw, hh]
      exact T'.circle_mem_openBox j t)
  arc_zero_mem := fun i =>
    combo_mem_endLines hs (T.arc_zero_mem i) (by
      rw [hw, hh]
      exact T'.arc_zero_mem i) (h0 i)
  arc_one_mem := fun i =>
    combo_mem_endLines hs (T.arc_one_mem i) (by
      rw [hw, hh]
      exact T'.arc_one_mem i) (h1 i)

/-- **Straight-line family with free ends.** Two tangles in one box whose arcs begin on the
same faces and end on the same faces are the members at `0` and at `1` of a smooth family of
tangles, as soon as every convex combination of the two, component by component, is again
embedded: the combined curves have nonvanishing velocities and no double points. Every member
of the family is such a combination. -/
theorem exists_isSmoothFamily_of_segment {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (h0 : ∀ i, (T'.arc i 0).2.2 = (T.arc i 0).2.2)
    (h1 : ∀ i, (T'.arc i 1).2.2 = (T.arc i 1).2.2)
    (hda : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - s) • deriv (T.arc i) t + s • deriv (T'.arc i) t ≠ 0)
    (hdc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j t,
      (1 - s) • deriv (T.circle j) t + s • deriv (T'.circle j) t ≠ 0)
    (hia : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - s) • T.arc i t + s • T'.arc i t = (1 - s) • T.arc i' t' + s • T'.arc i' t' →
        i = i' ∧ t = t')
    (hic : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      (1 - s) • T.circle j t + s • T'.circle j t =
        (1 - s) • T.circle j' t' + s • T'.circle j' t' → j = j' ∧ t = t')
    (hac : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t',
      (1 - s) • T.arc i t + s • T'.arc i t ≠ (1 - s) • T.circle j t' + s • T'.circle j t') :
    ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T' ∧
      ∀ u, ∃ s ∈ Icc (0 : ℝ) 1,
        (∀ i t, (F u).arc i t = (1 - s) • T.arc i t + s • T'.arc i t) ∧
        ∀ j t, (F u).circle j t = (1 - s) • T.circle j t + s • T'.circle j t := by
  have hρ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨fun u => interpolateFree T T' hw hh h0 h1 (Real.smoothTransition u) (hρ u)
    (hda _ (hρ u)) (hdc _ (hρ u)) (hia _ (hρ u)) (hic _ (hρ u)) (hac _ (hρ u)),
    ⟨fun u => rfl, fun u => rfl, fun i => ?_, fun j => ?_⟩, ?_, ?_,
    fun u => ⟨_, hρ u, fun i t => rfl, fun j t => rfl⟩⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - Real.smoothTransition p.1) • T.arc i p.2 +
      Real.smoothTransition p.1 • T'.arc i p.2
    exact ((contDiff_const.sub (hσ.comp contDiff_fst)).smul
      ((T.arc_contDiff i).comp contDiff_snd)).add
      ((hσ.comp contDiff_fst).smul ((T'.arc_contDiff i).comp contDiff_snd))
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - Real.smoothTransition p.1) • T.circle j p.2 +
      Real.smoothTransition p.1 • T'.circle j p.2
    exact ((contDiff_const.sub (hσ.comp contDiff_fst)).smul
      ((T.circle_contDiff j).comp contDiff_snd)).add
      ((hσ.comp contDiff_fst).smul ((T'.circle_contDiff j).comp contDiff_snd))
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_)
    · show (1 - Real.smoothTransition 0) • T.arc i t + Real.smoothTransition 0 • T'.arc i t = _
      rw [Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
    · show (1 - Real.smoothTransition 0) • T.circle j t +
        Real.smoothTransition 0 • T'.circle j t = _
      rw [Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
  · refine isReparam_of_eqOn hw hh (fun i t _ => ?_) (fun j t => ?_)
    · show T'.arc i t = (1 - Real.smoothTransition 1) • T.arc i t +
        Real.smoothTransition 1 • T'.arc i t
      rw [Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]
    · show T'.circle j t = (1 - Real.smoothTransition 1) • T.circle j t +
        Real.smoothTransition 1 • T'.circle j t
      rw [Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- **Blackboard lift of a free-end isotopy.** Let `T` and `T'` be framed tangles with the
blackboard framing. A free-end isotopy between their underlying tangles - a rescaling, then a
smooth family of tangles, up to changes of parametrisation at both ends - none of whose members
has a velocity parallel to the `y`-axis, lifts to a free-end isotopy between `T` and `T'`: all
members of the family carry the blackboard framing. -/
theorem freeEndIsotopic_of_isBlackboard {T T' : FramedTangleB a c} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) {T₁ : TangleB a c} (hr : T.toTangleB.IsRescaling T₁)
    {F : ℝ → TangleB a c} (hF : TangleB.IsSmoothFamily F) (h0 : T₁.IsReparam (F 0))
    (h1 : (F 1).IsReparam T'.toTangleB)
    (harc : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv ((F s).arc i) t).1 ≠ 0 ∨ (deriv ((F s).arc i) t).2.2 ≠ 0)
    (hcircle : ∀ s j t, (deriv ((F s).circle j) t).1 ≠ 0 ∨ (deriv ((F s).circle j) t).2.2 ≠ 0) :
    T.FreeEndIsotopic T' := by
  obtain ⟨f, g, hfg⟩ := hr
  have hf := hfg.diffeo_fst
  have hg := hfg.diffeo_snd
  have hf0 := hfg.fst_zero
  have hg0 := hfg.snd_zero
  have e : T₁ = T.toTangleB.rescale f g hf hg hf0 hg0 := hfg.eq_rescale
  clear hfg
  subst e
  refine ⟨T.rescale f g hf hg hf0 hg0,
    isRescaling_rescale T _ _ _ _, fun s => blackboard (F s) (harc s) (hcircle s),
    isSmoothFamily_blackboard hF harc hcircle, ?_, ?_⟩
  · obtain ⟨σ, τ, φ, ψ, h⟩ := h0
    refine ⟨σ, τ, φ, ψ, h, fun i t ht => ?_, fun j t => ?_⟩
    · show ((0, -1, 0) : ℝ × ℝ × ℝ) = (deriv f (T.arc i (φ i t)).1 * (T.arcFrame i (φ i t)).1,
        (T.arcFrame i (φ i t)).2.1, deriv g (T.arc i (φ i t)).2.2 * (T.arcFrame i (φ i t)).2.2)
      rw [hT.1 i _ ((h.arc_diffeo i).mem_Icc (h.arc_zero i) (h.arc_one i) ht)]
      simp
    · show ((0, -1, 0) : ℝ × ℝ × ℝ) =
        (deriv f (T.circle j (ψ j t)).1 * (T.circleFrame j (ψ j t)).1,
        (T.circleFrame j (ψ j t)).2.1,
        deriv g (T.circle j (ψ j t)).2.2 * (T.circleFrame j (ψ j t)).2.2)
      rw [hT.2 j _]
      simp
  · obtain ⟨σ, τ, φ, ψ, h⟩ := h1
    exact ⟨σ, τ, φ, ψ, h, fun i t ht => hT'.1 _ t ht, fun j t => hT'.2 _ t⟩

end FramedTangleB
