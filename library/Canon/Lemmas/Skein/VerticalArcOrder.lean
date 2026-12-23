/-
Vertical bands over one curve with the same order of heights: the isotopy class.
-/
import Canon.Lemmas.Skein.VerticalArcLift

/-!
# Vertical bands over a curve, with a given order of heights

Two vertical bands over the same curve which are boundary tangles with one rectangle have the
same isotopy class as soon as their heights are in the same order at every pair of parameters
where the curve crosses itself, and at the two ends when these lie over one connected component
of the end locus: the heights and the half-widths are interpolated along a straight line.  The
curve may be closed, with its two ends over one point of the end locus.

## Main results

* `Skein.VerticalArcTangle.two_mul_lt_abs_sub_of_eq`,
  `Skein.VerticalArcTangle.two_mul_lt_abs_sub_of_ends`: where the curve crosses itself, and at
  two ends over one component of the end locus, the heights of a vertical band that is a
  boundary tangle are further apart than its width.
* `Skein.class_arcTangle_verticalBand_eq_of_order`: the isotopy class of a vertical band over a
  curve depends only on the order of the heights at the crossings and at the ends.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

namespace VerticalArcTangle

variable {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}

/-- Two points of a vertical band of half-width `r > 0` over the parameters `t` and `t'` whose
heights `η t` and `η t'` differ by at most `2 * r`: they have the same height. -/
theorem exists_height_eq (hr : 0 < r) {t t' : ℝ} (hle : |η t - η t'| ≤ 2 * r) :
    ∃ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1, η t + r * s = η t' + r * s' := by
  rw [abs_le] at hle
  refine ⟨(η t' - η t) / (2 * r), ⟨?_, ?_⟩, (η t - η t') / (2 * r), ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith [hle.2]
  · rw [div_le_iff₀ (by positivity)]
    linarith [hle.1]
  · rw [le_div_iff₀ (by positivity)]
    linarith [hle.1]
  · rw [div_le_iff₀ (by positivity)]
    linarith [hle.2]
  · field_simp
    ring

/-- Where the curve of a vertical band that is a boundary tangle with one rectangle crosses
itself, the two heights are further apart than the width of the band. -/
theorem two_mul_lt_abs_sub_of_eq (hr : 0 < r)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (hne : t ≠ t')
    (heq : γ t = γ t') : 2 * r < |η t - η t'| := by
  by_contra hle
  obtain ⟨s, hs, s', hs', e⟩ := exists_height_eq hr (not_lt.1 hle)
  have hp : (t, s) ∈ bandRect := ⟨ht, hs⟩
  have hp' : (t', s') ∈ bandRect := ⟨ht', hs'⟩
  have key : verticalBand γ η r (t, s) = verticalBand γ η r (t', s') := Prod.ext heq e
  exact hne (congrArg Prod.fst (h.1.2.2.2.1 0 0 _ hp _ hp' key).2)

/-- The two ends of a vertical band that is a boundary tangle with one rectangle, when they lie
over one connected component of the end locus, have heights further apart than the width of the
band. -/
theorem two_mul_lt_abs_sub_of_ends (hr : 0 < r)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    {t t' : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (ht' : t' ∈ ({0, 1} : Set ℝ)) (hne : t ≠ t')
    (hcomp : connectedComponentIn X (γ t) = connectedComponentIn X (γ t')) :
    2 * r < |η t - η t'| := by
  by_contra hle
  obtain ⟨s, hs, s', hs', e⟩ := exists_height_eq hr (not_lt.1 hle)
  have hI : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  have hp : (t, s) ∈ bandRect := ⟨hI t ht, hs⟩
  have hp' : (t', s') ∈ bandRect := ⟨hI t' ht', hs'⟩
  have hmem : ∀ p ∈ bandRect, verticalBand γ η r p ∈
      bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r) :=
    fun p hp => Or.inr (mem_iUnion.2 ⟨0, p, hp, rfl⟩)
  have key := h.2.2.2 _ (hmem _ hp) _ (hmem _ hp')
    ((h.1.2.2.2.2.1 0 _ hp).2 (by rcases ht with rfl | rfl <;> simp))
    ((h.1.2.2.2.2.1 0 _ hp').2 (by rcases ht' with rfl | rfl <;> simp)) hcomp e
  exact hne (congrArg Prod.fst (h.1.2.2.2.1 0 0 _ hp _ hp' key).2)

/-- The half-width of a vertical band that is a boundary tangle with one rectangle is
positive. -/
theorem halfWidth_pos
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r)) :
    0 < r := by
  have hmono := h.2.2.1 0 0 (by simp)
  have := hmono (a := -1) (b := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  simp only [verticalBand_apply] at this
  linarith

end VerticalArcTangle

/-- A convex combination of two gaps of the same sign: if `2 * r < |a|`, `2 * r' < |a'|` and
`a`, `a'` have the same sign, then the combination of `a` and `a'` with weights `1 - u` and `u`
is larger in absolute value than twice the combination of `r` and `r'`. -/
theorem two_mul_lt_abs_convex {a a' r r' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : 2 * r < |a|)
    (ha' : 2 * r' < |a'|) (hsign : 0 < a * a') :
    2 * ((1 - u) * r + u * r') < |(1 - u) * a + u * a'| := by
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  have aux : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - u) * x + u * y := by
    intro x y hx hy
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1u hx.le) (mul_pos h0 hy)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsign with ⟨hp, hp'⟩ | ⟨hn, hn'⟩
  · rw [abs_of_pos hp] at ha
    rw [abs_of_pos hp'] at ha'
    have := aux (a - 2 * r) (a' - 2 * r') (by linarith) (by linarith)
    rw [abs_of_pos (aux a a' hp hp')]
    linarith
  · rw [abs_of_neg hn] at ha
    rw [abs_of_neg hn'] at ha'
    have := aux (-a - 2 * r) (-a' - 2 * r') (by linarith) (by linarith)
    have hneg : (1 - u) * a + u * a' < 0 := by
      have := aux (-a) (-a') (by linarith) (by linarith)
      linarith
    rw [abs_of_neg hneg]
    linarith

/-- **The class of a vertical band over a curve depends only on the order of the heights.**  Two
vertical bands over the same curve `γ`, which are boundary tangles with one rectangle, have the
same isotopy class when their height functions are in the same order at every two parameters
where `γ` takes the same value, and at the two ends when these lie over one connected component
of the end locus.  The curve need not be injective: it may be a loop with both ends over one
point of the end locus. -/
theorem class_arcTangle_verticalBand_eq_of_order {γ : ℝ → S} {η η' : ℝ → ℝ} {r r' : ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    (h' : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η' r'))
    (hcross : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t ≠ t' → γ t = γ t' →
      0 < (η t - η t') * (η' t - η' t'))
    (hends : connectedComponentIn X (γ 0) = connectedComponentIn X (γ 1) →
      0 < (η 0 - η 1) * (η' 0 - η' 1)) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle h ε₁ ε₂) : StatedTangle.Class I X L) =
      Quot.mk _ (arcTangle h' ε₁ ε₂) := by
  have hr := VerticalArcTangle.halfWidth_pos h
  have hr' := VerticalArcTangle.halfWidth_pos h'
  have hγ := VerticalArcTangle.contMDiffOn_curve h
  have hη := VerticalArcTangle.contDiffOn_height h
  have hη' := VerticalArcTangle.contDiffOn_height h'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcomb : ∀ (u t t' : ℝ), (1 - u) * η t + u * η' t - ((1 - u) * η t' + u * η' t') =
      (1 - u) * (η t - η t') + u * (η' t - η' t') := fun u t t' => by ring
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ (fun t => (1 - u) * η t + u * η' t)
        ((1 - u) * r + u * r')) := by
    intro u hu
    have hpos : 0 < (1 - u) * r + u * r' := by
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using hr
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hr.le) (mul_pos hu0 hr')
    refine isTangleParam_verticalArcs (γ := fun _ => γ)
      (η := fun _ t => (1 - u) * η t + u * η' t) (r := fun _ => (1 - u) * r + u * r')
      (isBandFamily_fin_zero _ _) ?_ (fun _ => hγ)
      (fun _ t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero h ht)
      (fun _ => (contDiffOn_const.mul hη).add (contDiffOn_const.mul hη'))
      (fun _ => hpos) ?_ (fun _ t ht => VerticalArcTangle.curve_mem_boundary_iff h ht)
      (fun _ => VerticalArcTangle.curve_mem h) ?_
    · rw [bandSet_fin_zero]
      exact disjoint_bot_left
    · intro j j' t ht t' ht' e
      by_cases hne : t = t'
      · exact Or.inl ⟨Subsingleton.elim _ _, hne⟩
      · right
        have := two_mul_lt_abs_convex hu
          (VerticalArcTangle.two_mul_lt_abs_sub_of_eq hr h ht ht' hne e)
          (VerticalArcTangle.two_mul_lt_abs_sub_of_eq hr' h' ht ht' hne e)
          (hcross t ht t' ht' hne e)
        rw [hcomb]
        linarith
    · intro j j' t ht t' ht' e
      by_cases hne : t = t'
      · exact Or.inl ⟨Subsingleton.elim _ _, hne⟩
      · right
        have hsign : 0 < (η t - η t') * (η' t - η' t') := by
          rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
          · exact absurd rfl hne
          · exact hends e
          · have := hends e.symm
            nlinarith [this]
          · exact absurd rfl hne
        have := two_mul_lt_abs_convex hu
          (VerticalArcTangle.two_mul_lt_abs_sub_of_ends hr h ht ht' hne e)
          (VerticalArcTangle.two_mul_lt_abs_sub_of_ends hr' h' ht ht' hne e) hsign
        rw [hcomb]
        linarith
  refine Quot.sound ⟨0, 1, fun _ i => i.elim0,
    fun u _ => verticalBand γ (fun t => (1 - u) * η t + u * η' t) ((1 - u) * r + u * r'),
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩, hfam, ?_, ?_⟩
  · have hsub : (univ : Set ℝ) ×ˢ bandRect ⊆ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Icc (0 : ℝ) 1 :=
      fun p hp => hp.2.1
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ => γ p.2.1)
        (univ ×ˢ bandRect) :=
      hγ.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn hsub
    have hη1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η p.2.1) (univ ×ˢ bandRect) :=
      hη.comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hη2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η' p.2.1) (univ ×ˢ bandRect) :=
      hη'.comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (1 - p.1) * η p.2.1 + p.1 * η' p.2.1 + ((1 - p.1) * r + p.1 * r') * p.2.2)
        (univ ×ˢ bandRect) := by
      have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - p.1) := by fun_prop
      have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := by fun_prop
      have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((1 - p.1) * r + p.1 * r') * p.2.2) := by
        fun_prop
      exact ((ha.contDiffOn.mul hη1).add (hb.contDiffOn.mul hη2)).add hc.contDiffOn
    exact hfst.prodMk hsnd.contMDiffOn
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · simp only [sub_self, zero_mul, one_mul, zero_add]
    rfl

end Skein
