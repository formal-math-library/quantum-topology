/-
Cutting a framed tangle at a level where it is vertical: the parts below and above the level
are framed tangles with vertical ends, the tangle is their product, and the parts read the words
of the two windows of the diagram.
-/
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.LevelStraighten
import Canon.Lemmas.Tangle.MorseCrossLayer
import Canon.Lemmas.Tangle.MorseWordInvariance
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Tangle.ProductFreeIsotopy

/-!
# Cutting a tangle at a level

Let `T` be a framed tangle that is vertical near two heights `z₀ < z₁`
(`TangleB.IsVerticalAt`) and carries the framing `(0, -1, 0)` there (`FramedTangleB.IsFlatAt`).
The part of `T` between the two heights, moved down by `z₀`, is a framed tangle in the box of
height `z₁ - z₀` (`FramedTangleB.exists_slab`): its oriented image and its framing are those of
`T` at the heights from `z₀` to `z₁`.

The part is built from the *pieces* of `T` (`TangleB.IsPiece`): the maximal parameter intervals
on which a component runs strictly between the two levels, from one level to a level. A level
is crossed with nonzero vertical velocity, so that the pieces are finite in number
(`TangleB.finite_setOf_isPiece`), two pieces have no common point
(`TangleB.IsPiece.eq_of_comp_eq`), and every point of `T` at a height from `z₀` to `z₁` lies on
a piece or on a closed curve that stays strictly between the levels
(`TangleB.exists_isPiece_of_mem_Icc`). Each piece, with the parameter interval `[0, 1]`
(`TangleB.pieceCurve`), is an arc of the part, and the closed curves between the levels are its
closed curves.

A tangle with vertical ends is vertical near its two faces. Hence a framed tangle with vertical
and flat ends that is vertical and flat near a height `ζ` is the product of its part above `ζ`
and its part below `ζ` (`FramedTangleB.exists_isProduct_of_isVerticalAt`); the parts have
vertical and flat ends, and their diagrams read the words of the windows above and below `ζ`
of the diagram of `T`.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

/-! ### Spans of a function between two levels -/

/-- The interval from `s` to `t` is a span of the function `h` between the levels `z₀` and
`z₁`: at `s` and at `t` the function takes one of the two levels, and on the open interval
its values lie strictly between them. -/
def IsSpan (h : ℝ → ℝ) (z₀ z₁ s t : ℝ) : Prop :=
  s < t ∧ (h s = z₀ ∨ h s = z₁) ∧ (h t = z₀ ∨ h t = z₁) ∧ ∀ u ∈ Ioo s t, h u ∈ Ioo z₀ z₁

/-- A level is not strictly between the two levels. -/
theorem notMem_Ioo_of_eq_or_eq {x z₀ z₁ : ℝ} (h : x = z₀ ∨ x = z₁) : x ∉ Ioo z₀ z₁ := by
  rintro ⟨h1, h2⟩
  rcases h with rfl | rfl
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2

/-- A time at which a continuous function lies strictly between two levels, and before and
after which it does not, lies in a span whose ends are between those two times. -/
theorem exists_isSpan_of_mem_Ioo {h : ℝ → ℝ} (hc : Continuous h) {z₀ z₁ τ u₀ u₁ : ℝ}
    (hτ : h τ ∈ Ioo z₀ z₁) (h₀ : u₀ ≤ τ) (hu₀ : h u₀ ∉ Ioo z₀ z₁) (h₁ : τ ≤ u₁)
    (hu₁ : h u₁ ∉ Ioo z₀ z₁) :
    ∃ s t, IsSpan h z₀ z₁ s t ∧ τ ∈ Ioo s t ∧ u₀ ≤ s ∧ t ≤ u₁ := by
  have hcl : IsClosed (h ⁻¹' (Ioo z₀ z₁)ᶜ) := isOpen_Ioo.isClosed_compl.preimage hc
  -- the last time before `τ` outside the levels
  obtain ⟨A, hAdef⟩ : ∃ A : Set ℝ, A = Icc u₀ τ ∩ h ⁻¹' (Ioo z₀ z₁)ᶜ := ⟨_, rfl⟩
  have hA : IsCompact A := by
    rw [hAdef]
    exact isCompact_Icc.inter_right hcl
  have hAne : A.Nonempty := ⟨u₀, by rw [hAdef]; exact ⟨⟨le_rfl, h₀⟩, hu₀⟩⟩
  have hsA : sSup A ∈ A := hA.sSup_mem hAne
  obtain ⟨s, hs⟩ : ∃ s, s = sSup A := ⟨_, rfl⟩
  rw [← hs] at hsA
  have hsA' : s ∈ Icc u₀ τ ∧ h s ∉ Ioo z₀ z₁ := by
    rw [hAdef] at hsA
    exact hsA
  have hsτ : s < τ := lt_of_le_of_ne hsA'.1.2 fun e => hsA'.2 (e ▸ hτ)
  have hs_in : ∀ u ∈ Ioc s τ, h u ∈ Ioo z₀ z₁ := by
    intro u hu
    by_contra hn
    have huA : u ∈ A := by
      rw [hAdef]
      exact ⟨⟨hsA'.1.1.trans hu.1.le, hu.2⟩, hn⟩
    have hle : u ≤ s := by
      rw [hs]
      exact le_csSup hA.bddAbove huA
    exact absurd hle (not_le.2 hu.1)
  have hs_lev : h s = z₀ ∨ h s = z₁ := by
    rcases lt_trichotomy (h s) z₀ with hlt | heq | hgt
    · obtain ⟨u, hu, e⟩ := intermediate_value_Ioo hsτ.le hc.continuousOn
        (show z₀ ∈ Ioo (h s) (h τ) from ⟨hlt, hτ.1⟩)
      exact absurd (hs_in u ⟨hu.1, hu.2.le⟩) (notMem_Ioo_of_eq_or_eq (Or.inl e))
    · exact Or.inl heq
    · rcases lt_trichotomy (h s) z₁ with hlt' | heq' | hgt'
      · exact absurd ⟨hgt, hlt'⟩ hsA'.2
      · exact Or.inr heq'
      · obtain ⟨u, hu, e⟩ := intermediate_value_Ioo' hsτ.le hc.continuousOn
          (show z₁ ∈ Ioo (h τ) (h s) from ⟨hτ.2, hgt'⟩)
        exact absurd (hs_in u ⟨hu.1, hu.2.le⟩) (notMem_Ioo_of_eq_or_eq (Or.inr e))
  -- the first time after `τ` outside the levels
  obtain ⟨B, hBdef⟩ : ∃ B : Set ℝ, B = Icc τ u₁ ∩ h ⁻¹' (Ioo z₀ z₁)ᶜ := ⟨_, rfl⟩
  have hB : IsCompact B := by
    rw [hBdef]
    exact isCompact_Icc.inter_right hcl
  have hBne : B.Nonempty := ⟨u₁, by rw [hBdef]; exact ⟨⟨h₁, le_rfl⟩, hu₁⟩⟩
  have htB : sInf B ∈ B := hB.sInf_mem hBne
  obtain ⟨t, ht⟩ : ∃ t, t = sInf B := ⟨_, rfl⟩
  rw [← ht] at htB
  have htB' : t ∈ Icc τ u₁ ∧ h t ∉ Ioo z₀ z₁ := by
    rw [hBdef] at htB
    exact htB
  have hτt : τ < t := lt_of_le_of_ne htB'.1.1 fun e => htB'.2 (e ▸ hτ)
  have ht_in : ∀ u ∈ Ico τ t, h u ∈ Ioo z₀ z₁ := by
    intro u hu
    by_contra hn
    have huB : u ∈ B := by
      rw [hBdef]
      exact ⟨⟨hu.1, hu.2.le.trans htB'.1.2⟩, hn⟩
    have hle : t ≤ u := by
      rw [ht]
      exact csInf_le hB.bddBelow huB
    exact absurd hle (not_le.2 hu.2)
  have ht_lev : h t = z₀ ∨ h t = z₁ := by
    rcases lt_trichotomy (h t) z₀ with hlt | heq | hgt
    · obtain ⟨u, hu, e⟩ := intermediate_value_Ioo' hτt.le hc.continuousOn
        (show z₀ ∈ Ioo (h t) (h τ) from ⟨hlt, hτ.1⟩)
      exact absurd (ht_in u ⟨hu.1.le, hu.2⟩) (notMem_Ioo_of_eq_or_eq (Or.inl e))
    · exact Or.inl heq
    · rcases lt_trichotomy (h t) z₁ with hlt' | heq' | hgt'
      · exact absurd ⟨hgt, hlt'⟩ htB'.2
      · exact Or.inr heq'
      · obtain ⟨u, hu, e⟩ := intermediate_value_Ioo hτt.le hc.continuousOn
          (show z₁ ∈ Ioo (h τ) (h t) from ⟨hτ.2, hgt'⟩)
        exact absurd (ht_in u ⟨hu.1.le, hu.2⟩) (notMem_Ioo_of_eq_or_eq (Or.inr e))
  refine ⟨s, t, ⟨hsτ.trans hτt, hs_lev, ht_lev, fun u hu => ?_⟩, ⟨hsτ, hτt⟩, hsA'.1.1, htB'.1.2⟩
  rcases le_or_gt u τ with hle | hgt
  · exact hs_in u ⟨hu.1, hle⟩
  · exact ht_in u ⟨hgt.le, hu.2⟩

/-- Two spans whose open intervals meet are equal. -/
theorem IsSpan.eq_of_mem_Ioo {h : ℝ → ℝ} {z₀ z₁ s t s' t' τ : ℝ} (H : IsSpan h z₀ z₁ s t)
    (H' : IsSpan h z₀ z₁ s' t') (hτ : τ ∈ Ioo s t) (hτ' : τ ∈ Ioo s' t') : s = s' ∧ t = t' := by
  constructor
  · rcases lt_trichotomy s s' with hlt | heq | hgt
    · exact absurd (H.2.2.2 s' ⟨hlt, hτ'.1.trans hτ.2⟩) (notMem_Ioo_of_eq_or_eq H'.2.1)
    · exact heq
    · exact absurd (H'.2.2.2 s ⟨hgt, hτ.1.trans hτ'.2⟩) (notMem_Ioo_of_eq_or_eq H.2.1)
  · rcases lt_trichotomy t t' with hlt | heq | hgt
    · exact absurd (H'.2.2.2 t ⟨hτ'.1.trans hτ.2, hlt⟩) (notMem_Ioo_of_eq_or_eq H.2.2.1)
    · exact heq
    · exact absurd (H.2.2.2 t' ⟨hτ.1.trans hτ'.2, hgt⟩) (notMem_Ioo_of_eq_or_eq H'.2.2.1)

/-- A span does not begin where another span ends, if the function has a nonzero derivative
there: it would have a local extremum. -/
theorem IsSpan.false_of_adjacent {h : ℝ → ℝ} {z₀ z₁ s t t' : ℝ} (H : IsSpan h z₀ z₁ s t)
    (H' : IsSpan h z₀ z₁ t t') (hd : deriv h t ≠ 0) : False := by
  have hnhd : Ioo s t' ∈ 𝓝 t := Ioo_mem_nhds H.1 H'.1
  have hmem : ∀ x ∈ Ioo s t', x ≠ t → h x ∈ Ioo z₀ z₁ := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact H.2.2.2 x ⟨hx.1, hlt⟩
    · exact H'.2.2.2 x ⟨hgt, hx.2⟩
  rcases H.2.2.1 with e | e
  · have hmin : IsLocalMin h t := by
      filter_upwards [hnhd] with x hx
      by_cases hxt : x = t
      · rw [hxt]
      · rw [e]
        exact (hmem x hx hxt).1.le
    exact hd hmin.deriv_eq_zero
  · have hmax : IsLocalMax h t := by
      filter_upwards [hnhd] with x hx
      by_cases hxt : x = t
      · rw [hxt]
      · rw [e]
        exact (hmem x hx hxt).2.le
    exact hd hmax.deriv_eq_zero

/-- Two spans with a common time are equal, if the function has a nonzero derivative at their
right ends. -/
theorem IsSpan.eq_of_mem_Icc {h : ℝ → ℝ} {z₀ z₁ s t s' t' τ : ℝ} (H : IsSpan h z₀ z₁ s t)
    (H' : IsSpan h z₀ z₁ s' t') (hd : deriv h t ≠ 0) (hd' : deriv h t' ≠ 0) (hτ : τ ∈ Icc s t)
    (hτ' : τ ∈ Icc s' t') : s = s' ∧ t = t' := by
  rcases lt_or_ge (max s s') (min t t') with hlt | hge
  · obtain ⟨m, hm1, hm2⟩ := exists_between hlt
    exact H.eq_of_mem_Ioo H' ⟨(le_max_left _ _).trans_lt hm1, hm2.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hm1, hm2.trans_le (min_le_right _ _)⟩
  · exfalso
    rcases le_total s s' with hss | hss <;> rcases le_total t t' with htt | htt
    · rw [max_eq_right hss, min_eq_left htt] at hge
      have e : s' = t := le_antisymm (hτ'.1.trans hτ.2) hge
      rw [e] at H'
      exact H.false_of_adjacent H' hd
    · rw [max_eq_right hss, min_eq_right htt] at hge
      exact absurd H'.1 (not_lt.2 hge)
    · rw [max_eq_left hss, min_eq_left htt] at hge
      exact absurd H.1 (not_lt.2 hge)
    · rw [max_eq_left hss, min_eq_right htt] at hge
      have e : s = t' := le_antisymm (hτ.1.trans hτ'.2) hge
      rw [e] at H
      exact H'.false_of_adjacent H hd'

/-- The times of a compact interval at which a continuous function takes a given value with a
nonzero derivative are finite in number. -/
theorem finite_setOf_eq_of_hasDerivAt {h : ℝ → ℝ} (hc : Continuous h) {A B L : ℝ}
    (hd : ∀ u ∈ Icc A B, h u = L → ∃ d, d ≠ 0 ∧ HasDerivAt h d u) :
    {u | u ∈ Icc A B ∧ h u = L}.Finite := by
  have hcomp : IsCompact {u | u ∈ Icc A B ∧ h u = L} :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  refine hcomp.finite (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
  obtain ⟨d, hd0, hder⟩ := hd x hx.1 hx.2
  refine inf_principal_eq_bot.2 ?_
  filter_upwards [hder.eventually_ne hd0] with u hu hZ
  exact hu (hZ.2.trans hx.2.symm)

/-- Near a time at which a function takes one of two levels with a nonzero derivative, its
values lie strictly between the levels on one side of that time. -/
theorem eventually_mem_Ioo_of_hasDerivAt {h : ℝ → ℝ} {z₀ z₁ τ d : ℝ} (hz : z₀ < z₁)
    (hd : HasDerivAt h d τ) (hd0 : d ≠ 0) (hτ : h τ = z₀ ∨ h τ = z₁) :
    (∀ᶠ u in 𝓝[<] τ, h u ∈ Ioo z₀ z₁) ∨ ∀ᶠ u in 𝓝[>] τ, h u ∈ Ioo z₀ z₁ := by
  have hsl : ∀ᶠ u in 𝓝[≠] τ, 0 < d * (h u - h τ) * (u - τ) := by
    have h1 : Tendsto (fun u => d * slope h τ u) (𝓝[≠] τ) (𝓝 (d * d)) :=
      hd.tendsto_slope.const_mul d
    filter_upwards [h1.eventually (lt_mem_nhds (mul_self_pos.2 hd0)), self_mem_nhdsWithin]
      with u hu hne
    have hne' : u - τ ≠ 0 := sub_ne_zero.2 hne
    have e : d * (h u - h τ) * (u - τ) = d * slope h τ u * (u - τ) ^ 2 := by
      rw [slope_def_field]
      field_simp
    rw [e]
    exact mul_pos hu (by positivity)
  have hslL : ∀ᶠ u in 𝓝[<] τ, 0 < d * (h u - h τ) * (u - τ) ∧ u < τ :=
    (hsl.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)).and self_mem_nhdsWithin
  have hslR : ∀ᶠ u in 𝓝[>] τ, 0 < d * (h u - h τ) * (u - τ) ∧ τ < u :=
    (hsl.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).and self_mem_nhdsWithin
  have hcont := hd.continuousAt
  rcases hτ with e | e
  · have hlt : ∀ᶠ u in 𝓝 τ, h u < z₁ := hcont.eventually (gt_mem_nhds (by rw [e]; exact hz))
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · left
      filter_upwards [hslL, hlt.filter_mono nhdsWithin_le_nhds] with u hu hu'
      refine ⟨?_, hu'⟩
      rw [e] at hu
      by_contra hcon
      have h1 : h u - z₀ ≤ 0 := by linarith [not_lt.1 hcon]
      have h2 : u - τ < 0 := by linarith [hu.2]
      nlinarith [hu.1, mul_nonneg_of_nonpos_of_nonpos h1 h2.le, mul_pos_of_neg_of_neg hneg h2]
    · right
      filter_upwards [hslR, hlt.filter_mono nhdsWithin_le_nhds] with u hu hu'
      refine ⟨?_, hu'⟩
      rw [e] at hu
      by_contra hcon
      have h1 : h u - z₀ ≤ 0 := by linarith [not_lt.1 hcon]
      have h2 : 0 < u - τ := by linarith [hu.2]
      nlinarith [hu.1, mul_nonpos_of_nonpos_of_nonneg h1 h2.le, mul_pos hpos h2]
  · have hgt : ∀ᶠ u in 𝓝 τ, z₀ < h u := hcont.eventually (lt_mem_nhds (by rw [e]; exact hz))
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · right
      filter_upwards [hslR, hgt.filter_mono nhdsWithin_le_nhds] with u hu hu'
      refine ⟨hu', ?_⟩
      rw [e] at hu
      by_contra hcon
      have h1 : 0 ≤ h u - z₁ := by linarith [not_lt.1 hcon]
      have h2 : 0 < u - τ := by linarith [hu.2]
      nlinarith [hu.1, mul_nonneg h1 h2.le, mul_neg_of_neg_of_pos hneg h2]
    · left
      filter_upwards [hslL, hgt.filter_mono nhdsWithin_le_nhds] with u hu hu'
      refine ⟨hu', ?_⟩
      rw [e] at hu
      by_contra hcon
      have h1 : 0 ≤ h u - z₁ := by linarith [not_lt.1 hcon]
      have h2 : u - τ < 0 := by linarith [hu.2]
      nlinarith [hu.1, mul_nonpos_of_nonneg_of_nonpos h1 h2.le, mul_neg_of_pos_of_neg hpos h2]


/-- A span of a function of period one, moved by an integer, is a span. -/
theorem IsSpan.add_int {h : ℝ → ℝ} (hper : Function.Periodic h 1) {z₀ z₁ s t : ℝ}
    (H : IsSpan h z₀ z₁ s t) (n : ℤ) : IsSpan h z₀ z₁ (s + n) (t + n) := by
  have key : ∀ x : ℝ, h (x + n) = h x := fun x => by simpa using hper.int_mul n x
  refine ⟨by linarith [H.1], by rw [key]; exact H.2.1, by rw [key]; exact H.2.2.1, fun u hu => ?_⟩
  have h1 := H.2.2.2 (u - n) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rwa [← key (u - n), sub_add_cancel] at h1

/-- On a span the function takes values between the two levels. -/
theorem IsSpan.mem_Icc {h : ℝ → ℝ} {z₀ z₁ s t : ℝ} (H : IsSpan h z₀ z₁ s t) (hz : z₀ ≤ z₁)
    {τ : ℝ} (hτ : τ ∈ Icc s t) : h τ ∈ Icc z₀ z₁ := by
  have hlev : ∀ x : ℝ, x = z₀ ∨ x = z₁ → x ∈ Icc z₀ z₁ := by
    rintro x (rfl | rfl)
    · exact ⟨le_rfl, hz⟩
    · exact ⟨hz, le_rfl⟩
  rcases eq_or_lt_of_le hτ.1 with e | hlt
  · rw [← e]
    exact hlev _ H.2.1
  · rcases eq_or_lt_of_le hτ.2 with e | hlt'
    · rw [e]
      exact hlev _ H.2.2.1
    · exact Ioo_subset_Icc_self (H.2.2.2 τ ⟨hlt, hlt'⟩)

variable {a c : ℕ}

/-! ### The heights of the components -/

/-- The derivative of the height of a component is the vertical part of the velocity. -/
theorem hasDerivAt_comp_height (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    HasDerivAt (fun t => (T.comp κ t).2.2) (deriv (T.comp κ) t).2.2 t :=
  (hasDerivAt_coords ((T.comp_contDiff κ).differentiable (by simp) t).hasDerivAt).2.2

/-- The velocity of a component does not vanish on its domain. -/
theorem comp_deriv_ne_zero_of_mem_familyDomain (T : TangleB a c) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain κ) : deriv (T.comp κ) t ≠ 0 := by
  rcases κ with i | j
  · exact T.arc_deriv_ne_zero i t ht
  · exact T.circle_deriv_ne_zero j t

/-- The first coordinate of a point of a component lies strictly between `0` and the width. -/
theorem comp_fst_mem_Ioo (T : TangleB a c) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain κ) : (T.comp κ t).1 ∈ Ioo (0 : ℝ) T.width := by
  rcases κ with i | j
  · exact T.arc_fst_mem_Ioo i ht
  · exact T.circle_fst_mem_Ioo j t

/-- At a point of a component at a height where the tangle is vertical, the point lies in the
plane `y = 0` and the height has a nonzero derivative. -/
theorem IsVerticalAt.of_comp {T : TangleB a c} {ζ : ℝ} (hv : T.IsVerticalAt ζ)
    {κ : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain κ) (hz : (T.comp κ t).2.2 = ζ) :
    (T.comp κ t).2.1 = 0 ∧ (deriv (T.comp κ) t).2.2 ≠ 0 := by
  obtain ⟨δ, hδ, H⟩ := hv
  have h := H _ (T.comp_mem_jets κ ht) (by simpa [hz] using hδ)
  exact ⟨h.1, fun h0 => T.comp_deriv_ne_zero_of_mem_familyDomain ht
    (Prod.ext h.2.1 (Prod.ext h.2.2 h0))⟩

/-- At a point of a component at one of two heights where the tangle is vertical, the point
lies in the plane `y = 0` and the height has a nonzero derivative. -/
theorem IsVerticalAt.of_comp_of_or {T : TangleB a c} {z₀ z₁ : ℝ} (hv₀ : T.IsVerticalAt z₀)
    (hv₁ : T.IsVerticalAt z₁) {κ : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain κ)
    (hz : (T.comp κ t).2.2 = z₀ ∨ (T.comp κ t).2.2 = z₁) :
    (T.comp κ t).2.1 = 0 ∧ deriv (fun t => (T.comp κ t).2.2) t ≠ 0 := by
  rw [(T.hasDerivAt_comp_height κ t).deriv]
  rcases hz with e | e
  · exact hv₀.of_comp ht e
  · exact hv₁.of_comp ht e

/-! ### The pieces of a tangle between two levels -/

/-- `(κ, s, t)` is a piece of the tangle `T` between the heights `z₀` and `z₁`: the component
`κ` runs from one of the two levels at the parameter `s` to one of them at `t`, strictly
between the levels in between. The parameters lie in `[0, 1]` for an arc; for a closed curve
`s` lies in `[0, 1)`. -/
def IsPiece (T : TangleB a c) (z₀ z₁ : ℝ) (p : (Fin a ⊕ Fin c) × ℝ × ℝ) : Prop :=
  IsSpan (fun t => (T.comp p.1 t).2.2) z₀ z₁ p.2.1 p.2.2 ∧ 0 ≤ p.2.1 ∧ p.2.1 < 1 ∧
    (p.1.isLeft = true → p.2.2 ≤ 1)

/-- The parameters of a piece lie in the domain of its component. -/
theorem IsPiece.mem_familyDomain {T : TangleB a c} {z₀ z₁ : ℝ} {p : (Fin a ⊕ Fin c) × ℝ × ℝ}
    (hp : T.IsPiece z₀ z₁ p) {τ : ℝ} (hτ : τ ∈ Icc p.2.1 p.2.2) : τ ∈ familyDomain p.1 := by
  obtain ⟨κ, s, t⟩ := p
  rcases κ with i | j
  · exact ⟨hp.2.1.trans hτ.1, hτ.2.trans (hp.2.2.2 rfl)⟩
  · exact mem_univ τ

/-- The pieces of a tangle between two levels at which it is vertical are finite in number. -/
theorem finite_setOf_isPiece {T : TangleB a c} {z₀ z₁ : ℝ} (hv₀ : T.IsVerticalAt z₀)
    (hv₁ : T.IsVerticalAt z₁) : {p | T.IsPiece z₀ z₁ p}.Finite := by
  have hlev : ∀ (κ : Fin a ⊕ Fin c) (L : ℝ), T.IsVerticalAt L →
      {u | u ∈ Icc (0 : ℝ) 1 ∧ (T.comp κ u).2.2 = L}.Finite := by
    intro κ L hL
    refine finite_setOf_eq_of_hasDerivAt (T.contDiff_comp_height κ).continuous fun u hu e => ?_
    have hdom : u ∈ familyDomain κ := by
      rcases κ with i | j
      · exact hu
      · exact mem_univ u
    exact ⟨_, (hL.of_comp hdom e).2, T.hasDerivAt_comp_height κ u⟩
  refine Set.Finite.of_finite_image (f := fun p : (Fin a ⊕ Fin c) × ℝ × ℝ => (p.1, p.2.1)) ?_ ?_
  · refine (Set.finite_iUnion fun κ : Fin a ⊕ Fin c =>
      ((hlev κ z₀ hv₀).union (hlev κ z₁ hv₁)).image fun u => (κ, u)).subset ?_
    rintro _ ⟨⟨κ, s, t⟩, hp, rfl⟩
    refine mem_iUnion.2 ⟨κ, s, ?_, rfl⟩
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hp.2.1, hp.2.2.1.le⟩
    rcases hp.1.2.1 with e | e
    · exact Or.inl ⟨hs, e⟩
    · exact Or.inr ⟨hs, e⟩
  · rintro ⟨κ, s, t⟩ hp ⟨κ', s', t'⟩ hp' e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hp.1.1 hp'.1.1)
    obtain ⟨-, rfl⟩ := hp.1.eq_of_mem_Ioo hp'.1 ⟨hm1, hm2.trans_le (min_le_left _ _)⟩
      ⟨hm1, hm2.trans_le (min_le_right _ _)⟩
    rfl

/-- Two pieces with a common point are the same piece, and the point has the same parameter on
both. -/
theorem IsPiece.eq_of_comp_eq {T : TangleB a c} {z₀ z₁ : ℝ} (hv₀ : T.IsVerticalAt z₀)
    (hv₁ : T.IsVerticalAt z₁) {p p' : (Fin a ⊕ Fin c) × ℝ × ℝ} (hp : T.IsPiece z₀ z₁ p)
    (hp' : T.IsPiece z₀ z₁ p') {τ τ' : ℝ} (hτ : τ ∈ Icc p.2.1 p.2.2)
    (hτ' : τ' ∈ Icc p'.2.1 p'.2.2) (e : T.comp p.1 τ = T.comp p'.1 τ') : p = p' ∧ τ = τ' := by
  have hd := (IsVerticalAt.of_comp_of_or hv₀ hv₁
    (hp.mem_familyDomain ⟨hp.1.1.le, le_rfl⟩) hp.1.2.2.1).2
  have hd' := (IsVerticalAt.of_comp_of_or hv₀ hv₁
    (hp'.mem_familyDomain ⟨hp'.1.1.le, le_rfl⟩) hp'.1.2.2.1).2
  have hdomτ := hp.mem_familyDomain hτ
  have hdomτ' := hp'.mem_familyDomain hτ'
  obtain ⟨κ, s, t⟩ := p
  obtain ⟨κ', s', t'⟩ := p'
  rcases κ with i | j <;> rcases κ' with i' | j'
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' τ hdomτ τ' hdomτ' e
    obtain ⟨rfl, rfl⟩ := hp.1.eq_of_mem_Icc hp'.1 hd hd' hτ hτ'
    exact ⟨rfl, rfl⟩
  · exact absurd e (T.arc_ne_circle i j' τ hdomτ τ')
  · exact absurd e.symm (T.arc_ne_circle i' j τ' hdomτ' τ)
  · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp e
    have hper : Function.Periodic (fun t => (T.comp (Sum.inr j) t).2.2) 1 := fun t => by
      show (T.circle j (t + 1)).2.2 = (T.circle j t).2.2
      rw [T.circle_periodic j t]
    have hsh := hp'.1.add_int hper n
    have hdn : deriv (fun t => (T.comp (Sum.inr j) t).2.2) (t' + n) ≠ 0 :=
      (IsVerticalAt.of_comp_of_or hv₀ hv₁ (mem_univ _) hsh.2.2.1).2
    have hτn : τ ∈ Icc (s' + n) (t' + n) := by
      have e1 : τ = τ' + n := by linarith
      rw [e1]
      exact ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
    obtain ⟨e1, e2⟩ := hp.1.eq_of_mem_Icc hsh hd hdn hτ hτn
    have hs0 : 0 ≤ s := hp.2.1
    have hs1 : s < 1 := hp.2.2.1
    have hs0' : 0 ≤ s' := hp'.2.1
    have hs1' : s' < 1 := hp'.2.2.1
    have h1 : (-1 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    have h5 : n = 0 := by omega
    rw [h5, Int.cast_zero] at hn e1 e2
    simp only [add_zero] at e1 e2
    subst e1 e2
    exact ⟨rfl, by linarith⟩


/-- A point of a component strictly between the two levels lies on a closed curve that stays
strictly between them, or in the interior of a piece; for a closed curve the parameter is
moved by an integer. -/
theorem exists_isPiece_of_mem_Ioo {T : TangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀)
    (h1 : z₁ ≤ T.height) {κ : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain κ)
    (hz : (T.comp κ τ).2.2 ∈ Ioo z₀ z₁) :
    (∃ j, κ = Sum.inr j ∧ ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁) ∨
      ∃ (s t : ℝ) (n : ℤ), T.IsPiece z₀ z₁ (κ, s, t) ∧ (κ.isLeft = true → n = 0) ∧
        τ - n ∈ Ioo s t := by
  rcases κ with i | j
  · right
    have hends : ∀ e : ℝ, e = 0 ∨ e = 1 → (T.arc i e).2.2 ∉ Ioo z₀ z₁ := by
      rintro e he ⟨h1', h2'⟩
      have hm : T.arc i e ∈ endLines T.width T.height := by
        rcases he with rfl | rfl
        · exact T.arc_zero_mem i
        · exact T.arc_one_mem i
      rcases hm.2.2.2 with hz0 | hzH
      · linarith
      · linarith
    obtain ⟨s, t, hst, hτst, hs0, ht1⟩ := exists_isSpan_of_mem_Ioo
      (T.contDiff_comp_height (Sum.inl i)).continuous hz hτ.1 (hends 0 (Or.inl rfl)) hτ.2
      (hends 1 (Or.inr rfl))
    refine ⟨s, t, 0, ⟨hst, hs0, lt_of_lt_of_le hst.1 ht1, fun _ => ht1⟩, fun _ => rfl, ?_⟩
    rw [Int.cast_zero, sub_zero]
    exact hτst
  · by_cases hall : ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁
    · exact Or.inl ⟨j, rfl, hall⟩
    · right
      obtain ⟨u, hu⟩ := not_forall.1 hall
      have hper : Function.Periodic (fun t => (T.comp (Sum.inr j) t).2.2) 1 := fun t => by
        show (T.circle j (t + 1)).2.2 = (T.circle j t).2.2
        rw [T.circle_periodic j t]
      have key : ∀ n : ℤ, (T.comp (Sum.inr j) (u - n)).2.2 ∉ Ioo z₀ z₁ := by
        intro n
        rw [(T.comp_sub_int (Sum.inr j) u (n := n) (fun h => absurd h (by simp))).1]
        exact hu
      obtain ⟨s, t, hst, hτst, -, -⟩ := exists_isSpan_of_mem_Ioo
        (T.contDiff_comp_height (Sum.inr j)).continuous hz
        (show u - ⌈u - τ⌉ ≤ τ by linarith [Int.le_ceil (u - τ)]) (key _)
        (show τ ≤ u - ⌊u - τ⌋ by linarith [Int.floor_le (u - τ)]) (key _)
      have hst' := hst.add_int hper (-⌊s⌋)
      have e1 : s + ((-⌊s⌋ : ℤ) : ℝ) = Int.fract s := by
        rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
      have e2 : t + ((-⌊s⌋ : ℤ) : ℝ) = t - ⌊s⌋ := by
        rw [Int.cast_neg, ← sub_eq_add_neg]
      rw [e1, e2] at hst'
      refine ⟨Int.fract s, t - ⌊s⌋, ⌊s⌋, ⟨hst', Int.fract_nonneg s, Int.fract_lt_one s,
        fun h => absurd h (by simp)⟩, fun h => absurd h (by simp), ?_, ?_⟩
      · rw [← Int.self_sub_floor]
        linarith [hτst.1]
      · linarith [hτst.2]

/-- Near an end point of an arc at one of the two levels, the arc lies strictly between the
levels. -/
theorem eventually_arc_mem_Ioo_of_end (T : TangleB a c) {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀)
    (h01 : z₀ < z₁) (h1 : z₁ ≤ T.height) (i : Fin a) {e : ℝ} (he : e = 0 ∨ e = 1)
    (hlev : (T.arc i e).2.2 = z₀ ∨ (T.arc i e).2.2 = z₁) {l : Filter ℝ} (hl : l ≤ 𝓝 e)
    (hl' : ∀ᶠ u in l, u ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ u in l, u ∈ familyDomain (a := a) (c := c) (Sum.inl i) ∧
      (T.comp (Sum.inl i) u).2.2 ∈ Ioo z₀ z₁ := by
  have hm : T.arc i e ∈ endLines T.width T.height := by
    rcases he with rfl | rfl
    · exact T.arc_zero_mem i
    · exact T.arc_one_mem i
  have hcont : ContinuousAt (fun t => (T.comp (Sum.inl i) t).2.2) e :=
    (T.contDiff_comp_height (Sum.inl i)).continuous.continuousAt
  have hbox : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (T.arc i u).2.2 ∧ (T.arc i u).2.2 < T.height :=
    fun u hu => ⟨(T.arc_mem_openBox i u hu).2.2.2.2.1, (T.arc_mem_openBox i u hu).2.2.2.2.2⟩
  rcases hm.2.2.2 with hf | hf
  · have hz0 : z₀ = 0 := by
      rcases hlev with e' | e'
      · rw [← e', hf]
      · exfalso
        linarith
    have hlt : ∀ᶠ u in 𝓝 e, (T.comp (Sum.inl i) u).2.2 < z₁ :=
      hcont.eventually (gt_mem_nhds (show (T.arc i e).2.2 < z₁ by rw [hf]; linarith))
    filter_upwards [hl', hlt.filter_mono hl] with u hu hu'
    exact ⟨Ioo_subset_Icc_self hu, by rw [hz0]; exact (hbox u hu).1, hu'⟩
  · have hz1 : z₁ = T.height := by
      rcases hlev with e' | e'
      · exfalso
        linarith
      · rw [← e', hf]
    have hgt : ∀ᶠ u in 𝓝 e, z₀ < (T.comp (Sum.inl i) u).2.2 :=
      hcont.eventually (lt_mem_nhds (show z₀ < (T.arc i e).2.2 by rw [hf]; linarith))
    filter_upwards [hl', hgt.filter_mono hl] with u hu hu'
    exact ⟨Ioo_subset_Icc_self hu, hu', by rw [hz1]; exact (hbox u hu).2⟩

/-- Near a point of a component at one of two levels where the tangle is vertical, the
component lies strictly between the levels on one side of the point, inside its domain. -/
theorem eventually_comp_mem_Ioo_of_level {T : TangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀)
    (h01 : z₀ < z₁) (h1 : z₁ ≤ T.height) (hv₀ : T.IsVerticalAt z₀) (hv₁ : T.IsVerticalAt z₁)
    {κ : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain κ)
    (hlev : (T.comp κ τ).2.2 = z₀ ∨ (T.comp κ τ).2.2 = z₁) :
    (∀ᶠ u in 𝓝[<] τ, u ∈ familyDomain κ ∧ (T.comp κ u).2.2 ∈ Ioo z₀ z₁) ∨
      ∀ᶠ u in 𝓝[>] τ, u ∈ familyDomain κ ∧ (T.comp κ u).2.2 ∈ Ioo z₀ z₁ := by
  have hd0 : (deriv (T.comp κ) τ).2.2 ≠ 0 := by
    rcases hlev with e | e
    · exact (hv₀.of_comp hτ e).2
    · exact (hv₁.of_comp hτ e).2
  have hS := eventually_mem_Ioo_of_hasDerivAt h01 (T.hasDerivAt_comp_height κ τ) hd0 hlev
  rcases κ with i | j
  · rcases eq_zero_or_eq_one_or_mem_Ioo hτ with rfl | rfl | hint
    · exact Or.inr (T.eventually_arc_mem_Ioo_of_end h0 h01 h1 i (Or.inl rfl) hlev
        nhdsWithin_le_nhds (Ioo_mem_nhdsGT one_pos))
    · exact Or.inl (T.eventually_arc_mem_Ioo_of_end h0 h01 h1 i (Or.inr rfl) hlev
        nhdsWithin_le_nhds (Ioo_mem_nhdsLT one_pos))
    · have hdom : ∀ᶠ u in 𝓝 τ, u ∈ familyDomain (a := a) (c := c) (Sum.inl i) :=
        Icc_mem_nhds hint.1 hint.2
      rcases hS with hL | hR
      · exact Or.inl ((hdom.filter_mono nhdsWithin_le_nhds).and hL)
      · exact Or.inr ((hdom.filter_mono nhdsWithin_le_nhds).and hR)
  · rcases hS with hL | hR
    · exact Or.inl (hL.mono fun u hu => ⟨mem_univ u, hu⟩)
    · exact Or.inr (hR.mono fun u hu => ⟨mem_univ u, hu⟩)

/-- A point of a component at a height between two levels where the tangle is vertical lies on
a closed curve that stays strictly between the levels, or on a piece; for a closed curve the
parameter is moved by an integer. -/
theorem exists_isPiece_of_mem_Icc {T : TangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀) (h01 : z₀ < z₁)
    (h1 : z₁ ≤ T.height) (hv₀ : T.IsVerticalAt z₀) (hv₁ : T.IsVerticalAt z₁)
    {κ : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain κ)
    (hz : (T.comp κ τ).2.2 ∈ Icc z₀ z₁) :
    (∃ j, κ = Sum.inr j ∧ ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁) ∨
      ∃ (s t : ℝ) (n : ℤ), T.IsPiece z₀ z₁ (κ, s, t) ∧ (κ.isLeft = true → n = 0) ∧
        τ - n ∈ Icc s t := by
  by_cases hin : (T.comp κ τ).2.2 ∈ Ioo z₀ z₁
  · rcases exists_isPiece_of_mem_Ioo h0 h1 hτ hin with hc | ⟨s, t, n, hp, hn, hmem⟩
    · exact Or.inl hc
    · exact Or.inr ⟨s, t, n, hp, hn, Ioo_subset_Icc_self hmem⟩
  · have hlev : (T.comp κ τ).2.2 = z₀ ∨ (T.comp κ τ).2.2 = z₁ := by
      rcases eq_or_lt_of_le hz.1 with e | hlt
      · exact Or.inl e.symm
      · rcases eq_or_lt_of_le hz.2 with e | hlt'
        · exact Or.inr e
        · exact absurd ⟨hlt, hlt'⟩ hin
    have hshift : ∀ (x : ℝ) (n : ℤ), (κ.isLeft = true → n = 0) →
        (T.comp κ (x + n)).2.2 = (T.comp κ x).2.2 := by
      intro x n hn
      have h := (T.comp_sub_int κ (x + n) hn).1
      rw [add_sub_cancel_right] at h
      rw [h]
    rcases eventually_comp_mem_Ioo_of_level h0 h01 h1 hv₀ hv₁ hτ hlev with hL | hR
    · obtain ⟨b, hb, hsub⟩ := (nhdsLT_basis τ).eventually_iff.1 hL
      have hb' : b < τ := hb
      have hu : (b + τ) / 2 ∈ Ioo b τ := ⟨by linarith, by linarith⟩
      rcases exists_isPiece_of_mem_Ioo h0 h1 (hsub hu).1 (hsub hu).2 with
        hc | ⟨s, t, n, hp, hn, hmem⟩
      · exact Or.inl hc
      · refine Or.inr ⟨s, t, n, hp, hn, by linarith [hmem.1], ?_⟩
        by_contra hcon
        have hcon' := not_le.1 hcon
        have hx : t + n ∈ Ioo b τ := ⟨by linarith [hmem.2, hu.1], by linarith⟩
        have h2 := (hsub hx).2
        rw [hshift t n hn] at h2
        exact notMem_Ioo_of_eq_or_eq hp.1.2.2.1 h2
    · obtain ⟨b, hb, hsub⟩ := (nhdsGT_basis τ).eventually_iff.1 hR
      have hb' : τ < b := hb
      have hu : (τ + b) / 2 ∈ Ioo τ b := ⟨by linarith, by linarith⟩
      rcases exists_isPiece_of_mem_Ioo h0 h1 (hsub hu).1 (hsub hu).2 with
        hc | ⟨s, t, n, hp, hn, hmem⟩
      · exact Or.inl hc
      · refine Or.inr ⟨s, t, n, hp, hn, ?_, by linarith [hmem.2]⟩
        by_contra hcon
        have hcon' := not_le.1 hcon
        have hx : s + n ∈ Ioo τ b := ⟨by linarith, by linarith [hmem.1, hu.2]⟩
        have h2 := (hsub hx).2
        rw [hshift s n hn] at h2
        exact notMem_Ioo_of_eq_or_eq hp.1.2.1 h2


/-! ### The curves of the pieces -/

/-- The points of the oriented image of a tangle in terms of its components. -/
theorem mem_orientedCarrier_iff_comp (T : TangleB a c) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ T.orientedCarrier ↔ ∃ κ, ∃ t ∈ familyDomain (a := a) (c := c) κ, ∃ k : ℝ, 0 < k ∧
      q = (T.comp κ t, k • deriv (T.comp κ) t) := by
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · exact ⟨Sum.inl i, t, ht, k, hk, rfl⟩
    · exact ⟨Sum.inr j, t, mem_univ t, k, hk, rfl⟩
  · rintro ⟨i | j, t, ht, k, hk, rfl⟩
    · exact Or.inl ⟨i, t, ht, k, hk, rfl⟩
    · exact Or.inr ⟨j, t, k, hk, rfl⟩

/-- An affine map with positive slope `t - s` and value `s` at `0` sends `[0, 1]` into
`[s, t]`. -/
theorem affine_mem_Icc {s t u : ℝ} (hst : s < t) (hu : u ∈ Icc (0 : ℝ) 1) :
    (t - s) * u + s ∈ Icc s t := by
  constructor
  · nlinarith [mul_nonneg (sub_pos.2 hst).le hu.1]
  · nlinarith [mul_nonneg (sub_pos.2 hst).le (sub_nonneg.2 hu.2)]

/-- An affine map with positive slope `t - s` and value `s` at `0` sends `(0, 1)` into
`(s, t)`. -/
theorem affine_mem_Ioo {s t u : ℝ} (hst : s < t) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (t - s) * u + s ∈ Ioo s t := by
  constructor
  · nlinarith [mul_pos (sub_pos.2 hst) hu.1]
  · nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 hu.2)]

/-- The curve of the piece `(κ, s, t)`: the component `κ` from `s` to `t`, with the parameter
interval `[0, 1]`, moved down by `z₀`. -/
def pieceCurve (T : TangleB a c) (z₀ : ℝ) (p : (Fin a ⊕ Fin c) × ℝ × ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun u => T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1) + (0, 0, -z₀)

/-- The curve of a piece is smooth. -/
theorem pieceCurve_contDiff (T : TangleB a c) (z₀ : ℝ) (p : (Fin a ⊕ Fin c) × ℝ × ℝ) :
    ContDiff ℝ ∞ (T.pieceCurve z₀ p) :=
  ((T.comp_contDiff p.1).comp ((contDiff_const.mul contDiff_id).add contDiff_const)).add
    contDiff_const

/-- The velocity of the curve of a piece. -/
theorem deriv_pieceCurve (T : TangleB a c) (z₀ : ℝ) (p : (Fin a ⊕ Fin c) × ℝ × ℝ) (u : ℝ) :
    deriv (T.pieceCurve z₀ p) u =
      (p.2.2 - p.2.1) • deriv (T.comp p.1) ((p.2.2 - p.2.1) * u + p.2.1) := by
  have h0 : deriv (T.pieceCurve z₀ p) u =
      deriv (fun u => T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1)) u := deriv_add_const _
  have h1 : deriv (fun u => T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1)) u =
      (p.2.2 - p.2.1) • deriv (fun v => T.comp p.1 (v + p.2.1)) ((p.2.2 - p.2.1) * u) :=
    deriv_comp_mul_left (p.2.2 - p.2.1) (fun v => T.comp p.1 (v + p.2.1)) u
  rw [h0, h1, deriv_comp_add_const]

/-- The curve of a piece, moved up again, is the component. -/
theorem pieceCurve_add (T : TangleB a c) (z₀ : ℝ) (p : (Fin a ⊕ Fin c) × ℝ × ℝ) (u : ℝ) :
    T.pieceCurve z₀ p u + (0, 0, z₀) = T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1) := by
  rw [pieceCurve, add_assoc]
  simp

/-- The coordinates of the curve of a piece. -/
theorem pieceCurve_apply (T : TangleB a c) (z₀ : ℝ) (p : (Fin a ⊕ Fin c) × ℝ × ℝ) (u : ℝ) :
    T.pieceCurve z₀ p u = ((T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1)).1,
      (T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1)).2.1,
      (T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1)).2.2 - z₀) :=
  Prod.ext (add_zero _) (Prod.ext (add_zero _) (sub_eq_add_neg _ _).symm)

/-- The curve of a piece is regular on `[0, 1]`. -/
theorem IsPiece.deriv_pieceCurve_ne_zero {T : TangleB a c} {z₀ z₁ : ℝ}
    {p : (Fin a ⊕ Fin c) × ℝ × ℝ} (hp : T.IsPiece z₀ z₁ p) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (T.pieceCurve z₀ p) u ≠ 0 := by
  rw [T.deriv_pieceCurve]
  exact smul_ne_zero (sub_pos.2 hp.1.1).ne' (T.comp_deriv_ne_zero_of_mem_familyDomain
    (hp.mem_familyDomain (affine_mem_Icc hp.1.1 hu)))

/-- The interior points of the curve of a piece lie in the open box between the levels. -/
theorem IsPiece.pieceCurve_mem_openBox {T : TangleB a c} {z₀ z₁ : ℝ}
    {p : (Fin a ⊕ Fin c) × ℝ × ℝ} (hp : T.IsPiece z₀ z₁ p) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    T.pieceCurve z₀ p u ∈ openBox T.width (z₁ - z₀) := by
  have hτ := affine_mem_Ioo hp.1.1 hu
  have hin := hp.1.2.2.2 _ hτ
  have hbox : T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1) ∈ openBox T.width T.height := by
    obtain ⟨κ, s, t⟩ := p
    rcases κ with i | j
    · exact T.arc_mem_openBox i _ ⟨lt_of_le_of_lt hp.2.1 hτ.1, lt_of_lt_of_le hτ.2 (hp.2.2.2 rfl)⟩
    · exact T.circle_mem_openBox j _
  rw [T.pieceCurve_apply]
  exact ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, by linarith [hin.1], by linarith [hin.2]⟩

/-- The end points of the curve of a piece lie on the end lines of the box between the
levels. -/
theorem IsPiece.pieceCurve_mem_endLines {T : TangleB a c} {z₀ z₁ : ℝ} (hv₀ : T.IsVerticalAt z₀)
    (hv₁ : T.IsVerticalAt z₁) {p : (Fin a ⊕ Fin c) × ℝ × ℝ} (hp : T.IsPiece z₀ z₁ p) {u : ℝ}
    (hu : u = 0 ∨ u = 1) : T.pieceCurve z₀ p u ∈ endLines T.width (z₁ - z₀) := by
  obtain ⟨τ, hτ, e, hlev⟩ : ∃ τ ∈ Icc p.2.1 p.2.2, (p.2.2 - p.2.1) * u + p.2.1 = τ ∧
      ((T.comp p.1 τ).2.2 = z₀ ∨ (T.comp p.1 τ).2.2 = z₁) := by
    rcases hu with rfl | rfl
    · exact ⟨p.2.1, ⟨le_rfl, hp.1.1.le⟩, by ring, hp.1.2.1⟩
    · exact ⟨p.2.2, ⟨hp.1.1.le, le_rfl⟩, by ring, hp.1.2.2.1⟩
  have hdom := hp.mem_familyDomain hτ
  have hx := T.comp_fst_mem_Ioo hdom
  have hy := (IsVerticalAt.of_comp_of_or hv₀ hv₁ hdom hlev).1
  rw [T.pieceCurve_apply, e]
  refine ⟨hx.1, hx.2, hy, ?_⟩
  rcases hlev with e' | e'
  · exact Or.inl (by rw [e', sub_self])
  · exact Or.inr (by rw [e'])

/-- Two curves of pieces meet only if the pieces are the same, and then at the same
parameter. -/
theorem IsPiece.eq_of_pieceCurve_eq {T : TangleB a c} {z₀ z₁ : ℝ} (hv₀ : T.IsVerticalAt z₀)
    (hv₁ : T.IsVerticalAt z₁) {p p' : (Fin a ⊕ Fin c) × ℝ × ℝ} (hp : T.IsPiece z₀ z₁ p)
    (hp' : T.IsPiece z₀ z₁ p') {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (e : T.pieceCurve z₀ p u = T.pieceCurve z₀ p' u') : p = p' ∧ u = u' := by
  obtain ⟨rfl, eτ⟩ := IsPiece.eq_of_comp_eq hv₀ hv₁ hp hp' (affine_mem_Icc hp.1.1 hu)
    (affine_mem_Icc hp'.1.1 hu') (add_right_cancel e)
  exact ⟨rfl, mul_left_cancel₀ (sub_pos.2 hp.1.1).ne' (add_right_cancel eτ)⟩

/-- The curve of a piece does not meet a closed curve that stays strictly between the
levels. -/
theorem IsPiece.pieceCurve_ne_circle {T : TangleB a c} {z₀ z₁ : ℝ}
    {p : (Fin a ⊕ Fin c) × ℝ × ℝ} (hp : T.IsPiece z₀ z₁ p) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {j : Fin c} (hj : ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁) (u' : ℝ) :
    T.pieceCurve z₀ p u ≠ T.circle j u' + (0, 0, -z₀) := by
  intro e
  have e' : T.comp p.1 ((p.2.2 - p.2.1) * u + p.2.1) = T.circle j u' := add_right_cancel e
  have hdom := hp.mem_familyDomain (affine_mem_Icc hp.1.1 hu)
  obtain ⟨κ, s, t⟩ := p
  rcases κ with i | j₀
  · exact T.arc_ne_circle i j _ hdom u' e'
  · obtain ⟨rfl, -⟩ := T.circle_eq_imp e'
    exact notMem_Ioo_of_eq_or_eq hp.1.2.1 (hj s)

variable {a' c' : ℕ}

/-! ### Tangles that are vertical at a level -/

/-- Near a height where a tangle is vertical, the points of its oriented image lie in the plane
`y = 0` and have vertical directions. -/
theorem IsVerticalAt.exists_forall_orientedCarrier {T : TangleB a c} {ζ : ℝ}
    (h : T.IsVerticalAt ζ) :
    ∃ δ > 0, ∀ q ∈ T.orientedCarrier, |q.1.2.2 - ζ| < δ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 := by
  obtain ⟨δ, hδ, H⟩ := h
  have key : ∀ (p u : ℝ × ℝ × ℝ) (k : ℝ), (p, u) ∈ T.jets → |p.2.2 - ζ| < δ →
      p.2.1 = 0 ∧ (k • u).1 = 0 ∧ (k • u).2.1 = 0 := by
    intro p u k hj hlt
    obtain ⟨h1, h2, h3⟩ := H (p, u) hj hlt
    refine ⟨h1, ?_, ?_⟩
    · show k * u.1 = 0
      rw [h2, mul_zero]
    · show k * u.2.1 = 0
      rw [h3, mul_zero]
  refine ⟨δ, hδ, fun q hq hlt => ?_⟩
  rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
  · exact key _ _ k (Or.inl ⟨i, t, ht, rfl⟩) hlt
  · exact key _ _ k (Or.inr ⟨j, t, rfl⟩) hlt

/-- A tangle with vertical ends is vertical near its bottom face and near its top face. -/
theorem HasVerticalEnds.isVerticalAt {T : TangleB a c} (hv : T.HasVerticalEnds) {z₀ : ℝ}
    (hz₀ : z₀ = 0 ∨ z₀ = T.height) : T.IsVerticalAt z₀ := by
  obtain ⟨δ, hδ, H⟩ := hv.exists_collar hz₀
  refine ⟨δ, hδ, fun j hj hlt => ?_⟩
  have h := H j (T.jets_subset_orientedCarrier hj) hlt
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- A tangle that is vertical near its bottom face and near its top face has vertical ends. -/
theorem hasVerticalEnds_of_isVerticalAt {S : TangleB a c} (h0 : S.IsVerticalAt 0)
    (h1 : S.IsVerticalAt S.height) : S.HasVerticalEnds := by
  intro i
  obtain ⟨δ₀, hδ₀, H₀⟩ := h0
  obtain ⟨δ₁, hδ₁, H₁⟩ := h1
  have hc : Continuous fun t => (S.arc i t).2.2 := (S.contDiff_comp_height (Sum.inl i)).continuous
  have key : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ᶠ t in 𝓝 e, t ∈ Icc (0 : ℝ) 1 →
      (deriv (S.arc i) t).1 = 0 ∧ (deriv (S.arc i) t).2.1 = 0 := by
    intro e he
    have hm : S.arc i e ∈ endLines S.width S.height := by
      rcases he with rfl | rfl
      · exact S.arc_zero_mem i
      · exact S.arc_one_mem i
    rcases hm.2.2.2 with hz | hz
    · have hev : ∀ᶠ t in 𝓝 e, |(S.arc i t).2.2 - 0| < δ₀ := by
        have h2 := (hc.tendsto e).eventually (Metric.ball_mem_nhds _ hδ₀)
        filter_upwards [h2] with t ht
        rw [Real.dist_eq, hz] at ht
        exact ht
      filter_upwards [hev] with t ht htI
      have h3 := H₀ _ (Or.inl ⟨i, t, htI, rfl⟩) ht
      exact ⟨h3.2.1, h3.2.2⟩
    · have hev : ∀ᶠ t in 𝓝 e, |(S.arc i t).2.2 - S.height| < δ₁ := by
        have h2 := (hc.tendsto e).eventually (Metric.ball_mem_nhds _ hδ₁)
        filter_upwards [h2] with t ht
        rw [Real.dist_eq, hz] at ht
        exact ht
      filter_upwards [hev] with t ht htI
      have h3 := H₁ _ (Or.inl ⟨i, t, htI, rfl⟩) ht
      exact ⟨h3.2.1, h3.2.2⟩
  obtain ⟨ε₀, hε₀, hsub₀⟩ := Metric.eventually_nhds_iff.1 (key 0 (Or.inl rfl))
  obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.eventually_nhds_iff.1 (key 1 (Or.inr rfl))
  have hmin : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  refine ⟨min (min ε₀ ε₁ / 2) (1 / 2), lt_min (half_pos hmin) (by norm_num), ?_⟩
  have hle1 : min (min ε₀ ε₁ / 2) (1 / 2) ≤ min ε₀ ε₁ / 2 := min_le_left _ _
  have hle2 : min (min ε₀ ε₁ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hle3 : min ε₀ ε₁ ≤ ε₀ := min_le_left _ _
  have hle4 : min ε₀ ε₁ ≤ ε₁ := min_le_right _ _
  rintro t (ht | ht)
  · refine hsub₀ ?_ ⟨ht.1, by linarith [ht.2]⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  · refine hsub₁ ?_ ⟨by linarith [ht.1], ht.2⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1]

/-- A tangle whose oriented image, moved up by `d`, lies in that of `T` is vertical near `ζ` if
`T` is vertical near `ζ + d`. -/
theorem isVerticalAt_of_forall_mem_orientedCarrier {T : TangleB a c} {S : TangleB a' c'}
    {d ζ : ℝ} (hoc : ∀ p v, (p, v) ∈ S.orientedCarrier → (p + (0, 0, d), v) ∈ T.orientedCarrier)
    (h : T.IsVerticalAt (ζ + d)) : S.IsVerticalAt ζ := by
  obtain ⟨δ, hδ, H⟩ := h.exists_forall_orientedCarrier
  refine ⟨δ, hδ, fun j hj hlt => ?_⟩
  have hm := hoc j.1 j.2 (S.jets_subset_orientedCarrier hj)
  have h3 := H _ hm (by
    show |j.1.2.2 + d - (ζ + d)| < δ
    rwa [add_sub_add_right_eq_sub])
  refine ⟨?_, h3.2.1, h3.2.2⟩
  have h4 : j.1.2.1 + 0 = 0 := h3.1
  rwa [add_zero] at h4

/-- The window of a tangle between two heights reads the word of the part of the tangle
between these heights. -/
theorem IsWordIn.isMorseWord_of_slab {T : TangleB a c} {S : TangleB a' c'} {z₀ z₁ : ℝ}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width z₀ z₁ [] w) (h0 : 0 ≤ z₀)
    (h1 : z₁ ≤ T.height) (hw : S.width = T.width) (hh : S.height = z₁ - z₀)
    (hoc : ∀ p v, (p, v) ∈ S.orientedCarrier ↔
      (p + (0, 0, z₀), v) ∈ T.orientedCarrier ∧ p.2.2 ∈ Icc 0 (z₁ - z₀)) :
    S.IsMorseWord w := by
  have hup : ∀ x : ℝ × ℝ × ℝ, x + (0, 0, -z₀) + (0, 0, z₀) = x := fun x => by
    rw [add_assoc]
    simp
  have key := h.of_orientedCarrier (S := S) (d := -z₀) h0 h1 (fun p v hp0 hp1 => by
    rw [hoc, hup]
    constructor
    · intro hq
      refine ⟨hq, ?_, ?_⟩
      · show 0 ≤ p.2.2 + -z₀
        linarith
      · show p.2.2 + -z₀ ≤ z₁ - z₀
        linarith
    · exact fun hq => hq.1)
  rw [add_neg_cancel, ← sub_eq_add_neg] at key
  unfold IsMorseWord
  rw [hw, hh]
  exact key

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-! ### The framings of the components -/

/-- The framings of the components of a framed tangle: those of the arcs, then those of the
closed curves. -/
def compFrame (T : FramedTangleB a c) : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim T.arcFrame T.circleFrame

/-- The framings of the components are smooth. -/
theorem compFrame_contDiff (T : FramedTangleB a c) (κ : Fin a ⊕ Fin c) :
    ContDiff ℝ ∞ (T.compFrame κ) := by
  rcases κ with i | j
  · exact T.arcFrame_contDiff i
  · exact T.circleFrame_contDiff j

/-- The framing of a component is nowhere tangent on the domain of the component. -/
theorem compFrame_not_tangent (T : FramedTangleB a c) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ TangleB.familyDomain κ) (k : ℝ) :
    T.compFrame κ t ≠ k • deriv (T.toTangleB.comp κ) t := by
  rcases κ with i | j
  · exact T.arcFrame_not_tangent i t ht k
  · exact T.circleFrame_not_tangent j t k

/-- The framing of a component is the same at parameters that differ by an integer, which is
zero for an arc. -/
theorem compFrame_sub_int (T : FramedTangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) {n : ℤ}
    (hn : κ.isLeft = true → n = 0) : T.compFrame κ (t - n) = T.compFrame κ t := by
  rcases κ with i | j
  · rw [hn rfl, Int.cast_zero, sub_zero]
  · have h := (T.circleFrame_periodic j).sub_int_mul_eq (x := t) n
    rw [mul_one] at h
    exact h

/-- The framing of a framed tangle in terms of its components. -/
theorem mem_framing_iff_comp (T : FramedTangleB a c) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ T.framing ↔ ∃ κ, ∃ t ∈ TangleB.familyDomain (a := a) (c := c) κ,
      q = (T.toTangleB.comp κ t, T.compFrame κ t) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨Sum.inl i, t, ht, rfl⟩
    · exact ⟨Sum.inr j, t, mem_univ t, rfl⟩
  · rintro ⟨i | j, t, ht, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

/-- At a point of a component at a height where the framing is flat, the framing vector is
`(0, -1, 0)`. -/
theorem IsFlatAt.compFrame_eq {T : FramedTangleB a c} {ζ : ℝ} (hf : T.IsFlatAt ζ)
    {κ : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ TangleB.familyDomain κ)
    (hz : (T.toTangleB.comp κ t).2.2 = ζ) : T.compFrame κ t = (0, -1, 0) := by
  obtain ⟨δ, hδ, H⟩ := hf
  exact H _ (T.mem_framing_iff_comp.2 ⟨κ, t, ht, rfl⟩) (by simpa [hz] using hδ)

/-- The framing along the curve of the piece `(κ, s, t)`. -/
def pieceFrame (T : FramedTangleB a c) (p : (Fin a ⊕ Fin c) × ℝ × ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun u => T.compFrame p.1 ((p.2.2 - p.2.1) * u + p.2.1)

/-- The framing along the curve of a piece is smooth. -/
theorem pieceFrame_contDiff (T : FramedTangleB a c) (p : (Fin a ⊕ Fin c) × ℝ × ℝ) :
    ContDiff ℝ ∞ (T.pieceFrame p) :=
  (T.compFrame_contDiff p.1).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- The framing along the curve of a piece is nowhere tangent to the curve. -/
theorem pieceFrame_not_tangent (T : FramedTangleB a c) {z₀ z₁ : ℝ}
    {p : (Fin a ⊕ Fin c) × ℝ × ℝ} (hp : T.toTangleB.IsPiece z₀ z₁ p) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (k : ℝ) :
    T.pieceFrame p u ≠ k • deriv (T.toTangleB.pieceCurve z₀ p) u := by
  rw [T.toTangleB.deriv_pieceCurve, smul_smul]
  exact T.compFrame_not_tangent (hp.mem_familyDomain (TangleB.affine_mem_Icc hp.1.1 hu)) _

/-- The framing at the end points of the curve of a piece between two levels where the framing
is flat is `(0, -1, 0)`. -/
theorem pieceFrame_end (T : FramedTangleB a c) {z₀ z₁ : ℝ} (hf₀ : T.IsFlatAt z₀)
    (hf₁ : T.IsFlatAt z₁) {p : (Fin a ⊕ Fin c) × ℝ × ℝ} (hp : T.toTangleB.IsPiece z₀ z₁ p)
    {u : ℝ} (hu : u = 0 ∨ u = 1) : T.pieceFrame p u = (0, -1, 0) := by
  obtain ⟨τ, hτ, e, hlev⟩ : ∃ τ ∈ Icc p.2.1 p.2.2, (p.2.2 - p.2.1) * u + p.2.1 = τ ∧
      ((T.toTangleB.comp p.1 τ).2.2 = z₀ ∨ (T.toTangleB.comp p.1 τ).2.2 = z₁) := by
    rcases hu with rfl | rfl
    · exact ⟨p.2.1, ⟨le_rfl, hp.1.1.le⟩, by ring, hp.1.2.1⟩
    · exact ⟨p.2.2, ⟨hp.1.1.le, le_rfl⟩, by ring, hp.1.2.2.1⟩
  have hdom := hp.mem_familyDomain hτ
  rw [pieceFrame, e]
  rcases hlev with e' | e'
  · exact hf₀.compFrame_eq hdom e'
  · exact hf₁.compFrame_eq hdom e'

/-! ### The part of a framed tangle between two levels -/

/-- The pieces of a framed tangle between two levels where it is vertical and flat, and its
closed curves strictly between the levels, are the components of a framed tangle in the box
between the levels. -/
theorem exists_slab_aux {T : FramedTangleB a c} {z₀ z₁ : ℝ} (h01 : z₀ < z₁)
    (hv₀ : T.toTangleB.IsVerticalAt z₀) (hv₁ : T.toTangleB.IsVerticalAt z₁)
    (hf₀ : T.IsFlatAt z₀) (hf₁ : T.IsFlatAt z₁) :
    ∃ (a' c' : ℕ) (S : FramedTangleB a' c') (e : Fin a' ≃ {p // T.toTangleB.IsPiece z₀ z₁ p})
      (f : Fin c' ≃ {j : Fin c // ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁}),
      S.width = T.width ∧ S.height = z₁ - z₀ ∧
      (∀ n, S.arc n = T.toTangleB.pieceCurve z₀ (e n)) ∧
      (∀ n, S.arcFrame n = T.pieceFrame (e n)) ∧
      (∀ m, S.circle m = fun u => T.circle (f m) u + (0, 0, -z₀)) ∧
      ∀ m, S.circleFrame m = T.circleFrame (f m) := by
  have : Finite {p // T.toTangleB.IsPiece z₀ z₁ p} :=
    (TangleB.finite_setOf_isPiece hv₀ hv₁).to_subtype
  obtain ⟨e, he⟩ : ∃ e : Fin (Nat.card {p // T.toTangleB.IsPiece z₀ z₁ p}) ≃
      {p // T.toTangleB.IsPiece z₀ z₁ p}, e = (Finite.equivFin _).symm := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin (Nat.card {j : Fin c // ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁}) ≃
      {j : Fin c // ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁}, f = (Finite.equivFin _).symm :=
    ⟨_, rfl⟩
  refine ⟨_, _,
    { width := T.width
      height := z₁ - z₀
      width_pos := T.width_pos
      height_pos := sub_pos.2 h01
      arc := fun n => T.toTangleB.pieceCurve z₀ (e n)
      circle := fun m u => T.circle (f m) u + (0, 0, -z₀)
      arc_contDiff := fun n => T.toTangleB.pieceCurve_contDiff z₀ _
      circle_contDiff := fun m => (T.circle_contDiff (f m)).add contDiff_const
      circle_periodic := fun m u => by
        show T.circle (f m) (u + 1) + (0, 0, -z₀) = T.circle (f m) u + (0, 0, -z₀)
        rw [T.circle_periodic (f m) u]
      arc_deriv_ne_zero := fun n u hu => (e n).2.deriv_pieceCurve_ne_zero hu
      circle_deriv_ne_zero := fun m u => by
        rw [deriv_add_const]
        exact T.circle_deriv_ne_zero (f m) u
      arc_injective := fun n n' u hu u' hu' h => by
        obtain ⟨h1, h2⟩ := TangleB.IsPiece.eq_of_pieceCurve_eq hv₀ hv₁ (e n).2 (e n').2 hu hu' h
        exact ⟨e.injective (Subtype.ext h1), h2⟩
      circle_injective := fun m m' u hu u' hu' h => by
        obtain ⟨h1, h2⟩ := T.circle_injective (f m) (f m') u hu u' hu' (add_right_cancel h)
        exact ⟨f.injective (Subtype.ext h1), h2⟩
      arc_ne_circle := fun n m u hu u' => (e n).2.pieceCurve_ne_circle hu (f m).2 u'
      arc_mem_openBox := fun n u hu => (e n).2.pieceCurve_mem_openBox hu
      circle_mem_openBox := fun m u => by
        have hb := T.circle_mem_openBox (f m) u
        have hj := (f m).2 u
        exact ⟨by simpa using hb.1, by simpa using hb.2.1, by simpa using hb.2.2.1,
          by simpa using hb.2.2.2.1, by simpa using hj.1,
          by simpa [sub_eq_add_neg] using hj.2⟩
      arc_zero_mem := fun n =>
        TangleB.IsPiece.pieceCurve_mem_endLines hv₀ hv₁ (e n).2 (Or.inl rfl)
      arc_one_mem := fun n =>
        TangleB.IsPiece.pieceCurve_mem_endLines hv₀ hv₁ (e n).2 (Or.inr rfl)
      arcFrame := fun n => T.pieceFrame (e n)
      circleFrame := fun m => T.circleFrame (f m)
      arcFrame_not_tangent := fun n u hu k => T.pieceFrame_not_tangent (e n).2 hu k
      arcFrame_zero := fun n => T.pieceFrame_end hf₀ hf₁ (e n).2 (Or.inl rfl)
      arcFrame_one := fun n => T.pieceFrame_end hf₀ hf₁ (e n).2 (Or.inr rfl)
      arcFrame_contDiff := fun n => T.pieceFrame_contDiff _
      circleFrame_not_tangent := fun m u k => by
        rw [deriv_add_const]
        exact T.circleFrame_not_tangent (f m) u k
      circleFrame_periodic := fun m => T.circleFrame_periodic (f m)
      circleFrame_contDiff := fun m => T.circleFrame_contDiff (f m) },
    e, f, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩


/-- **The part of a framed tangle between two levels, with its pieces.**  If a framed tangle is
vertical and flat near the heights `z₀ < z₁`, its part between these heights, moved down by
`z₀`, is a framed tangle in the box of height `z₁ - z₀`: its arcs are the curves of the pieces
of the tangle between the two levels, with the framings along them, its closed curves are the
closed curves of the tangle strictly between the levels, and its oriented image and its framing
are those of the tangle at the heights from `z₀` to `z₁`. -/
theorem exists_slab_pieces {T : FramedTangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀) (h01 : z₀ < z₁)
    (h1 : z₁ ≤ T.height) (hv₀ : T.toTangleB.IsVerticalAt z₀) (hv₁ : T.toTangleB.IsVerticalAt z₁)
    (hf₀ : T.IsFlatAt z₀) (hf₁ : T.IsFlatAt z₁) :
    ∃ (a' c' : ℕ) (S : FramedTangleB a' c') (e : Fin a' ≃ {p // T.toTangleB.IsPiece z₀ z₁ p})
      (f : Fin c' ≃ {j : Fin c // ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁}),
      (∀ n, S.arc n = T.toTangleB.pieceCurve z₀ (e n)) ∧
      (∀ n, S.arcFrame n = T.pieceFrame (e n)) ∧
      (∀ m, S.circle m = fun u => T.circle (f m) u + (0, 0, -z₀)) ∧
      (∀ m, S.circleFrame m = T.circleFrame (f m)) ∧
      S.width = T.width ∧ S.height = z₁ - z₀ ∧
      (∀ p v, (p, v) ∈ S.toTangleB.orientedCarrier ↔
        (p + (0, 0, z₀), v) ∈ T.toTangleB.orientedCarrier ∧ p.2.2 ∈ Icc 0 (z₁ - z₀)) ∧
      ∀ p ν, (p, ν) ∈ S.framing ↔ (p + (0, 0, z₀), ν) ∈ T.framing ∧ p.2.2 ∈ Icc 0 (z₁ - z₀) := by
  obtain ⟨a', c', S, e, f, hw, hh, harc, hframe, hcirc, hcframe⟩ :=
    exists_slab_aux h01 hv₀ hv₁ hf₀ hf₁
  have hup : ∀ x : ℝ × ℝ × ℝ, x + (0, 0, -z₀) + (0, 0, z₀) = x := fun x => by
    rw [add_assoc]
    simp
  have hdown : ∀ x : ℝ × ℝ × ℝ, x + (0, 0, z₀) + (0, 0, -z₀) = x := fun x => by
    rw [add_assoc]
    simp
  -- the arcs of the part
  have key_arc : ∀ (n : Fin a') (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      ∃ τ ∈ TangleB.familyDomain (e n).1.1, ∃ r : ℝ, 0 < r ∧
        S.arc n u + (0, 0, z₀) = T.toTangleB.comp (e n).1.1 τ ∧
        deriv (S.arc n) u = r • deriv (T.toTangleB.comp (e n).1.1) τ ∧
        S.arcFrame n u = T.compFrame (e n).1.1 τ ∧ (S.arc n u).2.2 ∈ Icc 0 (z₁ - z₀) := by
    intro n u hu
    have hp := (e n).2
    have hτ := TangleB.affine_mem_Icc hp.1.1 hu
    have hz := hp.1.mem_Icc h01.le hτ
    refine ⟨_, hp.mem_familyDomain hτ, _, sub_pos.2 hp.1.1, ?_, ?_, ?_, ?_⟩
    · rw [harc, TangleB.pieceCurve_add]
    · rw [harc, TangleB.deriv_pieceCurve]
    · rw [hframe]
      rfl
    · rw [harc, TangleB.pieceCurve_apply]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- the closed curves of the part
  have key_circ : ∀ (m : Fin c') (u : ℝ), S.circle m u + (0, 0, z₀) = T.circle (f m) u ∧
      deriv (S.circle m) u = deriv (T.circle (f m)) u ∧
      (S.circle m u).2.2 ∈ Icc 0 (z₁ - z₀) := by
    intro m u
    have hj := (f m).2 u
    refine ⟨?_, ?_, ?_⟩
    · rw [hcirc, hup]
    · rw [hcirc, deriv_add_const]
    · rw [hcirc]
      show (T.circle (f m) u).2.2 + -z₀ ∈ Icc 0 (z₁ - z₀)
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  -- every point of the tangle between the levels lies on the part
  have key_rev : ∀ (κ : Fin a ⊕ Fin c) (τ : ℝ), τ ∈ TangleB.familyDomain κ →
      (T.toTangleB.comp κ τ).2.2 ∈ Icc z₀ z₁ →
      (∃ n, ∃ u ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        S.arc n u = T.toTangleB.comp κ τ + (0, 0, -z₀) ∧
        deriv (S.arc n) u = r • deriv (T.toTangleB.comp κ) τ ∧
        S.arcFrame n u = T.compFrame κ τ) ∨
      ∃ m u, S.circle m u = T.toTangleB.comp κ τ + (0, 0, -z₀) ∧
        deriv (S.circle m) u = deriv (T.toTangleB.comp κ) τ ∧
        S.circleFrame m u = T.compFrame κ τ := by
    intro κ τ hτ hz
    rcases TangleB.exists_isPiece_of_mem_Icc h0 h01 h1 hv₀ hv₁ hτ hz with
      ⟨j, rfl, hj⟩ | ⟨s, t, n, hp, hn, hmem⟩
    · refine Or.inr ⟨f.symm ⟨j, hj⟩, τ, ?_, ?_, ?_⟩
      · rw [hcirc, Equiv.apply_symm_apply]
        rfl
      · rw [hcirc, Equiv.apply_symm_apply, deriv_add_const]
        rfl
      · rw [hcframe, Equiv.apply_symm_apply]
        rfl
    · have hpos : 0 < t - s := sub_pos.2 hp.1.1
      have hpar : (t - s) * ((τ - n - s) / (t - s)) + s = τ - n := by
        field_simp
        ring
      refine Or.inl ⟨e.symm ⟨(κ, s, t), hp⟩, (τ - n - s) / (t - s),
        ⟨div_nonneg (by linarith [hmem.1]) hpos.le, (div_le_one hpos).2 (by linarith [hmem.2])⟩,
        t - s, hpos, ?_, ?_, ?_⟩
      · rw [harc, Equiv.apply_symm_apply]
        show T.toTangleB.comp κ ((t - s) * ((τ - n - s) / (t - s)) + s) + (0, 0, -z₀) = _
        rw [hpar, (T.toTangleB.comp_sub_int κ τ hn).1]
      · rw [harc, Equiv.apply_symm_apply, TangleB.deriv_pieceCurve]
        show (t - s) • deriv (T.toTangleB.comp κ) ((t - s) * ((τ - n - s) / (t - s)) + s) = _
        rw [hpar, (T.toTangleB.comp_sub_int κ τ hn).2]
      · rw [hframe, Equiv.apply_symm_apply]
        show T.compFrame κ ((t - s) * ((τ - n - s) / (t - s)) + s) = _
        rw [hpar, T.compFrame_sub_int κ τ hn]
  refine ⟨a', c', S, e, f, harc, hframe, hcirc, hcframe, hw, hh, fun p v => ⟨?_, ?_⟩,
    fun p ν => ⟨?_, ?_⟩⟩
  · rintro (⟨n, u, hu, k, hk, hq⟩ | ⟨m, u, k, hk, hq⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨τ, hτ, r, hr, e1, e2, -, e4⟩ := key_arc n u hu
      refine ⟨?_, e4⟩
      rw [e1, e2, smul_smul]
      exact T.toTangleB.mem_orientedCarrier_iff_comp.2 ⟨_, τ, hτ, k * r, mul_pos hk hr, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨e1, e2, e3⟩ := key_circ m u
      refine ⟨?_, e3⟩
      rw [e1, e2]
      exact T.toTangleB.mem_orientedCarrier_circle _ u hk
  · rintro ⟨hq, hz⟩
    obtain ⟨κ, τ, hτ, k, hk, hq'⟩ := T.toTangleB.mem_orientedCarrier_iff_comp.1 hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj hq'
    have hp_eq : p = T.toTangleB.comp κ τ + (0, 0, -z₀) := by rw [← e1, hdown]
    have hz' : (T.toTangleB.comp κ τ).2.2 ∈ Icc z₀ z₁ := by
      rw [← e1]
      show z₀ ≤ p.2.2 + z₀ ∧ p.2.2 + z₀ ≤ z₁
      constructor <;> linarith [hz.1, hz.2]
    rcases key_rev κ τ hτ hz' with ⟨n, u, hu, r, hr, e3, e4, -⟩ | ⟨m, u, e3, e4, -⟩
    · refine Or.inl ⟨n, u, hu, k / r, div_pos hk hr, ?_⟩
      rw [e3, e4, smul_smul, div_mul_cancel₀ k hr.ne', ← hp_eq, ← e2]
    · refine Or.inr ⟨m, u, k, hk, ?_⟩
      rw [e3, e4, ← hp_eq, ← e2]
  · rintro (⟨n, u, hu, hq⟩ | ⟨m, u, hq⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨τ, hτ, r, hr, e1, -, e3, e4⟩ := key_arc n u hu
      refine ⟨?_, e4⟩
      rw [e1, e3]
      exact T.mem_framing_iff_comp.2 ⟨_, τ, hτ, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨e1, -, e3⟩ := key_circ m u
      refine ⟨?_, e3⟩
      rw [e1, hcframe]
      exact Or.inr ⟨_, u, rfl⟩
  · rintro ⟨hq, hz⟩
    obtain ⟨κ, τ, hτ, hq'⟩ := T.mem_framing_iff_comp.1 hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj hq'
    have hp_eq : p = T.toTangleB.comp κ τ + (0, 0, -z₀) := by rw [← e1, hdown]
    have hz' : (T.toTangleB.comp κ τ).2.2 ∈ Icc z₀ z₁ := by
      rw [← e1]
      show z₀ ≤ p.2.2 + z₀ ∧ p.2.2 + z₀ ≤ z₁
      constructor <;> linarith [hz.1, hz.2]
    rcases key_rev κ τ hτ hz' with ⟨n, u, hu, r, hr, e3, -, e5⟩ | ⟨m, u, e3, -, e5⟩
    · refine Or.inl ⟨n, u, hu, ?_⟩
      rw [e3, e5, ← hp_eq, ← e2]
    · refine Or.inr ⟨m, u, ?_⟩
      rw [e3, e5, ← hp_eq, ← e2]

/-- **The part of a framed tangle between two levels.**  If a framed tangle is vertical and
flat near the heights `z₀ < z₁`, its part between these heights, moved down by `z₀`, is a framed
tangle in the box of height `z₁ - z₀`: the oriented image and the framing of the part are those
of the tangle at the heights from `z₀` to `z₁`. -/
theorem exists_slab {T : FramedTangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀) (h01 : z₀ < z₁)
    (h1 : z₁ ≤ T.height) (hv₀ : T.toTangleB.IsVerticalAt z₀) (hv₁ : T.toTangleB.IsVerticalAt z₁)
    (hf₀ : T.IsFlatAt z₀) (hf₁ : T.IsFlatAt z₁) :
    ∃ (a' c' : ℕ) (S : FramedTangleB a' c'), S.width = T.width ∧ S.height = z₁ - z₀ ∧
      (∀ p v, (p, v) ∈ S.toTangleB.orientedCarrier ↔
        (p + (0, 0, z₀), v) ∈ T.toTangleB.orientedCarrier ∧ p.2.2 ∈ Icc 0 (z₁ - z₀)) ∧
      ∀ p ν, (p, ν) ∈ S.framing ↔ (p + (0, 0, z₀), ν) ∈ T.framing ∧ p.2.2 ∈ Icc 0 (z₁ - z₀) := by
  obtain ⟨a', c', S, -, -, -, -, -, -, h⟩ := exists_slab_pieces h0 h01 h1 hv₀ hv₁ hf₀ hf₁
  exact ⟨a', c', S, h⟩

variable {a' c' : ℕ}

/-- A framed tangle whose framing, moved up by `d`, lies in that of `T` is flat near `ζ` if `T`
is flat near `ζ + d`. -/
theorem isFlatAt_of_forall_mem_framing {T : FramedTangleB a c} {S : FramedTangleB a' c'}
    {d ζ : ℝ} (hfr : ∀ p ν, (p, ν) ∈ S.framing → (p + (0, 0, d), ν) ∈ T.framing)
    (h : T.IsFlatAt (ζ + d)) : S.IsFlatAt ζ := by
  obtain ⟨δ, hδ, H⟩ := h
  exact ⟨δ, hδ, fun q hq hlt => H (q.1 + (0, 0, d), q.2) (hfr q.1 q.2 hq) (by
    show |q.1.2.2 + d - (ζ + d)| < δ
    rwa [add_sub_add_right_eq_sub])⟩

/-- A framed tangle whose framing, moved up by `d`, lies in that of a tangle with the
blackboard framing has the blackboard framing. -/
theorem isBlackboard_of_forall_mem_framing {T : FramedTangleB a c} {S : FramedTangleB a' c'}
    {d : ℝ} (hfr : ∀ p ν, (p, ν) ∈ S.framing → (p + (0, 0, d), ν) ∈ T.framing)
    (h : T.IsBlackboard) : S.IsBlackboard := by
  have key : ∀ q ∈ T.framing, q.2 = (0, -1, 0) := by
    rintro q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact h.1 i t ht
    · exact h.2 j t
  exact ⟨fun i t ht => key _ (hfr _ _ (Or.inl ⟨i, t, ht, rfl⟩)),
    fun j t => key _ (hfr _ _ (Or.inr ⟨j, t, rfl⟩))⟩

/-- A set of points with vectors at heights from `0` to `H` is the union of its part below the
height `ζ` and of its part above `ζ`, the latter being given moved down by `ζ`. -/
theorem eq_union_image_of_slabs {A A₁ A₂ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {ζ H : ℝ}
    (hA : ∀ q ∈ A, q.1.2.2 ∈ Icc 0 H)
    (h₂ : ∀ p v, (p, v) ∈ A₂ ↔ (p + (0, 0, 0), v) ∈ A ∧ p.2.2 ∈ Icc 0 (ζ - 0))
    (h₁ : ∀ p v, (p, v) ∈ A₁ ↔ (p + (0, 0, ζ), v) ∈ A ∧ p.2.2 ∈ Icc 0 (H - ζ)) :
    A = A₂ ∪ (fun q => (q.1 + (0, 0, ζ), q.2)) '' A₁ := by
  have hz : ∀ p : ℝ × ℝ × ℝ, p + (0, 0, 0) = p := fun p => by simp
  have hup : ∀ x : ℝ × ℝ × ℝ, x + (0, 0, -ζ) + (0, 0, ζ) = x := fun x => by
    rw [add_assoc]
    simp
  ext ⟨p, v⟩
  constructor
  · intro hq
    have hh := hA _ hq
    rcases le_total p.2.2 ζ with hle | hge
    · exact Or.inl ((h₂ p v).2 ⟨by rw [hz]; exact hq, hh.1, by rw [sub_zero]; exact hle⟩)
    · refine Or.inr ⟨(p + (0, 0, -ζ), v), (h₁ _ v).2 ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hup]
        exact hq
      · show 0 ≤ p.2.2 + -ζ
        linarith
      · show p.2.2 + -ζ ≤ H - ζ
        linarith [hh.2]
      · show (p + (0, 0, -ζ) + (0, 0, ζ), v) = (p, v)
        rw [hup]
  · rintro (hq | ⟨⟨p', v'⟩, hq, e⟩)
    · have h3 := ((h₂ p v).1 hq).1
      rwa [hz] at h3
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ((h₁ p' v').1 hq).1

/-! ### Cutting at a level where the tangle is vertical -/

/-- A framed tangle that is vertical, with framing `(0, -1, 0)`, near a level `ζ` is
the product of the part above the level and the part below it; the parts are framed tangles
with vertical ends, and they read the words of the two windows. -/
theorem exists_isProduct_of_isVerticalAt {T : FramedTangleB a c}
    (hv : T.toTangleB.HasVerticalEnds) (h0 : T.IsFlatAt 0) (h1 : T.IsFlatAt T.height) {ζ : ℝ}
    (hζ : 0 < ζ ∧ ζ < T.height) (hvert : T.toTangleB.IsVerticalAt ζ) (hflat : T.IsFlatAt ζ)
    {w₁ w₂ : List (Slab TangleB.RibbonCat.sig)}
    (h₁ : T.toTangleB.IsWordIn 0 T.width 0 ζ [] w₁)
    (h₂ : T.toTangleB.IsWordIn 0 T.width ζ T.height [] w₂) :
    ∃ (a₁ c₁ a₂ c₂ : ℕ) (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂),
      T₁.IsProduct T₂ T ∧
      T₁.toTangleB.HasVerticalEnds ∧ T₁.IsFlatAt 0 ∧ T₁.IsFlatAt T₁.height ∧
      T₂.toTangleB.HasVerticalEnds ∧ T₂.IsFlatAt 0 ∧ T₂.IsFlatAt T₂.height ∧
      T₂.toTangleB.IsMorseWord w₁ ∧ T₁.toTangleB.IsMorseWord w₂ ∧
      (T.IsBlackboard → T₁.IsBlackboard ∧ T₂.IsBlackboard) := by
  have hV0 : T.toTangleB.IsVerticalAt 0 := hv.isVerticalAt (Or.inl rfl)
  have hVH : T.toTangleB.IsVerticalAt T.height := hv.isVerticalAt (Or.inr rfl)
  obtain ⟨a₂, c₂, T₂, hw₂, hh₂, hoc₂, hfr₂⟩ :=
    exists_slab le_rfl hζ.1 hζ.2.le hV0 hvert h0 hflat
  obtain ⟨a₁, c₁, T₁, hw₁, hh₁, hoc₁, hfr₁⟩ :=
    exists_slab hζ.1.le hζ.2 le_rfl hvert hVH hflat h1
  have hh₂' : T₂.height = ζ := by rw [hh₂, sub_zero]
  have hsub₂ : ∀ p v, (p, v) ∈ T₂.toTangleB.orientedCarrier →
      (p + (0, 0, 0), v) ∈ T.toTangleB.orientedCarrier := fun p v hq => ((hoc₂ p v).1 hq).1
  have hsub₁ : ∀ p v, (p, v) ∈ T₁.toTangleB.orientedCarrier →
      (p + (0, 0, ζ), v) ∈ T.toTangleB.orientedCarrier := fun p v hq => ((hoc₁ p v).1 hq).1
  have hfsub₂ : ∀ p ν, (p, ν) ∈ T₂.framing → (p + (0, 0, 0), ν) ∈ T.framing :=
    fun p ν hq => ((hfr₂ p ν).1 hq).1
  have hfsub₁ : ∀ p ν, (p, ν) ∈ T₁.framing → (p + (0, 0, ζ), ν) ∈ T.framing :=
    fun p ν hq => ((hfr₁ p ν).1 hq).1
  have hv₂ : T₂.toTangleB.HasVerticalEnds := by
    refine TangleB.hasVerticalEnds_of_isVerticalAt
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hsub₂ ?_)
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hsub₂ ?_)
    · rw [add_zero]
      exact hV0
    · rw [hh₂', add_zero]
      exact hvert
  have hv₁ : T₁.toTangleB.HasVerticalEnds := by
    refine TangleB.hasVerticalEnds_of_isVerticalAt
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hsub₁ ?_)
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hsub₁ ?_)
    · rw [zero_add]
      exact hvert
    · rw [hh₁, sub_add_cancel]
      exact hVH
  refine ⟨a₁, c₁, a₂, c₂, T₁, T₂, ⟨⟨hw₁.trans hw₂.symm, hw₂.symm, ?_, ?_, ?_⟩, ?_⟩, hv₁,
    isFlatAt_of_forall_mem_framing hfsub₁ (by rw [zero_add]; exact hflat),
    isFlatAt_of_forall_mem_framing hfsub₁ (by rw [hh₁, sub_add_cancel]; exact h1), hv₂,
    isFlatAt_of_forall_mem_framing hfsub₂ (by rw [add_zero]; exact h0),
    isFlatAt_of_forall_mem_framing hfsub₂ (by rw [hh₂', add_zero]; exact hflat),
    h₁.isMorseWord_of_slab le_rfl hζ.2.le hw₂ hh₂ hoc₂,
    h₂.isMorseWord_of_slab hζ.1.le le_rfl hw₁ hh₁ hoc₁,
    fun hb => ⟨isBlackboard_of_forall_mem_framing hfsub₁ hb,
      isBlackboard_of_forall_mem_framing hfsub₂ hb⟩⟩
  · rw [hh₁, hh₂']
    ring
  · intro x v
    rw [hoc₁, hoc₂, hh₂']
    constructor
    · rintro ⟨hq, -⟩
      exact ⟨by simpa using hq, by simp [hζ.1.le]⟩
    · rintro ⟨hq, -⟩
      exact ⟨by simpa using hq, by simp [hζ.2.le]⟩
  · rw [hh₂']
    exact eq_union_image_of_slabs
      (fun q hq => T.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq) hoc₂ hoc₁
  · rw [hh₂']
    exact eq_union_image_of_slabs (fun q hq => T.snd_snd_mem_Icc_of_mem_framing hq) hfr₂ hfr₁

end FramedTangleB
