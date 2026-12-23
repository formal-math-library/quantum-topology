/-
Height exchange for two arcs of the bigon without a point of its right edge.
-/
import Canon.Lemmas.Skein.BigonTriangle
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Height exchange on a surface with three boundary edges

In the strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge, the arc across the
strip at the level `1` and the arc at the level `0` leave the same boundary edge, the left edge,
and end on two different boundary edges.  Their two stacks differ by the order of the heights of
their left ends.  The crossing of the two arcs near the left edge, its two smoothings and the
trivial arc relation give the height exchange relation of the stated skein algebra: when the two
left ends have the same state, the product of the upper and the lower arc is `q⁻¹` times their
product in the other order.

## Main definitions and statements

* `Skein.BigonTriangle.orientation`: the orientation of the surface.
* `Skein.BigonTriangle.pairTangle`: two parallel arcs with given heights of their ends;
  `Skein.BigonTriangle.isotopic_pairTangle`: their right ends move freely.
* `Skein.BigonTriangle.upperArc`, `Skein.BigonTriangle.lowerArc`: the two arcs.
* `Skein.BigonTriangle.mk_upperArc_mul_mk_lowerArc_eq_mk`,
  `Skein.BigonTriangle.mk_lowerArc_mul_mk_upperArc_eq_mk`: the two products as classes of two
  parallel arcs, with any heights of the right ends.
* `Skein.BigonTriangle.mk_upperArc_mul_mk_lowerArc`: the height exchange relation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

open HalfPlaneCrossing (param param_zero param_one hasDerivAt_param)

/-! ### The crossing of the bigon in its coordinate ball -/

/-- A stage of the straight-line homotopy from the curves of the crossing at the constant
heights `-1` and `1` to two parallel arcs, the second above the first. -/
theorem isRibbonFamily_flat_segment {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsRibbonFamily (fun (_ : Fin 2) t => (1 - u) * xi (param (-8) 8 t) + u * t)
      (fun j t => (1 - u) * (eps j * param (-8) 8 t) + u * (![0, 1] : Fin 2 → ℝ) j)
      (fun j t => (1 - u) * eps j + u * ((![0, 1] : Fin 2 → ℝ) j +
        ((![0, 1] : Fin 2 → ℝ) j - (![0, 1] : Fin 2 → ℝ) j) * t)) := by
  have hgap : ∀ {j j' : Fin 2}, j ≠ j' → ∀ t t' : ℝ,
      1 / 2 < |(1 - u) * eps j + u * ((![0, 1] : Fin 2 → ℝ) j +
          ((![0, 1] : Fin 2 → ℝ) j - (![0, 1] : Fin 2 → ℝ) j) * t) -
        ((1 - u) * eps j' + u * ((![0, 1] : Fin 2 → ℝ) j' +
          ((![0, 1] : Fin 2 → ℝ) j' - (![0, 1] : Fin 2 → ℝ) j') * t'))| := by
    intro j j' hj t t'
    refine half_lt_abs_segment_sub hu ?_
    rcases fin_two_ne hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [eps]
  refine isRibbonFamily_segment isRibbonFamily_cross_flat
    (isRibbonFamily_level injective_levels₂ separated_flat₂ separated_flat₂) hu
    (fun j => ?_) (fun j => ?_) ?_ ?_ ?_
  · show xi (param (-8) 8 0) = 0
    rw [param_zero, xi_neg_eight]
  · show xi (param (-8) 8 1) = 1
    rw [param_one, xi_eight]
  · intro j t _
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_segment_one _ t⟩
    · right
      refine ⟨(1 - u) * (eps j * (8 - -8)),
        mul_ne_zero (sub_pos.2 hu1).ne' (mul_ne_zero (eps_ne_zero j) (by norm_num)), ?_⟩
      exact ((((hasDerivAt_param (-8) 8 t).const_mul (eps j)).const_mul (1 - u)).add_const
        _).hasDerivWithinAt
  · intro j j' t ht t' ht' e0 _
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, segment_xi_injOn hu ht ht' e0⟩
    · exact Or.inr (hgap hj t t')
  · intro j j' t ht t' ht' e0
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, segment_xi_injOn hu (mem_Icc_of_mem_pair ht) (mem_Icc_of_mem_pair ht') e0⟩
    · exact Or.inr (hgap hj t t')

/-- In the coordinate ball `Skein.Bigon.crossBall` the upper ribbon of the standard crossing is
a piece of the upper ribbon of the crossing of the bigon, run through lengthwise. -/
theorem isArcCrossStrip_overRibbon :
    IsArcCrossStrip (fun j : Fin 2 => ribbonBand
        (fun t => xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t)))
        (fun t => (![fun s => -s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t))
        (fun t => (![fun s => -hill s - rise s, fun s => hill s + rise s] : Fin 2 → ℝ → ℝ) j
          (param (-8) 8 t))) crossBall overRibbon := by
  refine ⟨1, 1 / 2, 1 / 16, 1, by norm_num, by norm_num, fun t ht s hs =>
    ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩
  have hpar : param (-8) 8 (1 / 2 + 1 / 16 * t) = t := by
    unfold param
    ring
  have ht7 : |t| ≤ 7 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht6 : |t| ≤ 6 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [ribbonBand, verticalBand, stripCurve, crossBall, crossChart, overRibbon,
    Matrix.cons_val_one, Matrix.cons_val_zero, hpar]
  rw [xi_of_abs_le ht7, rise_of_abs_le ht6, sub_zero, add_zero, add_zero]
  simp only [one_mul, Matrix.cons_val, Prod.mk.injEq, true_and]
  ring

/-- In the coordinate ball `Skein.Bigon.crossBall` the lower ribbon of the standard crossing is
a piece of the lower ribbon of the crossing of the bigon, run through lengthwise. -/
theorem isArcCrossStrip_underRibbon :
    IsArcCrossStrip (fun j : Fin 2 => ribbonBand
        (fun t => xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t)))
        (fun t => (![fun s => -s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t))
        (fun t => (![fun s => -hill s - rise s, fun s => hill s + rise s] : Fin 2 → ℝ → ℝ) j
          (param (-8) 8 t))) crossBall underRibbon := by
  refine ⟨0, 1 / 2, -(1 / 16), 1, by norm_num, by norm_num, fun t ht s hs =>
    ⟨by linarith [ht.2], by linarith [ht.1], ?_⟩⟩
  have hpar : param (-8) 8 (1 / 2 + -(1 / 16) * t) = -t := by
    unfold param
    ring
  have ht7 : |(-t)| ≤ 7 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht6 : |(-t)| ≤ 6 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [ribbonBand, verticalBand, stripCurve, crossBall, crossChart, underRibbon,
    Matrix.cons_val_one, Matrix.cons_val_zero, hpar]
  rw [xi_of_abs_le ht7, rise_of_abs_le ht6, hill_neg, zero_sub, zero_add, neg_neg, sub_zero]
  simp only [one_mul, Matrix.cons_val, Prod.mk.injEq, true_and]
  ring

variable {L : Type*} (σ : Fin 2 → Bool → L)

/-- Inside the coordinate ball the crossing of the bigon is the standard crossing. -/
theorem crossTangle_inter_crossBall :
    (crossTangle σ).1.1 ∩ crossBall '' standardBall =
      crossBall '' (ribbonCrossing ∩ standardBall) := by
  rw [crossTangle_fst]
  refine inter_image_crossBall fun p hp => ?_
  rw [mem_union, crossBall_mem_strandOver hp, crossBall_mem_strandUnder hp, or_comm]
  rfl

/-- Inside the coordinate ball the `0`-smoothing of the crossing of the bigon is the standard
`0`-smoothing. -/
theorem zeroTangle_inter_crossBall :
    (zeroTangle σ).1.1 ∩ crossBall '' standardBall =
      crossBall '' (ribbonASmoothing ∩ standardBall) := by
  rw [zeroTangle_fst]
  refine inter_image_crossBall fun p hp => ?_
  rw [mem_union, crossBall_mem_zeroLeft hp, crossBall_mem_zeroRight hp]
  change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)
  rw [abs_eq (smoothAbs_pos _).le]
  tauto

/-- Inside the coordinate ball the `∞`-smoothing of the crossing of the bigon is the standard
`∞`-smoothing. -/
theorem inftyTangle_inter_crossBall :
    (inftyTangle σ).1.1 ∩ crossBall '' standardBall =
      crossBall '' (ribbonBSmoothing ∩ standardBall) := by
  rw [inftyTangle_fst]
  refine inter_image_crossBall fun p hp => ?_
  rw [mem_union, crossBall_mem_inftyLower hp, crossBall_mem_inftyUpper hp]
  change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)
  rw [abs_eq (smoothAbs_pos _).le]
  tauto

/-- Outside the coordinate ball the crossing of the bigon and its `0`-smoothing coincide. -/
theorem crossTangle_diff_crossBall_eq_zeroTangle :
    (crossTangle σ).1.1 \ crossBall '' standardBall =
      (zeroTangle σ).1.1 \ crossBall '' standardBall := by
  rw [crossTangle_fst, zeroTangle_fst]
  ext x
  constructor
  · rintro ⟨hx | hx, hxB⟩
    · exact ⟨((strandUnder_subset hx).resolve_left hxB).1, hxB⟩
    · exact ⟨((strandOver_subset hx).resolve_left hxB).1, hxB⟩
  · rintro ⟨hx | hx, hxB⟩
    · exact ⟨(zeroLeft_subset hx).resolve_left hxB, hxB⟩
    · exact ⟨(zeroRight_subset hx).resolve_left hxB, hxB⟩

/-- Outside the coordinate ball the crossing of the bigon and its `∞`-smoothing coincide. -/
theorem crossTangle_diff_crossBall_eq_inftyTangle :
    (crossTangle σ).1.1 \ crossBall '' standardBall =
      (inftyTangle σ).1.1 \ crossBall '' standardBall := by
  rw [crossTangle_fst, inftyTangle_fst]
  ext x
  constructor
  · rintro ⟨hx | hx, hxB⟩
    · exact ⟨((strandUnder_subset hx).resolve_left hxB).2, hxB⟩
    · exact ⟨((strandOver_subset hx).resolve_left hxB).2, hxB⟩
  · rintro ⟨hx | hx, hxB⟩
    · exact ⟨(inftyLower_subset hx).resolve_left hxB, hxB⟩
    · exact ⟨(inftyUpper_subset hx).resolve_left hxB, hxB⟩

end Bigon

/-! ### Stacks of tangles of bounded heights -/

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

/-- **A stack of two tangles near the height `0`.**  If the stated tangle `T₁` lies above the
height `-1/4` and the stated tangle `T₂` below the height `1/4`, the stack of `T₁` above `T₂` is
isotopic to the union of `T₁` raised by `1` and of `T₂`, the ends keeping their labels. -/
theorem StatedTangle.isotopic_stack_of_le {T₁ T₂ T : StatedTangle I X L}
    (h₁ : ∀ p ∈ T₁.1.1, -(1 / 4 : ℝ) ≤ p.2) (h₂ : ∀ q ∈ T₂.1.1, q.2 ≤ (1 / 4 : ℝ))
    (hT : T.1 = (Prod.map (id : S → S) (fun h : ℝ => h + 1) '' T₁.1.1 ∪
        Prod.map (id : S → S) (id : ℝ → ℝ) '' T₂.1.1,
      fun l => Prod.map (id : S → S) (fun h : ℝ => h + 1) '' T₁.1.2 l ∪
        Prod.map (id : S → S) (id : ℝ → ℝ) '' T₂.1.2 l)) :
    (T₁.stack T₂).IsotopicB T := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := T₂.2
  set H₁ : ℝ → ℝ → ℝ := Height.mix Height.up (fun h => h + 1) with hH₁
  set H₂ : ℝ → ℝ → ℝ := Height.mix Height.down id with hH₂
  have hadd : ContDiff ℝ ∞ (fun h : ℝ => h + (1 : ℝ)) := by fun_prop
  have hdadd : ∀ t : ℝ, 0 < deriv (fun h : ℝ => h + (1 : ℝ)) t := fun t => by
    simp
  have hcH₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₁ q.1 q.2 :=
    Height.contDiff_mix Height.contDiff_up hadd
  have hcH₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₂ q.1 q.2 :=
    Height.contDiff_mix Height.contDiff_down contDiff_id
  have hdH₁ : ∀ u t, 0 < deriv (H₁ u) t :=
    Height.deriv_mix_pos Height.differentiable_up (hadd.differentiable (by simp))
      Height.deriv_up_pos hdadd
  have hdH₂ : ∀ u t, 0 < deriv (H₂ u) t :=
    Height.deriv_mix_pos Height.differentiable_down differentiable_id
      Height.deriv_down_pos Height.deriv_id_pos
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet c₁ a₁, ∀ q ∈ bandSystemSet c₂ a₂,
      H₁ u p.2 ≠ H₂ u q.2 := by
    intro u _ p hp q hq
    rw [← hB₁] at hp
    rw [← hB₂] at hq
    have hp2 := h₁ p hp
    have hq2 := h₂ q hq
    have hlow : (1 - Real.smoothTransition u) * 0 + Real.smoothTransition u * (1 / 2) <
        H₁ u p.2 :=
      Height.lt_mix (h₀ := Height.up) (h₁ := fun h => h + 1) (Height.up_pos _)
        (by show (1 / 2 : ℝ) < p.2 + 1; linarith) u
    have hupp : H₂ u q.2 <
        (1 - Real.smoothTransition u) * 0 + Real.smoothTransition u * (1 / 2) :=
      Height.mix_lt (h₀ := Height.down) (h₁ := id) (Height.down_neg _)
        (by show q.2 < (1 / 2 : ℝ); linarith) u
    exact (hupp.trans hlow).ne'
  obtain ⟨hs, ht⟩ := TangleStack.layers_deformation (X := X)
    (c₁ := fun _ => c₁) (a₁ := fun _ => a₁) (c₂ := fun _ => c₂) (a₂ := fun _ => a₂)
    (H₁ := H₁) (H₂ := H₂) (TangleStack.isSmoothBandDeformation_const ht₁.1) (fun _ _ => ht₁)
    (TangleStack.isSmoothBandDeformation_const ht₂.1) (fun _ _ => ht₂) hcH₁ hdH₁ hcH₂ hdH₂ hsep
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, Fin.append σ₁ σ₂, hs, ht, ?_, ?_⟩
  · have e₁ : H₁ 0 = Height.up := funext (Height.mix_zero _ _)
    have e₂ : H₂ 0 = Height.down := funext (Height.mix_zero _ _)
    refine Prod.ext ?_ (funext fun l => ?_)
    · show Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' T₂.1.1 = _
      rw [hB₁, hB₂]
      simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, e₁, e₂]
    · show Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' T₂.1.2 l = _
      rw [he₁, he₂]
      simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, e₁, e₂]
  · have e₁ : H₁ 1 = fun h : ℝ => h + 1 := funext (Height.mix_one _ _)
    have e₂ : H₂ 1 = id := funext (Height.mix_one _ _)
    rw [hT, hB₁, hB₂, he₁, he₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, e₁, e₂]
    · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, e₁, e₂]

end Stack

namespace BigonTriangle

/-- The orientation of the surface: the restriction of the orientation of the bigon. -/
def orientation : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface :=
  Bigon.orientation.restrictOpens surface

/-- The inclusion of the thickened surface in the thickened strip. -/
def incl (q : surface × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2)

/-- The inclusion of the thickened surface is injective. -/
theorem incl_injective : Function.Injective incl := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  have h1 : (a : Icc (0 : ℝ) 1 × ℝ) = b := congrArg Prod.fst h
  have h2 : s = t := congrArg Prod.snd h
  rw [Subtype.ext h1, h2]

/-- A point of the thickened surface lies in the image of a set under a map to the thickened
surface exactly when it lies, as a point of the thickened strip, in the image of the set under
the same map to the thickened strip. -/
theorem mem_image_iff_incl {α : Type*} {φU : α → surface × ℝ}
    {φ : α → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hφ : ∀ x, incl (φU x) = φ x) (B : Set α)
    (q : surface × ℝ) : q ∈ φU '' B ↔ incl q ∈ φ '' B := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hφ x).symm⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, incl_injective ((hφ x).trans e)⟩

/-- A description of the part of a set of the thickened strip in the image of a chart holds for
its part in the thickened surface. -/
theorem inter_image_of_incl {TU : Set (surface × ℝ)} {T : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    {α : Type*} {φU : α → surface × ℝ} {φ : α → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {B P : Set α}
    (hT : ∀ q, q ∈ TU ↔ incl q ∈ T) (hφ : ∀ x, incl (φU x) = φ x)
    (h : T ∩ φ '' B = φ '' P) : TU ∩ φU '' B = φU '' P := by
  ext q
  rw [mem_inter_iff, hT, mem_image_iff_incl hφ, mem_image_iff_incl hφ, ← mem_inter_iff, h]

/-- Two sets of the thickened strip that coincide outside the image of a chart have parts in
the thickened surface that coincide outside it. -/
theorem diff_image_of_incl {TU TU' : Set (surface × ℝ)}
    {T T' : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {α : Type*} {φU : α → surface × ℝ}
    {φ : α → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {B : Set α} (hT : ∀ q, q ∈ TU ↔ incl q ∈ T)
    (hT' : ∀ q, q ∈ TU' ↔ incl q ∈ T') (hφ : ∀ x, incl (φU x) = φ x)
    (h : T \ φ '' B = T' \ φ '' B) : TU \ φU '' B = TU' \ φU '' B := by
  ext q
  rw [mem_sdiff, mem_sdiff, hT, hT', mem_image_iff_incl hφ, ← mem_sdiff, ← mem_sdiff, h]

/-! ### Charts of the strip as charts of the surface -/

section Charts

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- A smooth map into the strip with values in the surface is smooth as a map into the
surface. -/
theorem contMDiff_toSurface_comp {f : N → Icc (0 : ℝ) 1 × ℝ}
    (hf : ContMDiff J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ f) (hmem : ∀ x, f x ∈ surface) :
    ContMDiff J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (fun x => toSurface (f x)) :=
  contMDiffOn_univ.1 (contMDiffOn_toSurface_comp hf.contMDiffOn fun x _ => hmem x)

/-- A smooth orientation-preserving map into the strip with values in the surface preserves
orientation as a map into the surface. -/
theorem preserves_toSurface_comp [IsManifold J 1 N] {o' : Manifold.Orientation J N}
    {f : N → Icc (0 : ℝ) 1 × ℝ} (hf : ContMDiff J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ f)
    (hmem : ∀ x, f x ∈ surface) (ho : o'.Preserves Bigon.orientation f) :
    o'.Preserves orientation (fun x => toSurface (f x)) := by
  intro x
  refine preservesAt_restrictOpens_of_comp
    ((contMDiff_toSurface_comp hf hmem).mdifferentiableAt (by simp)) ?_
  have e : (fun y => ((toSurface (f y) : surface) : Icc (0 : ℝ) 1 × ℝ)) = f :=
    funext fun y => coe_toSurface (hmem y)
  rw [e]
  exact ho x

/-- The points of the chart `Skein.Bigon.crossChart` of the strip lie in the surface. -/
theorem crossChart_mem (p : ℝ × ℝ) : Bigon.crossChart p ∈ surface := by
  rw [mem_surface_iff, Bigon.crossChart_fst_coe]
  intro h
  exact absurd h (Real.sigmoid_lt_one _).ne

/-- The points of a chart of the strip at its left edge lie in the surface. -/
theorem leftChart_mem (a b : ℝ) (x : EuclideanHalfSpace 2) : Bigon.leftChart a b x ∈ surface := by
  rw [mem_surface_iff, Bigon.leftChart_fst_coe]
  intro h
  have hx : 0 ≤ x.1 0 := x.2
  have hpos : 0 < 1 + x.1 0 := by linarith
  rw [div_eq_one_iff_eq hpos.ne'] at h
  linarith

end Charts

/-- An oriented coordinate ball of the thickened surface: the point `(u, v, z)` of `ℝ³` goes to
the point over `(sigmoid (u - v), u + v)` at the height `z`. -/
def crossBall (p : EuclideanSpace ℝ (Fin 3)) : surface × ℝ :=
  (toSurface (Bigon.crossChart (p 0, p 1)), p 2)

/-- The coordinate ball of the thickened surface is the coordinate ball `Skein.Bigon.crossBall`
of the thickened strip. -/
theorem incl_crossBall (p : EuclideanSpace ℝ (Fin 3)) : incl (crossBall p) = Bigon.crossBall p := by
  show ((toSurface (Bigon.crossChart (p 0, p 1)) : Icc (0 : ℝ) 1 × ℝ), p 2) =
    (Bigon.crossChart (p 0, p 1), p 2)
  rw [coe_toSurface (crossChart_mem _)]

/-- The map `crossBall` parametrises an oriented coordinate ball of the thickened surface. -/
theorem isOrientedBall_crossBall : IsOrientedBall (thickenedOrientation orientation) crossBall :=
  isOrientedBall_planeChart (contMDiff_toSurface_comp Bigon.contMDiff_crossChart crossChart_mem)
    (preserves_toSurface_comp Bigon.contMDiff_crossChart crossChart_mem Bigon.preserves_crossChart)
    fun p _ q _ h => Bigon.injective_crossChart (by
      have h' := congrArg Subtype.val h
      rwa [coe_toSurface (crossChart_mem p), coe_toSurface (crossChart_mem q)] at h')

/-- The chart of the surface at its left edge: `(x₀, x₁) ↦ (x₀ / (1 + x₀), a x₁ + b)`. -/
def leftChart (a b : ℝ) (x : EuclideanHalfSpace 2) : surface :=
  toSurface (Bigon.leftChart a b x)

/-- The chart of the surface at its left edge is the chart `Skein.Bigon.leftChart` of the
strip. -/
theorem coe_leftChart (a b : ℝ) (x : EuclideanHalfSpace 2) :
    (leftChart a b x : Icc (0 : ℝ) 1 × ℝ) = Bigon.leftChart a b x :=
  coe_toSurface (leftChart_mem a b x)

/-- For `a > 0` the map `(x₀, x₁) ↦ (x₀ / (1 + x₀), a x₁ + b)` is an orientation-preserving chart
of the surface at its left edge. -/
theorem isOrientedHalfDisc_leftChart {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsOrientedHalfDisc orientation (leftChart a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := Bigon.isOrientedHalfDisc_leftChart ha b
  refine ⟨contMDiff_toSurface_comp h1 (leftChart_mem a b),
    preserves_toSurface_comp h1 (leftChart_mem a b) h2, ?_, fun x => ?_⟩
  · intro x hx y hy h
    refine h3 hx hy ?_
    have h' := congrArg Subtype.val h
    rwa [coe_leftChart, coe_leftChart] at h'
  · rw [mem_boundary_iff, coe_leftChart, ← mem_boundary_strip_iff]
    exact h4 x

/-- The image of a set under a chart of the thickened surface at its left edge, with a change
of heights, is the image under the chart of the thickened strip. -/
theorem incl_prodMap_leftChart (a b : ℝ) (f : ℝ → ℝ) (x : EuclideanHalfSpace 2 × ℝ) :
    incl (Prod.map (leftChart a b) f x) = Prod.map (Bigon.leftChart a b) f x := by
  show ((leftChart a b x.1 : Icc (0 : ℝ) 1 × ℝ), f x.2) = (Bigon.leftChart a b x.1, f x.2)
  rw [coe_leftChart]

/-! ### Ribbons of the surface and of the strip -/

section Ribbons

variable {m : ℕ} {L : Type*}

/-- The tangle of a family of ribbons of the surface depends only on the curves and the
heights. -/
theorem ribbonTangle_congr {X Y H X' Y' H' : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (h' : IsRibbonFamily X' Y' H') (eX : X = X') (eY : Y = Y') (eH : H = H')
    (σ : Fin m → Bool → L) : ribbonTangle X Y H h σ = ribbonTangle X' Y' H' h' σ := by
  subst eX eY eH
  rfl

/-- A point of a ribbon of the surface, as a point of the thickened strip, is the point of the
same ribbon of the strip. -/
theorem incl_ribbonBand {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H) (j : Fin m)
    {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    incl (ribbonBand (X j) (Y j) (H j) p) = Bigon.ribbonBand (X j) (Y j) (H j) p :=
  Prod.ext (h.coe_curve j hp) rfl

/-- A piece of a ribbon of the strip in the coordinate ball is a piece of the same ribbon of
the surface. -/
theorem isArcCrossStrip_of_bigon {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    {ρ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsArcCrossStrip (fun j => Bigon.ribbonBand (X j) (Y j) (H j)) Bigon.crossBall ρ) :
    IsArcCrossStrip (fun j => ribbonBand (X j) (Y j) (H j)) crossBall ρ := by
  obtain ⟨j, t₀, c, e, hc, he, hH⟩ := hb
  refine ⟨j, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  obtain ⟨h0, h1, heq⟩ := hH t ht s hs
  refine ⟨h0, h1, incl_injective ?_⟩
  rw [incl_crossBall, ← heq]
  exact incl_ribbonBand h j ⟨h0, h1⟩

end Ribbons

/-! ### The crossing, its smoothings and the caps -/

section Tangles

open HalfPlaneCrossing (param param_zero param_one smoothAbs_of_ge smoothAbs_of_le_neg)

/-- The ends of the ribbons of the crossing of the bigon are not the removed point. -/
theorem ne_notch_cross : ∀ j : Fin 2, ∀ t ∈ ({0, 1} : Set ℝ),
    Bigon.xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t)) = 1 →
      (![fun s => -s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t) ≠ 1 / 2 := by
  rintro j t (rfl | rfl) - <;> fin_cases j <;> norm_num [param_zero, param_one]

/-- The ends of the ribbons of the `0`-smoothing are not the removed point. -/
theorem ne_notch_zero : ∀ j : Fin 2, ∀ t ∈ ({0, 1} : Set ℝ),
    Bigon.xi ((![fun s => -smoothAbs s, fun s => smoothAbs s] : Fin 2 → ℝ → ℝ) j
        (param (-8) 8 t)) = 1 →
      (![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t) ≠ 1 / 2 := by
  rintro j t (rfl | rfl) - <;> fin_cases j <;> norm_num [param_zero, param_one]

/-- The absolute value smoothed near `0` is `8` at `-8` and at `8`. -/
theorem smoothAbs_eight : smoothAbs (-8) = 8 ∧ smoothAbs 8 = 8 := by
  constructor
  · rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  · exact smoothAbs_of_ge (by norm_num)

/-- The ends of the ribbons of the `∞`-smoothing are not the removed point. -/
theorem ne_notch_infty : ∀ j : Fin 2, ∀ t ∈ ({0, 1} : Set ℝ),
    Bigon.xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t)) = 1 →
      (![fun s => -smoothAbs s, fun s => smoothAbs s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t) ≠
        1 / 2 := by
  rintro j t (rfl | rfl) - <;> fin_cases j <;>
    norm_num [param_zero, param_one, smoothAbs_eight.1, smoothAbs_eight.2]

/-- The ends of the two caps are not the removed point. -/
theorem ne_notch_cap : ∀ j : Fin 2, ∀ t ∈ ({0, 1} : Set ℝ),
    Bigon.capX j t = 1 → Bigon.capY j t ≠ 1 / 2 := by
  rintro j t (rfl | rfl) - <;> norm_num [Bigon.capY_apply]

variable {L : Type*} (σ : Fin 2 → Bool → L)

/-- The crossing of the bigon as a stated tangle of the surface. -/
def crossTangle : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle _ _ _ (Bigon.isRibbonFamily_cross.triangle ne_notch_cross) σ

/-- The `0`-smoothing of the crossing of the bigon as a stated tangle of the surface. -/
def zeroTangle : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle _ _ _ (Bigon.isRibbonFamily_zero.triangle ne_notch_zero) (Bigon.zeroLabels σ)

/-- The `∞`-smoothing of the crossing of the bigon as a stated tangle of the surface. -/
def inftyTangle : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle _ _ _ (Bigon.isRibbonFamily_infty.triangle ne_notch_infty) (Bigon.inftyLabels σ)

/-- The two caps of the bigon as a stated tangle of the surface; the right cap passes around
the removed point. -/
def capTangle : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle Bigon.capX Bigon.capY Bigon.capH (Bigon.isRibbonFamily_cap.triangle ne_notch_cap) σ

/-- The right cap alone as a stated tangle of the surface. -/
def rightCapTangle (τ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle (fun _ : Fin 1 => Bigon.capX 1) (fun _ => Bigon.capY 1) (fun _ => Bigon.capH 1)
    ((Bigon.isRibbonFamily_cap.comp_injective (e := fun _ : Fin 1 => (1 : Fin 2))
      (Function.injective_of_subsingleton _)).triangle fun _ t ht h => ne_notch_cap 1 t ht h)
    fun _ => τ

/-- The points of the crossing are those of the crossing of the bigon. -/
theorem mem_crossTangle_iff (q : surface × ℝ) :
    q ∈ (crossTangle σ).1.1 ↔ incl q ∈ (Bigon.crossTangle σ).1.1 :=
  mem_ribbonTangle_bands_iff _ _ σ q

/-- The points of the `0`-smoothing are those of the `0`-smoothing in the bigon. -/
theorem mem_zeroTangle_iff (q : surface × ℝ) :
    q ∈ (zeroTangle σ).1.1 ↔ incl q ∈ (Bigon.zeroTangle σ).1.1 :=
  mem_ribbonTangle_bands_iff _ _ _ q

/-- The points of the `∞`-smoothing are those of the `∞`-smoothing in the bigon. -/
theorem mem_inftyTangle_iff (q : surface × ℝ) :
    q ∈ (inftyTangle σ).1.1 ↔ incl q ∈ (Bigon.inftyTangle σ).1.1 :=
  mem_ribbonTangle_bands_iff _ _ _ q

/-- **A skein triple of stated tangles of the surface.**  The crossing of the bigon and its two
smoothings form a skein triple of the bigon without the point `(1, 1/2)`. -/
theorem isSkeinTriple_crossTangle :
    (crossTangle σ).IsSkeinTriple orientation (zeroTangle σ) (inftyTangle σ) := by
  refine ⟨crossBall, isOrientedBall_crossBall,
    ⟨0, 2, _, _, (Bigon.isRibbonFamily_cross.triangle ne_notch_cross).isTangleParam _, rfl,
      Or.inr ?_, Or.inr ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isArcCrossStrip_of_bigon (Bigon.isRibbonFamily_cross.triangle ne_notch_cross)
      Bigon.isArcCrossStrip_overRibbon
  · exact isArcCrossStrip_of_bigon (Bigon.isRibbonFamily_cross.triangle ne_notch_cross)
      Bigon.isArcCrossStrip_underRibbon
  · exact inter_image_of_incl (mem_crossTangle_iff σ) incl_crossBall
      (Bigon.crossTangle_inter_crossBall σ)
  · exact inter_image_of_incl (mem_zeroTangle_iff σ) incl_crossBall
      (Bigon.zeroTangle_inter_crossBall σ)
  · exact inter_image_of_incl (mem_inftyTangle_iff σ) incl_crossBall
      (Bigon.inftyTangle_inter_crossBall σ)
  · exact diff_image_of_incl (mem_crossTangle_iff σ) (mem_zeroTangle_iff σ) incl_crossBall
      (Bigon.crossTangle_diff_crossBall_eq_zeroTangle σ)
  · exact diff_image_of_incl (mem_crossTangle_iff σ) (mem_inftyTangle_iff σ) incl_crossBall
      (Bigon.crossTangle_diff_crossBall_eq_inftyTangle σ)
  · funext l
    ext q
    refine (mem_ribbonTangle_ends_iff _ Bigon.isRibbonFamily_cross σ l q).trans
      (Iff.trans ?_ (mem_ribbonTangle_ends_iff _ Bigon.isRibbonFamily_zero _ l q).symm)
    have e : (Bigon.crossTangle σ).1.2 = (Bigon.zeroTangle σ).1.2 :=
      (Bigon.crossTangle_snd σ).trans (Bigon.zeroTangle_snd σ).symm
    exact iff_of_eq (congrArg (fun A => ((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2) ∈ A l) e)
  · funext l
    ext q
    refine (mem_ribbonTangle_ends_iff _ Bigon.isRibbonFamily_cross σ l q).trans
      (Iff.trans ?_ (mem_ribbonTangle_ends_iff _ Bigon.isRibbonFamily_infty _ l q).symm)
    have e : (Bigon.crossTangle σ).1.2 = (Bigon.inftyTangle σ).1.2 :=
      (Bigon.crossTangle_snd σ).trans (Bigon.inftyTangle_snd σ).symm
    exact iff_of_eq (congrArg (fun A => ((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2) ∈ A l) e)

/-! ### Two parallel arcs ending on the two right edges -/

/-- Two parallel arcs across the strip at the levels `0` and `1`, with left heights at distance
at least `1` and with any right heights, are ribbons of a tangle of the surface: their right
ends lie on the two different right edges. -/
theorem isRibbonFamily_pair {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hr : Fin 2 → ℝ) :
    IsRibbonFamily (fun (_ : Fin 2) t => t) (fun j _ => (![0, 1] : Fin 2 → ℝ) j)
      (fun j t => hl j + (hr j - hl j) * t) where
  contDiffOn_fst := fun _ => contDiffOn_id
  contDiffOn_snd := fun _ => contDiffOn_const
  contDiffOn_height := fun j => ContDiff.contDiffOn (by fun_prop)
  mem_Icc := fun _ _ ht => ht
  boundary_iff := fun _ _ _ => Iff.rfl
  velocity := fun _ t _ => Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_id t _⟩
  separated := fun j j' t _ t' _ e1 e2 => Or.inl ⟨Bigon.injective_levels₂ e2, e1⟩
  ne_notch := by
    intro j t _ _
    fin_cases j <;> norm_num
  ends_separated := by
    intro j j' t ht t' ht' e hside
    have e' : t = t' := e
    subst e'
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · right
      rcases ht with rfl | rfl
      · have := hL j j' hj
        simp only [mul_zero, add_zero]
        linarith
      · exfalso
        have hs := hside rfl
        fin_cases j <;> fin_cases j' <;> first | exact hj rfl | norm_num at hs

/-- The stated tangle of two parallel arcs of the surface at the levels `0` and `1`, with the
heights `hl` of their left ends and `hr` of their right ends. -/
def pairTangle (hl : Fin 2 → ℝ) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hr : Fin 2 → ℝ)
    (σ : Fin 2 → Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle _ _ _ (isRibbonFamily_pair hL hr) σ

/-- **The right ends move freely.**  Two parallel arcs of the surface at the levels `0` and `1`
with the same heights of their left ends are isotopic, whatever the heights of their right
ends: these lie on two different boundary edges. -/
theorem isotopic_pairTangle {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hr hr' : Fin 2 → ℝ) :
    (pairTangle hl hL hr σ).IsotopicB (pairTangle hl hL hr' σ) := by
  refine isotopic_ribbonTangle_of_eq (X := fun _ _ t => t)
    (Y := fun _ j _ => (![0, 1] : Fin 2 → ℝ) j)
    (H := fun u j t => hl j + ((1 - u) * hr j + u * hr' j - hl j) * t)
    (fun _ => contDiff_snd.contDiffOn) (fun _ => contDiffOn_const)
    (fun j => ContDiff.contDiffOn (by fun_prop))
    (fun u _ => isRibbonFamily_pair hL fun j => (1 - u) * hr j + u * hr' j)
    (isRibbonFamily_pair hL hr) (isRibbonFamily_pair hL hr') rfl rfl ?_ rfl rfl ?_ σ
  · funext j t
    simp
  · funext j t
    simp

/-! ### The isotopies -/

/-- The ends of the ribbons of the crossing, written with the signs of the two ribbons, are not
the removed point. -/
theorem ne_notch_eps : ∀ j : Fin 2, ∀ t ∈ ({0, 1} : Set ℝ),
    Bigon.xi (param (-8) 8 t) = 1 → Bigon.eps j * param (-8) 8 t ≠ 1 / 2 := by
  rintro j t (rfl | rfl) - <;> fin_cases j <;> norm_num [Bigon.eps, param_zero, param_one]

/-- The crossing is isotopic, in the surface, to the tangle of the same curves at the constant
heights `-1` and `1`. -/
theorem isotopic_crossTangle_flat :
    (crossTangle σ).IsotopicB
      (ribbonTangle _ _ _ (Bigon.isRibbonFamily_cross_flat.triangle ne_notch_eps) σ) := by
  have hc : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f (param (-8) 8 p.2)) (Icc 0 1 ×ˢ Icc 0 1) := fun hf =>
    (hf.comp ((HalfPlaneCrossing.contDiff_param (-8) 8).comp contDiff_snd)).contDiffOn
  refine isotopic_ribbonTangle_of_eq (X := fun _ _ t => Bigon.xi (param (-8) 8 t))
    (Y := fun _ j t => Bigon.eps j * param (-8) 8 t)
    (H := fun u j t => (1 - u) * (Bigon.eps j * (hill (param (-8) 8 t) +
      Bigon.rise (param (-8) 8 t))) + u * Bigon.eps j)
    (fun _ => hc Bigon.contDiff_xi) (fun j => hc (contDiff_const.mul contDiff_id)) ?_
    (fun u _ => (Bigon.isRibbonFamily_cross_heights u).triangle ne_notch_eps)
    (Bigon.isRibbonFamily_cross.triangle ne_notch_cross)
    (Bigon.isRibbonFamily_cross_flat.triangle ne_notch_eps) ?_ ?_ ?_ rfl rfl ?_ σ
  · intro j
    have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => Bigon.eps j * (hill (param (-8) 8 t) +
        Bigon.rise (param (-8) 8 t))) (Icc 0 1) :=
      (contDiff_const.mul ((contDiff_hill.add Bigon.contDiff_rise).comp
        (HalfPlaneCrossing.contDiff_param (-8) 8))).contDiffOn
    exact Bigon.contDiffOn_segment_prod h1 contDiffOn_const
  · funext j t
    fin_cases j <;> rfl
  · funext j t
    fin_cases j <;> simp [Bigon.eps]
  · funext j t
    fin_cases j
    · show (1 - 0) * (Bigon.eps 0 * (hill _ + Bigon.rise _)) + 0 * Bigon.eps 0 =
        -hill _ - Bigon.rise _
      rw [Bigon.eps_zero]
      ring
    · show (1 - 0) * (Bigon.eps 1 * (hill _ + Bigon.rise _)) + 0 * Bigon.eps 1 =
        hill _ + Bigon.rise _
      rw [Bigon.eps_one]
      ring
  · funext j t
    ring

/-- The crossing is isotopic, in the surface, to two parallel arcs, the second above the first
on both edges. -/
theorem mk_crossTangle :
    (Quot.mk _ (crossTangle σ) : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L) =
      Quot.mk _ (pairTangle ![0, 1] Bigon.separated_flat₂ ![0, 1] σ) := by
  refine (Quot.sound (isotopic_crossTangle_flat σ)).trans (Quot.sound ?_)
  refine isotopic_ribbonTangle_segment _ (isRibbonFamily_pair Bigon.separated_flat₂ ![0, 1])
    (fun u hu => (Bigon.isRibbonFamily_flat_segment hu).triangle ?_) σ
  rintro j t (rfl | rfl) h
  · exfalso
    rw [param_zero, Bigon.xi_neg_eight] at h
    norm_num at h
  · rw [param_one]
    fin_cases j
    · show (1 - u) * (Bigon.eps 0 * 8) + u * 0 ≠ 1 / 2
      rw [Bigon.eps_zero]
      intro e
      linarith [hu.1, hu.2]
    · show (1 - u) * (Bigon.eps 1 * 8) + u * 1 ≠ 1 / 2
      rw [Bigon.eps_one]
      intro e
      linarith [hu.1, hu.2]

/-- The `∞`-smoothing is isotopic, in the surface, to two parallel arcs of which the first is
the higher one on the left edge and the lower one on the right edge. -/
theorem mk_inftyTangle :
    (Quot.mk _ (inftyTangle σ) : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L) =
      Quot.mk _ (pairTangle ![1, 0] Bigon.separated_twist₂ ![0, 1] (Bigon.inftyLabels σ)) := by
  have eX : (fun (j : Fin 2) t => Bigon.xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j
      (param (-8) 8 t))) = fun _ t => Bigon.xi (param (-8) 8 t) := by
    funext j t
    fin_cases j <;> rfl
  have eY : (fun (j : Fin 2) t => (![fun s => -smoothAbs s, fun s => smoothAbs s] :
      Fin 2 → ℝ → ℝ) j (param (-8) 8 t)) =
      fun j t => Bigon.eps j * smoothAbs (param (-8) 8 t) := by
    funext j t
    fin_cases j <;> simp [Bigon.eps]
  have eH : (fun (j : Fin 2) t => (![fun s => -Bigon.orise s, fun s => Bigon.orise s] :
      Fin 2 → ℝ → ℝ) j (param (-8) 8 t)) =
      fun j t => Bigon.eps j * Bigon.orise (param (-8) 8 t) := by
    funext j t
    fin_cases j <;> simp [Bigon.eps]
  have h₀ := Bigon.isRibbonFamily_infty.congr eX eY eH
  have hn : ∀ j : Fin 2, ∀ t ∈ ({0, 1} : Set ℝ), Bigon.xi (param (-8) 8 t) = 1 →
      Bigon.eps j * smoothAbs (param (-8) 8 t) ≠ 1 / 2 := by
    rintro j t (rfl | rfl) - <;> fin_cases j <;>
      norm_num [Bigon.eps, param_zero, param_one, smoothAbs_eight.1, smoothAbs_eight.2]
  have e : inftyTangle σ = ribbonTangle _ _ _ (h₀.triangle hn) (Bigon.inftyLabels σ) :=
    ribbonTangle_congr _ _ eX eY eH _
  rw [e]
  refine Quot.sound (isotopic_ribbonTangle_segment (h₀.triangle hn)
    (isRibbonFamily_pair Bigon.separated_twist₂ ![0, 1])
    (fun u hu => (Bigon.isRibbonFamily_infty_segment h₀ hu).triangle ?_) _)
  rintro j t (rfl | rfl) h
  · exfalso
    rw [param_zero, Bigon.xi_neg_eight] at h
    norm_num at h
  · rw [param_one, smoothAbs_eight.2]
    fin_cases j
    · show (1 - u) * (Bigon.eps 0 * 8) + u * 0 ≠ 1 / 2
      rw [Bigon.eps_zero]
      intro e
      linarith [hu.1, hu.2]
    · show (1 - u) * (Bigon.eps 1 * 8) + u * 1 ≠ 1 / 2
      rw [Bigon.eps_one]
      intro e
      linarith [hu.1, hu.2]

/-- The `0`-smoothing is isotopic, in the surface, to the two caps. -/
theorem mk_zeroTangle :
    (Quot.mk _ (zeroTangle σ) : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L) =
      Quot.mk _ (capTangle (Bigon.zeroLabels σ)) := by
  have eX : (fun (j : Fin 2) t => Bigon.xi ((![fun s => -smoothAbs s, fun s => smoothAbs s] :
      Fin 2 → ℝ → ℝ) j (param (-8) 8 t))) =
      fun j t => Bigon.xi (Bigon.eps j * smoothAbs (param (-8) 8 t)) := by
    funext j t
    fin_cases j <;> simp [Bigon.eps]
  have eY : (fun (j : Fin 2) t => (![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j
      (param (-8) 8 t)) = fun _ t => param (-8) 8 t := by
    funext j t
    fin_cases j <;> rfl
  have eH : (fun (j : Fin 2) t => (![fun s => -Bigon.orise s, fun s => Bigon.orise s] :
      Fin 2 → ℝ → ℝ) j (param (-8) 8 t)) =
      fun j t => Bigon.eps j * Bigon.orise (param (-8) 8 t) := by
    funext j t
    fin_cases j <;> simp [Bigon.eps]
  have h₀ := Bigon.isRibbonFamily_zero.congr eX eY eH
  have hn : ∀ j : Fin 2, ∀ t ∈ ({0, 1} : Set ℝ),
      Bigon.xi (Bigon.eps j * smoothAbs (param (-8) 8 t)) = 1 → param (-8) 8 t ≠ 1 / 2 := by
    rintro j t (rfl | rfl) - <;> norm_num [param_zero, param_one]
  have e : zeroTangle σ = ribbonTangle _ _ _ (h₀.triangle hn) (Bigon.zeroLabels σ) :=
    ribbonTangle_congr _ _ eX eY eH _
  rw [e]
  refine Quot.sound (isotopic_ribbonTangle_segment (h₀.triangle hn)
    (Bigon.isRibbonFamily_cap.triangle ne_notch_cap)
    (fun u hu => (Bigon.isRibbonFamily_zero_segment h₀ hu).triangle ?_) _)
  rintro j t (rfl | rfl) - <;> rw [Bigon.capY_apply] <;>
    norm_num [param_zero, param_one] <;> intro e <;> linarith

/-! ### The caps as a trivial arc -/

/-- The two caps are the right cap together with a trivial arc at the left edge: the left cap,
whose higher end has the label `σ 0 false` and whose lower end has the label `σ 0 true`. -/
theorem isTrivialArcUnion_capTangle :
    StatedTangle.IsTrivialArcUnion orientation (σ 0 false) (σ 0 true) (rightCapTangle (σ 1))
      (capTangle σ) := by
  have hR : ∀ q : surface × ℝ, q ∈ (rightCapTangle (σ 1)).1.1 ↔
      incl q ∈ (Bigon.rightCapTangle (σ 1)).1.1 := fun q => mem_ribbonTangle_bands_iff _ _ _ q
  have hC : ∀ q : surface × ℝ, q ∈ (capTangle σ).1.1 ↔ incl q ∈ (Bigon.capTangle σ).1.1 :=
    fun q => mem_ribbonTangle_bands_iff _ _ _ q
  have hRe : ∀ (l : L) (q : surface × ℝ), q ∈ (rightCapTangle (σ 1)).1.2 l ↔
      incl q ∈ (Bigon.rightCapTangle (σ 1)).1.2 l := fun l q =>
    mem_ribbonTangle_ends_iff _ _ _ l q
  have hCe : ∀ (l : L) (q : surface × ℝ), q ∈ (capTangle σ).1.2 l ↔
      incl q ∈ (Bigon.capTangle σ).1.2 l := fun l q => mem_ribbonTangle_ends_iff _ _ _ l q
  have hI : ∀ (A : Set (EuclideanHalfSpace 2 × ℝ)) (q : surface × ℝ),
      q ∈ Prod.map (leftChart 8 0) (fun h : ℝ => h - 1 / 2) '' A ↔
        incl q ∈ Prod.map (Bigon.leftChart 8 0) (fun h : ℝ => h - 1 / 2) '' A := fun A q =>
    mem_image_iff_incl (incl_prodMap_leftChart 8 0 _) A q
  refine ⟨leftChart 8 0, fun h => h - 1 / 2, isOrientedHalfDisc_leftChart (by norm_num) 0,
    ⟨by fun_prop, fun h => by simp⟩, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro q hq hq'
    obtain ⟨t, ht, e1, -⟩ := (Bigon.mem_rightCapTangle_bands _ _).1 ((hR q).1 hq')
    have h1 := Bigon.fst_le_of_mem_image_leftChart ((hI _ q).1 hq)
    have h2 := Bigon.le_capX_one ht
    linarith
  · intro p hp hpb hcc
    exfalso
    obtain ⟨t, ht, e1, -⟩ := (Bigon.mem_rightCapTangle_bands _ _).1 ((hR p).1 hp)
    have h2 := Bigon.le_capX_one ht
    have e1' : ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = Bigon.capX 1 t := e1
    have hb0 : leftChart 8 0 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface :=
      ((isOrientedHalfDisc_leftChart (a := 8) (by norm_num) 0).2.2.2 0).2 rfl
    have h0 : (((leftChart 8 0 0 : surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := by
      have hz : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
      rw [coe_leftChart, Bigon.leftChart_fst_coe, hz, zero_div]
    have h3 := (ends_of_connectedComponentIn_eq hpb hb0 hcc).1
    rw [h0, e1'] at h3
    linarith
  · ext q
    rw [hC, mem_union, hR, hI, Bigon.mem_capTangle_bands, Bigon.mem_rightCapTangle_bands,
      Bigon.mem_image_leftChart_returnArc, or_comm]
  · funext l
    ext q
    rw [hCe, Bigon.mem_capTangle_ends]
    simp only [addEnds, mem_union, mem_ofPred_eq, hRe, hI, Bigon.mem_rightCapTangle_ends,
      Bigon.mem_image_leftChart_upperEnd, Bigon.mem_image_leftChart_lowerEnd]
    tauto

/-- In the stated skein module of the surface the two caps vanish when the two ends of the left
cap have the same state. -/
theorem mk_capTangle_eq_zero (R : Type*) [CommRing R] (r : Rˣ) (σ : Fin 2 → Bool → ℤˣ)
    (h : σ 0 false = σ 0 true) : StatedSkein.mk orientation R r (capTangle σ) = 0 := by
  have key := isTrivialArcUnion_capTangle σ
  rw [← h] at key
  rcases Int.units_eq_one_or (σ 0 false) with h1 | h1
  · rw [h1] at key
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inl key)
  · rw [h1] at key
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inr key)

/-! ### The two arcs and their stacks -/

/-- A single arc across the strip at the level `0` or `1`, at the height `0`, is a ribbon of a
tangle of the surface. -/
theorem isRibbonFamily_arc (k : Fin 2) :
    IsRibbonFamily (fun (_ : Fin 1) t => t) (fun _ _ => (![0, 1] : Fin 2 → ℝ) k)
      (fun _ _ => 0) where
  contDiffOn_fst := fun _ => contDiffOn_id
  contDiffOn_snd := fun _ => contDiffOn_const
  contDiffOn_height := fun _ => contDiffOn_const
  mem_Icc := fun _ _ ht => ht
  boundary_iff := fun _ _ _ => Iff.rfl
  velocity := fun _ t _ => Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_id t _⟩
  separated := fun _ _ _ _ _ _ e1 _ => Or.inl ⟨Subsingleton.elim _ _, e1⟩
  ne_notch := by
    intro _ t _ _
    fin_cases k <;> norm_num
  ends_separated := fun _ _ _ _ _ _ e _ => Or.inl ⟨Subsingleton.elim _ _, e⟩

/-- The arc across the strip at the level `0` (for `k = 0`) or `1` (for `k = 1`), at the height
`0`, as a stated tangle of the surface; `τ false` is the label of its left end and `τ true` the
label of its right end. -/
def arcTangle (k : Fin 2) (τ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle _ _ _ (isRibbonFamily_arc k) fun _ => τ

/-- The points of an arc. -/
theorem mem_arcTangle_bands (k : Fin 2) (τ : Bool → L) (q : surface × ℝ) :
    q ∈ (arcTangle k τ).1.1 ↔
      (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) k ∧ |q.2| ≤ 1 / 4 := by
  rw [arcTangle, mem_ribbonTangle_bands]
  constructor
  · rintro ⟨-, t, -, -, e2, e3⟩
    rw [sub_zero] at e3
    exact ⟨e2, e3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨0, _, (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2, rfl, h2, by rwa [sub_zero]⟩

/-- The points of the ends of an arc with the label `l`. -/
theorem mem_arcTangle_ends (k : Fin 2) (τ : Bool → L) (l : L) (q : surface × ℝ) :
    q ∈ (arcTangle k τ).1.2 l ↔
      (τ false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) k ∧ |q.2| ≤ 1 / 4) ∨
        (τ true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) k ∧ |q.2| ≤ 1 / 4) := by
  rw [arcTangle, mem_ribbonTangle_ends]
  simp only [sub_zero]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The points of two parallel arcs: those over the level `0` or `1` of the strip whose height
differs by at most `1 / 4` from the height of the arc, which goes linearly in the first
coordinate from the left height to the right height. -/
theorem mem_pairTangle_bands {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hr : Fin 2 → ℝ) (q : surface × ℝ) :
    q ∈ (pairTangle hl hL hr σ).1.1 ↔
      ∃ j, (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) j ∧
        |q.2 - (hl j + (hr j - hl j) * ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ))| ≤ 1 / 4 := by
  rw [pairTangle, mem_ribbonTangle_bands]
  refine exists_congr fun j => ?_
  constructor
  · rintro ⟨t, -, e1, e2, e3⟩
    exact ⟨e2, e1 ▸ e3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨_, (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2, rfl, h2, h3⟩

/-- The points of the ends with the label `l` of two parallel arcs: the left end of an arc lies
over the left edge around its left height, the right end over the right edge around its right
height. -/
theorem mem_pairTangle_ends {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hr : Fin 2 → ℝ) (l : L) (q : surface × ℝ) :
    q ∈ (pairTangle hl hL hr σ).1.2 l ↔
      ∃ j, (σ j false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) j ∧ |q.2 - hl j| ≤ 1 / 4) ∨
        (σ j true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) j ∧ |q.2 - hr j| ≤ 1 / 4) := by
  rw [pairTangle, mem_ribbonTangle_ends]
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel]

/-- A point lies in a set raised by `1` when the point below it at distance `1` lies in the
set. -/
theorem mem_image_add_one {A : Set (surface × ℝ)} (q : surface × ℝ) :
    q ∈ Prod.map (id : surface → surface) (fun h : ℝ => h + 1) '' A ↔ (q.1, q.2 - 1) ∈ A := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨(q.1, q.2 - 1), h, by simp⟩

/-- **The stack of the two arcs.**  For two parallel arcs at the levels `0` and `1` of which
the arc `k₁` has the height `1` and the other arc `k₂` the height `0` at both ends, the stack of
the single arc `k₁` above the single arc `k₂` is isotopic to the two arcs. -/
theorem isotopic_stack_arcTangle {hh : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hh i - hh j|)
    {k₁ k₂ : Fin 2} (hk : k₁ ≠ k₂) (h1 : hh k₁ = 1) (h2 : hh k₂ = 0) :
    ((arcTangle k₁ (σ k₁)).stack (arcTangle k₂ (σ k₂))).IsotopicB (pairTangle hh hL hh σ) := by
  have hcases : ∀ j : Fin 2, j = k₁ ∨ j = k₂ := by
    intro j
    fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  refine StatedTangle.isotopic_stack_of_le (fun p hp => ?_) (fun q hq => ?_)
    (Prod.ext (Set.ext fun q => ?_) (funext fun l => Set.ext fun q => ?_))
  · have := (abs_le.1 ((mem_arcTangle_bands _ _ p).1 hp).2).1
    linarith
  · exact (abs_le.1 ((mem_arcTangle_bands _ _ q).1 hq).2).2
  · show q ∈ (pairTangle hh hL hh σ).1.1 ↔ _
    rw [mem_pairTangle_bands, mem_union, mem_image_add_one, Prod.map_id, image_id,
      mem_arcTangle_bands, mem_arcTangle_bands]
    simp only [sub_self, zero_mul, add_zero]
    constructor
    · rintro ⟨j, hy, hq⟩
      rcases hcases j with rfl | rfl
      · rw [h1] at hq
        exact Or.inl ⟨hy, hq⟩
      · rw [h2, sub_zero] at hq
        exact Or.inr ⟨hy, hq⟩
    · rintro (⟨hy, hq⟩ | ⟨hy, hq⟩)
      · exact ⟨k₁, hy, by rwa [h1]⟩
      · exact ⟨k₂, hy, by rwa [h2, sub_zero]⟩
  · show q ∈ (pairTangle hh hL hh σ).1.2 l ↔ _
    rw [mem_pairTangle_ends, mem_union, mem_image_add_one, Prod.map_id, image_id,
      mem_arcTangle_ends, mem_arcTangle_ends]
    constructor
    · rintro ⟨j, hj⟩
      rcases hcases j with rfl | rfl
      · rw [h1] at hj
        exact Or.inl hj
      · rw [h2, sub_zero] at hj
        exact Or.inr hj
    · rintro (hj | hj)
      · exact ⟨k₁, by rwa [h1]⟩
      · exact ⟨k₂, by rwa [h2, sub_zero]⟩

end Tangles

/-! ### The height exchange relation -/

/-- The upper arc: the arc across the strip at the level `1`, at the height `0`, with the state
`η` on its left end and the state `μ` on its right end.  It joins the left edge to the part
`y > 1/2` of the right edge. -/
def upperArc (η μ : ℤˣ) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ :=
  arcTangle 1 fun e => bif e then μ else η

/-- The lower arc: the arc across the strip at the level `0`, at the height `0`, with the state
`η` on its left end and the state `μ` on its right end.  It joins the left edge to the part
`y < 1/2` of the right edge. -/
def lowerArc (η μ : ℤˣ) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ :=
  arcTangle 0 fun e => bif e then μ else η

/-- **The product of the upper and the lower arc as a diagram.**  The product of the classes of
the upper arc, with the states `η₁`, `μ₁`, and the lower arc, with the states `η₀`, `μ₀`, is the
class of the two parallel arcs in which the upper arc has the left height `1` and the lower arc
the left height `0`, whatever the heights `hr` of their right ends: these lie on two different
boundary edges, so their heights are not compared. -/
theorem mk_upperArc_mul_mk_lowerArc_eq_mk (R : Type*) [CommRing R] (r : Rˣ) (η₀ η₁ μ₀ μ₁ : ℤˣ)
    (hr : Fin 2 → ℝ) :
    StatedSkein.mk orientation R r (upperArc η₁ μ₁) *
        StatedSkein.mk orientation R r (lowerArc η₀ μ₀) =
      StatedSkein.mk orientation R r (pairTangle ![0, 1] Bigon.separated_flat₂ hr
        (Bigon.endLabels ![η₀, η₁] ![μ₀, μ₁])) := by
  set σ : Fin 2 → Bool → ℤˣ := Bigon.endLabels ![η₀, η₁] ![μ₀, μ₁] with hσ
  have hu : upperArc η₁ μ₁ = arcTangle 1 (σ 1) := rfl
  have hl : lowerArc η₀ μ₀ = arcTangle 0 (σ 0) := rfl
  rw [StatedSkein.mk_mul_mk, hu, hl]
  exact (StatedSkein.mk_eq_of_isotopic
    (isotopic_stack_arcTangle σ Bigon.separated_flat₂ (k₁ := 1) (k₂ := 0) (by decide) rfl
      rfl)).trans
    (StatedSkein.mk_eq_of_isotopic (isotopic_pairTangle σ Bigon.separated_flat₂ _ hr))

/-- **The product of the lower and the upper arc as a diagram.**  The product of the classes of
the lower arc, with the states `η₀`, `μ₀`, and the upper arc, with the states `η₁`, `μ₁`, is the
class of the two parallel arcs in which the lower arc has the left height `1` and the upper arc
the left height `0`, whatever the heights `hr` of their right ends. -/
theorem mk_lowerArc_mul_mk_upperArc_eq_mk (R : Type*) [CommRing R] (r : Rˣ) (η₀ η₁ μ₀ μ₁ : ℤˣ)
    (hr : Fin 2 → ℝ) :
    StatedSkein.mk orientation R r (lowerArc η₀ μ₀) *
        StatedSkein.mk orientation R r (upperArc η₁ μ₁) =
      StatedSkein.mk orientation R r (pairTangle ![1, 0] Bigon.separated_twist₂ hr
        (Bigon.endLabels ![η₀, η₁] ![μ₀, μ₁])) := by
  set σ : Fin 2 → Bool → ℤˣ := Bigon.endLabels ![η₀, η₁] ![μ₀, μ₁] with hσ
  have hu : upperArc η₁ μ₁ = arcTangle 1 (σ 1) := rfl
  have hl : lowerArc η₀ μ₀ = arcTangle 0 (σ 0) := rfl
  rw [StatedSkein.mk_mul_mk, hu, hl]
  exact (StatedSkein.mk_eq_of_isotopic
    (isotopic_stack_arcTangle σ Bigon.separated_twist₂ (k₁ := 0) (k₂ := 1) (by decide) rfl
      rfl)).trans
    (StatedSkein.mk_eq_of_isotopic (isotopic_pairTangle σ Bigon.separated_twist₂ _ hr))

/-- **Height exchange on a surface with three boundary edges.**  In the stated skein algebra of
the strip without the point `(1, 1/2)` of its right edge, let the upper and the lower arc have
the same state `s` on the left edge, the boundary edge which they share.  Then the product of
the upper and the lower arc is `q⁻¹ = r⁻²` times their product in the other order: the two
products differ by the order of the heights of the two left ends. -/
theorem mk_upperArc_mul_mk_lowerArc (R : Type*) [CommRing R] (r : Rˣ) (s μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk orientation R r (upperArc s μ₁) *
        StatedSkein.mk orientation R r (lowerArc s μ₀) =
      (((r ^ 2)⁻¹ : Rˣ) : R) •
        (StatedSkein.mk orientation R r (lowerArc s μ₀) *
          StatedSkein.mk orientation R r (upperArc s μ₁)) := by
  set σ : Fin 2 → Bool → ℤˣ := Bigon.endLabels ![s, s] ![μ₀, μ₁] with hσ
  have hmk : ∀ T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ,
      (Quot.mk _ T : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ) = Quot.mk _ T' →
      StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r T' := by
    intro T T' h
    unfold StatedSkein.mk
    rw [h]
  have hlab : Bigon.inftyLabels σ = σ := by
    funext j b
    fin_cases j <;> cases b <;> rfl
  have hzero : StatedSkein.mk orientation R r (zeroTangle σ) = 0 := by
    rw [hmk _ _ (mk_zeroTangle σ)]
    exact mk_capTangle_eq_zero R r _ rfl
  have hinfty : StatedSkein.mk orientation R r (inftyTangle σ) =
      StatedSkein.mk orientation R r (pairTangle ![1, 0] Bigon.separated_twist₂ ![1, 0] σ) := by
    rw [hmk _ _ (mk_inftyTangle σ), hlab]
    exact StatedSkein.mk_eq_of_isotopic (isotopic_pairTangle σ Bigon.separated_twist₂ _ _)
  have key : StatedSkein.mk orientation R r (crossTangle σ) -
      ((r ^ 2 : Rˣ) : R) • StatedSkein.mk orientation R r (zeroTangle σ) -
      (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r (inftyTangle σ) = 0 :=
    (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule orientation R r)).2
      (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨_, _, _, isSkeinTriple_crossTangle σ, rfl⟩)))))
  rw [hzero, smul_zero, sub_zero, hinfty, hmk _ _ (mk_crossTangle σ)] at key
  rw [mk_upperArc_mul_mk_lowerArc_eq_mk R r s s μ₀ μ₁ ![0, 1],
    mk_lowerArc_mul_mk_upperArc_eq_mk R r s s μ₀ μ₁ ![1, 0]]
  exact sub_eq_zero.1 key

end BigonTriangle

end Skein
