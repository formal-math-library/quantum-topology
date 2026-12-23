/-
The chord lemma at the ends of a family of arcs of the thickened strip.
-/
import Canon.Lemmas.Skein.BigonCollarBasic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The chord lemma at the ends of a family of arcs

Let `F` be a smooth family of arcs of the slab `0 ≤ x ≤ 1` of the space, in coordinates, with
the time as first variable, whose ends `t = 0` lie on the two walls and whose velocity at the
end is not zero.  The velocity `v` at the end points into the slab or along the wall, and the
scalar product of the core with `v` increases strictly on a segment `[0, ρ]` of parameters
which does not depend on the time.  So two points of the core at parameters `≤ ρ` never differ
by an outward multiple of the normal of the wall: the chord from the first one to the second
one has a positive scalar product with `v`.

This is what makes the collar of a germ of a tangle of the bigon (`Skein.Bigon.collarArc`)
injective near its ends: there the later point of the core is shifted outwards less than the
earlier one.

## Main results

* `Skein.Bigon.exists_pos_forall_chord_ne_zero`: the chord lemma at the end `t = 0`.
* `Skein.Bigon.exists_pos_forall_chord_ne_one`: the chord lemma at the end `t = 1`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.Bigon

/-- A continuous function on the square which is positive on the side `t = 0` is positive on a
strip `0 ≤ t ≤ ρ`. -/
private theorem exists_pos_forall_pos {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < g (u, 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) ρ, 0 < g (u, t) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hB : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' Iic 0) :=
    hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic)
      inter_subset_left
  rcases ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' Iic 0).eq_empty_or_nonempty with hne | hne
  · refine ⟨1, one_pos, le_rfl, fun u hu t ht => ?_⟩
    by_contra h
    have : (u, t) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' Iic 0 := ⟨⟨hu, ht⟩, not_lt.1 h⟩
    rw [hne] at this
    exact this
  · obtain ⟨k, hk, hmin⟩ := hB.exists_isMinOn hne
      (f := fun q : ℝ × ℝ => q.2) (by fun_prop)
    have hk0 : 0 < k.2 := by
      rcases hk.1.2.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 := h0 k.1 hk.1.1
        have h2 : g k ≤ 0 := hk.2
        have h3 : k = (k.1, 0) := by rw [h]
        rw [h3] at h2
        linarith
    refine ⟨min (k.2 / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
      fun u hu t ht => ?_⟩
    by_contra h
    have h1 : t ≤ k.2 / 2 := ht.2.trans (min_le_left _ _)
    have h2 : t ≤ 1 := ht.2.trans (min_le_right _ _)
    have h3 : k.2 ≤ t := hmin (a := (u, t)) ⟨⟨hu, ⟨ht.1, h2⟩⟩, not_lt.1 h⟩
    linarith

variable {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- At an end on a wall the velocity of the core points into the slab or along the wall. -/
private theorem cone_zero (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hx : ∀ q, (F q).1 ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hwall : (F (u, 0, 0)).1 = 0 ∨ (F (u, 0, 0)).1 = 1) :
    0 ≤ (1 - 2 * (F (u, 0, 0)).1) * (dT F u 0).1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd : HasFDerivWithinAt (fun t : ℝ => (F (u, t, 0)).1)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dT F u 0).1) (Icc (0 : ℝ) 1) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
      (hasDerivWithinAt_dT hF u h0)).hasFDerivWithinAt
  have hy : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one])
  rcases hwall with h | h
  · have hmin : IsLocalMinOn (fun t : ℝ => (F (u, t, 0)).1) (Icc (0 : ℝ) 1) 0 :=
      Filter.Eventually.of_forall fun t => by
        show (F (u, 0, 0)).1 ≤ (F (u, t, 0)).1
        rw [h]; exact (hx _).1
    have h1 := hmin.hasFDerivWithinAt_nonneg hd hy
    rw [h]
    simpa using h1
  · have hmax : IsLocalMaxOn (fun t : ℝ => (F (u, t, 0)).1) (Icc (0 : ℝ) 1) 0 :=
      Filter.Eventually.of_forall fun t => by
        show (F (u, t, 0)).1 ≤ (F (u, 0, 0)).1
        rw [h]; exact (hx _).2
    have h1 := hmax.hasFDerivWithinAt_nonpos hd hy
    rw [h]
    have h2 : (dT F u 0).1 ≤ 0 := by simpa using h1
    linarith

/-- **The chord lemma at the end `t = 0`.**  For a smooth family of arcs of the slab
`0 ≤ x ≤ 1` whose ends `t = 0` lie on the walls, with a velocity which is not zero there, two
points of a core at parameters `τ < τ' ≤ ρ` never differ by an outward multiple of the normal
of the wall, for some `ρ > 0` which does not depend on the time. -/
theorem exists_pos_forall_chord_ne_zero
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hx : ∀ q, (F q).1 ∈ Icc (0 : ℝ) 1)
    (hwall : ∀ u ∈ Icc (0 : ℝ) 1, (F (u, 0, 0)).1 = 0 ∨ (F (u, 0, 0)).1 = 1)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, dT F u 0 ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) ρ, ∀ τ' ∈ Icc (0 : ℝ) ρ,
      τ < τ' → ∀ c : ℝ, 0 ≤ c →
        F (u, τ', 0) - F (u, τ, 0) ≠ (-(c * (1 - 2 * (F (u, 0, 0)).1)), 0, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hT : ContinuousOn (fun z : ℝ × ℝ => dT F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_dT hF).mono fun z hz => ⟨mem_univ _, hz.2⟩
  have hV : ContinuousOn (fun z : ℝ × ℝ => dT F z.1 0) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_dT hF).comp (f := fun z : ℝ × ℝ => ((z.1, 0) : ℝ × ℝ)) (by fun_prop)
      fun z _ => ⟨mem_univ _, h0⟩
  have hg : ContinuousOn (fun z : ℝ × ℝ => (dT F z.1 z.2).1 * (dT F z.1 0).1 +
      (dT F z.1 z.2).2.1 * (dT F z.1 0).2.1 + (dT F z.1 z.2).2.2 * (dT F z.1 0).2.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((hT.fst.mul hV.fst).add (hT.snd.fst.mul hV.snd.fst)).add (hT.snd.snd.mul hV.snd.snd)
  obtain ⟨ρ, hρ, hρ1, hpos⟩ := exists_pos_forall_pos hg fun u hu => by
    have hv := hne u hu
    have h1 : (dT F u 0).1 ≠ 0 ∨ (dT F u 0).2.1 ≠ 0 ∨ (dT F u 0).2.2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (Prod.ext hcon.1 (Prod.ext hcon.2.1 hcon.2.2))
    rcases h1 with h | h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (dT F u 0).2.1,
        mul_self_nonneg (dT F u 0).2.2]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (dT F u 0).1,
        mul_self_nonneg (dT F u 0).2.2]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (dT F u 0).1,
        mul_self_nonneg (dT F u 0).2.1]
  refine ⟨ρ, hρ, hρ1, fun u hu τ hτ τ' hτ' hlt c hc heq => ?_⟩
  -- the scalar product of the core with the velocity at the end
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ =>
      (F (u, t, 0)).1 * (dT F u 0).1 + (F (u, t, 0)).2.1 * (dT F u 0).2.1 +
        (F (u, t, 0)).2.2 * (dT F u 0).2.2)
      ((dT F u t).1 * (dT F u 0).1 + (dT F u t).2.1 * (dT F u 0).2.1 +
        (dT F u t).2.2 * (dT F u 0).2.2) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hd := hasDerivWithinAt_dT hF u ht
    have h1 : HasDerivWithinAt (fun t : ℝ => (F (u, t, 0)).1) (dT F u t).1 (Icc (0 : ℝ) 1) t :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hd
    have h2 : HasDerivWithinAt (fun t : ℝ => (F (u, t, 0)).2.1) (dT F u t).2.1
        (Icc (0 : ℝ) 1) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hd
    have h3 : HasDerivWithinAt (fun t : ℝ => (F (u, t, 0)).2.2) (dT F u t).2.2
        (Icc (0 : ℝ) 1) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hd
    exact ((h1.mul_const _).add (h2.mul_const _)).add (h3.mul_const _)
  have hsub : Icc (0 : ℝ) ρ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hρ1
  have hmono : StrictMonoOn (fun t : ℝ =>
      (F (u, t, 0)).1 * (dT F u 0).1 + (F (u, t, 0)).2.1 * (dT F u 0).2.1 +
        (F (u, t, 0)).2.2 * (dT F u 0).2.2) (Icc (0 : ℝ) ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ρ)
      (fun t ht => ((hderiv t (hsub ht)).continuousWithinAt).mono hsub) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := hsub ⟨ht.1.le, ht.2.le⟩
    have hat := (hderiv t ht1).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hρ1))
    rw [hat.deriv]
    exact hpos u hu t ⟨ht.1.le, ht.2.le⟩
  have hlt' := hmono hτ hτ' hlt
  have hcone := cone_zero hF hx (hwall u hu)
  have e1 : (F (u, τ', 0)).1 - (F (u, τ, 0)).1 = -(c * (1 - 2 * (F (u, 0, 0)).1)) := by
    simpa using congrArg Prod.fst heq
  have e2 : (F (u, τ', 0)).2.1 - (F (u, τ, 0)).2.1 = 0 := by
    simpa using congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) heq
  have e3 : (F (u, τ', 0)).2.2 - (F (u, τ, 0)).2.2 = 0 := by
    simpa using congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) heq
  have hlt'' : (F (u, τ, 0)).1 * (dT F u 0).1 + (F (u, τ, 0)).2.1 * (dT F u 0).2.1 +
      (F (u, τ, 0)).2.2 * (dT F u 0).2.2 < (F (u, τ', 0)).1 * (dT F u 0).1 +
      (F (u, τ', 0)).2.1 * (dT F u 0).2.1 + (F (u, τ', 0)).2.2 * (dT F u 0).2.2 := hlt'
  have e2' : (F (u, τ', 0)).2.1 = (F (u, τ, 0)).2.1 := by linarith
  have e3' : (F (u, τ', 0)).2.2 = (F (u, τ, 0)).2.2 := by linarith
  rw [e2', e3'] at hlt''
  have h4 : 0 < ((F (u, τ', 0)).1 - (F (u, τ, 0)).1) * (dT F u 0).1 := by nlinarith
  rw [e1] at h4
  nlinarith [mul_nonneg hc hcone]

/-- **The chord lemma at the end `t = 1`.**  For a smooth family of arcs of the slab
`0 ≤ x ≤ 1` whose ends `t = 1` lie on the walls, with a velocity which is not zero there, two
points of a core at parameters `1 - ρ ≤ τ < τ'` never differ by an outward multiple of the
normal of the wall, for some `ρ > 0` which does not depend on the time. -/
theorem exists_pos_forall_chord_ne_one
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hx : ∀ q, (F q).1 ∈ Icc (0 : ℝ) 1)
    (hwall : ∀ u ∈ Icc (0 : ℝ) 1, (F (u, 1, 0)).1 = 0 ∨ (F (u, 1, 0)).1 = 1)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, dT F u 1 ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (1 - ρ) 1, ∀ τ' ∈ Icc (1 - ρ) 1,
      τ < τ' → ∀ c : ℝ, 0 ≤ c →
        F (u, τ, 0) - F (u, τ', 0) ≠ (-(c * (1 - 2 * (F (u, 1, 0)).1)), 0, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the family with the arcs run through backwards
  have hR : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => F (q.1, 1 - q.2.1, q.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    hF.comp (f := fun q : ℝ × ℝ × ℝ => ((q.1, 1 - q.2.1, q.2.2) : ℝ × ℝ × ℝ))
      (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((q.1, 1 - q.2.1, q.2.2) : ℝ × ℝ × ℝ)).contDiffOn
      fun q hq => ⟨mem_univ _, ⟨by linarith [hq.2.1.2], by linarith [hq.2.1.1]⟩, mem_univ _⟩
  have hdT : ∀ u : ℝ, dT (fun q : ℝ × ℝ × ℝ => F (q.1, 1 - q.2.1, q.2.2)) u 0 = -dT F u 1 := by
    intro u
    have ha := hasDerivWithinAt_dT hR u h0
    have hb : HasDerivWithinAt (fun t : ℝ => F (u, 1 - t, 0)) (-dT F u 1) (Icc (0 : ℝ) 1) 0 := by
      have hc : HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Icc (0 : ℝ) 1) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_sub 1).hasDerivWithinAt
      have hd : HasDerivWithinAt (fun t : ℝ => F (u, t, 0)) (dT F u 1) (Icc (0 : ℝ) 1)
          (1 - 0) := by
        rw [sub_zero]; exact hasDerivWithinAt_dT hF u h1
      rw [← neg_one_smul ℝ (dT F u 1)]
      exact hd.scomp (0 : ℝ) hc fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _ ha hb
  obtain ⟨ρ, hρ, hρ1, hch⟩ := exists_pos_forall_chord_ne_zero hR (fun q => hx _)
    (fun u hu => by simpa using hwall u hu)
    (fun u hu => by rw [hdT u]; exact neg_ne_zero.2 (hne u hu))
  refine ⟨ρ, hρ, hρ1, fun u hu τ hτ τ' hτ' hlt c hc heq => ?_⟩
  refine hch u hu (1 - τ') ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩ (1 - τ)
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ (by linarith) c hc ?_
  simpa using heq

end Skein.Bigon
