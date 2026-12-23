/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.MullerExchange.ReturnCurve
import Canon.Lemmas.Skein.TangleComponents

/-!
# A tangle with a pinched returning arc has class zero

A tangle of a marked surface which is a closed set together with the returning arc of a pinched
crossing has the class `0`: after a change of the heights along the arc to strictly decreasing
ones, the arc bounds a disc with the vertical segment over its marked point.

## Main results

* `Skein.MullerExchange.mk_eq_zero_of_pinch_crossArc`: the class is zero.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.MullerExchange

open HalfPlaneBand KRel

/-- The part of the pictures which the returning arc and its disc fill. -/
def arcBox : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.1.1 0 ≤ 21 / 16 ∧ |q.1.1 1| ≤ 1 ∧ q.2 ∈ Icc (-(1 / 4) : ℝ) (5 / 4)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {l c ρ : ℝ}

/-- The pinched curve of the returning arc. -/
def arcCurve (ψ : EuclideanHalfSpace 2 → S) (l t : ℝ) : S :=
  ψ (blowDown l (arcPoint t))

/-- The band over the returning arc at the heights `z`, with the width of the pictures. -/
def arcBand (ψ : EuclideanHalfSpace 2 → S) (l c ρ : ℝ) (z : ℝ → ℝ) : ℝ × ℝ → S × ℝ :=
  verticalBand (arcCurve ψ l) (fun t => boxHeight c ρ (z t)) ρ

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The band over the returning arc is a pinched picture. -/
theorem arcBand_eq_pinch (ψ : EuclideanHalfSpace 2 → S) (l c ρ : ℝ) (z : ℝ → ℝ) (t s : ℝ) :
    arcBand ψ l c ρ z (t, s) = pinch ψ l c ρ (arcPoint t, z t + s / 4) := by
  refine Prod.ext rfl ?_
  simp only [arcBand, verticalBand, pinch, boxHeight]
  ring

/-- A point of the band over the returning arc at heights in `[0, 1]` is in the box. -/
theorem mem_arcBox {t s h : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hh : h ∈ Icc (0 : ℝ) 1) : (arcPoint t, h + s / 4) ∈ arcBox := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arcPoint, pt_val_zero, max_eq_left (arcFar_mem ht).1]
    exact (arcFar_mem ht).2
  · rw [arcPoint, pt_val_one]
    exact abs_arcSide_le t
  · linarith [hh.1, hs.1]
  · linarith [hh.2, hs.2]

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The band over the returning arc at its own heights is the pinched picture of the arc. -/
theorem image_arcBand (ψ : EuclideanHalfSpace 2 → S) (l c ρ : ℝ) :
    arcBand ψ l c ρ crossArcHeight '' bandRect = pinch ψ l c ρ '' crossArc := by
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨_, mem_crossArc_iff.2 ⟨t, ht, rfl, ?_⟩,
      (arcBand_eq_pinch ψ l c ρ crossArcHeight t s).symm⟩
    rw [add_sub_cancel_left, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, ht, e, h2⟩ := mem_crossArc_iff.1 hq
    refine ⟨(t, 4 * (q.2 - crossArcHeight t)), ⟨ht, ?_⟩, ?_⟩
    · obtain ⟨h3, h4⟩ := abs_le.1 h2
      constructor <;> linarith
    · rw [arcBand_eq_pinch]
      exact congrArg _ (Prod.ext e.symm (by ring))

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The pinched picture of the returning arc is in the image of the box. -/
theorem pinch_crossArc_subset (ψ : EuclideanHalfSpace 2 → S) (l c ρ : ℝ) :
    pinch ψ l c ρ '' crossArc ⊆ pinch ψ l c ρ '' arcBox := by
  rw [← image_arcBand]
  rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
  exact ⟨_, mem_arcBox ht hs (crossArcHeight_mem t),
    (arcBand_eq_pinch ψ l c ρ crossArcHeight t s).symm⟩

omit [FiniteDimensional ℝ E] in
/-- The pinched curve is smooth. -/
theorem contMDiffOn_arcCurve (hψ : IsOrientedHalfDisc o ψ) (hl : 0 < l) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arcCurve ψ l) (Icc 0 1) := by
  have h := hψ.1.comp_contMDiffOn (contMDiffOn_pt (x := fun t => l * arcFar t)
    (y := fun t => l * arcFar t * arcSide t) (T := Icc (0 : ℝ) 1)
    (contDiff_const.mul contDiff_arcFar).contDiffOn
    ((contDiff_const.mul contDiff_arcFar).mul contDiff_arcSide).contDiffOn
    fun t ht => mul_nonneg hl.le (arcFar_mem ht).1)
  refine h.congr fun t ht => ?_
  simp only [arcCurve, blowDown, arcPoint, pt_val_zero, pt_val_one, Function.comp_apply,
    max_eq_left (arcFar_mem ht).1]

omit [FiniteDimensional ℝ E] in
/-- The pinched curve has nowhere the velocity zero. -/
theorem mfderivWithin_arcCurve_ne_zero (hψ : IsOrientedHalfDisc o ψ) (hl : 0 < l) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) I (arcCurve ψ l) (Icc 0 1) t ≠ 0 := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hX := ((contDiff_arcFar.differentiable (by simp) t).hasDerivAt.const_mul l).hasFDerivAt
  have hXP := ((contDiff_const.mul (contDiff_arcFar.mul contDiff_arcSide)).differentiable
    (by simp) t : DifferentiableAt ℝ (fun s => l * (arcFar s * arcSide s)) t).hasFDerivAt
  have hg := hasMFDerivWithinAt_pt (E' := ℝ) (T := Icc (0 : ℝ) 1) ht hX.hasFDerivWithinAt
    hXP.hasFDerivWithinAt fun s hs => mul_nonneg hl.le (arcFar_mem hs).1
  have he : ∀ s ∈ Icc (0 : ℝ) 1,
      arcCurve ψ l s = ψ (pt (l * arcFar s) (l * (arcFar s * arcSide s))) := fun s hs => by
    simp only [arcCurve, blowDown, arcPoint, pt_val_zero, pt_val_one,
      max_eq_left (arcFar_mem hs).1, mul_assoc]
  have hc := (((hψ.1.mdifferentiableAt (by simp)).hasMFDerivAt
    (x := pt (l * arcFar t) (l * (arcFar t * arcSide t)))).comp_hasMFDerivWithinAt t hg
    ).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall he) (he t ht)
  rw [hc.mfderivWithin hu]
  intro h0
  have h1 := injective_mfderiv_of_preservesAt
    (hψ.2.1 (pt (l * arcFar t) (l * (arcFar t * arcSide t))))
  have h2 := h1 ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm)
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h2
  rcases deriv_arcFar_or_deriv_mul_ne ht with h | h
  · refine h ?_
    have e' : (1 : ℝ) • (l * deriv arcFar t) = 0 := e0
    simpa [hl.ne'] using e'
  · refine h ?_
    have e := (((contDiff_arcFar.mul contDiff_arcSide).differentiable (by simp) t).hasDerivAt
      ).const_mul l
    have e' : deriv (fun s => l * (arcFar s * arcSide s)) t = 0 := e1
    rw [e.deriv] at e'
    simpa [hl.ne'] using e'

/-- Heights between the heights of the arc and the decreasing ones. -/
def arcMorph (v t : ℝ) : ℝ :=
  (1 - v) * crossArcHeight t + v * arcSlope t

/-- The heights between stay in `[0, 1]`. -/
theorem arcMorph_mem {v t : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    arcMorph v t ∈ Icc (0 : ℝ) 1 :=
  convex_Icc (0 : ℝ) 1 (crossArcHeight_mem t) (arcSlope_mem ht) (sub_nonneg.2 hv.2) hv.1
    (by ring)

/-- The heights between have the heights of the arc at its ends. -/
theorem arcMorph_end (v : ℝ) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    arcMorph v t = crossArcHeight t := by
  rw [arcMorph, arcSlope_end ht]
  ring

variable [T2Space S] {P : Set S}

/-- **A tangle which is a closed set and the returning arc of a pinched crossing has class
zero.** -/
theorem mk_eq_zero_of_pinch_crossArc (R : Type*) [CommRing R] (q : Rˣ)
    (hψ : IsOrientedHalfDisc o ψ) (hl : 0 < l) (hl1 : l ≤ 1) (hρ : 0 < ρ)
    {T : StatedTangle I P Unit} {K : Set (S × ℝ)} (hK : IsClosed K)
    (hdisj : Disjoint (pinch ψ l c ρ '' arcBox) K)
    (hT : T.1.1 = K ∪ pinch ψ l c ρ '' crossArc) :
    MullerSkein.mk o P R q T = 0 := by
  obtain ⟨n, m, cl, a, σ, hp, hB, he⟩ := T.2
  have hset : bandSystemSet cl a = K ∪ pinch ψ l c ρ '' crossArc := hB.symm.trans hT
  set A : Set (S × ℝ) := pinch ψ l c ρ '' crossArc with hA
  set A₀ := arcBand ψ l c ρ crossArcHeight with hA₀
  have hAK : Disjoint A K := hdisj.mono_left (pinch_crossArc_subset ψ l c ρ)
  have hAimg : A₀ '' bandRect = A := image_arcBand ψ l c ρ
  have h0r : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have hAconn : IsPreconnected A := by
    rw [← hAimg]
    exact (isPreconnected_Icc.prod isPreconnected_Icc).image _ (contMDiffOn_verticalArc
      (contMDiffOn_arcCurve hψ hl) ((contDiff_const.add (contDiff_const.mul
        contDiff_crossArcHeight)).contDiffOn)).continuousOn
  have hAclosed : IsClosed A := by
    rw [← hAimg]
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (contMDiffOn_verticalArc
      (contMDiffOn_arcCurve hψ hl) ((contDiff_const.add (contDiff_const.mul
        contDiff_crossArcHeight)).contDiffOn)).continuousOn).isClosed
  have hbdy : ∀ {z : ℝ → ℝ} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ s,
      (arcBand ψ l c ρ z (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1) := by
    intro z t ht s
    rw [I.boundary_of_boundaryless_right, arcBand_eq_pinch]
    refine (and_iff_left (mem_univ _)).trans ?_
    rw [pinch_fst_mem_boundary_iff hψ hl, arcPoint, pt_val_zero,
      max_eq_left (arcFar_mem ht).1, arcFar_eq_zero_iff ht]
  -- the band through the first end of the arc sweeps out the arc
  have hstart : A₀ (0, 0) ∈ bandSystemSet cl a := hset ▸ Or.inr (hAimg ▸ mem_image_of_mem A₀ h0r)
  obtain ⟨j, t₀, ht₀, s₀, hs₀, hj⟩ :=
    hp.exists_end_of_mem_boundary hstart ((hbdy h0r.1 0).2 (Or.inl rfl))
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hjA : a j '' bandRect = A := by
    refine Subset.antisymm ?_ fun y hy => hp.mem_arc_of_joined ⟨_, ⟨ht₀', hs₀⟩, hj⟩
      (Joined.of_isPreconnected hAconn (fun z hz => hset ▸ Or.inr hz)
        (hAimg ▸ mem_image_of_mem A₀ h0r) hy)
    have hsub : a j '' bandRect ⊆ A ∪ K := by
      rw [union_comm, ← hset]
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨j, x, hx, rfl⟩)
    have hconn : IsPreconnected (a j '' bandRect) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hp.1.2.1 j).continuousOn
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hconn) A K hAclosed hK hsub
      (by rw [hAK.inter_eq, inter_empty])).resolve_right fun hle => ?_
    exact Set.disjoint_left.1 hAK (hAimg ▸ mem_image_of_mem A₀ h0r)
      (hle ⟨(t₀, s₀), ⟨ht₀', hs₀⟩, hj⟩)
  -- the other bands are in the closed set
  have hrest : ∀ i, i ≠ j → a i '' bandRect ⊆ K := by
    rintro i hi _ ⟨x, hx, rfl⟩
    have hm : a i x ∈ K ∪ A := hset ▸
      (show a i x ∈ bandSystemSet cl a from Or.inr (mem_iUnion.2 ⟨i, x, hx, rfl⟩))
    rcases hm with h | h
    · exact h
    · obtain ⟨y, hy, e⟩ := hjA.symm ▸ h
      exact absurd (hp.1.2.2.2.1 i j x hx y hy e.symm).1 hi
  have hcl : bandSet cl ⊆ K := by
    intro x hx
    have hm : x ∈ K ∪ A := hset ▸ (show x ∈ bandSystemSet cl a from Or.inl hx)
    rcases hm with h | h
    · exact h
    · exact absurd (mem_iUnion.2 ⟨j, hjA.symm ▸ h⟩) (Set.disjoint_left.1 hp.1.2.2.2.2.2 hx)
  -- the family of bands over the arc
  set B : ℝ → ℝ × ℝ → S × ℝ := fun v => arcBand ψ l c ρ (arcMorph v) with hBdef
  have hBbox : ∀ v ∈ Icc (0 : ℝ) 1, B v '' bandRect ⊆ pinch ψ l c ρ '' arcBox := by
    rintro v hv _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact ⟨_, mem_arcBox ht hs (arcMorph_mem hv ht),
      (arcBand_eq_pinch ψ l c ρ (arcMorph v) t s).symm⟩
  have hBend : ∀ v, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, B v (t, s) = A₀ (t, s) := fun v t ht s => by
    simp [hBdef, hA₀, arcBand, arcMorph_end v ht]
  have hsm : ∀ v, ContDiff ℝ ∞ fun t => boxHeight c ρ (arcMorph v t) := fun v =>
    contDiff_const.add (contDiff_const.mul ((contDiff_const.mul contDiff_crossArcHeight).add
      (contDiff_const.mul contDiff_arcSlope)))
  have hinj : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ bandRect, ∀ y ∈ bandRect, B v x = B v y → x = y := by
    rintro v hv ⟨t, s⟩ ⟨ht, hs⟩ ⟨t', s'⟩ ⟨ht', hs'⟩ e
    have hp1 : t = t' := by
      rw [hBdef] at e
      simp only [arcBand_eq_pinch] at e
      obtain ⟨b0, b1, -⟩ := mem_arcBox ht hs (arcMorph_mem hv ht)
      obtain ⟨b0', b1', -⟩ := mem_arcBox ht' hs' (arcMorph_mem hv ht')
      rcases (arcFar_mem ht).1.lt_or_eq with hpos | hz
      · have he := eq_of_pinch_eq hψ hl hl1 hρ (b0.trans (by norm_num))
          (b1.trans (by norm_num)) (b0'.trans (by norm_num)) (b1'.trans (by norm_num))
          (by rw [arcPoint, pt_val_zero, max_eq_left (arcFar_mem ht).1]; exact hpos) e
        obtain ⟨g0, g1⟩ := pt_eq_iff.1 (congrArg Prod.fst he)
        rw [max_eq_left (arcFar_mem ht).1, max_eq_left (arcFar_mem ht').1] at g0
        exact eq_of_arcFar_eq g0 g1
      · have hb := (pinch_fst_mem_boundary_iff (c := c) (ρ := ρ) hψ hl
          (q := (arcPoint t, arcMorph v t + s / 4))).2
          (by simp [arcPoint, pt_val_zero, ← hz])
        rw [e, pinch_fst_mem_boundary_iff hψ hl] at hb
        simp only [arcPoint, pt_val_zero, max_eq_left (arcFar_mem ht').1] at hb
        have h1 := (arcFar_eq_zero_iff ht).1 hz.symm
        have h2 := (arcFar_eq_zero_iff ht').1 hb
        have e2 := congrArg Prod.snd e
        simp only [pinch, boxHeight, add_right_inj, mul_eq_mul_left_iff] at e2
        replace e2 := e2.resolve_right (by positivity)
        rw [arcMorph_end v (by rcases h1 with rfl | rfl <;> simp),
          arcMorph_end v (by rcases h2 with rfl | rfl <;> simp)] at e2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          simp only [crossArcHeight_zero, crossArcHeight_one] at e2 <;>
            first | rfl | linarith [hs.1, hs.2, hs'.1, hs'.2]
    subst hp1
    have e2 := congrArg Prod.snd e
    simp only [hBdef, arcBand, verticalBand, add_right_inj, mul_eq_mul_left_iff] at e2
    rw [e2.resolve_right hρ.ne']
  have hpar : ∀ v ∈ Icc (0 : ℝ) 1, IsTangleParam I P cl (Function.update a j (B v)) := by
    intro v hv
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9⟩ := hp
    have hd : ∀ {x}, x ∈ B v '' bandRect → x ∉ K := fun hx =>
      Set.disjoint_left.1 hdisj (hBbox v hv hx)
    have hcases : ∀ i, (i = j ∧ Function.update a j (B v) i = B v) ∨
        (i ≠ j ∧ Function.update a j (B v) i = a i) := fun i => by
      rcases eq_or_ne i j with rfl | hi
      · exact .inl ⟨rfl, Function.update_self ..⟩
      · exact .inr ⟨hi, Function.update_of_ne hi ..⟩
    refine ⟨⟨h1, fun i => ?_, fun i => ?_, fun i i' x hx y hy e => ?_, fun i => ?_, ?_⟩,
      fun i => ?_, fun i => ?_, ?_⟩
    · rcases hcases i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact contMDiffOn_verticalArc (contMDiffOn_arcCurve hψ hl) (hsm v).contDiffOn
      · exact h2 i
    · rcases hcases i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact fun x hx => injective_mfderivWithin_verticalArc hx
          ((contMDiffOn_arcCurve hψ hl x.1 hx.1).mdifferentiableWithinAt (by simp))
          (mfderivWithin_arcCurve_ne_zero hψ hl hx.1)
          ((hsm v).differentiable (by simp) x.1).differentiableWithinAt hρ.ne'
      · exact h3 i
    · rcases hcases i with ⟨rfl, ei⟩ | ⟨hi, ei⟩ <;>
        rcases hcases i' with ⟨rfl, ei'⟩ | ⟨hi', ei'⟩ <;> simp only [ei, ei'] at e
      · exact ⟨rfl, hinj v hv x hx y hy e⟩
      · exact absurd (hrest i' hi' ⟨y, hy, e.symm⟩) (hd ⟨x, hx, rfl⟩)
      · exact absurd (hrest i hi ⟨x, hx, e⟩) (hd ⟨y, hy, rfl⟩)
      · exact h4 i i' x hx y hy e
    · rcases hcases i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact fun x hx => hbdy hx.1 x.2
      · exact h5 i
    · refine Set.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx'
      rcases hcases i with ⟨-, e⟩ | ⟨hi, e⟩
      · rw [e] at hx
        exact hd ⟨y, hy, rfl⟩ (hcl hx)
      · rw [e] at hx
        exact Set.disjoint_left.1 h6 hx (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
    · rcases hcases i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · intro t ht s hs
        refine ⟨?_, rfl⟩
        have hm : A₀ (t, 0) ∈ a j '' bandRect := hjA ▸ hAimg ▸ mem_image_of_mem A₀
          (show (t, (0 : ℝ)) ∈ bandRect from
            ⟨by rcases ht with rfl | rfl <;> simp, by norm_num⟩)
        obtain ⟨x, hx, ex⟩ := hm
        have hxb : x.1 = 0 ∨ x.1 = 1 := (h5 j x hx).1 (ex ▸ (hbdy
          (by rcases ht with rfl | rfl <;> simp) 0).2 (by simpa using ht))
        have h := (h7 j x.1 (by simpa using hxb) x.2 hx.2).1
        rw [ex] at h
        exact h
      · exact h7 i
    · rcases hcases i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · intro t _ s _ s' _ hlt
        simp only [hBdef, arcBand, verticalBand, add_lt_add_iff_left]
        exact mul_lt_mul_of_pos_left hlt hρ
      · exact h8 i
    · intro x hx y hy hxb hyb
      have key : ∀ z ∈ bandSystemSet cl (Function.update a j (B v)),
          z ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → z ∈ bandSystemSet cl a := by
        rintro z (hz | hz) hzb
        · exact Or.inl hz
        · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
          rcases hcases i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hzb ⊢
          · rw [show y = (y.1, y.2) from rfl,
              hBend v y.1 (by simpa using (hbdy hy.1 y.2).1 hzb)]
            exact Or.inr (mem_iUnion.2 ⟨j, hjA ▸ hAimg ▸ mem_image_of_mem A₀
              (show (y.1, y.2) ∈ bandRect from hy)⟩)
          · exact Or.inr (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
      exact h9 x (key x hx hxb) y (key y hy hyb) hxb hyb
  -- the isotopy to the decreasing heights
  set T' : StatedTangle I P Unit :=
    StatedTangle.ofParam (hpar 1 ⟨zero_le_one, le_rfl⟩) fun _ _ => () with hT'
  set T₀ : StatedTangle I P Unit :=
    StatedTangle.ofParam (hpar 0 ⟨le_rfl, zero_le_one⟩) fun _ _ => () with hT₀
  have h0 : B 0 = A₀ := by
    funext x
    simp [hBdef, hA₀, arcBand, arcMorph]
  have hTT₀ : T = T₀ := by
    refine StatedTangle.ext_of_fst_eq ?_
    rw [hB]
    change bandSystemSet cl a = bandSystemSet cl (Function.update a j (B 0))
    refine congrArg (bandSet cl ∪ ·) (iUnion_congr fun i => ?_)
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self, h0, hjA, hAimg]
    · rw [Function.update_of_ne hi]
  have hiso : T₀.IsotopicB T' := by
    refine ⟨n, m, fun _ => cl, fun v => Function.update a j (B v), fun _ _ => (), ⟨fun i => ?_,
      fun i => ?_⟩, hpar, rfl, rfl⟩
    · exact (hp.1.1.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)
    · rcases eq_or_ne i j with rfl | hi
      · simp only [Function.update_self]
        have hpr : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 := contDiff_fst.comp contDiff_snd
        exact ((contMDiffOn_arcCurve hψ hl).comp
          (contMDiff_iff_contDiff.2 hpr).contMDiffOn
          fun z (hz : z ∈ (univ : Set ℝ) ×ˢ bandRect) => hz.2.1).prodMk
          (contMDiffOn_iff_contDiffOn.2 (((contDiff_const.add (contDiff_const.mul
            (((contDiff_const.sub contDiff_fst).mul (contDiff_crossArcHeight.comp hpr)).add
              (contDiff_fst.mul (contDiff_arcSlope.comp hpr))))).add
            (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).contDiffOn
            (s := (univ : Set ℝ) ×ˢ bandRect)))
      · simp only [Function.update_of_ne hi]
        exact (hp.1.2.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn
          fun z hz => hz.2
  rw [hTT₀, MullerSkein.mk_eq_of_isotopic o P R q hiso]
  -- the tangle without the arc
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := j.isLt; omega⟩
  set a₁ := Function.update a j (B 1)
  have hW := (hpar 1 ⟨zero_le_one, le_rfl⟩).comp_injective
    (f := j.succAbove) Fin.succAbove_right_injective
  set W : StatedTangle I P Unit := StatedTangle.ofParam hW fun _ _ => () with hWdef
  have hWK : W.1.1 ⊆ K := by
    rintro x (hx | hx)
    · exact hcl hx
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      exact hrest _ (Fin.succAbove_ne j i)
        ⟨y, hy, by simp⟩
  have ha₁ : a₁ j = B 1 := Function.update_self ..
  refine MullerSkein.mk_contractibleArc o P R q (T := W) ?_
  refine ⟨n, k + 1, cl, a₁, fun _ _ => (), j,
    fun x => pinch ψ l c ρ (pt (x.2 * arcFar x.1) (arcSide x.1), arcSlope x.1),
    hpar 1 ⟨zero_le_one, le_rfl⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨-, -, -, h4, -, h6⟩, -⟩ := hpar 1 ⟨zero_le_one, le_rfl⟩
    refine Prod.ext ?_ (funext fun u => ?_)
    · ext x
      simp only [hWdef, StatedTangle.ofParam, bandSystemSet, arcBandSet, mem_union, mem_iUnion,
        mem_sdiff]
      constructor
      · rintro (hx | ⟨i, y, hy, rfl⟩)
        · exact ⟨Or.inl hx, fun ⟨y, hy, e⟩ => Set.disjoint_left.1 h6 hx
            (mem_iUnion.2 ⟨j, y, hy, e⟩)⟩
        · exact ⟨Or.inr ⟨_, y, hy, rfl⟩, fun ⟨y', hy', e⟩ =>
            Fin.succAbove_ne j i (h4 _ j y hy y' hy' e.symm).1⟩
      · rintro ⟨hx | ⟨i, y, hy, rfl⟩, hne⟩
        · exact Or.inl hx
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq
            (fun e : i = j => hne ⟨y, hy, by rw [e]⟩)
          exact Or.inr ⟨i', y, hy, rfl⟩
    · have hz : ∀ b : Bool, ∀ s ∈ Icc (-1 : ℝ) 1, (endParam b, s) ∈ bandRect := fun b s hs =>
        ⟨by cases b <;> simp [endParam], hs⟩
      ext x
      simp only [hWdef, StatedTangle.ofParam, mem_sdiff, mem_bandEnds_iff]
      constructor
      · rintro ⟨⟨i, b⟩, hu, s, hs, rfl⟩
        exact ⟨⟨(j.succAbove i, b), hu, s, hs, rfl⟩, fun ⟨y', hy', e⟩ =>
          Fin.succAbove_ne j i (h4 _ j _ (hz b s hs) y' hy' e.symm).1⟩
      · rintro ⟨⟨⟨i, b⟩, hu, s, hs, rfl⟩, hne⟩
        obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq
          (fun e : i = j => hne ⟨_, hz b s hs, by rw [e]⟩)
        exact ⟨(i', b), hu, s, hs, rfl⟩
  · refine (Continuous.prodMk (hψ.1.continuous.comp ?_) ?_).continuousOn
    · have hX := contDiff_arcFar.continuous
      have hY := contDiff_arcSide.continuous
      simp only [blowDown, pt_val_zero, pt_val_one]
      exact (𝓡∂ 2).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
    · have hZ := contDiff_arcSlope.continuous
      simp only [boxHeight]
      fun_prop
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [ha₁, hBdef]
      simp only [arcBand_eq_pinch, one_mul, zero_div, add_zero]
      simp [arcPoint, arcMorph]
    · have hm : A₀ (0, 0) ∈ a j '' bandRect := ⟨_, ⟨ht₀', hs₀⟩, hj⟩
      have hX := (hp.2.1 j t₀ ht₀ s₀ hs₀).1
      rw [hj] at hX
      have h0z : (pt (0 * arcFar t) (arcSide t)).val 0 = 0 := by simp [pt_val_zero]
      dsimp only
      rw [pinch_of_val_zero ψ l c ρ (q := (pt (0 * arcFar t) (arcSide t), arcSlope t)) h0z]
      have h00 : (A₀ (0, 0)).1 = ψ (pt 0 0) := by
        rw [hA₀, arcBand_eq_pinch, pinch_of_val_zero ψ l c ρ (by
          simp [arcPoint, pt_val_zero, (arcFar_eq_zero_iff h0r.1).2 (Or.inl rfl)])]
      rw [h00] at hX
      exact hX
  · intro u _
    rw [ha₁, hBdef]
    simp only [arcBand_eq_pinch, zero_div, add_zero]
    constructor <;>
    · rw [pinch_of_val_zero ψ l c ρ, pinch_of_val_zero ψ l c ρ] <;>
        simp [arcPoint, pt_val_zero, arcMorph, (arcFar_eq_zero_iff h0r.1).2 (Or.inl rfl),
          (arcFar_eq_zero_iff (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)).2 (Or.inr rfl)]
  · rintro ⟨t, u⟩ ⟨ht, hu⟩ ⟨t', u'⟩ ⟨ht', hu'⟩ e
    have hnn := mul_nonneg hu.1 (arcFar_mem ht).1
    have hnn' := mul_nonneg hu'.1 (arcFar_mem ht').1
    have e2 := congrArg Prod.snd e
    simp only [pinch, boxHeight, add_right_inj, mul_eq_mul_left_iff] at e2
    obtain rfl : t = t' := strictAntiOn_arcSlope.injOn ht ht'
      (e2.resolve_right (by positivity))
    by_cases hz : arcFar t = 0
    · exact Or.inr ⟨rfl, (arcFar_eq_zero_iff ht).1 hz⟩
    left
    have hle : ∀ w ∈ Icc (0 : ℝ) 1, (pt (w * arcFar t) (arcSide t)).val 0 ≤ 2 := fun w hw => by
      rw [pt_val_zero, max_le_iff]
      exact ⟨(mul_le_of_le_one_left (arcFar_mem ht).1 hw.2).trans
        ((arcFar_mem ht).2.trans (by norm_num)), by norm_num⟩
    have hy : |(pt (u * arcFar t) (arcSide t)).val 1| ≤ 3 / 2 ∧
        |(pt (u' * arcFar t) (arcSide t)).val 1| ≤ 3 / 2 := by
      simp only [pt_val_one]
      exact ⟨(abs_arcSide_le t).trans (by norm_num), (abs_arcSide_le t).trans (by norm_num)⟩
    rcases (mul_pos_iff_of_pos_right ((arcFar_mem ht).1.lt_of_ne' hz)).symm with hiff
    rcases hu.1.lt_or_eq with h | rfl
    · have he := eq_of_pinch_eq hψ hl hl1 hρ (hle u hu) hy.1 (hle u' hu') hy.2
        (by rw [pt_val_zero, max_eq_left hnn]; exact hiff.1 h) e
      obtain ⟨g0, -⟩ := pt_eq_iff.1 (congrArg Prod.fst he)
      rw [max_eq_left hnn, max_eq_left hnn'] at g0
      exact Prod.ext rfl (mul_right_cancel₀ hz g0)
    · have hb := (pinch_fst_mem_boundary_iff (c := c) (ρ := ρ) hψ hl
        (q := (pt (0 * arcFar t) (arcSide t), arcSlope t))).2 (by simp [pt_val_zero])
      dsimp only at e
      rw [e, pinch_fst_mem_boundary_iff hψ hl] at hb
      simp only [pt_val_zero, max_eq_left hnn'] at hb
      exact Prod.ext rfl ((mul_eq_zero.1 hb).resolve_right hz).symm
  · refine hdisj.mono ?_ hWK
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    refine ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [pt_val_zero, max_le_iff]
      exact ⟨(mul_le_of_le_one_left (arcFar_mem ht).1 hu.2).trans (arcFar_mem ht).2,
        by norm_num⟩
    · rw [pt_val_one]
      exact abs_arcSide_le t
    · exact ⟨by linarith [(arcSlope_mem ht).1], by linarith [(arcSlope_mem ht).2]⟩

end Skein.MullerExchange
