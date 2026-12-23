/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.BandLift
import Canon.Lemmas.Skein.Cut.CollarClosedBand
import Canon.Lemmas.Skein.Cut.CollarEdges
import Canon.Lemmas.Skein.Cut.CollarOpen
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Skein.GraphBand
import Canon.Lemmas.Skein.Relative.Narrow
import Canon.Lemmas.Skein.TanglePieceCount

/-!
# Transitions of the ends over a wall into a band chart

Let `j : S₁ → S` cut the surface `S` along a wall, and let a tangle of the cut surface sweep out
the preimage of a tangle of `S`.  Two ends of the tangle upstairs with the same image segment
over the wall are pieces of one band of the tangle downstairs.  This file reads that band in a
band chart `b` on the strip `ℝ × [-1, 1]` (`Skein.IsBandChart`) and the thirds of the two
rectangles at these ends as transitions into it (`Skein.IsBandTransition`).

The image of a third is connected, so it lies in one band, the same for both thirds.  If this is
a rectangle, the thirds lie in it off its ends, the chart is the rectangle read through a
diffeomorphism of the line onto the open unit interval (`Skein.stripToRect`), and the transitions
are the transitions of rectangles (`Skein.rectTransition`) read back.  If it is a closed band,
the chart is the band and the transitions are lifts of the thirds to the strip
(`Skein.IsBandFamily.exists_continuousOn_lift`), the second one chosen so that the two end curves
agree in one point, hence everywhere.

## Main results

* `Skein.IsBandChart.injective_fderivWithin_of_comp`, `Skein.IsBandChart.abs_snd_eq_one_of_comp`:
  a smooth map `θ` of the rectangle into the strip with `b ∘ θ` an immersed rectangle which is
  open into the set off its ends has injective derivative and sends the long edges to the edges
  of the strip.
* `Skein.IsTangleParam.isBandChart_comp_stripToRect`: a rectangle of a tangle, read through the
  strip, is a band chart.
* `Skein.IsCutMap.isBandTransition_prodMap_endPart`: a smooth map into the strip which lifts the
  part of a rectangle at an end is a transition.
* `Skein.IsWallCut.exists_isBandChart`: the band chart and the two transitions.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

universe u

/-! ### Transitions into a band chart -/

section Chart

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {B : Set (S × ℝ)} {b f : ℝ × ℝ → S × ℝ} {θ : ℝ × ℝ → ℝ × ℝ}

/-- The derivative of a map `θ` of the rectangle into the strip such that `b ∘ θ` is an immersed
rectangle `f`, for a band chart `b`, is injective. -/
theorem IsBandChart.injective_fderivWithin_of_comp (hb : IsBandChart B b)
    (hθ : ContDiffOn ℝ ∞ θ bandRect) (hle : ∀ p ∈ bandRect, |(θ p).2| ≤ 1)
    (heq : ∀ p ∈ bandRect, b (θ p) = f p) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hd : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f bandRect p)) :
    Injective (fderivWithin ℝ θ bandRect p) := by
  have hmaps : MapsTo θ bandRect ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := fun q hq =>
    ⟨mem_univ _, abs_le.1 (hle q hq)⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_bandRect p hp)
  have hθd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) θ bandRect p :=
    ((hθ p hp).differentiableWithinAt (by simp)).mdifferentiableWithinAt
  have hbd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b
      ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (θ p) :=
    (hb.contMDiffOn (θ p) (hmaps hp)).mdifferentiableWithinAt (by simp)
  have hcomp := mfderivWithin_comp p hbd hθd hmaps hu
  have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (b ∘ θ) bandRect p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f bandRect p :=
    mfderivWithin_congr_of_mem (fun q hq => heq q hq) hp
  rw [hcongr, mfderivWithin_eq_fderivWithin] at hcomp
  rw [hcomp] at hd
  exact Function.Injective.of_comp hd

/-- **All points of the long edges go to the edges of the strip.**  Let `b` be a band chart of
`B` and `f = b ∘ θ` an immersed rectangle, for a smooth map `θ` of the rectangle into the strip,
which is open into `B` at the points off its two ends.  Then `θ` sends the long edges of the
rectangle to the edges of the strip, their end points included: off the ends this is
`Skein.IsBandChart.abs_snd_eq_one_of_open`, and the end points are limits of such points. -/
theorem IsBandChart.abs_snd_eq_one_of_comp [IsManifold (𝓡∂ 2) ∞ S] (hb : IsBandChart B b)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f bandRect)
    (hd : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f bandRect p))
    (hθ : ContDiffOn ℝ ∞ θ bandRect) (hle : ∀ p ∈ bandRect, |(θ p).2| ≤ 1)
    (heq : ∀ p ∈ bandRect, b (θ p) = f p)
    (hopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 → ∀ U ∈ 𝓝 p,
      ∃ O ∈ 𝓝 (f p), O ∩ B ⊆ f '' (U ∩ bandRect))
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (hp2 : |p.2| = 1) : |(θ p).2| = 1 := by
  have hcont : ContinuousOn (fun t : ℝ => |(θ (t, p.2)).2|) (Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ => ((t, p.2) : ℝ × ℝ)) (Icc (0 : ℝ) 1) := by fun_prop
    have h2 : MapsTo (fun t : ℝ => ((t, p.2) : ℝ × ℝ)) (Icc (0 : ℝ) 1) bandRect := fun t ht =>
      ⟨ht, hp.2⟩
    exact (continuous_snd.comp_continuousOn (hθ.continuousOn.comp h1 h2)).abs
  have heqOn : EqOn (fun t : ℝ => |(θ (t, p.2)).2|) (fun _ => 1) (Ioo (0 : ℝ) 1) := fun t ht =>
    have hq : ((t, p.2) : ℝ × ℝ) ∈ bandRect := ⟨Ioo_subset_Icc_self ht, hp.2⟩
    hb.abs_snd_eq_one_of_open hf hθ hle heq hq (hd _ hq) (hopen _ hq ht.1 ht.2) hp2
  exact heqOn.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (zero_ne_one' ℝ)]) hp.1

end Chart

/-! ### The chart of a rectangle -/

/-- The strip read as the rectangle without its ends: the first variable is squeezed to the
open interval `(0, 1)`. -/
def stripToRect (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + Real.arctan q.1 / Real.pi, q.2)

/-- The rectangle without its ends read as the strip: the inverse of `Skein.stripToRect`. -/
def rectToStrip (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.tan (Real.pi * (q.1 - 1 / 2)), q.2)

/-- The strip goes to the rectangle without its ends. -/
theorem stripToRect_fst_mem (q : ℝ × ℝ) : (stripToRect q).1 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan q.1
  have h2 := Real.arctan_lt_pi_div_two q.1
  have hπ := Real.pi_pos
  constructor
  · show 0 < 1 / 2 + Real.arctan q.1 / Real.pi
    have : -(1 / 2) < Real.arctan q.1 / Real.pi := by
      rw [lt_div_iff₀ hπ]
      linarith
    linarith
  · show 1 / 2 + Real.arctan q.1 / Real.pi < 1
    have : Real.arctan q.1 / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hπ]
      linarith
    linarith

/-- Reading the rectangle as the strip undoes reading the strip as the rectangle. -/
theorem rectToStrip_stripToRect (q : ℝ × ℝ) : rectToStrip (stripToRect q) = q := by
  have hπ := Real.pi_ne_zero
  refine Prod.ext ?_ rfl
  show Real.tan (Real.pi * (1 / 2 + Real.arctan q.1 / Real.pi - 1 / 2)) = q.1
  have : Real.pi * (1 / 2 + Real.arctan q.1 / Real.pi - 1 / 2) = Real.arctan q.1 := by
    field_simp
    ring
  rw [this, Real.tan_arctan]

/-- Reading the strip as the rectangle undoes reading the rectangle as the strip, off the ends
of the rectangle. -/
theorem stripToRect_rectToStrip {q : ℝ × ℝ} (hq : q.1 ∈ Ioo (0 : ℝ) 1) :
    stripToRect (rectToStrip q) = q := by
  have hπ := Real.pi_pos
  refine Prod.ext ?_ rfl
  show 1 / 2 + Real.arctan (Real.tan (Real.pi * (q.1 - 1 / 2))) / Real.pi = q.1
  rw [Real.arctan_tan (by nlinarith [hq.1]) (by nlinarith [hq.2])]
  field_simp
  ring

/-- Reading the strip as the rectangle is smooth. -/
theorem contDiff_stripToRect : ContDiff ℝ ∞ stripToRect :=
  (contDiff_const.add ((Real.contDiff_arctan.comp contDiff_fst).div_const _)).prodMk contDiff_snd

/-- Reading the rectangle as the strip is smooth off the ends of the rectangle. -/
theorem contDiffOn_rectToStrip : ContDiffOn ℝ ∞ rectToStrip (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  intro q hq
  have hπ := Real.pi_pos
  have hcos : Real.cos (Real.pi * (q.1 - 1 / 2)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩).ne'
  have h1 : ContDiffAt ℝ ∞ Real.tan (Real.pi * (q.1 - 1 / 2)) := Real.contDiffAt_tan.2 hcos
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.pi * (q.1 - 1 / 2)) q := by fun_prop
  exact ((h1.comp q h2).prodMk contDiffAt_snd).contDiffWithinAt

/-- The derivative of the map reading the strip as the rectangle is injective. -/
theorem injective_fderiv_stripToRect (q : ℝ × ℝ) : Injective (fderiv ℝ stripToRect q) := by
  have hmem : stripToRect q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨stripToRect_fst_mem q, mem_univ _⟩
  exact injective_fderiv_of_comp_eq (P := rectToStrip) (L := ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (contDiff_stripToRect.differentiable (by simp)).differentiableAt
    (((contDiffOn_rectToStrip _ hmem).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp))
    injective_id fun y => rectToStrip_stripToRect y

section Downstairs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A point of a band of a tangle has a neighbourhood which meets no other band. -/
theorem IsTangleParam.exists_nhds_inter_subset_tangleBand [T2Space S]
    (h : IsTangleParam (𝓡∂ 2) X c a) {κ : Fin n ⊕ Fin m} {x : S × ℝ}
    (hx : x ∈ tangleBand c a κ) :
    ∃ O ∈ 𝓝 x, O ∩ bandSystemSet c a ⊆ tangleBand c a κ := by
  have hcl : IsClosed (⋃ κ' ∈ {κ' : Fin n ⊕ Fin m | κ' ≠ κ}, tangleBand c a κ') :=
    (Set.toFinite _).isClosed_biUnion fun κ' _ => h.isClosed_tangleBand κ'
  refine ⟨_, hcl.isOpen_compl.mem_nhds ?_, ?_⟩
  · intro hx'
    obtain ⟨κ', hκ', hxκ'⟩ := mem_iUnion₂.1 hx'
    exact Set.disjoint_left.1 (h.pairwise_disjoint_tangleBand hκ') hxκ' hx
  · rintro y ⟨hy, hyB⟩
    rw [bandSystemSet_eq_iUnion_tangleBand] at hyB
    obtain ⟨κ', hκ'⟩ := mem_iUnion.1 hyB
    by_contra hne
    exact hy (mem_biUnion (x := κ') (fun e => hne (e ▸ hκ')) hκ')

/-- The strip `ℝ × [-1, 1]` is a set of unique differentiability. -/
theorem uniqueDiffOn_univ_prod_Icc : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))

/-- **The chart of a rectangle.**  A rectangle of a tangle, read through the strip, is a band
chart of the tangle. -/
theorem IsTangleParam.isBandChart_comp_stripToRect [T2Space S] (h : IsTangleParam (𝓡∂ 2) X c a)
    (i : Fin m) : IsBandChart (bandSystemSet c a) fun q => a i (stripToRect q) := by
  have hmaps : MapsTo stripToRect ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) bandRect := fun q hq =>
    ⟨Ioo_subset_Icc_self (stripToRect_fst_mem q), hq.2⟩
  refine ⟨(h.1.2.1 i).comp contDiff_stripToRect.contMDiff.contMDiffOn hmaps, fun p hp => ?_, ?_,
    fun p hp U hU => ?_⟩
  · exact KRel.injective_mfderivWithin_comp (h.1.2.1 i) uniqueDiffOn_univ_prod_Icc hmaps hp
      (contDiff_stripToRect.differentiable (by simp)).differentiableAt
      (injective_fderiv_stripToRect p) (h.1.2.2.1 i _ (hmaps hp))
  · rintro _ ⟨q, hq, rfl⟩
    exact Or.inr (mem_iUnion.2 ⟨i, _, hmaps hq, rfl⟩)
  · -- the part of the rectangle which is read in `U`, and the rest of the rectangle
    set V : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ ∩ rectToStrip ⁻¹' interior U with hV
    have hVo : IsOpen V := contDiffOn_rectToStrip.continuousOn.isOpen_inter_preimage
      (isOpen_Ioo.prod isOpen_univ) isOpen_interior
    have hpV : stripToRect p ∈ V := by
      refine ⟨⟨stripToRect_fst_mem p, mem_univ _⟩, ?_⟩
      show rectToStrip (stripToRect p) ∈ interior U
      rw [rectToStrip_stripToRect]
      exact mem_interior_iff_mem_nhds.2 hU
    have hcl : IsClosed (a i '' (bandRect \ V)) :=
      ((isCompact_bandRect.diff hVo).image_of_continuousOn
        ((h.1.continuousOn_arc i).mono sdiff_subset)).isClosed
    have hnot : a i (stripToRect p) ∉ a i '' (bandRect \ V) := by
      rintro ⟨q, ⟨hq, hqV⟩, hqe⟩
      exact hqV ((h.1.2.2.2.1 i i q hq _ (hmaps hp) hqe).2 ▸ hpV)
    obtain ⟨O, hO, hOsub⟩ := h.exists_nhds_inter_subset_tangleBand (κ := Sum.inr i)
      (x := a i (stripToRect p)) ⟨_, hmaps hp, rfl⟩
    refine ⟨O ∩ (a i '' (bandRect \ V))ᶜ,
      Filter.inter_mem hO (hcl.isOpen_compl.mem_nhds hnot), ?_⟩
    rintro x ⟨⟨hxO, hxK⟩, hxB⟩
    obtain ⟨q, hq, rfl⟩ := hOsub ⟨hxO, hxB⟩
    have hqV : q ∈ V := by
      by_contra hqV
      exact hxK ⟨q, ⟨hq, hqV⟩, rfl⟩
    refine ⟨rectToStrip q, ⟨interior_subset hqV.2, mem_univ _, hq.2⟩, ?_⟩
    show a i (stripToRect (rectToStrip q)) = a i q
    rw [stripToRect_rectToStrip hqV.1.1]

/-- **The transition into the chart of a rectangle.**  If a smooth rectangle `f` lies in a
rectangle `a i` of a tangle and has no boundary points, the transition from `f` to `a i`, read
in the strip, is smooth, and `f` is the chart of `a i` after it. -/
theorem IsTangleParam.contDiffOn_rectToStrip_rectTransition [T2Space S]
    [IsManifold (𝓡∂ 2) ∞ S] (h : IsTangleParam (𝓡∂ 2) X c a) (i : Fin m) {f : ℝ × ℝ → S × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f bandRect)
    (himg : f '' bandRect ⊆ a i '' bandRect)
    (hbd : ∀ p ∈ bandRect, f p ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ContDiffOn ℝ ∞ (fun p => rectToStrip (rectTransition (a i) f p)) bandRect ∧
      ∀ p ∈ bandRect, |(rectToStrip (rectTransition (a i) f p)).2| ≤ 1 ∧
        a i (stripToRect (rectToStrip (rectTransition (a i) f p))) = f p := by
  have hinj : InjOn (a i) bandRect := fun p hp q hq hpq => (h.1.2.2.2.1 i i p hp q hq hpq).2
  have hmem : ∀ p ∈ bandRect, rectTransition (a i) f p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro p hp
    have h1 := rectTransition_mem himg hp
    have h2 := apply_rectTransition himg hp
    have h3 : ¬ ((rectTransition (a i) f p).1 = 0 ∨ (rectTransition (a i) f p).1 = 1) :=
      fun h4 => hbd p hp (h2 ▸ (h.1.2.2.2.2.1 i _ h1).2 h4)
    rw [not_or] at h3
    exact ⟨⟨lt_of_le_of_ne h1.1.1 (Ne.symm h3.1), lt_of_le_of_ne h1.1.2 h3.2⟩, mem_univ _⟩
  refine ⟨contDiffOn_rectToStrip.comp
    (Skein.contDiffOn_rectTransition hf (h.1.2.1 i) hinj himg (h.1.2.2.1 i)) hmem,
    fun p hp => ⟨abs_le.2 (rectTransition_mem himg hp).2, ?_⟩⟩
  rw [stripToRect_rectToStrip (hmem p hp).1, apply_rectTransition himg hp]

end Downstairs

/-! ### The part of a rectangle at an end over the wall -/

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
  {j : S₁ → S} {W : Set S}

section Part

variable {n₁ m₁ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
  {B : Set (S × ℝ)}

omit [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The part at an end of a rectangle of a tangle which sweeps out the preimage of `B` lies in
`B`. -/
theorem prodMap_endPart_mem (hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' B) (k : Fin m₁)
    (e : Bool) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Prod.map j id (a₁ k (endPart e c p)) ∈ B := by
  have h1 : a₁ k (endPart e c p) ∈ bandSystemSet c₁ a₁ :=
    Or.inr (mem_iUnion.2 ⟨k, _, endPart_mem_bandRect e hc0 hc1 hp, rfl⟩)
  rw [hset] at h1
  exact h1

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The part of a rectangle at an end over the wall, shorter than the rectangle, has no boundary
points in the glued surface. -/
theorem IsCutMap.prodMap_endPart_notMem_boundary (hj : IsCutMap j W)
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool)
    (hk : j (a₁ k (KRel.fromEnd e 0, 0)).1 ∈ W) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Prod.map j id (a₁ k (endPart e c p)) ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  intro hb
  have h1 : j (a₁ k (endPart e c p)).1 ∈ (𝓡∂ 2).boundary S :=
    Height.mem_boundary_prod_real_iff.1 hb
  have h2 : a₁ k (endPart e c p) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) :=
    Height.mem_boundary_prod_real_iff.2 (hj.mem_boundary _ h1)
  exact Set.disjoint_left.1 hj.disjoint_wall_boundary
    ((hj.prodMap_endPart_mem_wall_iff h₁ k e hk hc0 hc1 hp).2
      ((h₁.endPart_mem_boundary_iff k e hc0 hc1 hp).1 h2)) h1

omit [IsManifold (𝓡∂ 2) ∞ S₁] in
/-- **The transition of the part of a rectangle at an end into a band chart.**  Let the tangle
`(c₁, a₁)` of the cut surface sweep out the preimage of `B` and let `b` be a band chart of `B`.
A smooth map `θ` of the rectangle into the strip such that `b ∘ θ` is the part of a rectangle at
an end, shorter than the rectangle, is a transition of this part into the chart. -/
theorem IsCutMap.isBandTransition_prodMap_endPart [T2Space S₁] (hj : IsCutMap j W)
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁)
    (hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' B) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) {b : ℝ × ℝ → S × ℝ} {θ : ℝ × ℝ → ℝ × ℝ}
    (hb : IsBandChart B b) (hθ : ContDiffOn ℝ ∞ θ bandRect)
    (hle : ∀ p ∈ bandRect, |(θ p).2| ≤ 1)
    (heq : ∀ p ∈ bandRect, b (θ p) = Prod.map j id (a₁ k (endPart e c p))) :
    IsBandTransition b (fun p => Prod.map j id (a₁ k (endPart e c p))) θ where
  contDiffOn := hθ
  injective_fderivWithin _ hp := hb.injective_fderivWithin_of_comp hθ hle heq hp
    (hj.injective_mfderivWithin_prodMap_endPart h₁ k e hc0 hc1.le hp)
  abs_snd_le := hle
  apply_eq := heq
  abs_snd_eq_one _ hp hp2 :=
    hb.abs_snd_eq_one_of_comp (hj.contMDiffOn_prodMap_endPart h₁ k e hc0.le hc1.le)
      (fun _ hq => hj.injective_mfderivWithin_prodMap_endPart h₁ k e hc0 hc1.le hq) hθ hle heq
      (fun _ hq h0 h1 _ hU => hj.exists_nhds_prodMap_endPart h₁ hset k e hc0 hc1 hq h0 h1 hU)
      hp hp2

end Part

/-! ### The band chart of two ends over the wall -/

/-- **The band chart of two ends over the wall.**  Let `j` cut the surface `S` along the wall
`W`, let the tangle `(c₁, a₁)` of the cut surface sweep out the preimage of the tangle
`(cl₀, a₀)` of `S`, and let the ends `(k, e)` and `(k', e')` of the tangle upstairs have the same
image segment over the wall.  Then the band of the tangle downstairs through this segment has a
band chart `b` into which the thirds of the two rectangles at these ends have transitions `θ`,
`θ'`, and the two end curves agree in the chart wherever the two ends agree. -/
theorem IsWallCut.exists_isBandChart [T2Space S₁] (h : IsWallCut o₁ o j W) {n₁ m₁ n₀ m₀ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁)
    {cl₀ : Fin n₀ → ℝ × ℝ → S × ℝ} {a₀ : Fin m₀ → ℝ × ℝ → S × ℝ}
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl₀ a₀)
    (hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' bandSystemSet cl₀ a₀)
    (k k' : Fin m₁) (e e' : Bool) (hk : j (a₁ k (KRel.fromEnd e 0, 0)).1 ∈ W)
    (hseg : (fun s => Prod.map j id (a₁ k' (KRel.fromEnd e' 0, s))) '' Icc (-1 : ℝ) 1 =
      (fun s => Prod.map j id (a₁ k (KRel.fromEnd e 0, s))) '' Icc (-1 : ℝ) 1) :
    ∃ (b : ℝ × ℝ → S × ℝ) (θ θ' : ℝ × ℝ → ℝ × ℝ), IsBandChart (bandSystemSet cl₀ a₀) b ∧
      IsBandTransition b (fun p => Prod.map j id (a₁ k (KRel.fromEnd e (p.1 / 3), p.2))) θ ∧
      IsBandTransition b (fun p => Prod.map j id (a₁ k' (KRel.fromEnd e' (p.1 / 3), p.2))) θ' ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
        Prod.map j id (a₁ k (KRel.fromEnd e 0, s)) =
          Prod.map j id (a₁ k' (KRel.fromEnd e' 0, s')) → θ (0, s) = θ' (0, s') := by
  have hj := h.isCutMap
  have hT2 : T2Space S := hj.t2Space
  -- the thirds are the parts of length `1 / 3` at the ends
  have hfun : ∀ (k₀ : Fin m₁) (e₀ : Bool),
      (fun p : ℝ × ℝ => Prod.map j id (a₁ k₀ (KRel.fromEnd e₀ (p.1 / 3), p.2))) =
        fun p => Prod.map j id (a₁ k₀ (endPart e₀ (1 / 3) p)) := by
    intro k₀ e₀
    funext p
    simp only [endPart, one_div_mul_eq_div]
  rw [hfun k e, hfun k' e']
  have hc0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hc1 : (1 / 3 : ℝ) < 1 := by norm_num
  set A : ℝ × ℝ → S × ℝ := fun p => Prod.map j id (a₁ k (endPart e (1 / 3) p)) with hA
  set A' : ℝ × ℝ → S × ℝ := fun p => Prod.map j id (a₁ k' (endPart e' (1 / 3) p)) with hA'
  have hrect : IsPreconnected (bandRect : Set (ℝ × ℝ)) :=
    isPreconnected_Icc.prod isPreconnected_Icc
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have hend : ∀ (k₀ : Fin m₁) (e₀ : Bool) (s : ℝ),
      Prod.map j id (a₁ k₀ (endPart e₀ (1 / 3) (0, s))) =
        Prod.map j id (a₁ k₀ (KRel.fromEnd e₀ 0, s)) := by
    intro k₀ e₀ s
    simp only [endPart, mul_zero]
  have h0s : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → ((0 : ℝ), s) ∈ bandRect := fun hs =>
    ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  -- the partner end lies over the wall as well
  obtain ⟨s₀', hs₀', hs₀'eq⟩ : ∃ s₀' ∈ Icc (-1 : ℝ) 1, A' (0, s₀') = A (0, 0) := by
    have h1 : A (0, 0) ∈ (fun s => Prod.map j id (a₁ k (KRel.fromEnd e 0, s))) '' Icc (-1 : ℝ) 1 :=
      ⟨0, ⟨by norm_num, by norm_num⟩, (hend k e 0).symm⟩
    rw [← hseg] at h1
    obtain ⟨s, hs, h2⟩ := h1
    exact ⟨s, hs, (hend k' e' s).trans h2⟩
  have hk' : j (a₁ k' (KRel.fromEnd e' 0, 0)).1 ∈ W := by
    have h1 : Prod.map j id (a₁ k' (KRel.fromEnd e' 0, 0)) ∈
        (fun s => Prod.map j id (a₁ k' (KRel.fromEnd e' 0, s))) '' Icc (-1 : ℝ) 1 :=
      ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [hseg] at h1
    obtain ⟨s, hs, h2⟩ := h1
    have h3 : j (a₁ k (KRel.fromEnd e 0, s)).1 = j (a₁ k' (KRel.fromEnd e' 0, 0)).1 :=
      congrArg Prod.fst h2
    rw [← h3, (h₁.2.1 k _ (by rw [KRel.fromEnd_zero]; exact endParam_mem e) s hs).2]
    exact hk
  -- the two thirds lie in one band
  have hAc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ A bandRect :=
    hj.contMDiffOn_prodMap_endPart h₁ k e hc0.le hc1.le
  have hA'c : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ A' bandRect :=
    hj.contMDiffOn_prodMap_endPart h₁ k' e' hc0.le hc1.le
  have hAB : A '' bandRect ⊆ ⋃ κ, tangleBand cl₀ a₀ κ := by
    rw [← bandSystemSet_eq_iUnion_tangleBand]
    rintro _ ⟨p, hp, rfl⟩
    exact prodMap_endPart_mem hset k e hc0.le hc1.le hp
  have hA'B : A' '' bandRect ⊆ ⋃ κ, tangleBand cl₀ a₀ κ := by
    rw [← bandSystemSet_eq_iUnion_tangleBand]
    rintro _ ⟨p, hp, rfl⟩
    exact prodMap_endPart_mem hset k' e' hc0.le hc1.le hp
  obtain ⟨κ, hκ⟩ := mem_iUnion.1 (hAB ⟨(0, 0), h00, rfl⟩)
  have hAκ : A '' bandRect ⊆ tangleBand cl₀ a₀ κ :=
    FinitePieces.subset_of_inter_nonempty h₀.isClosed_tangleBand h₀.pairwise_disjoint_tangleBand
      (hrect.image _ hAc.continuousOn) hAB ⟨_, ⟨(0, 0), h00, rfl⟩, hκ⟩
  have hA'κ : A' '' bandRect ⊆ tangleBand cl₀ a₀ κ :=
    FinitePieces.subset_of_inter_nonempty h₀.isClosed_tangleBand h₀.pairwise_disjoint_tangleBand
      (hrect.image _ hA'c.continuousOn) hA'B ⟨_, ⟨(0, s₀'), h0s hs₀', rfl⟩, hs₀'eq ▸ hκ⟩
  have hAeq : ∀ {s s' : ℝ}, Prod.map j id (a₁ k (KRel.fromEnd e 0, s)) =
      Prod.map j id (a₁ k' (KRel.fromEnd e' 0, s')) → A (0, s) = A' (0, s') := fun hss' =>
    (hend k e _).trans (hss'.trans (hend k' e' _).symm)
  cases κ with
  | inr i =>
    -- a rectangle: the transitions of rectangles, read in the strip
    have hb := h₀.isBandChart_comp_stripToRect i
    have hθ := h₀.contDiffOn_rectToStrip_rectTransition i hAc hAκ
      fun p hp => hj.prodMap_endPart_notMem_boundary h₁ k e hk hc0 hc1 hp
    have hθ' := h₀.contDiffOn_rectToStrip_rectTransition i hA'c hA'κ
      fun p hp => hj.prodMap_endPart_notMem_boundary h₁ k' e' hk' hc0 hc1 hp
    refine ⟨_, _, _, hb,
      hj.isBandTransition_prodMap_endPart h₁ hset k e hc0 hc1 hb hθ.1 (fun p hp => (hθ.2 p hp).1)
        fun p hp => (hθ.2 p hp).2,
      hj.isBandTransition_prodMap_endPart h₁ hset k' e' hc0 hc1 hb hθ'.1
        (fun p hp => (hθ'.2 p hp).1) fun p hp => (hθ'.2 p hp).2, fun s hs s' hs' hss' => ?_⟩
    show rectToStrip (rectTransition (a₀ i) A (0, s)) =
      rectToStrip (rectTransition (a₀ i) A' (0, s'))
    unfold rectTransition
    rw [hAeq hss']
  | inl i =>
    -- a closed band: lifts to the strip, the second one through a point of the first end curve
    have hb := h₀.isBandChart_closedBand i
    obtain ⟨q₀, hq₀, hq₀eq⟩ := hκ
    have hq₀' : |q₀.2| ≤ 1 := abs_le.2 hq₀.2
    obtain ⟨θ, hθc, hθ0, hθ⟩ :=
      h₀.1.1.exists_continuousOn_lift i hAc.continuousOn hAκ h00 hq₀' hq₀eq
    obtain ⟨θ', hθ'c, hθ'0, hθ'⟩ := h₀.1.1.exists_continuousOn_lift i hA'c.continuousOn hA'κ
      (h0s hs₀') hq₀' (hq₀eq.trans hs₀'eq.symm)
    refine ⟨_, θ, θ', hb,
      hj.isBandTransition_prodMap_endPart h₁ hset k e hc0 hc1 hb
        (h₀.1.1.contDiffOn_of_lift i hAc hθc hθ) (fun p hp => (hθ p hp).1)
        fun p hp => (hθ p hp).2,
      hj.isBandTransition_prodMap_endPart h₁ hset k' e' hc0 hc1 hb
        (h₀.1.1.contDiffOn_of_lift i hA'c hθ'c hθ') (fun p hp => (hθ' p hp).1)
        fun p hp => (hθ' p hp).2, fun s hs s' hs' hss' => ?_⟩
    have hcs : ContinuousOn (fun s : ℝ => ((0 : ℝ), s)) (Icc (-1 : ℝ) 1) := by fun_prop
    have hms : MapsTo (fun s : ℝ => ((0 : ℝ), s)) (Icc (-1 : ℝ) 1) bandRect := fun s hs => h0s hs
    refine h₀.1.1.eq_of_lift_segment i (γ := fun s => A (0, s)) (γ' := fun s => A' (0, s))
      (ϑ := fun s => θ (0, s)) (ϑ' := fun s => θ' (0, s)) (hAc.continuousOn.comp hcs hms)
      (hA'c.continuousOn.comp hcs hms) ?_ ?_ (hθc.comp hcs hms) (hθ'c.comp hcs hms)
      (fun s hs => hθ _ (h0s hs)) (fun s hs => hθ' _ (h0s hs))
      (s₀ := 0) (s₀' := s₀') ⟨by norm_num, by norm_num⟩ hs₀' (hθ0.trans hθ'0.symm) hs hs'
      (hAeq hss')
    · intro s hs s' hs' hss'
      exact (Prod.mk.inj (hj.injOn_prodMap_endPart h₁ k' e' hc0 hc1 (h0s hs) (h0s hs') hss')).2
    · rintro _ ⟨s, hs, rfl⟩
      have h1 : A (0, s) ∈
          (fun s => Prod.map j id (a₁ k (KRel.fromEnd e 0, s))) '' Icc (-1 : ℝ) 1 :=
        ⟨s, hs, (hend k e s).symm⟩
      rw [← hseg] at h1
      obtain ⟨s', hs', h2⟩ := h1
      exact ⟨s', hs', (hend k' e' s').trans h2⟩

end Skein
