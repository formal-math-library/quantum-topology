/-
An arc of a crossingless link between two different punctures is an ideal arc.
-/
import Canon.Skein.RogerYang.Simple
import Canon.Lemmas.Skein.RogerYang.Span.Ends
import Canon.Lemmas.Skein.RogerYang.Span.Induction
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Arcs between different punctures

The projected core of an arc of a crossingless link with two different end points is an embedded
interval, so it bounds no disc: a circle does not inject continuously into an interval.

## Main statements

* `Skein.RogerYang.Span.no_embedded_circle_interval`: a circle is no embedded interval.
* `Skein.RogerYang.Span.isIdealArc_of_ne`: the core of such an arc is an ideal arc.
* `Skein.RogerYang.Span.isEssentialParam_of_hasSimpleEnds`: a crossingless link with simple ends
  and without inessential knot is a reduced multicurve.
* `Skein.RogerYang.IsEssentialParam.hasSimpleEnds`, `isIdealArc`: the arcs of a reduced
  multicurve have simple ends and are ideal arcs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Skein.RogerYang.Span

/-- A circle maps to no real interval continuously and injectively. -/
theorem not_injOn_sphere {h : ℂ → ℝ} (hc : ContinuousOn h (Metric.sphere 0 1)) :
    ¬ InjOn h (Metric.sphere 0 1) := by
  intro hinj
  have hS : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1
  have hneg : MapsTo (fun z : ℂ => -z) (Metric.sphere 0 1) (Metric.sphere 0 1) := fun z hz => by
    simpa using hz
  have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  obtain ⟨z, hz, hz0⟩ : (0 : ℝ) ∈ (fun z => h z - h (-z)) '' Metric.sphere (0 : ℂ) 1 := by
    have hf : ContinuousOn (fun z => h z - h (-z)) (Metric.sphere (0 : ℂ) 1) :=
      hc.sub (hc.comp continuous_neg.continuousOn hneg)
    rcases le_total (h 1 - h (-1)) 0 with hle | hle
    · refine hS.intermediate_value h1 (hneg h1) hf ⟨hle, ?_⟩
      simp only [neg_neg]
      linarith
    · refine hS.intermediate_value (hneg h1) h1 hf ⟨?_, hle⟩
      simp only [neg_neg]
      linarith
  have e : z = -z := hinj hz (hneg hz) (sub_eq_zero.1 hz0)
  have hn : ‖z‖ = 1 := by simpa using hz
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero, or_iff_right (two_ne_zero (α := ℂ))] at e
  simp [e] at hn

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [T2Space Sbar]

/-- An embedded interval is the image of no circle under an embedding. -/
theorem no_embedded_circle_interval {g : ℝ → Sbar} (hg : ContinuousOn g (Icc 0 1))
    (hinj : InjOn g (Icc 0 1)) (d : C(Metric.closedBall (0 : ℂ) 1, Sbar)) (hd : IsEmbedding d) :
    d '' {z | ‖(z : ℂ)‖ = 1} ≠ g '' Icc 0 1 := by
  classical
  intro he
  have hcl : IsClosedEmbedding ((Icc (0 : ℝ) 1).domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding hinj.injective
  let Φ : Icc (0 : ℝ) 1 ≃ₜ range ((Icc (0 : ℝ) 1).domRestrict g) := hcl.isEmbedding.toHomeomorph
  have hmem : ∀ z : ℂ, z ∈ Metric.sphere (0 : ℂ) 1 →
      ∃ hz : z ∈ Metric.closedBall (0 : ℂ) 1, d ⟨z, hz⟩ ∈ range ((Icc (0 : ℝ) 1).domRestrict g) := by
    intro z hz
    refine ⟨Metric.sphere_subset_closedBall hz, ?_⟩
    rw [range_domRestrict, ← he]
    exact mem_image_of_mem d (show ‖z‖ = 1 by simpa using hz)
  let f : Metric.sphere (0 : ℂ) 1 → range ((Icc (0 : ℝ) 1).domRestrict g) := fun z =>
    ⟨d ⟨z, (hmem z z.2).1⟩, (hmem z z.2).2⟩
  have hf : Continuous f := (d.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  let h : ℂ → ℝ := fun z =>
    if hz : z ∈ Metric.sphere (0 : ℂ) 1 then (Φ.symm (f ⟨z, hz⟩) : ℝ) else 0
  have hh : (Metric.sphere (0 : ℂ) 1).domRestrict h = fun z => (Φ.symm (f z) : ℝ) := by
    funext z
    simp only [domRestrict_apply, h, dif_pos z.2]
  refine not_injOn_sphere (h := h) ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict, hh]
    exact continuous_subtype_val.comp (Φ.symm.continuous.comp hf)
  · intro z hz w hw e
    simp only [h, dif_pos hz, dif_pos hw] at e
    have e' := congrArg Subtype.val (Φ.symm.injective (Subtype.ext e))
    exact congrArg Subtype.val (hd.injective e')

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar]
  {ι : S → Sbar} {L : Link ((range ι)ᶜ)} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- **The core of an arc of a crossingless link between two different punctures is an ideal
arc.** -/
theorem isIdealArc_of_ne (hι : IsEmbedding ι) (hL : L.IsCrossingless c a) (j : Fin m)
    (hne : (a j (0, 0)).1 ≠ (a j (1, 0)).1) :
    Teichmuller.IsIdealArc ι (ι ⁻¹' ((fun t => (a j (t, 0)).1) '' Ioo 0 1)) := by
  obtain ⟨hP, -, -, -, hsimple⟩ := hL
  have hA := hP.isArcParam j
  set g : ℝ → Sbar := fun t => (a j (t, 0)).1
  have hrect : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect :=
    fun ht => ⟨ht, by norm_num, zero_le_one⟩
  have hg : ContinuousOn g (Icc 0 1) :=
    (continuous_fst.comp_continuousOn hA.contMDiffOn.continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => hrect ht
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ range ι ↔ t ≠ 0 ∧ t ≠ 1 := fun t ht => by
    rw [← not_or, ← hA.mem_iff _ (hrect ht)]
    exact not_not.symm
  have hinj : InjOn g (Icc 0 1) := by
    intro t ht t' ht' e
    by_cases h : g t ∈ range ι
    · have he : a j (t, 0) = a j (t', 0) :=
        hsimple _ (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩))
          _ (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht'⟩)) e fun hn => hn h
      exact congrArg Prod.fst (hA.injOn (hrect ht) (hrect ht') he)
    · have h' : ¬ g t' ∈ range ι := e ▸ h
      rw [hin t ht] at h
      rw [hin t' ht'] at h'
      simp only [not_and_or, not_not] at h h'
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      exacts [rfl, absurd e hne, absurd e.symm hne, rfl]
  -- the open arc as a line
  have hsig : ∀ t : ℝ, Real.sigmoid t ∈ Ioo (0 : ℝ) 1 := fun t =>
    ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  have hmem : ∀ t : ℝ, g (Real.sigmoid t) ∈ range ι := fun t =>
    (hin _ (Ioo_subset_Icc_self (hsig t))).2 ⟨(hsig t).1.ne', (hsig t).2.ne⟩
  choose b hb using hmem
  have hbe : ι ∘ b = (Icc (0 : ℝ) 1).domRestrict g ∘
      fun t => (⟨Real.sigmoid t, Ioo_subset_Icc_self (hsig t)⟩ : Icc (0 : ℝ) 1) := funext hb
  have hbemb : IsEmbedding b := by
    refine (hι.of_comp_iff).1 (hbe ▸ ?_)
    refine ((continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding
      hinj.injective).isEmbedding.comp ?_
    exact Topology.isEmbedding_sigmoid
  refine ⟨⟨b, hbemb.continuous⟩, hbemb, ?_, ⟨g 0, ?_, ?_⟩, ⟨g 1, ?_, ?_⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Real.sigmoid t, hsig t, (hb t).symm⟩
    · rintro ⟨t, ht, hx⟩
      obtain ⟨u, rfl⟩ : t ∈ range Real.sigmoid := Real.range_sigmoid ▸ ht
      exact ⟨u, hι.injective ((hb u).trans hx)⟩
  · exact fun h => ((hin 0 (left_mem_Icc.2 zero_le_one)).1 h).1 rfl
  · simp only [ContinuousMap.coe_mk, hb]
    exact (hg 0 (left_mem_Icc.2 zero_le_one)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atBot,
        Eventually.of_forall fun t => Ioo_subset_Icc_self (hsig t)⟩)
  · exact fun h => ((hin 1 (right_mem_Icc.2 zero_le_one)).1 h).2 rfl
  · simp only [ContinuousMap.coe_mk, hb]
    exact (hg 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atTop,
        Eventually.of_forall fun t => Ioo_subset_Icc_self (hsig t)⟩)
  · rintro ⟨d, hd, he, -⟩
    have h1 : ι '' (ι ⁻¹' (g '' Ioo 0 1)) = g '' Ioo 0 1 :=
      image_preimage_eq_of_subset fun x ⟨t, ht, hx⟩ =>
        hx ▸ (hin t (Ioo_subset_Icc_self ht)).2 ⟨ht.1.ne', ht.2.ne⟩
    rw [h1, ← image_closure_of_isCompact (by
      rw [closure_Ioo zero_ne_one]; exact isCompact_Icc) (by
      rw [closure_Ioo zero_ne_one]; exact hg), closure_Ioo zero_ne_one] at he
    exact no_embedded_circle_interval hg hinj d hd he

omit [TopologicalSpace S] in
/-- **Reduced multicurves.**  A crossingless link with simple ends is a reduced multicurve as soon
as none of its knots bounds a disc with at most one puncture. -/
theorem isEssentialParam_of_hasSimpleEnds (hL : L.IsCrossingless c a) (ha : HasSimpleEnds a)
    (hloop : ∀ i, ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (c i (s, 0)).1) ∧
      (d '' {z | ‖(z : ℂ)‖ < 1} \ range ι).Subsingleton) :
    IsEssentialParam L c a := by
  refine ⟨hL, fun x hx y hy e => ?_, fun i ⟨d, hd, hb, hs⟩ => hloop i ⟨d, hd, hb, hs⟩⟩
  by_cases hv : x.1 ∈ (range ι)ᶜ
  · have hend : ∀ z ∈ (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
        z.1 ∈ (range ι)ᶜ → ∃ p : Fin m × Bool, a p.1 (Straighten.endFlip p.2 (0, 0)) = z := by
      rintro z (hz | hz) hzV
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
        exact absurd hzV (hL.1.2.1 _ ⟨i, s, 0, by norm_num, rfl⟩)
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
        rcases ((hL.1.isArcParam j).mem_iff (t, 0) ⟨ht, by norm_num, zero_le_one⟩).1 hzV with
          (h : t = 0) | (h : t = 1)
        · exact ⟨(j, false), by simp [Straighten.endFlip, h]⟩
        · exact ⟨(j, true), by simp [Straighten.endFlip, h]⟩
    obtain ⟨p, rfl⟩ := hend x hx hv
    obtain ⟨p', rfl⟩ := hend y hy (e ▸ hv)
    rw [ha (a₁ := p) (a₂ := p') e]
  · exact hL.2.2.2.2 x hx y hy e hv

end Skein.RogerYang.Span

namespace Skein.RogerYang

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {L : Link V} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- A reduced multicurve has at most one end at each puncture. -/
theorem IsEssentialParam.hasSimpleEnds (h : IsEssentialParam L c a) : Span.HasSimpleEnds a := by
  have hmem : ∀ p : Fin m × Bool, a p.1 (endFlip p.2 (0, 0)) ∈
      (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 := by
    rintro ⟨j, b⟩
    refine .inr (mem_iUnion.2 ⟨j, if b then 1 else 0, by cases b <;> simp, ?_⟩)
    cases b <;> simp [endFlip]
  intro p q e
  have e' : a p.1 (endFlip p.2 (0, 0)) = a q.1 (endFlip q.2 (0, 0)) := h.2.1 (hmem p) (hmem q) e
  have hr : ∀ b : Bool, endFlip b (0, 0) ∈ bandRect := fun b => by
    cases b <;> simp [bandRect, endFlip]
  obtain ⟨hj, ht⟩ := h.1.1.2.2.2.2.1 p.1 q.1 _ (hr p.2) _ (hr q.2) e'
  refine Prod.ext hj ?_
  have h1 := congrArg Prod.fst ht
  revert h1
  cases p.2 <;> cases q.2 <;> simp [endFlip]

/-- The arcs of a reduced multicurve are ideal arcs. -/
theorem IsEssentialParam.isIdealArc {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
    (hι : IsEmbedding ι) {L : Link (range ι)ᶜ} (h : IsEssentialParam L c a) (j : Fin m) :
    Teichmuller.IsIdealArc ι (ι ⁻¹' ((fun t => (a j (t, 0)).1) '' Ioo 0 1)) :=
  Span.isIdealArc_of_ne hι h.1 j (h.hasSimpleEnds.ne j)

end Skein.RogerYang
