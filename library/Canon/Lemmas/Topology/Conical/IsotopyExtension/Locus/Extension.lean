/-
Scaled maps extended to time zero.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.ScaledLimit

/-!
# Scaled maps up to time zero

The scaled maps of a map with a scaled limit extend by the limit to a map which is continuous up
to time zero.  Limits are local, so a conically smooth map which fixes the cone-locus has one.
For maps over parameters the scaled map of a composite is made of the two scaled maps, at time
zero as well.

## Main definitions

* `Topology.Conical.scaledExt A g D`: the scaled maps, extended by the limit.

## Main results

* `Topology.Conical.HasScaledLimit.continuousOn_scaledExt`.
* `Topology.Conical.exists_hasScaledLimit_of_smoothOn`.
* `Topology.Conical.scaled_comp`, `Topology.Conical.HasScaledLimit.comp`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology.Conical

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : P →L[ℝ] F} {U : Set (P × OpenCone Y)} {g D : P × OpenCone Y → F × OpenCone Z}

/-- The scaled maps, with the limit at time zero. -/
def scaledExt (A : P →L[ℝ] F) (g D : P × OpenCone Y → F × OpenCone Z)
    (q : ℝ≥0 × (P × OpenCone Y)) : F × OpenCone Z :=
  if q.1 = 0 then D q.2 else scaled A g q

omit [TopologicalSpace Y] [TopologicalSpace Z] in
theorem scaledExt_zero (x : P × OpenCone Y) : scaledExt A g D ((0 : ℝ≥0), x) = D x := if_pos rfl

omit [TopologicalSpace Y] [TopologicalSpace Z] in
theorem scaledExt_of_pos {q : ℝ≥0 × (P × OpenCone Y)} (hq : 0 < q.1) :
    scaledExt A g D q = scaled A g q :=
  if_neg hq.ne'

/-- The domain of the extended scaled maps. -/
abbrev scaledExtDomain (U : Set (P × OpenCone Y)) : Set (ℝ≥0 × (P × OpenCone Y)) :=
  {q | (q.2.1, OpenCone.apex) ∈ U ∧ (q.2.1, OpenCone.scale q.1 q.2.2) ∈ U}

/-- The extended scaled maps are continuous, up to time zero. -/
theorem HasScaledLimit.continuousOn_scaledExt [CompactSpace Y] (h : HasScaledLimit A U g D)
    (hU : IsOpen U) (hg : ContinuousOn g U) (hZ : Continuous
      fun q : ℝ≥0 × OpenCone Z => OpenCone.scale q.1 q.2) :
    ContinuousOn (scaledExt A g D) (scaledExtDomain U) := by
  intro q hq
  rcases eq_or_ne q.1 0 with h0 | h0
  · obtain ⟨t, x⟩ := q
    obtain rfl : t = 0 := h0
    have hx : (x.1, OpenCone.apex) ∈ U := hq.1
    have h1 : Tendsto (scaledExt A g D)
        (𝓝[scaledExtDomain U ∩ {q | q.1 = 0}] ((0 : ℝ≥0), x)) (𝓝 (D x)) := by
      have hD : Tendsto (fun q : ℝ≥0 × (P × OpenCone Y) => D q.2)
          (𝓝[scaledExtDomain U ∩ {q | q.1 = 0}] ((0 : ℝ≥0), x)) (𝓝 (D x)) :=
        (h.continuousOn_limit x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(continuous_snd.tendsto ((0 : ℝ≥0), x)).mono_left inf_le_left,
            eventually_nhdsWithin_of_forall fun q hq => hq.1.1⟩)
      exact hD.congr' (eventually_nhdsWithin_of_forall fun q hq => (if_pos hq.2).symm)
    have h2 : Tendsto (scaledExt A g D)
        (𝓝[scaledExtDomain U ∩ {q | 0 < q.1}] ((0 : ℝ≥0), x)) (𝓝 (D x)) :=
      ((h.tendsto x hx).mono_left (nhdsWithin_mono _
        (fun q hq => ⟨hq.2, hq.1.2⟩ : scaledExtDomain U ∩ {q | 0 < q.1} ⊆ scaledDomain U))).congr'
        (eventually_nhdsWithin_of_forall fun q hq => (scaledExt_of_pos hq.2).symm)
    show Tendsto _ _ (𝓝 (scaledExt A g D ((0 : ℝ≥0), x)))
    rw [scaledExt_zero]
    refine (h1.sup h2).mono_left ?_
    rw [← nhdsWithin_union]
    refine nhdsWithin_mono _ fun q hq => ?_
    rcases eq_or_ne q.1 0 with h0 | h0
    exacts [Or.inl ⟨hq, h0⟩, Or.inr ⟨hq, pos_iff_ne_zero.2 h0⟩]
  · refine ContinuousWithinAt.congr_of_eventuallyEq (f := scaled A g) ?_ ?_ (if_neg h0)
    · have hw : ContinuousWithinAt
          (fun q : ℝ≥0 × (P × OpenCone Y) => g (q.2.1, OpenCone.scale q.1 q.2.2))
          (scaledExtDomain U) q :=
        (hg.continuousAt (hU.mem_nhds hq.2)).comp_continuousWithinAt
          (f := fun q : ℝ≥0 × (P × OpenCone Y) => (q.2.1, OpenCone.scale q.1 q.2.2))
          (continuous_snd.fst.prodMk (continuous_scale₂.comp
            (continuous_fst.prodMk continuous_snd.snd))).continuousWithinAt
      have ht : ContinuousWithinAt (fun q : ℝ≥0 × (P × OpenCone Y) => (q.1 : ℝ)⁻¹)
          (scaledExtDomain U) q :=
        ((NNReal.continuous_coe.comp continuous_fst).continuousAt.inv₀
          (NNReal.coe_ne_zero.2 h0)).continuousWithinAt
      refine (ht.smul ((hw.fst).sub
        (A.continuous.comp continuous_snd.fst).continuousWithinAt)).prodMk ?_
      exact hZ.continuousAt.comp_continuousWithinAt
        (((continuous_fst.continuousAt.inv₀ h0).continuousWithinAt).prodMk hw.snd)
    · refine mem_nhdsWithin_of_mem_nhds ?_
      filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds h0] with q hq
      exact if_neg hq

/-- Scaled limits are local. -/
theorem exists_hasScaledLimit_of_local [CompactSpace Y] [T2Space Z] (hU : IsOpen U)
    (hap : ∀ p, (p, OpenCone.apex) ∈ U → g (p, OpenCone.apex) = (A p, OpenCone.apex))
    (h : ∀ p, (p, OpenCone.apex) ∈ U → ∃ W, IsOpen W ∧ (p, OpenCone.apex) ∈ W ∧
      ∃ D, HasScaledLimit A (U ∩ W) g D) : ∃ D, HasScaledLimit A U g D := by
  have : Nonempty (P × OpenCone Y → F × OpenCone Z) := ⟨g⟩
  choose! W hW hpW D hD using h
  let D₀ : P × OpenCone Y → F × OpenCone Z := fun x => D x.1 x
  have hloc : ∀ p, (p, OpenCone.apex) ∈ U → ∀ x : P × OpenCone Y, (x.1, OpenCone.apex) ∈ U →
      (x.1, OpenCone.apex) ∈ W p →
      Tendsto (scaled A g) (𝓝[scaledDomain U] ((0 : ℝ≥0), x)) (𝓝 (D p x)) := by
    intro p hp x hx hxW
    refine ((hD p hp).tendsto x ⟨hx, hxW⟩).mono_left
      (le_inf inf_le_left (le_principal_iff.2 ?_))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_mem_scaledDomain (hW p hp) hxW),
      self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq'.1, hq'.2, hq⟩
  have heq : ∀ p, (p, OpenCone.apex) ∈ U → ∀ x : P × OpenCone Y, (x.1, OpenCone.apex) ∈ U →
      (x.1, OpenCone.apex) ∈ W p → D₀ x = D p x := fun p hp x hx hxW =>
    tendsto_nhds_unique ((hloc x.1 hx x hx (hpW _ hx)).comp (tendsto_time_scaledDomain hU hx))
      ((hloc p hp x hx hxW).comp (tendsto_time_scaledDomain hU hx))
  refine ⟨D₀, hap, fun x hx => ?_, fun x hx => hloc x.1 hx x hx (hpW _ hx)⟩
  have hc : Continuous fun y : P × OpenCone Y => (y.1, (OpenCone.apex : OpenCone Y)) :=
    continuous_fst.prodMk continuous_const
  have ho : {y : P × OpenCone Y | (y.1, OpenCone.apex) ∈ U ∩ W x.1} ∈ 𝓝 x :=
    ((hU.inter (hW _ hx)).preimage hc).mem_nhds ⟨hx, hpW _ hx⟩
  refine (((hD _ hx).continuousOn_limit.continuousAt ho).congr ?_).continuousWithinAt
  filter_upwards [ho] with y hy
  exact (heq x.1 hx y hy.1 hy.2).symm

/-- A conically smooth map which fixes the cone-locus has a scaled limit. -/
theorem exists_hasScaledLimit_of_smoothOn {S S' : StratifiedSpace.{0}}
    {a : ConicallySmoothStructure S} {b : ConicallySmoothStructure S'} [CompactSpace S.carrier]
    {U : Set (P × OpenCone S.carrier)} {g : P × OpenCone S.carrier → F × OpenCone S'.carrier}
    (hU : IsOpen U) (hg : conicallySmoothLevel.SmoothOn a b P F U g)
    (hap : ∀ p, (p, OpenCone.apex) ∈ U → g (p, OpenCone.apex) = (A p, OpenCone.apex)) :
    ∃ D, HasScaledLimit A U g D := by
  rw [ConicalLevel.SmoothOn.eq_1] at hg
  refine exists_hasScaledLimit_of_local hU hap fun p hp => ?_
  obtain ⟨W, hW, hpW, hk⟩ := hg.2.1 p hp (by rw [hap p hp])
  exact ⟨W, hW, hpW,
    hasScaledLimit_of_along (hU.inter hW) (hk 1) fun q hq => hap q hq.1⟩

section Composition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g h : (E × F) × OpenCone Y → F × OpenCone Y} {U V : Set ((E × F) × OpenCone Y)}
  {D D' : (E × F) × OpenCone Y → F × OpenCone Y}

/-- The scaled map of a composite over parameters, from the two scaled maps. -/
def scaledComp (a b : ℝ≥0 × ((E × F) × OpenCone Y) → F × OpenCone Y)
    (q : ℝ≥0 × ((E × F) × OpenCone Y)) : F × OpenCone Y :=
  ((a q).1 + (b (q.1, ((q.2.1.1, q.2.1.2 + (q.1 : ℝ) • (a q).1), (a q).2))).1,
    (b (q.1, ((q.2.1.1, q.2.1.2 + (q.1 : ℝ) • (a q).1), (a q).2))).2)

/-- A composite of maps over parameters. -/
def fibreComp (g h : (E × F) × OpenCone Y → F × OpenCone Y) :
    (E × F) × OpenCone Y → F × OpenCone Y :=
  fun x => h ((x.1.1, (g x).1), (g x).2)

omit [TopologicalSpace Y] in
theorem scaled_comp {q : ℝ≥0 × ((E × F) × OpenCone Y)} (hq : 0 < q.1) :
    scaled (ContinuousLinearMap.snd ℝ E F) (fibreComp g h) q =
      scaledComp (scaled (ContinuousLinearMap.snd ℝ E F) g)
        (scaled (ContinuousLinearMap.snd ℝ E F) h) q := by
  have ht : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 hq).ne'
  simp only [scaled, scaledComp, fibreComp, ContinuousLinearMap.coe_snd', smul_inv_smul₀ ht,
    add_sub_cancel, OpenCone.scale_scale, mul_inv_cancel₀ hq.ne', OpenCone.scale_one]
  refine Prod.ext ?_ rfl
  rw [← smul_add]
  congr 1
  abel_nf

/-- Maps over parameters with scaled limits compose. -/
theorem HasScaledLimit.comp [CompactSpace Y] [T2Space Y]
    (hg : HasScaledLimit (ContinuousLinearMap.snd ℝ E F) U g D)
    (hh : HasScaledLimit (ContinuousLinearMap.snd ℝ E F) V h D')
    (hUV : ∀ x ∈ U, ((x.1.1, (g x).1), (g x).2) ∈ V) :
    HasScaledLimit (ContinuousLinearMap.snd ℝ E F) U (fibreComp g h)
      fun x => scaledComp (fun q => D q.2) (fun q => D' q.2) ((0 : ℝ≥0), x) := by
  have hbase : ∀ p : E × F, (p, OpenCone.apex) ∈ U → (p, OpenCone.apex) ∈ V := fun p hp => by
    have := hUV _ hp
    rwa [hg.apex p hp] at this
  refine ⟨fun p hp => ?_, ?_, fun x hx => ?_⟩
  · show h ((p.1, (g (p, OpenCone.apex)).1), (g (p, OpenCone.apex)).2) = _
    rw [hg.apex p hp]
    exact hh.apex p (hbase p hp)
  · have h1 : ContinuousOn
        (fun x : (E × F) × OpenCone Y => D' ((x.1.1, x.1.2), (D x).2))
        {x | (x.1, OpenCone.apex) ∈ U} :=
      hh.continuousOn_limit.comp (continuous_fst.continuousOn.prodMk hg.continuousOn_limit.snd)
        fun x hx => hbase _ hx
    simp only [scaledComp, NNReal.coe_zero, zero_smul, add_zero]
    exact (hg.continuousOn_limit.fst.add h1.fst).prodMk h1.snd
  · let a : ℝ≥0 × ((E × F) × OpenCone Y) → ℝ≥0 × ((E × F) × OpenCone Y) := fun q =>
      (q.1, ((q.2.1.1, q.2.1.2 + (q.1 : ℝ) • (scaled (ContinuousLinearMap.snd ℝ E F) g q).1),
        (scaled (ContinuousLinearMap.snd ℝ E F) g q).2))
    have hs := hg.tendsto x hx
    have ha : Tendsto a (𝓝[scaledDomain U] ((0 : ℝ≥0), x))
        (𝓝[scaledDomain V] ((0 : ℝ≥0), (x.1, (D x).2))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : Tendsto (fun q : ℝ≥0 × ((E × F) × OpenCone Y) => q)
            (𝓝[scaledDomain U] ((0 : ℝ≥0), x)) (𝓝 ((0 : ℝ≥0), x)) :=
          tendsto_id.mono_left inf_le_left
        have ht := (continuous_fst.tendsto _).comp h0
        have he := ((continuous_snd.fst.fst).tendsto _).comp h0
        have hf := ((continuous_snd.fst.snd).tendsto _).comp h0
        have hc := (NNReal.continuous_coe.tendsto _).comp ht
        refine ht.prodMk_nhds ((he.prodMk_nhds ?_).prodMk_nhds ((continuous_snd.tendsto _).comp hs))
        simpa using hf.add (hc.smul ((continuous_fst.tendsto _).comp hs))
      · refine eventually_nhdsWithin_of_forall fun q hq => ⟨hq.1, ?_⟩
        have := hUV _ hq.2
        simpa [a, scaled, smul_inv_smul₀ (NNReal.coe_pos.2 hq.1).ne', OpenCone.scale_scale,
          mul_inv_cancel₀ hq.1.ne'] using this
    have hb := (hh.tendsto (x.1, (D x).2) (hbase _ hx)).comp ha
    simp only [scaledComp, NNReal.coe_zero, zero_smul, add_zero]
    refine ((((continuous_fst.tendsto _).comp hs).add
      ((continuous_fst.tendsto _).comp hb)).prodMk_nhds
        ((continuous_snd.tendsto _).comp hb)).congr'
      (eventually_nhdsWithin_of_forall fun q hq => ?_)
    exact (scaled_comp (g := g) (h := h) hq.1).symm

end Composition

end Topology.Conical
