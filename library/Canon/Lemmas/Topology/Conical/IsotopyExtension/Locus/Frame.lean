/-
Isotopies which fix a cone-locus, seen in small blocks.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Block
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Extension
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Solves
import Canon.Lemmas.Topology.Conical.SecondCountable
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Isotopies which fix a cone-locus, seen in small blocks

An isotopy which fixes the cone-locus of a chart on a box has, read in blocks shrinking to a
point of the locus, a limit which is continuous in everything.  So the change between two close
times is uniformly close to the identity in small blocks.

## Main definitions

* `Topology.LocusFrame φ E`: an isotopy fixing the cone-locus of `φ` on a box, both ways.
* `Topology.Conical.blockRead`: a map read in a block, extended to size zero.

## Main results

* `Topology.LocusFrame.exists_eventually_close`: close times give close maps in small blocks.
* `Topology.exists_seq_nhdsSet_diagonal`: closeness over a compact set is countably generated.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

namespace Conical

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : ℕ} {X : Type}
  [TopologicalSpace X]

/-- A map over parameters read in the block of size `z.1` at `z.2.1`, extended by the limit. -/
def blockRead (g D : (P × EuclideanSpace ℝ (Fin d)) × OpenCone X →
      EuclideanSpace ℝ (Fin d) × OpenCone X)
    (z : ℝ≥0 × ((P × EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) × OpenCone X))) :
    EuclideanSpace ℝ (Fin d) × OpenCone X :=
  (z.2.2.1 + (scaledExt (ContinuousLinearMap.snd ℝ P (EuclideanSpace ℝ (Fin d))) g D
      (z.1, ((z.2.1.1, z.2.1.2 + (z.1 : ℝ) • z.2.2.1), z.2.2.2))).1,
    (scaledExt (ContinuousLinearMap.snd ℝ P (EuclideanSpace ℝ (Fin d))) g D
      (z.1, ((z.2.1.1, z.2.1.2 + (z.1 : ℝ) • z.2.2.1), z.2.2.2))).2)

omit [TopologicalSpace X] in
theorem blockRead_of_pos {g D : (P × EuclideanSpace ℝ (Fin d)) × OpenCone X →
      EuclideanSpace ℝ (Fin d) × OpenCone X} {s : ℝ≥0} (hs : 0 < s) (p : P)
    (q : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d) × OpenCone X) :
    blockRead g D (s, ((p, q), x)) =
      affineInv s q (g ((p, (affine s q x).1), (affine s q x).2)) := by
  have hs' : (s : ℝ) ≠ 0 := (NNReal.coe_pos.2 hs).ne'
  simp only [blockRead, scaledExt_of_pos (q := (s, ((p, q + (s : ℝ) • x.1), x.2))) hs, scaled,
    affine, affineInv, ContinuousLinearMap.coe_snd']
  refine Prod.ext ?_ rfl
  simp only [smul_sub, smul_add, inv_smul_smul₀ hs']
  abel

theorem continuousAt_blockRead [CompactSpace X] {U : Set ((P × EuclideanSpace ℝ (Fin d)) ×
      OpenCone X)} {g D : (P × EuclideanSpace ℝ (Fin d)) × OpenCone X →
      EuclideanSpace ℝ (Fin d) × OpenCone X}
    (h : HasScaledLimit (ContinuousLinearMap.snd ℝ P (EuclideanSpace ℝ (Fin d))) U g D)
    (hU : IsOpen U) (hg : ContinuousOn g U) {p : P} {q : EuclideanSpace ℝ (Fin d)}
    (hp : ((p, q), OpenCone.apex) ∈ U) (x : EuclideanSpace ℝ (Fin d) × OpenCone X) :
    ContinuousAt (blockRead g D) ((0 : ℝ≥0), ((p, q), x)) := by
  let a : ℝ≥0 × ((P × EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) × OpenCone X)) →
      ℝ≥0 × ((P × EuclideanSpace ℝ (Fin d)) × OpenCone X) := fun z =>
    (z.1, ((z.2.1.1, z.2.1.2 + (z.1 : ℝ) • z.2.2.1), z.2.2.2))
  have ha : Continuous a := by fun_prop
  have hopen : IsOpen (scaledExtDomain U) :=
    (hU.preimage (continuous_snd.fst.prodMk continuous_const)).inter
      (hU.preimage (continuous_snd.fst.prodMk
        (continuous_scale₂.comp (continuous_fst.prodMk continuous_snd.snd))))
  have hmem : a ((0 : ℝ≥0), ((p, q), x)) ∈ scaledExtDomain U := by
    constructor <;> simpa [a] using hp
  have hs : ContinuousAt
      (fun z => scaledExt (ContinuousLinearMap.snd ℝ P (EuclideanSpace ℝ (Fin d))) g D (a z))
      ((0 : ℝ≥0), ((p, q), x)) :=
    ((h.continuousOn_scaledExt hU hg continuous_scale₂).continuousAt
      (hopen.mem_nhds hmem)).comp (f := a) ha.continuousAt
  exact (continuous_snd.snd.fst.continuousAt.add hs.fst).prodMk hs.snd

end Conical

/-- Closeness over a compact set of a second countable space is countably generated. -/
theorem exists_seq_nhdsSet_diagonal {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [RegularSpace Z] [T0Space Z] {K : Set Z} (hK : IsCompact K) :
    ∃ W : ℕ → Set (Z × Z), (∀ m, W m ∈ 𝓝ˢ (diagonal Z)) ∧ Antitone W ∧
      ∀ V ∈ 𝓝ˢ (diagonal Z), ∃ m, ∀ x ∈ K, ∀ x', (x, x') ∈ W m → (x, x') ∈ V := by
  let := TopologicalSpace.metrizableSpaceMetric Z
  refine ⟨fun m => {w | w.1 ∈ K → dist w.1 w.2 < 1 / (m + 1)}, fun m => ?_, ?_, fun V hV => ?_⟩
  · refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨x, x'⟩ (rfl : x = x')
    refine mem_of_superset ((isOpen_lt continuous_dist continuous_const).mem_nhds
      (show dist x x < 1 / ((m : ℝ) + 1) by rw [dist_self]; positivity)) fun w hw _ => hw
  · exact fun m m' hm w hw hwK => (hw hwK).trans_le (Nat.one_div_le_one_div hm)
  · obtain ⟨δ, hδ, hsub⟩ :=
      (hK.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open
      (isOpen_interior (s := V)) (by
        rintro _ ⟨x, -, rfl⟩
        exact subset_interior_iff_mem_nhdsSet.2 hV rfl)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun x hx x' hw => interior_subset (hsub ?_)⟩
    exact Metric.mem_thickening_iff.2 ⟨(x, x), ⟨x, hx, rfl⟩, by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact (hw hx).trans hm⟩

open Conical

variable {Y : ConicallySmoothStratifiedSpace}

/-- An isotopy which, over an open set of parameters and for times up to four, is defined both
ways on a box around part of the cone-locus of a chart, stays in the chart and fixes the
cone-locus. -/
structure LocusFrame (φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The isotopy. -/
  family : PartialFamily (ℝ × E) Y
  /-- The parameters. -/
  params : Set E
  /-- The Euclidean part of the box. -/
  base : Set (EuclideanSpace ℝ (Fin φ.dim))
  /-- The radius of the box. -/
  height : ℝ≥0
  /-- It is a chart of the space. -/
  mem_charts : φ ∈ Y.charts
  /-- The parameters are open. -/
  isOpen_params : IsOpen params
  /-- The box is open. -/
  isOpen_base : IsOpen base
  /-- The box is not empty above the cone-locus. -/
  height_pos : 0 < height
  /-- It starts at the identity. -/
  startsAtId : family.StartsAtId
  /-- It is defined on the box and stays in the chart. -/
  mapsTo_range : ∀ τ ∈ Ioo (-4 : ℝ) 4, ∀ e ∈ params, ∀ x, x.1 ∈ base →
    OpenCone.radius x.2 < height → ((τ, e), φ.map x) ∈ family.source ∧
      family.fn ((τ, e), φ.map x) ∈ range φ.map
  /-- The inverse is defined on the box and stays in the chart. -/
  symm_mapsTo_range : ∀ τ ∈ Ioo (-4 : ℝ) 4, ∀ e ∈ params, ∀ x, x.1 ∈ base →
    OpenCone.radius x.2 < height → ((τ, e), φ.map x) ∈ family.target ∧
      family.symm.fn ((τ, e), φ.map x) ∈ range φ.map
  /-- It fixes the cone-locus. -/
  fix_locus : ∀ τ ∈ Ioo (-4 : ℝ) 4, ∀ e ∈ params, ∀ q ∈ base,
    family.fn ((τ, e), φ.map (q, OpenCone.apex)) = φ.map (q, OpenCone.apex)

namespace LocusFrame

variable {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (F : LocusFrame φ E)

/-- The box over the times and parameters. -/
def dom : Set (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :=
  {x | x.1.1.1 ∈ Ioo (-4 : ℝ) 4 ∧ x.1.1.2 ∈ F.params ∧ x.1.2 ∈ F.base ∧
    OpenCone.radius x.2 < F.height}

theorem isOpen_dom : IsOpen F.dom :=
  (isOpen_Ioo.preimage continuous_fst.fst.fst).inter ((F.isOpen_params.preimage
    continuous_fst.fst.snd).inter ((F.isOpen_base.preimage continuous_fst.snd).inter
      (isOpen_Iio.preimage (OpenCone.continuous_radius.comp continuous_snd))))

theorem mem_dom_apex {τ : ℝ} (hτ : τ ∈ Ioo (-4 : ℝ) 4) {e : E} (he : e ∈ F.params)
    {q : EuclideanSpace ℝ (Fin φ.dim)} (hq : q ∈ F.base) :
    (((τ, e), q), OpenCone.apex) ∈ F.dom :=
  ⟨hτ, he, hq, by rw [OpenCone.radius_apex]; exact F.height_pos⟩

/-- The inverse isotopy. -/
protected def symm : LocusFrame φ E where
  family := F.family.symm
  params := F.params
  base := F.base
  height := F.height
  mem_charts := F.mem_charts
  isOpen_params := F.isOpen_params
  isOpen_base := F.isOpen_base
  height_pos := F.height_pos
  startsAtId e y hy := by
    have h := F.family.mk_symm_fn_mem_source hy
    exact (F.startsAtId e _ h).symm.trans (F.family.fn_symm_fn hy)
  mapsTo_range := F.symm_mapsTo_range
  symm_mapsTo_range := F.mapsTo_range
  fix_locus τ hτ e he q hq := by
    have h := (F.mapsTo_range τ hτ e he (q, OpenCone.apex) hq
      (by rw [OpenCone.radius_apex]; exact F.height_pos)).1
    have h' := F.family.symm_fn_fn h
    rwa [F.fix_locus τ hτ e he q hq] at h'

/-- On the box the isotopy read in the chart. -/
theorem map_read {x : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier}
    (hx : x ∈ F.dom) :
    φ.map (φ.read F.family.fn x) = F.family.fn (x.1.1, φ.map (x.1.2, x.2)) :=
  BasicChart.map_read (F.mapsTo_range _ hx.1 _ hx.2.1 (x.1.2, x.2) hx.2.2.1 hx.2.2.2).2

theorem smoothOn_read : conicallySmoothLevel.SmoothOn φ.str φ.str
    ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) (EuclideanSpace ℝ (Fin φ.dim)) F.dom
    (φ.read F.family.fn) :=
  (F.family.smooth.smoothOn_read F.mem_charts).mono fun x hx =>
    F.mapsTo_range _ hx.1 _ hx.2.1 (x.1.2, x.2) hx.2.2.1 hx.2.2.2

theorem exists_limit : ∃ D, HasScaledLimit
    (ContinuousLinearMap.snd ℝ (ℝ × E) (EuclideanSpace ℝ (Fin φ.dim))) F.dom
    (φ.read F.family.fn) D := by
  have := Y.str.compactSpace_link F.mem_charts
  exact exists_hasScaledLimit_of_smoothOn F.isOpen_dom F.smoothOn_read fun p hp =>
    BasicChart.read_eq F.mem_charts (F.fix_locus _ hp.1 _ hp.2.1 _ hp.2.2.1)

/-- Near the cone-locus the maps read in blocks stay in the box. -/
theorem eventually_affine_mem_dom {τ : ℝ} (hτ : τ ∈ Ioo (-4 : ℝ) 4) {e : E} (he : e ∈ F.params)
    {q : EuclideanSpace ℝ (Fin φ.dim)} (hq : q ∈ F.base)
    (x : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :
    Tendsto (fun z : (ℝ≥0 × (ℝ × E)) ×
        (EuclideanSpace ℝ (Fin φ.dim) × (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier)) =>
        ((z.1.2, (affine z.1.1 z.2.1 z.2.2).1), (affine z.1.1 z.2.1 z.2.2).2))
      (𝓝 (((0 : ℝ≥0), (τ, e)), (q, x))) (𝓝 (((τ, e), q), OpenCone.apex)) ∧
    (((τ, e), q), OpenCone.apex) ∈ F.dom := by
  have := Y.str.compactSpace_link F.mem_charts
  refine ⟨Continuous.tendsto' ?_ _ _ (by simp [affine]), F.mem_dom_apex hτ he hq⟩
  exact (continuous_fst.snd.prodMk (continuous_snd.fst.add
    ((NNReal.continuous_coe.comp continuous_fst.fst).smul continuous_snd.snd.fst))).prodMk
      (continuous_scale₂.comp (continuous_fst.fst.prodMk continuous_snd.snd.snd))

/-- **Close times give close maps in small blocks**: for compact sets of parameters, centres and
points there is a bound on the difference of two times such that in small blocks the map at one
time followed by the inverse of the map at the other is close to the identity. -/
theorem exists_eventually_close {KE : Set E} (hKE : IsCompact KE) (hKE' : KE ⊆ F.params)
    {KB : Set (EuclideanSpace ℝ (Fin φ.dim))} (hKB : IsCompact KB) (hKB' : KB ⊆ F.base)
    {X : Set (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier)} (hX : IsCompact X)
    {V : Set ((EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) ×
      (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier))}
    (hV : V ∈ 𝓝ˢ (diagonal _)) :
    ∃ δ > 0, ∀ᶠ s : ℝ≥0 in 𝓝 0, 0 < s → ∀ e ∈ KE, ∀ q ∈ KB, ∀ x ∈ X,
      ∀ τ₁ ∈ Icc (-3 : ℝ) 3, ∀ τ₂ ∈ Icc (-3 : ℝ) 3, |τ₂ - τ₁| ≤ δ →
        ((τ₂, e), φ.map (affine s q x)) ∈ F.family.source ∧ ∃ w x',
          F.family.fn ((τ₂, e), φ.map (affine s q x)) = φ.map w ∧
          ((τ₁, e), φ.map w) ∈ F.family.target ∧
          F.family.symm.fn ((τ₁, e), φ.map w) = φ.map (affine s q x') ∧ (x, x') ∈ V := by
  have := Y.str.compactSpace_link F.mem_charts
  obtain ⟨D, hD⟩ := F.exists_limit
  obtain ⟨D', hD'⟩ := F.symm.exists_limit
  let g := φ.read F.family.fn
  let g' := φ.read F.family.symm.fn
  -- the properties for small size and small difference of times, near each point
  let Q : ℝ≥0 × ℝ → (E × EuclideanSpace ℝ (Fin φ.dim)) ×
      ((EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) × ℝ) → Prop := fun z p =>
    0 < z.1 → ((p.2.2 + z.2, p.1.1), φ.map (affine z.1 p.1.2 p.2.1)) ∈ F.family.source ∧ ∃ w x',
      F.family.fn ((p.2.2 + z.2, p.1.1), φ.map (affine z.1 p.1.2 p.2.1)) = φ.map w ∧
      ((p.2.2, p.1.1), φ.map w) ∈ F.family.target ∧
      F.family.symm.fn ((p.2.2, p.1.1), φ.map w) = φ.map (affine z.1 p.1.2 x') ∧ (p.2.1, x') ∈ V
  have hQ : ∀ᶠ z in 𝓝 ((0 : ℝ≥0), (0 : ℝ)),
      ∀ p ∈ (KE ×ˢ KB) ×ˢ (X ×ˢ Icc (-3 : ℝ) 3), Q z p := by
    refine ((hKE.prod hKB).prod (hX.prod isCompact_Icc)).eventually_forall_of_forall_eventually ?_
    rintro ⟨⟨e, q⟩, x, τ⟩ ⟨⟨he, hq⟩, -, hτ⟩
    have hτ' : τ ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    set z₀ : (ℝ≥0 × ℝ) × (E × EuclideanSpace ℝ (Fin φ.dim)) ×
        ((EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) × ℝ) :=
      (((0 : ℝ≥0), (0 : ℝ)), ((e, q), (x, τ))) with hz₀
    let P₂ : (ℝ≥0 × ℝ) × (E × EuclideanSpace ℝ (Fin φ.dim)) ×
        ((EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) × ℝ) →
        ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
          (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier)) := fun y =>
      (y.1.1, (((y.2.2.2 + y.1.2, y.2.1.1), y.2.1.2), y.2.2.1))
    let inner := fun y => blockRead g D (P₂ y)
    let P₁ : (ℝ≥0 × ℝ) × (E × EuclideanSpace ℝ (Fin φ.dim)) ×
        ((EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) × ℝ) →
        ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
          (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier)) := fun y =>
      (y.1.1, (((y.2.2.2, y.2.1.1), y.2.1.2), inner y))
    have hP₂ : Continuous P₂ := by fun_prop
    have hinner : ContinuousAt inner z₀ :=
      (continuousAt_blockRead hD F.isOpen_dom F.smoothOn_read.continuousOn
        (F.mem_dom_apex hτ' (hKE' he) (hKB' hq)) x).comp_of_eq hP₂.continuousAt (by simp [P₂, z₀])
    have hP₁ : ContinuousAt P₁ z₀ :=
      continuous_fst.fst.continuousAt.prodMk
        ((((continuous_snd.snd.snd.continuousAt).prodMk continuous_snd.fst.fst.continuousAt).prodMk
          continuous_snd.fst.snd.continuousAt).prodMk hinner)
    have houter : ContinuousAt (fun y => blockRead g' D' (P₁ y)) z₀ :=
      (continuousAt_blockRead hD' F.symm.isOpen_dom F.symm.smoothOn_read.continuousOn
        (F.symm.mem_dom_apex hτ' (hKE' he) (hKB' hq)) (inner z₀)).comp_of_eq hP₁
          (by simp [P₁, z₀])
    -- the point moved in a block tends to the centre
    have hdom₂ : ∀ᶠ y in 𝓝 z₀,
        (((y.2.2.2 + y.1.2, y.2.1.1), (affine y.1.1 y.2.1.2 y.2.2.1).1),
          (affine y.1.1 y.2.1.2 y.2.2.1).2) ∈ F.dom := by
      obtain ⟨ht, hm⟩ := F.eventually_affine_mem_dom hτ' (hKE' he) (hKB' hq) x
      refine (ht.comp (Continuous.tendsto' (f := fun y : (ℝ≥0 × ℝ) ×
        (E × EuclideanSpace ℝ (Fin φ.dim)) × ((EuclideanSpace ℝ (Fin φ.dim) ×
          OpenCone φ.link.carrier) × ℝ) => ((y.1.1, (y.2.2.2 + y.1.2, y.2.1.1)),
            (y.2.1.2, y.2.2.1))) (by fun_prop) z₀ _ (by simp [z₀]))).eventually
        (F.isOpen_dom.mem_nhds hm)
    have hdom₁ : ∀ᶠ y in 𝓝 z₀,
        (((y.2.2.2, y.2.1.1), (affine y.1.1 y.2.1.2 (inner y)).1),
          (affine y.1.1 y.2.1.2 (inner y)).2) ∈ F.dom := by
      obtain ⟨ht, hm⟩ := F.eventually_affine_mem_dom hτ' (hKE' he) (hKB' hq) (inner z₀)
      have hc : ContinuousAt (fun y => ((y.1.1, (y.2.2.2, y.2.1.1)), (y.2.1.2, inner y))) z₀ :=
        (by fun_prop : Continuous fun y : (ℝ≥0 × ℝ) × (E × EuclideanSpace ℝ (Fin φ.dim)) ×
          ((EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) × ℝ) =>
            (y.1.1, (y.2.2.2, y.2.1.1))).continuousAt.prodMk
          (continuous_snd.fst.snd.continuousAt.prodMk hinner)
      have hz : Tendsto (fun y => ((y.1.1, (y.2.2.2, y.2.1.1)), (y.2.1.2, inner y))) (𝓝 z₀)
          (𝓝 (((0 : ℝ≥0), (τ, e)), (q, inner z₀))) := hc.tendsto
      exact (ht.comp hz).eventually (F.isOpen_dom.mem_nhds hm)
    have hall : ∀ y, 0 < y.1.1 →
        (((y.2.2.2 + y.1.2, y.2.1.1), (affine y.1.1 y.2.1.2 y.2.2.1).1),
          (affine y.1.1 y.2.1.2 y.2.2.1).2) ∈ F.dom →
        (((y.2.2.2, y.2.1.1), (affine y.1.1 y.2.1.2 (inner y)).1),
          (affine y.1.1 y.2.1.2 (inner y)).2) ∈ F.dom →
        ((y.2.2.2 + y.1.2, y.2.1.1), φ.map (affine y.1.1 y.2.1.2 y.2.2.1)) ∈ F.family.source ∧
          F.family.fn ((y.2.2.2 + y.1.2, y.2.1.1), φ.map (affine y.1.1 y.2.1.2 y.2.2.1)) =
            φ.map (affine y.1.1 y.2.1.2 (inner y)) ∧
          ((y.2.2.2, y.2.1.1), φ.map (affine y.1.1 y.2.1.2 (inner y))) ∈ F.family.target ∧
          F.family.symm.fn ((y.2.2.2, y.2.1.1), φ.map (affine y.1.1 y.2.1.2 (inner y))) =
            φ.map (affine y.1.1 y.2.1.2 (blockRead g' D' (P₁ y))) := by
      intro y hy h₂ h₁
      refine ⟨(F.mapsTo_range _ h₂.1 _ h₂.2.1 _ h₂.2.2.1 h₂.2.2.2).1, ?_,
        (F.symm_mapsTo_range _ h₁.1 _ h₁.2.1 _ h₁.2.2.1 h₁.2.2.2).1, ?_⟩
      · simp only [inner, P₂, blockRead_of_pos hy, affine_affineInv hy.ne']
        exact (F.map_read h₂).symm
      · simp only [P₁, blockRead_of_pos hy, affine_affineInv hy.ne']
        exact (F.symm.map_read h₁).symm
    -- at equal times the two moves cancel
    have hF0 : blockRead g' D' (P₁ z₀) = x := by
      have ht : Tendsto (fun s : ℝ≥0 => ((s, (0 : ℝ)), ((e, q), (x, τ)))) (𝓝[>] 0) (𝓝 z₀) :=
        (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left inf_le_left
      refine tendsto_nhds_unique (houter.tendsto.comp ht) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, ht.eventually hdom₂, ht.eventually hdom₁]
        with s hs h₂ h₁
      obtain ⟨hsrc, hR, -, hR'⟩ := hall ((s, 0), ((e, q), (x, τ))) hs h₂ h₁
      simp only [add_zero] at hsrc hR hR'
      have h := F.family.symm_fn_fn hsrc
      rw [hR, hR'] at h
      have h' := (Y.str.isOpenEmbedding_map F.mem_charts).injective h
      exact ((affineInv_affine hs.ne' q _).symm.trans
        ((congrArg (affineInv s q) h').trans (affineInv_affine hs.ne' q x))).symm
    have hclose : ∀ᶠ y in 𝓝 z₀, (y.2.2.1, blockRead g' D' (P₁ y)) ∈ V := by
      have hc : Tendsto (fun y => (y.2.2.1, blockRead g' D' (P₁ y))) (𝓝 z₀) (𝓝 (x, x)) := by
        have := (continuous_snd.snd.fst.continuousAt (x := z₀)).tendsto.prodMk_nhds houter.tendsto
        rwa [hF0] at this
      exact hc.eventually (mem_nhdsSet_iff_forall.1 hV (x, x) rfl)
    filter_upwards [hdom₂, hdom₁, hclose] with y h₂ h₁ hy hpos
    obtain ⟨h, hR, h', hR'⟩ := hall y hpos h₂ h₁
    exact ⟨h, _, _, hR, h', hR', hy⟩
  rw [nhds_prod_eq, eventually_prod_iff] at hQ
  obtain ⟨ps, hps, pt, hpt, hQ⟩ := hQ
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hpt
  refine ⟨δ, hδ, hps.mono fun s hs hs0 e he q hq x hx τ₁ hτ₁ τ₂ _ hτ => ?_⟩
  have h := hQ hs (hsub (show τ₂ - τ₁ ∈ Metric.closedBall (0 : ℝ) δ by simpa using hτ))
    ((e, q), (x, τ₁)) ⟨⟨he, hq⟩, hx, hτ₁⟩ hs0
  simpa using h

end LocusFrame

end Topology
