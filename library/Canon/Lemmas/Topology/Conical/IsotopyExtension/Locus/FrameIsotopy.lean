/-
An isotopy fixing a cone-locus, run to a varying time.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Polar
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.UnionNear

/-!
# An isotopy fixing a cone-locus, run to a varying time

The maps of the blocks, extended by the identity on the cone-locus, form a conically smooth
isotopy: read at the scale of a point they have the limit of the isotopy at the time of that
point, both ways.  It equals the isotopy at the time of the point wherever that is still.

## Main results

* `Topology.LocusFrame.exists_isotopy`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open Conical PartialFamily

variable {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- A family read in the chart, extended by the identity on the cone-locus. -/
def BasicChart.extendRead (φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace)
    (f : (ℝ × E) × Y.carrier → Y.carrier)
    (x : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :
    EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier :=
  if x.2 = OpenCone.apex then (x.1.2, OpenCone.apex) else φ.read f x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem BasicChart.extendRead_apex (f : (ℝ × E) × Y.carrier → Y.carrier)
    (p : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) :
    φ.extendRead f (p, OpenCone.apex) = (p.2, OpenCone.apex) :=
  if_pos rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem BasicChart.extendRead_of_ne (f : (ℝ × E) × Y.carrier → Y.carrier)
    {x : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier}
    (hx : x.2 ≠ OpenCone.apex) : φ.extendRead f x = φ.read f x :=
  if_neg hx

namespace LocusFrame

variable {F : LocusFrame φ E} {σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ}
  {B : Set (EuclideanSpace ℝ (Fin φ.dim))}
  {C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))} {μ a : ℝ} {K : Set E} {k₀ : ℕ}
  {Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y} {ν : ℝ} {k₁ : ℕ}
  {G : PartialFamily (ℝ × E) Y}

namespace IsUnion

/-- Read at the scale of a point, the extension tends to the limit of the isotopy at the time of
the point. -/
theorem tendsto_fwd (h : F.IsUnion σ B C μ a K k₀ Ψ ν k₁ G)
    {D : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier}
    (hD : HasScaledLimit (ContinuousLinearMap.snd ℝ (ℝ × E) (EuclideanSpace ℝ (Fin φ.dim))) F.dom
      (φ.read F.family.fn) D) {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Ioo (-a) a) {e₀ : E}
    (he₀ : e₀ ∈ interior K) {q₀ : EuclideanSpace ℝ (Fin φ.dim)} (hq₀ : q₀ ∈ interior B)
    (l₀ : φ.link.carrier) :
    Tendsto (fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) =>
        scaled (ContinuousLinearMap.snd ℝ (ℝ × E) (EuclideanSpace ℝ (Fin φ.dim)))
          (φ.extendRead G.fn) (q.1, (q.2.1, OpenCone.mk 1 q.2.2)))
      (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (((lam₀, e₀), q₀), l₀)))
      (𝓝 (D (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.mk 1 l₀))) := by
  have := Y.str.compactSpace_link F.mem_charts
  have hinjφ := (Y.str.isOpenEmbedding_map F.mem_charts).injective
  set l := 𝓝[{q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) | 0 < q.1}]
    ((0 : ℝ≥0), (((lam₀, e₀), q₀), l₀))
  have hid : Tendsto (fun q => q) l (𝓝 ((0 : ℝ≥0), (((lam₀, e₀), q₀), l₀))) := inf_le_left
  have hpos : ∀ᶠ q in l, 0 < q.1 := eventually_nhdsWithin_of_forall fun _ hq => hq
  let zq : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) →
      ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier := fun q =>
    (q.2.1, OpenCone.mk q.1 q.2.2)
  have hzq : Tendsto zq l (𝓝 (((lam₀, e₀), q₀), OpenCone.apex)) := by
    refine Tendsto.mono_left (Continuous.tendsto' ?_ _ _ (by simp [zq])) inf_le_left
    exact continuous_snd.fst.prodMk
      (OpenCone.continuous_mk.comp (continuous_fst.prodMk continuous_snd.snd))
  -- a block of each point and the displacement in it
  have hblock : ∀ q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier),
      ∃ (b : ℕ × (Fin φ.dim → ℤ)) (x : φ.Basic), 0 < q.1 → q.1 ≤ 1 → x ∈ closedBand φ.dim 0 ∧
        toBlock b x = (q.2.1.2, OpenCone.mk q.1 q.2.2) ∧ dyadic b.1 ≤ 2 * q.1 ∧
        ‖centre b - q.2.1.2‖ ≤ dyadic b.1 * width φ.dim := by
    intro q
    by_cases hq : 0 < q.1 ∧ q.1 ≤ 1
    · obtain ⟨b, x, hx, hxu, hs, hc⟩ := exists_toBlock_eq (q.2.1.2, OpenCone.mk q.1 q.2.2)
        (fun h0 => hq.1.ne' (OpenCone.mk_eq_apex_iff.1 h0)) (by simpa using hq.2)
      exact ⟨b, x, fun _ _ => ⟨hx, hxu, by simpa using hs, hc⟩⟩
    · exact ⟨(0, 0), (0, OpenCone.apex), fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  choose b x hbx using hblock
  have hle : ∀ᶠ q in l, q.1 ≤ 1 :=
    (((continuous_fst.tendsto _).comp hid).eventually (eventually_le_nhds one_pos))
  have hex : ∀ q, ∃ x' : φ.Basic,
      (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), φ.map (toBlock (b q) x')) ∈
          F.family.source ∧
        G.fn (φ.prodMap (ℝ × E) (zq q)) = F.family.fn
          ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), φ.map (toBlock (b q) x'))) ∨
      ¬∃ x'' : φ.Basic, ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2),
          φ.map (toBlock (b q) x'')) ∈ F.family.source ∧
        G.fn (φ.prodMap (ℝ × E) (zq q)) = F.family.fn
          ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), φ.map (toBlock (b q) x'')) :=
    fun q => (em (∃ x' : φ.Basic, _)).elim (fun ⟨x', hx'⟩ => ⟨x', Or.inl hx'⟩)
      fun hn => ⟨(0, OpenCone.apex), Or.inr hn⟩
  choose x' hx' using hex
  have hclose : ∀ W ∈ 𝓝ˢ (diagonal φ.Basic), ∀ᶠ q in l, (x q, x' q) ∈ W ∧
      ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), φ.map (toBlock (b q) (x' q))) ∈
          F.family.source ∧
        G.fn (φ.prodMap (ℝ × E) (zq q)) = F.family.fn
          ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), φ.map (toBlock (b q) (x' q))) := by
    intro W hW
    filter_upwards [hzq.eventually (h.eventually_fwd hlam₀ he₀ hq₀ hW), hpos, hle] with q hq h0 h1
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hbx q h0 h1
    obtain ⟨-, y, hyW, hys, hy⟩ := hq (b q) (x q) hx1 hx2 (by simpa [zq] using hx3) hx4
    obtain ⟨hs, hv⟩ := (hx' q).resolve_right fun hn => hn ⟨y, hys, hy⟩
    exact ⟨toBlock_injective _ (hinjφ (F.family.eq_of_fn_eq hs hys (hv.symm.trans hy))) ▸ hyW,
      hs, hv⟩
  -- the displaced point at the scale of the point
  set v : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) → φ.Basic := fun q =>
    affineInv q.1 q.2.1.2 (toBlock (b q) (x' q)) with hv_def
  have hv : Tendsto v l (𝓝 (0, OpenCone.mk 1 l₀)) := by
    refine tendsto_affineInv_of_close (x := x) ?_ ?_
      (fun W hW => (hclose W hW).mono fun q hq => hq.1)
    · have h1 : Tendsto (fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
          φ.link.carrier) => (((0 : EuclideanSpace ℝ (Fin φ.dim)), OpenCone.mk 1 q.2.2) : φ.Basic))
          l (𝓝 (0, OpenCone.mk 1 l₀)) :=
        ((continuous_const.prodMk (OpenCone.continuous_mk.comp
          (continuous_const.prodMk continuous_snd.snd))).tendsto' _ _ rfl).comp hid
      refine h1.congr' ?_
      filter_upwards [hpos, hle] with q h0 h1
      rw [show affine (dyadic (b q).1) (centre (b q)) (x q) = _ from (hbx q h0 h1).2.1]
      simp [affineInv, OpenCone.scale_mk, inv_mul_cancel₀ h0.ne']
    · filter_upwards [hpos, hle] with q h0 h1
      exact band_subset_closedBand _ (closedBand_subset_band (by norm_num) (hbx q h0 h1).1)
  have hτ : Tendsto (fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) =>
      ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), q.2.1.2)) l
      (𝓝 ((lam₀ * σ (e₀, q₀), e₀), q₀)) := by
    have hc := h.continuous_time
    have h1 : Continuous fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
        φ.link.carrier) =>
        ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), q.2.1.2) := by fun_prop
    exact (h1.tendsto' _ _ rfl).comp hid
  have hI := h.time_mem hlam₀ (e₀, q₀)
  have hI' : lam₀ * σ (e₀, q₀) ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hmem := F.mem_dom_apex hI' (h.params_subset (interior_subset he₀))
    (h.centres_subset (interior_subset hq₀))
  have hlim : Tendsto (fun q => blockRead (φ.read F.family.fn) D
      (q.1, (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), q.2.1.2), v q))) l
      (𝓝 (D (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.mk 1 l₀))) := by
    have hb : blockRead (φ.read F.family.fn) D
        ((0 : ℝ≥0), (((lam₀ * σ (e₀, q₀), e₀), q₀), (0, OpenCone.mk 1 l₀))) =
        D (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.mk 1 l₀) := by
      simp [blockRead, scaledExt]
    rw [← hb]
    exact (continuousAt_blockRead hD F.isOpen_dom F.smoothOn_read.continuousOn hmem _).tendsto.comp
      (((continuous_fst.tendsto _).comp hid).prodMk_nhds (hτ.prodMk_nhds hv))
  refine hlim.congr' ?_
  filter_upwards [hpos, hclose univ univ_mem] with q h0 ⟨_, _, hfn⟩
  have h1 : (q.2.1, OpenCone.mk q.1 q.2.2).2 ≠ OpenCone.apex :=
    fun h2 => h0.ne' (OpenCone.mk_eq_apex_iff.1 h2)
  have h2 : affine q.1 q.2.1.2 (v q) = toBlock (b q) (x' q) := affine_affineInv h0.ne' _ _
  rw [blockRead_of_pos h0, h2]
  simp only [scaled, OpenCone.scale_mk, mul_one, ContinuousLinearMap.coe_snd',
    φ.extendRead_of_ne _ h1, affineInv]
  have : Nonempty φ.Basic := ⟨(0, OpenCone.apex)⟩
  rw [show φ.read G.fn (q.2.1, OpenCone.mk q.1 q.2.2) = φ.read F.family.fn
      (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), (toBlock (b q) (x' q)).1),
        (toBlock (b q) (x' q)).2) from congrArg (Function.invFun φ.map) hfn]

/-- Read at the scale of a point, the extended inverse tends to the limit of the inverse isotopy at
the time of the point. -/
theorem tendsto_bwd (h : F.IsUnion σ B C μ a K k₀ Ψ ν k₁ G)
    {D' : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier}
    (hD' : HasScaledLimit (ContinuousLinearMap.snd ℝ (ℝ × E) (EuclideanSpace ℝ (Fin φ.dim)))
      F.symm.dom (φ.read F.family.symm.fn) D') {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Ioo (-a) a) {e₀ : E}
    (he₀ : e₀ ∈ interior K) {q₀ : EuclideanSpace ℝ (Fin φ.dim)} (hq₀ : q₀ ∈ interior B)
    (l₀ : φ.link.carrier) :
    Tendsto (fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) =>
        scaled (ContinuousLinearMap.snd ℝ (ℝ × E) (EuclideanSpace ℝ (Fin φ.dim)))
          (φ.extendRead G.symm.fn) (q.1, (q.2.1, OpenCone.mk 1 q.2.2)))
      (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (((lam₀, e₀), q₀), l₀)))
      (𝓝 (D' (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.mk 1 l₀))) := by
  have := Y.str.compactSpace_link F.mem_charts
  have hinjφ := (Y.str.isOpenEmbedding_map F.mem_charts).injective
  set l := 𝓝[{q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) | 0 < q.1}]
    ((0 : ℝ≥0), (((lam₀, e₀), q₀), l₀))
  have hid : Tendsto (fun q => q) l (𝓝 ((0 : ℝ≥0), (((lam₀, e₀), q₀), l₀))) := inf_le_left
  have hpos : ∀ᶠ q in l, 0 < q.1 := eventually_nhdsWithin_of_forall fun _ hq => hq
  let zq : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) →
      ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier := fun q =>
    (q.2.1, OpenCone.mk q.1 q.2.2)
  have hzq : Tendsto zq l (𝓝 (((lam₀, e₀), q₀), OpenCone.apex)) := by
    refine Tendsto.mono_left (Continuous.tendsto' ?_ _ _ (by simp [zq])) inf_le_left
    exact continuous_snd.fst.prodMk
      (OpenCone.continuous_mk.comp (continuous_fst.prodMk continuous_snd.snd))
  have hI := h.time_mem hlam₀ (e₀, q₀)
  have hI' : lam₀ * σ (e₀, q₀) ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hmem := F.symm.mem_dom_apex hI' (h.params_subset (interior_subset he₀))
    (h.centres_subset (interior_subset hq₀))
  -- the inverse isotopy at the scale of the point
  let w : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) → φ.Basic := fun q =>
    blockRead (φ.read F.family.symm.fn) D'
      (q.1, (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), q.2.1.2), (0, OpenCone.mk 1 q.2.2)))
  have hc := h.continuous_time
  have hct : Continuous fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
      φ.link.carrier) =>
      ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), q.2.1.2) := by fun_prop
  have harg : Tendsto (fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) =>
      ((q.1, (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), q.2.1.2),
        ((0 : EuclideanSpace ℝ (Fin φ.dim)), OpenCone.mk 1 q.2.2))) :
          ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.Basic))) l
      (𝓝 ((0 : ℝ≥0), (((lam₀ * σ (e₀, q₀), e₀), q₀), (0, OpenCone.mk 1 l₀)))) := by
    exact ((continuous_fst.prodMk (hct.prodMk
      (continuous_const.prodMk (OpenCone.continuous_mk.comp
        (continuous_const.prodMk continuous_snd.snd))))).tendsto' _ _ rfl).comp hid
  have hw : Tendsto w l (𝓝 (D' (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.mk 1 l₀))) := by
    have hb : blockRead (φ.read F.family.symm.fn) D'
        ((0 : ℝ≥0), (((lam₀ * σ (e₀, q₀), e₀), q₀), (0, OpenCone.mk 1 l₀))) =
        D' (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.mk 1 l₀) := by
      simp [blockRead, scaledExt]
    rw [← hb]
    exact (continuousAt_blockRead hD' F.symm.isOpen_dom F.symm.smoothOn_read.continuousOn hmem
      _).tendsto.comp harg
  -- the inverse image of the point
  let u : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) → φ.Basic := fun q =>
    affine q.1 q.2.1.2 (w q)
  have hu0 : Tendsto u l (𝓝 (q₀, OpenCone.apex)) := by
    refine (continuous_affine₃.tendsto' (((0 : ℝ≥0), q₀), D' (((lam₀ * σ (e₀, q₀), e₀), q₀),
      OpenCone.mk 1 l₀)) _ (by simp [affine])).comp
      ((((continuous_fst.tendsto _).comp hid).prodMk_nhds
        ((continuous_snd.fst.snd.tendsto' _ _ rfl).comp hid)).prodMk_nhds hw)
  have hdom : ∀ᶠ q in l, (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), q.2.1.2),
      OpenCone.mk q.1 q.2.2) ∈ F.dom ∧
        ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), (u q).1) ∈
          {p : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim) | (p, OpenCone.apex) ∈ F.dom} := by
    have h1 : Tendsto (fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
        φ.link.carrier) => (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), q.2.1.2),
          OpenCone.mk q.1 q.2.2)) l (𝓝 (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.apex)) := by
      exact ((hct.prodMk (OpenCone.continuous_mk.comp
        (continuous_fst.prodMk continuous_snd.snd))).tendsto' _ _ (by simp)).comp hid
    refine (h1.eventually (F.isOpen_dom.mem_nhds hmem)).and ?_
    have h2 : Tendsto (fun q => ((((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), (u q).1),
        OpenCone.apex) : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier)) l
        (𝓝 (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.apex)) := by
      exact ((((hct.fst).tendsto' _ _ rfl).comp hid).prodMk_nhds
        ((continuous_fst.tendsto _).comp hu0)).prodMk_nhds tendsto_const_nhds
    exact h2.eventually (F.isOpen_dom.mem_nhds hmem)
  have hinv : ∀ᶠ q in l, ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2), φ.map (u q)) ∈
      F.family.source ∧ F.family.fn ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2), q.2.1.1.2),
        φ.map (u q)) = φ.map (q.2.1.2, OpenCone.mk q.1 q.2.2) ∧ (u q).2 ≠ OpenCone.apex := by
    filter_upwards [hdom, hpos] with q ⟨hq, hq'⟩ h0
    have ht := (F.symm_mapsTo_range _ hq.1 _ hq.2.1 (q.2.1.2, OpenCone.mk q.1 q.2.2) hq.2.2.1
      hq.2.2.2).1
    have hval : u q = φ.read F.family.symm.fn (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2),
        q.2.1.1.2), q.2.1.2), OpenCone.mk q.1 q.2.2) := by
      simp only [u, w, blockRead_of_pos h0, affine_affineInv h0.ne']
      simp [affine, OpenCone.scale_mk]
    have hmap : φ.map (u q) = F.family.symm.fn ((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2),
        q.2.1.1.2), φ.map (q.2.1.2, OpenCone.mk q.1 q.2.2)) := by
      rw [hval]
      exact F.symm.map_read (x := (((q.2.1.1.1 * σ (q.2.1.1.2, q.2.1.2),
        q.2.1.1.2), q.2.1.2), OpenCone.mk q.1 q.2.2)) hq
    rw [hmap]
    refine ⟨F.family.mk_symm_fn_mem_source ht, F.family.fn_symm_fn ht, fun h2 => ?_⟩
    have hfix := F.fix_locus _ hq'.1 _ hq'.2.1 _ hq'.2.2.1
    have h3 := F.family.fn_symm_fn ht
    rw [← hmap, show u q = ((u q).1, OpenCone.apex) from Prod.ext rfl h2, hfix] at h3
    exact h0.ne' (OpenCone.mk_eq_apex_iff.1 (congrArg Prod.snd (hinjφ h3)).symm)
  have hblock : ∀ q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier),
      ∃ (b : ℕ × (Fin φ.dim → ℤ)) (x : φ.Basic), (u q).2 ≠ OpenCone.apex →
        OpenCone.radius (u q).2 ≤ 1 → x ∈ closedBand φ.dim 0 ∧ toBlock b x = u q ∧
        dyadic b.1 ≤ 2 * OpenCone.radius (u q).2 ∧
        ‖centre b - (u q).1‖ ≤ dyadic b.1 * width φ.dim := by
    intro q
    by_cases hq : (u q).2 ≠ OpenCone.apex ∧ OpenCone.radius (u q).2 ≤ 1
    · obtain ⟨b, x, hx⟩ := exists_toBlock_eq (u q) hq.1 hq.2
      exact ⟨b, x, fun _ _ => hx⟩
    · exact ⟨(0, 0), (0, OpenCone.apex), fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  choose b x hbx using hblock
  have hle : ∀ᶠ q in l, OpenCone.radius (u q).2 ≤ 1 :=
    (((OpenCone.continuous_radius.comp continuous_snd).tendsto' ((q₀, OpenCone.apex) : φ.Basic) 0
      (by simp)).comp hu0).eventually (eventually_le_nhds one_pos)
  let x₁ : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) → φ.Basic := fun q =>
    affineInv (dyadic (b q).1) (centre (b q)) (φ.read G.symm.fn (zq q))
  have hclose : ∀ W ∈ 𝓝ˢ (diagonal φ.Basic), ∀ᶠ q in l, (x q, x₁ q) ∈ W ∧
      φ.read G.symm.fn (zq q) = toBlock (b q) (x₁ q) := by
    intro W hW
    filter_upwards [hzq.eventually (h.eventually_bwd hlam₀ he₀ hq₀ hW), hinv, hle]
      with q hq ⟨hus, huz, hu⟩ h1
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hbx q hu h1
    obtain ⟨-, y, hyW, hy⟩ := hq (b q) (x q) (u q) hx1 hus huz hx2 hx3 hx4
    have hr := BasicChart.read_eq F.mem_charts hy
    have hy' : x₁ q = y := by
      simp only [x₁, hr]
      exact affineInv_affine (dyadic_ne_zero _) _ y
    exact ⟨hy'.symm ▸ hyW, hy'.symm ▸ hr⟩
  have hlim : Tendsto (fun q => affineInv q.1 q.2.1.2 (toBlock (b q) (x₁ q))) l
      (𝓝 (D' (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.mk 1 l₀))) := by
    refine tendsto_affineInv_of_close (x := x) (hw.congr' ?_) ?_
      (fun W hW => (hclose W hW).mono fun q hq => hq.1)
    · filter_upwards [hinv, hle, hpos] with q ⟨_, _, hu⟩ h1 h0
      rw [show affine (dyadic (b q).1) (centre (b q)) (x q) = u q from (hbx q hu h1).2.1]
      exact (affineInv_affine h0.ne' _ _).symm
    · filter_upwards [hinv, hle] with q ⟨_, _, hu⟩ h1
      exact band_subset_closedBand _ (closedBand_subset_band (by norm_num) (hbx q hu h1).1)
  refine hlim.congr' ?_
  filter_upwards [hpos, hclose univ univ_mem] with q h0 ⟨_, hfn⟩
  have h1 : (q.2.1, OpenCone.mk q.1 q.2.2).2 ≠ OpenCone.apex :=
    fun h2 => h0.ne' (OpenCone.mk_eq_apex_iff.1 h2)
  simp only [scaled, OpenCone.scale_mk, mul_one, ContinuousLinearMap.coe_snd',
    φ.extendRead_of_ne _ h1, affineInv]
  rw [← hfn]

end IsUnion

/-- The conical smoothness of an extension over the cone-locus from its limit at radius one. -/
theorem smoothOn_extendRead (hφ : φ ∈ Y.charts) {H : PartialFamily (ℝ × E) Y}
    {U : Set (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier)} (hU : IsOpen U)
    (hUH : ∀ x ∈ U, x.2 ≠ OpenCone.apex → φ.prodMap (ℝ × E) x ∈ H.source ∧
      H.fn (φ.prodMap (ℝ × E) x) ∈ range φ.map)
    {D : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier}
    (hDc : ContinuousOn D {x | (x.1, OpenCone.apex) ∈ U})
    (hD0 : ∀ p, (p, OpenCone.apex) ∈ U → D (p, OpenCone.apex) = (0, OpenCone.apex))
    (hDr : ∀ p, (p, OpenCone.apex) ∈ U → ∀ (r : ℝ≥0) l,
      D (p, OpenCone.mk r l) = scaleValue r (D (p, OpenCone.mk 1 l)))
    (hunit : ∀ p, (p, OpenCone.apex) ∈ U → ∀ l, Tendsto
      (fun q : ℝ≥0 × (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × φ.link.carrier) =>
        scaled (ContinuousLinearMap.snd ℝ (ℝ × E) (EuclideanSpace ℝ (Fin φ.dim)))
          (φ.extendRead H.fn) (q.1, (q.2.1, OpenCone.mk 1 q.2.2)))
      (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, l))) (𝓝 (D (p, OpenCone.mk 1 l)))) :
    conicallySmoothLevel.SmoothOn φ.str φ.str ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) U (φ.extendRead H.fn) := by
  have := Y.str.compactSpace_link hφ
  let g := φ.extendRead H.fn
  have hV : IsOpen {p : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim) | (p, OpenCone.apex) ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  have hap : ∀ p, (p, OpenCone.apex) ∈ U →
      ∀ p' ∈ {p : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim) | (p, OpenCone.apex) ∈ U},
        g (p', OpenCone.apex) =
          (ContinuousLinearMap.snd ℝ (ℝ × E) (EuclideanSpace ℝ (Fin φ.dim)) p', OpenCone.apex) :=
    fun p _ p' _ => φ.extendRead_apex H.fn p'
  have hoff : conicallySmoothLevel.SmoothOn φ.str φ.str ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) {x ∈ U | x.2 ≠ OpenCone.apex} g :=
    ((H.smooth.smoothOn_read hφ).mono fun x hx => hUH x hx.1 hx.2).congr
      fun x hx => φ.extendRead_of_ne H.fn hx.2
  have hopen : IsOpen {x ∈ U | x.2 ≠ OpenCone.apex} :=
    hU.inter (isOpen_ne.preimage continuous_snd)
  have hcont : ContinuousOn g U := fun x hx => by
    obtain ⟨p, c⟩ := x
    refine ContinuousAt.continuousWithinAt ?_
    rcases eq_or_ne c OpenCone.apex with rfl | hc
    · exact continuousAt_of_unit (hV.mem_nhds hx) (hap p hx) (hunit p hx)
    · exact hoff.continuousOn.continuousAt (hopen.mem_nhds ⟨hx, hc⟩)
  refine smoothOn_of_hasScaledLimit hU hcont ⟨fun p hp => hap p hp p hp, hDc, fun x hx => ?_⟩ hoff
  exact (tendsto_scaled_of_unit (hV.mem_nhds hx) (hap x.1 hx) (hunit x.1 hx) (hD0 x.1 hx)
    (hDr x.1 hx) x.2).mono_left (nhdsWithin_mono _ fun q hq => hq.1)

/-- **An isotopy fixing the cone-locus, run to the times `lam * σ`**: near the cone-locus over
the centres there is an isotopy which equals it, at the time of the point, wherever that is
still. -/
theorem exists_isotopy (F : LocusFrame φ E) [FiniteDimensional ℝ E]
    (hCE : ControlledExtensionIn Y (φ.map '' {x | x.2 ≠ OpenCone.apex})) (hK : IsCompact K)
    (hKU : K ⊆ F.params) (hB : IsCompact B) (hBF : B ⊆ F.base) (hσ : ContDiff ℝ (⊤ : ℕ∞) σ)
    (hσs : HasCompactSupport σ) (hσ1 : ∀ z, |σ z| ≤ 1) :
    ∃ G : PartialFamily (ℝ × E) Y, G.StartsAtId ∧
      (∀ z ∈ G.source, z.2 ∈ range φ.map ∧ G.fn z ∈ range φ.map) ∧
      (∀ lam ∈ Ioo (-2 : ℝ) 2, ∀ e ∈ interior K, ∀ q ∈ interior B,
        ((lam, e), φ.map (q, OpenCone.apex)) ∈ G.source ∧
          G.fn ((lam, e), φ.map (q, OpenCone.apex)) = φ.map (q, OpenCone.apex)) ∧
      ∀ e₀ ∈ interior K, ∀ q₀ ∈ interior B, ∀ ρ > 0,
        ∀ᶠ z : E × φ.Basic in 𝓝 (e₀, (q₀, OpenCone.apex)), F.StillOn σ z.1 q₀ ρ →
          ∀ lam ∈ Ioo (-2 : ℝ) 2,
          ((lam, z.1), φ.map z.2) ∈ G.source ∧
            G.fn ((lam, z.1), φ.map z.2) =
              F.family.fn ((lam * σ (z.1, z.2.1), z.1), φ.map z.2) := by
  have := Y.str.compactSpace_link F.mem_charts
  have hinjφ := (Y.str.isOpenEmbedding_map F.mem_charts).injective
  obtain ⟨k₀, Ψ, hS⟩ := exists_patchSystem F hCE hB hBF hσ hσs hσ1 Finset.univ (1 / 32) (5 / 2)
    (by norm_num) (by norm_num) K hK hKU
  obtain ⟨k₁, hk, G₀, hs, hf, ht⟩ := hS.exists_union (fun c => Finset.mem_univ c) (by norm_num)
    hK hKU hB hBF hσ hσs hσ1 (by norm_num) (ν := 1 / 64) (by norm_num)
  have hG₀ : F.IsUnion σ B Finset.univ (1 / 32) (5 / 2) K k₀ Ψ (1 / 64) k₁ G₀ :=
    ⟨hS, fun c => Finset.mem_univ c, hk, hK, hKU, hB, hBF, by norm_num, hσ1, hσ.continuous,
      by norm_num, by norm_num, hs, hf, ht⟩
  obtain ⟨D, hD⟩ := F.exists_limit
  obtain ⟨D', hD'⟩ := F.symm.exists_limit
  -- the domains
  let Z : Set ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) :=
    (Ioo (-(5 / 2) : ℝ) (5 / 2) ×ˢ interior K) ×ˢ interior B
  let U : Set (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :=
    {x | (x.2 = OpenCone.apex ∧ x.1 ∈ Z) ∨ φ.prodMap (ℝ × E) x ∈ G₀.source}
  let V : Set (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :=
    {x | (x.2 = OpenCone.apex ∧ x.1 ∈ Z) ∨ φ.prodMap (ℝ × E) x ∈ G₀.target}
  have hsrc0 : ∀ x, φ.prodMap (ℝ × E) x ∈ G₀.source → x.2 ≠ OpenCone.apex ∧
      ∃ w : φ.Basic, G₀.fn (φ.prodMap (ℝ × E) x) = φ.map w ∧ w.2 ≠ OpenCone.apex := by
    intro x hx
    obtain ⟨-, -, b, y, -, -, hy, heq⟩ := hG₀.exists_of_mem_source hx
    obtain ⟨w, hw, hw0, -⟩ := hG₀.target_subset _ (G₀.mk_fn_mem_target hx)
    refine ⟨fun h0 => ?_, w, hw, hw0⟩
    have h2 : x.2 = OpenCone.scale (dyadic b.1) y.2 := congrArg Prod.snd (hinjφ heq)
    rw [h0] at h2
    have h3 := congrArg OpenCone.radius h2
    rw [OpenCone.radius_apex, OpenCone.radius_scale] at h3
    exact snd_ne_apex_of_mem_closedBand (show (1 / 8 : ℝ) < 1 / 2 by norm_num)
      (band_subset_closedBand _ (band_mono (by norm_num) hy))
      (OpenCone.radius_eq_zero_iff.1 ((mul_eq_zero.1 h3.symm).resolve_left (dyadic_ne_zero _)))
  have htgt0 : ∀ x, φ.prodMap (ℝ × E) x ∈ G₀.target → x.2 ≠ OpenCone.apex ∧
      ∃ w : φ.Basic, G₀.symm.fn (φ.prodMap (ℝ × E) x) = φ.map w ∧ w.2 ≠ OpenCone.apex := by
    intro x hx
    obtain ⟨w, hw, hw0, -⟩ := hG₀.target_subset _ hx
    have hsx := G₀.mk_symm_fn_mem_source hx
    obtain ⟨-, -, b, y, -, -, -, heq⟩ := hG₀.exists_of_mem_source hsx
    refine ⟨?_, toBlock b y, heq, ?_⟩
    · have h2 : (x.1.2, x.2) = w := hinjφ hw
      exact fun h0 => hw0 (h2 ▸ h0)
    · have h3 := (hsrc0 ((x.1.1, (toBlock b y).1), (toBlock b y).2) (by
        show (x.1.1, φ.map (toBlock b y)) ∈ G₀.source
        rw [← heq]
        exact hsx)).1
      exact h3
  have hmemU : ∀ p, (p, OpenCone.apex) ∈ U → p ∈ Z := fun p hp =>
    hp.elim (fun h => h.2) fun h => absurd rfl (hsrc0 _ h).1
  have hmemV : ∀ p, (p, OpenCone.apex) ∈ V → p ∈ Z := fun p hp =>
    hp.elim (fun h => h.2) fun h => absurd rfl (htgt0 _ h).1
  have hdomZ : ∀ p ∈ Z, (((p.1.1 * σ (p.1.2, p.2), p.1.2), p.2), OpenCone.apex) ∈ F.dom := by
    intro p hp
    have hI := hG₀.time_mem hp.1.1 (p.1.2, p.2)
    exact F.mem_dom_apex ⟨by linarith [hI.1], by linarith [hI.2]⟩
      (hKU (interior_subset hp.1.2)) (hBF (interior_subset hp.2))
  have hZ : IsOpen Z := (isOpen_Ioo.prod isOpen_interior).prod isOpen_interior
  have hσc := hσ.continuous
  -- the domains are open
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => by
    rcases hx with ⟨hx0, hxZ⟩ | hx
    · obtain ⟨⟨⟨lam, e⟩, q⟩, c⟩ := x
      obtain rfl : c = OpenCone.apex := hx0
      filter_upwards [hG₀.eventually_fwd hxZ.1.1 hxZ.1.2 hxZ.2 univ_mem,
        (continuous_fst.tendsto' (((lam, e), q), (OpenCone.apex : OpenCone φ.link.carrier))
          ((lam, e), q) rfl).eventually (hZ.mem_nhds hxZ),
        ((OpenCone.continuous_radius.comp continuous_snd).tendsto'
          (((lam, e), q), (OpenCone.apex : OpenCone φ.link.carrier)) 0 (by simp)).eventually
            (eventually_le_nhds one_pos)] with z hz hzZ hz1
      rcases eq_or_ne z.2 OpenCone.apex with h0 | h0
      · exact Or.inl ⟨h0, hzZ⟩
      · obtain ⟨b, y, hy, hyz, hs, hc⟩ := exists_toBlock_eq ((z.1.2, z.2) : φ.Basic) h0 hz1
        exact Or.inr (hz b y hy hyz hs hc).1
    · exact mem_of_superset ((G₀.open_source.preimage
        (isOpenEmbedding_prodMap F.mem_charts).continuous).mem_nhds hx) fun z hz => Or.inr hz
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun x hx => by
    rcases hx with ⟨hx0, hxZ⟩ | hx
    · obtain ⟨⟨⟨lam, e⟩, q⟩, c⟩ := x
      obtain rfl : c = OpenCone.apex := hx0
      have hm := hdomZ _ hxZ
      have hp : Tendsto (fun z : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
          OpenCone φ.link.carrier => (((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), z.1.2), z.2))
          (𝓝 (((lam, e), q), OpenCone.apex))
          (𝓝 (((lam * σ (e, q), e), q), OpenCone.apex)) :=
        (by fun_prop : Continuous _).tendsto' _ _ rfl
      have hg : Tendsto (φ.read F.family.symm.fn) (𝓝 (((lam * σ (e, q), e), q), OpenCone.apex))
          (𝓝 (q, OpenCone.apex)) := by
        have h1 := F.symm.smoothOn_read.continuousOn.continuousAt (F.symm.isOpen_dom.mem_nhds hm)
        rwa [ContinuousAt, BasicChart.read_eq F.mem_charts (f := F.symm.family.fn)
          (x := (((lam * σ (e, q), e), q), OpenCone.apex)) (y := (q, OpenCone.apex))
          (F.symm.fix_locus _ hm.1 _ hm.2.1 _ hm.2.2.1)] at h1
      have hur : ∀ᶠ z : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier in
          𝓝 (((lam, e), q), OpenCone.apex),
          OpenCone.radius (φ.read F.family.symm.fn
            (((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), z.1.2), z.2)).2 ≤ 1 ∧
          (φ.read F.family.symm.fn
            (((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), z.1.2), z.2)).1 ∈ F.base :=
        ((((OpenCone.continuous_radius.comp continuous_snd).tendsto'
          ((q, OpenCone.apex) : φ.Basic) 0 (by simp)).comp (hg.comp hp)).eventually
            (eventually_le_nhds one_pos)).and
          (((continuous_fst.tendsto _).comp (hg.comp hp)).eventually
            (F.isOpen_base.mem_nhds hm.2.2.1))
      filter_upwards [hG₀.eventually_bwd hxZ.1.1 hxZ.1.2 hxZ.2 univ_mem,
        (continuous_fst.tendsto' (((lam, e), q), (OpenCone.apex : OpenCone φ.link.carrier))
          ((lam, e), q) rfl).eventually (hZ.mem_nhds hxZ),
        hp.eventually (F.isOpen_dom.mem_nhds hm), hur] with z hz hzZ hzd ⟨hz1, hzb⟩
      rcases eq_or_ne z.2 OpenCone.apex with h0 | h0
      · exact Or.inl ⟨h0, hzZ⟩
      · have hy := (F.symm_mapsTo_range _ hzd.1 _ hzd.2.1 (z.1.2, z.2) hzd.2.2.1 hzd.2.2.2).1
        have hmap := F.symm.map_read
          (x := (((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), z.1.2), z.2)) hzd
        set u := φ.read F.family.symm.fn
          (((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), z.1.2), z.2)
        have hus := F.family.mk_symm_fn_mem_source hy
        have huz := F.family.fn_symm_fn hy
        change φ.map u = _ at hmap
        rw [← show φ.map u = F.family.symm.fn
          ((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), φ.map (z.1.2, z.2)) from hmap] at hus huz
        have hu0 : u.2 ≠ OpenCone.apex := fun h2 => by
          rw [show u = (u.1, OpenCone.apex) from Prod.ext rfl h2,
            F.fix_locus _ hzd.1 _ hzd.2.1 _ hzb] at huz
          exact h0 (congrArg Prod.snd (hinjφ huz)).symm
        obtain ⟨b, y, hyb, hyz, hs, hc⟩ := exists_toBlock_eq u hu0 hz1
        exact Or.inr (hz b y u hyb hus huz hyz hs hc).1
    · exact mem_of_superset ((G₀.open_target.preimage
        (isOpenEmbedding_prodMap F.mem_charts).continuous).mem_nhds hx) fun z hz => Or.inr hz
  -- smoothness
  let T : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
      ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier := fun x =>
    (((x.1.1.1 * σ (x.1.1.2, x.1.2), x.1.1.2), x.1.2), x.2)
  have hT : Continuous T := by fun_prop
  have hlimit : ∀ {F' : LocusFrame φ E}
      {D₁ : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
        EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier},
      HasScaledLimit (ContinuousLinearMap.snd ℝ (ℝ × E) (EuclideanSpace ℝ (Fin φ.dim))) F'.dom
        (φ.read F'.family.fn) D₁ →
      ∀ {O : Set (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier)},
      (∀ p, (p, OpenCone.apex) ∈ O → (T (p, OpenCone.apex)) ∈ F'.dom) →
      ContinuousOn (D₁ ∘ T) {x | (x.1, OpenCone.apex) ∈ O} ∧
        (∀ p, (p, OpenCone.apex) ∈ O → D₁ (T (p, OpenCone.apex)) = (0, OpenCone.apex)) ∧
        ∀ p, (p, OpenCone.apex) ∈ O → ∀ (r : ℝ≥0) l,
          D₁ (T (p, OpenCone.mk r l)) = scaleValue r (D₁ (T (p, OpenCone.mk 1 l))) := by
    intro F' D₁ hD₁ O hO
    refine ⟨hD₁.continuousOn_limit.comp hT.continuousOn fun x hx => hO x.1 hx,
      fun p hp => hD₁.limit_apex F'.isOpen_dom (hO p hp), fun p hp r l => ?_⟩
    have h1 := hD₁.map_scale F'.isOpen_dom (x := T (p, OpenCone.mk 1 l)) (hO p hp) r
    simpa [T, scaleValue, OpenCone.scale_mk] using h1
  obtain ⟨hc₁, ha₁, hr₁⟩ := hlimit hD (O := U) fun p hp => hdomZ p (hmemU p hp)
  obtain ⟨hc₂, ha₂, hr₂⟩ := hlimit (F' := F.symm) hD' (O := V) fun p hp => hdomZ p (hmemV p hp)
  have hg : conicallySmoothLevel.SmoothOn φ.str φ.str ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) U (φ.extendRead G₀.fn) :=
    smoothOn_extendRead F.mem_charts hUo (fun x hx h0 => by
      have hx' := hx.resolve_left fun h => h0 h.1
      exact ⟨hx', let ⟨w, hw, _⟩ := (hsrc0 x hx').2; ⟨w, hw.symm⟩⟩) hc₁ ha₁ hr₁
      fun p hp l => hG₀.tendsto_fwd hD (hmemU p hp).1.1 (hmemU p hp).1.2 (hmemU p hp).2 l
  have hh : conicallySmoothLevel.SmoothOn φ.str φ.str ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) V (φ.extendRead G₀.symm.fn) :=
    smoothOn_extendRead F.mem_charts hVo (fun x hx h0 => by
      have hx' := hx.resolve_left fun h => h0 h.1
      exact ⟨hx', let ⟨w, hw, _⟩ := (htgt0 x hx').2; ⟨w, hw.symm⟩⟩) hc₂ ha₂ hr₂
      fun p hp l => hG₀.tendsto_bwd hD' (hmemV p hp).1.1 (hmemV p hp).1.2 (hmemV p hp).2 l
  have hgV : ∀ x ∈ U, ((x.1.1, (φ.extendRead G₀.fn x).1),
      (φ.extendRead G₀.fn x).2) ∈ V ∧
      φ.extendRead G₀.symm.fn ((x.1.1, (φ.extendRead G₀.fn x).1),
        (φ.extendRead G₀.fn x).2) = (x.1.2, x.2) := by
    intro x hx
    rcases hx with ⟨h0, hxZ⟩ | hx
    · rw [show x = (x.1, OpenCone.apex) from Prod.ext rfl h0, φ.extendRead_apex]
      exact ⟨Or.inl ⟨rfl, hxZ⟩, φ.extendRead_apex _ x.1⟩
    · obtain ⟨h0, w, hw, hw0⟩ := hsrc0 x hx
      rw [φ.extendRead_of_ne _ h0, BasicChart.read_eq F.mem_charts hw]
      refine ⟨Or.inr ?_, ?_⟩
      · show (x.1.1, φ.map w) ∈ G₀.target
        rw [← hw]
        exact G₀.mk_fn_mem_target hx
      · rw [φ.extendRead_of_ne _ (show (((x.1.1, w.1), w.2) :
          ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier).2 ≠ _ from hw0)]
        refine BasicChart.read_eq F.mem_charts ?_
        show G₀.symm.fn (x.1.1, φ.map w) = _
        rw [← hw]
        exact G₀.symm_fn_fn hx
  have hhU : ∀ x ∈ V, ((x.1.1, (φ.extendRead G₀.symm.fn x).1),
      (φ.extendRead G₀.symm.fn x).2) ∈ U ∧
      φ.extendRead G₀.fn ((x.1.1, (φ.extendRead G₀.symm.fn x).1),
        (φ.extendRead G₀.symm.fn x).2) = (x.1.2, x.2) := by
    intro x hx
    rcases hx with ⟨h0, hxZ⟩ | hx
    · rw [show x = (x.1, OpenCone.apex) from Prod.ext rfl h0, φ.extendRead_apex]
      exact ⟨Or.inl ⟨rfl, hxZ⟩, φ.extendRead_apex _ x.1⟩
    · obtain ⟨h0, w, hw, hw0⟩ := htgt0 x hx
      rw [φ.extendRead_of_ne _ h0, BasicChart.read_eq F.mem_charts hw]
      refine ⟨Or.inr ?_, ?_⟩
      · show (x.1.1, φ.map w) ∈ G₀.source
        rw [← hw]
        exact G₀.mk_symm_fn_mem_source hx
      · rw [φ.extendRead_of_ne _ (show (((x.1.1, w.1), w.2) :
          ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier).2 ≠ _ from hw0)]
        refine BasicChart.read_eq F.mem_charts ?_
        show G₀.fn (x.1.1, φ.map w) = _
        rw [← hw]
        exact G₀.fn_symm_fn hx
  let G : PartialFamily (ℝ × E) Y := PartialFamily.ofChart F.mem_charts hUo hVo hg hh
    (fun x hx => (hgV x hx).1) (fun x hx => (hhU x hx).1) (fun x hx => (hgV x hx).2)
    fun x hx => (hhU x hx).2
  have hGfn : ∀ x, G.fn (φ.prodMap (ℝ × E) x) = φ.map (φ.extendRead G₀.fn x) := fun x =>
    congrArg Prod.snd ((isOpenEmbedding_prodMap (E := ℝ × E) F.mem_charts).injective.extend_apply
      (fun x => (x.1.1, φ.map (φ.extendRead G₀.fn x))) id x)
  have hGmem : ∀ x ∈ U, φ.prodMap (ℝ × E) x ∈ G.source := fun x hx => ⟨x, hx, rfl⟩
  refine ⟨G, fun e y hy => ?_, fun z hz => ?_, fun lam hlam e he q hq => ?_,
    fun e₀ he₀ q₀ hq₀ ρ hρ => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hy
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hxy
    rw [← hxy, hGfn]
    rcases hx with ⟨h0, -⟩ | hx
    · rw [show x = (x.1, OpenCone.apex) from Prod.ext rfl h0, φ.extendRead_apex]
    · obtain ⟨h0, -⟩ := hsrc0 x hx
      obtain ⟨hlam, he, b, y, hb, hbB, hy, heq⟩ := hG₀.exists_of_mem_source hx
      obtain ⟨hv, hvs⟩ := hG₀.fn_eq b hb hbB _ hlam _ he y hy
      rw [φ.extendRead_of_ne _ h0]
      have h2 : (Ψ b).fn ((x.1.1.1, x.1.1.2), φ.map y) = φ.map y := by
        rw [show x.1.1.1 = (0 : ℝ) from congrArg Prod.fst h1]
        exact hS.start b _ _
      have hz : ((x.1.1.1, x.1.1.2), φ.map (toBlock b y)) = φ.prodMap (ℝ × E) x :=
        Prod.ext rfl heq.symm
      have hfix : G₀.fn (φ.prodMap (ℝ × E) x) = φ.map (x.1.2, x.2) := by
        rw [← hz]
        refine hv.trans ?_
        show F.blockValue σ Ψ b (x.1.1.1, x.1.1.2) y = _
        rw [blockValue, hS.read_eq_self h2,
          show φ.map (toBlock b y) = φ.map (x.1.2, x.2) from heq.symm]
        have hlam0 : x.1.1.1 = (0 : ℝ) := congrArg Prod.fst h1
        change ((x.1.1.1 * σ (x.1.1.2, centre b), x.1.1.2), φ.map (toBlock b (φ.read (Ψ b).fn
          (((x.1.1.1, x.1.1.2), y.1), y.2)))) ∈ F.family.source at hvs
        simp only [hlam0, zero_mul] at hvs ⊢
        rw [hS.read_eq_self (by rw [← hlam0]; exact h2),
          show φ.map (toBlock b y) = φ.map (x.1.2, x.2) from heq.symm] at hvs
        exact F.startsAtId _ _ hvs
      rw [BasicChart.read_eq F.mem_charts hfix]
  · obtain ⟨x, -, rfl⟩ := hz
    exact ⟨⟨_, rfl⟩, _, (hGfn x).symm⟩
  · have hx : (((lam, e), q), OpenCone.apex) ∈ U :=
      Or.inl ⟨rfl, ⟨⟨by linarith [hlam.1], by linarith [hlam.2]⟩, he⟩, hq⟩
    exact ⟨hGmem _ hx, (hGfn (((lam, e), q), OpenCone.apex)).trans
      (congrArg φ.map (φ.extendRead_apex _ _))⟩
  · filter_upwards [hG₀.eventually_eq_of_stillOn he₀ hq₀ hρ,
      (continuous_fst.tendsto' (e₀, ((q₀, OpenCone.apex) : φ.Basic)) e₀ rfl).eventually
        (isOpen_interior.mem_nhds he₀),
      (continuous_snd.fst.tendsto' (e₀, ((q₀, OpenCone.apex) : φ.Basic)) q₀ rfl).eventually
        (isOpen_interior.mem_nhds hq₀)] with z hz he hq hst lam hlam
    obtain ⟨e, q, c⟩ := z
    have hlam' : lam ∈ Ioo (-(5 / 2) : ℝ) (5 / 2) :=
      ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    show φ.prodMap (ℝ × E) (((lam, e), q), c) ∈ G.source ∧
      G.fn (φ.prodMap (ℝ × E) (((lam, e), q), c)) = _
    rcases eq_or_ne c OpenCone.apex with rfl | hc
    · refine ⟨hGmem _ (Or.inl ⟨rfl, ⟨hlam', he⟩, hq⟩), ?_⟩
      rw [hGfn, φ.extendRead_apex]
      have hI := hG₀.time_mem hlam' (e, q)
      exact (F.fix_locus _ ⟨by linarith [hI.1], by linarith [hI.2]⟩ e
        (hKU (interior_subset he)) q (hBF (interior_subset hq))).symm
    · obtain ⟨hs', hv⟩ := hz hc hst lam hlam'
      refine ⟨hGmem _ (Or.inr hs'), ?_⟩
      rw [hGfn, φ.extendRead_of_ne _ (show (((lam, e), q), c).2 ≠ OpenCone.apex from hc),
        BasicChart.map_read (let ⟨w, hw, _⟩ := (hsrc0 (((lam, e), q), c) hs').2; ⟨w, hw.symm⟩)]
      exact hv

end LocusFrame

end Topology
