/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Lemmas.Skein.EndNormal.Coords
import Canon.Lemmas.Skein.IntervalCollapse.Basic
import Canon.Lemmas.Skein.IntervalCollapse.Squeeze
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# Collapses of disjoint boundary segments read in oriented charts

Let `ψ i` be finitely many oriented charts at the boundary of a surface which carry the segment
`{0} × [-1, 0]` to pairwise disjoint segments of the boundary.  A box around the segment small
enough has disjoint images, and implanting the squeeze of the segment into all charts at once
gives a collapse of the union of the segments to the images of the midpoint.

## Main definitions and results

* `Skein.IntervalCollapse.collapse ψ δ`: the implanted squeeze.
* `Skein.IntervalCollapse.exists_isSeparating`: small boxes have disjoint images.
* `Skein.IntervalCollapse.isIntervalCollapse_collapse`.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.IntervalCollapse

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {ι : Type*}

/-- The squeezes of the segments of the charts `ψ i`, implanted in the surface. -/
def collapse (ψ : ι → EuclideanHalfSpace 2 → S) (δ w : ℝ) : S → S :=
  Manifold.implantFamily ψ (squeezeBox δ) (halfSegmentSqueeze δ (smoothTransition w))

/-- The union of the segments. -/
def segments (ψ : ι → EuclideanHalfSpace 2 → S) : Set S := ⋃ i, ψ i '' boundarySegment

/-- The midpoints of the segments. -/
def midpoints (ψ : ι → EuclideanHalfSpace 2 → S) : Set S := range fun i => ψ i segmentMidpoint

/-- The boxes of size `δ` are in the standard half-disc and have pairwise disjoint images. -/
def IsSeparating (ψ : ι → EuclideanHalfSpace 2 → S) (δ : ℝ) : Prop :=
  0 < δ ∧ squeezeBox δ ⊆ standardHalfDisc ∧
    Pairwise fun i j => Disjoint (ψ i '' squeezeBox δ) (ψ j '' squeezeBox δ)

theorem isCompact_boundarySegment : IsCompact boundarySegment :=
  (isCompact_squeezeSupport one_pos).of_isClosed_subset
    ((isClosed_eq (continuous_coord 0) continuous_const).inter
      (isClosed_le (continuous_segmentCoord.pow 2) continuous_const))
    (boundarySegment_subset_squeezeSupport one_pos)

theorem isPreconnected_boundarySegment : IsPreconnected boundarySegment := by
  have he : boundarySegment =
      (fun u : ℝ => (⟨!₂[0, u - 1 / 2], by simp⟩ : EuclideanHalfSpace 2)) ''
        Icc (-(1 / 2)) (1 / 2) := by
    ext x
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨segmentCoord x.1, abs_le.1 (abs_le_of_sq_le_sq (h1.trans_eq (by norm_num))
        (by norm_num)), halfPlane_eq_of_coord (by simp [h0]) (by simp [segmentCoord])⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨by simp, ?_⟩
      simp only [segmentCoord]
      simpa using (sq_le_sq.2 (by simpa using abs_le.2 hu) : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2).trans_eq
        (by norm_num)
  rw [he]
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop) |>.subtype_mk _

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Small boxes around the segments have disjoint images. -/
theorem exists_isSeparating [Finite ι] [T2Space S] {ψ : ι → EuclideanHalfSpace 2 → S}
    (hψ : ∀ i, Continuous (ψ i))
    (hdisj : Pairwise fun i j => Disjoint (ψ i '' boundarySegment) (ψ j '' boundarySegment)) :
    ∃ δ, IsSeparating ψ δ := by
  have key : ∀ O : Set (EuclideanHalfSpace 2), IsOpen O → boundarySegment ⊆ O →
      ∀ᶠ n : ℕ in Filter.atTop, squeezeBox ((1 : ℝ) / (n + 1)) ⊆ O := by
    intro O hO hsub
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨ε, hε, hεO⟩ := (isCompact_boundarySegment.image
      continuous_subtype_val).exists_thickening_subset_open hO' (image_subset_iff.2 hsub)
    have hlim : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / (n + 1) < ε / 4 ∧ (1 : ℝ) / (n + 1) ≤ 1 := by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
        (show (0 : ℝ) < ε / 4 by positivity)] with n hn
      exact ⟨hn, (div_le_one (by positivity)).2 (by simp)⟩
    filter_upwards [hlim] with n ⟨hn, hn1⟩ x hx
    set δ := (1 : ℝ) / (n + 1)
    refine mem_preimage.2 (hεO (Metric.mem_thickening_iff.2 ?_))
    set c := max (-(1 / 2)) (min (1 / 2) (segmentCoord x.1)) with hc
    refine ⟨!₂[0, c - 1 / 2], ⟨⟨!₂[0, c - 1 / 2], by simp⟩, ⟨by simp, ?_⟩, rfl⟩, ?_⟩
    · have : |c| ≤ 1 / 2 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      simp only [segmentCoord]
      simpa using (sq_le_sq.2 (by simpa using this) : c ^ 2 ≤ (1 / 2 : ℝ) ^ 2).trans_eq
        (by norm_num)
    · have hδ : 0 < δ := by positivity
      have hu : |segmentCoord x.1| ≤ 1 / 2 + 2 * δ :=
        abs_le_of_sq_le_sq (by nlinarith [hx.2, sq_nonneg δ]) (by linarith)
      have hd : |segmentCoord x.1 - c| ≤ 2 * δ := by
        rw [hc]
        rcases abs_le.1 hu with ⟨h1, h2⟩
        rcases max_cases (-(1 / 2)) (min (1 / 2) (segmentCoord x.1)) with ⟨e, he⟩ | ⟨e, he⟩ <;>
          rcases min_cases (1 / 2) (segmentCoord x.1) with ⟨e', he'⟩ | ⟨e', he'⟩ <;>
          rw [e] <;> (try rw [e'] at he ⊢) <;>
          exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩ : _ ≤ 4 * δ).trans_lt (by linarith)
      have h0 : |x.1 0| ≤ 2 * δ := by rw [abs_of_nonneg x.2]; exact hx.1.le
      have hd' : |x.1 1 - (c - 1 / 2)| ≤ 2 * δ := by
        convert hd using 2
        simp [segmentCoord]
        ring
      simp only [Real.dist_eq, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [abs_nonneg (x.1 0), abs_nonneg (x.1 1 - (c - 1 / 2))]
  have hdisc : boundarySegment ⊆ {x : EuclideanHalfSpace 2 | |x.1 0| < 3 ∧ |x.1 1| < 3} := by
    rintro x ⟨h0, h1⟩
    have := abs_le.1 (abs_le_of_sq_le_sq (h1.trans_eq (by norm_num : (1 : ℝ) / 4 = (1 / 2) ^ 2))
      (by norm_num))
    simp only [segmentCoord] at this
    exact ⟨by rw [h0]; norm_num, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, squeezeBox ((1 : ℝ) / (n + 1)) ⊆
      {x : EuclideanHalfSpace 2 | |x.1 0| < 3 ∧ |x.1 1| < 3} :=
    key _ ((isOpen_lt (continuous_coord 0).abs continuous_const).inter
      (isOpen_lt (continuous_coord 1).abs continuous_const)) hdisc
  have hall : ∀ i j, i ≠ j → ∀ᶠ n : ℕ in Filter.atTop,
      Disjoint (ψ i '' squeezeBox ((1 : ℝ) / (n + 1)))
        (ψ j '' squeezeBox ((1 : ℝ) / (n + 1))) := by
    intro i j hij
    obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_boundarySegment.image (hψ i)) (isCompact_boundarySegment.image (hψ j))
      (hdisj hij)
    filter_upwards [key _ (hU.preimage (hψ i)) (image_subset_iff.1 hiU),
      key _ (hV.preimage (hψ j)) (image_subset_iff.1 hjV)] with n h1 h2
    exact hUV.mono (image_subset_iff.2 h1) (image_subset_iff.2 h2)
  have hall' : ∀ᶠ n : ℕ in Filter.atTop, ∀ i j, i ≠ j →
      Disjoint (ψ i '' squeezeBox ((1 : ℝ) / (n + 1)))
        (ψ j '' squeezeBox ((1 : ℝ) / (n + 1))) := by
    simp only [Filter.eventually_all]
    exact hall
  obtain ⟨n, hn1, hn2⟩ := (hev.and hall').exists
  exact ⟨1 / (n + 1), by positivity, fun x hx k => by
    fin_cases k
    · exact (hn1 hx).1.le
    · exact (hn1 hx).2.le, fun i j hij => hn2 i j hij⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : ι → EuclideanHalfSpace 2 → S} {δ w : ℝ}

theorem smoothTransition_mem_Icc (w : ℝ) : smoothTransition w ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg w, smoothTransition.le_one w⟩

/-- The differential of an oriented chart at a boundary point takes exactly the tangent vectors
of the boundary line to tangent vectors of the boundary. -/
theorem mfderiv_zero_coord_eq_zero_iff {φ : EuclideanHalfSpace 2 → S}
    (hφ : IsOrientedHalfDisc o φ) {z : EuclideanHalfSpace 2} (hz : z.1 0 = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) φ z v) 0 = 0 ↔ v 0 = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, z = HalfPlaneBoundary.bpt s := ⟨z.1 1, halfPlane_eq_of_coord
    (by rw [hz, HalfPlaneBoundary.bpt_val_zero])
    (by simp [segmentCoord, HalfPlaneBoundary.bpt])⟩
  obtain ⟨D, hD, -, h1, -⟩ := BoundaryDirection.exists_mfderiv_boundary hφ s
  have hbij : Bijective D :=
    hD ▸ Surface.AnnulusExtension.bijective_mfderiv_of_preserves hφ.2.1 _
  rw [hD]
  change D v 0 = 0 ↔ v 0 = 0
  have hdec : ∀ v : EuclideanSpace ℝ (Fin 2),
      D v 0 = v 0 * D (EuclideanSpace.single 0 1) 0 := fun v => by
    have : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [this]
    simp [h1]
  have hne : D (EuclideanSpace.single 0 1) 0 ≠ 0 := fun h0 => by
    obtain ⟨u, hu⟩ := hbij.2 (EuclideanSpace.single 0 1)
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) hu
    simp [hdec u, h0] at this
  simp [hdec v, hne]

section

variable (hψ : ∀ i, IsOrientedHalfDisc o (ψ i)) (hδ : IsSeparating ψ δ)
include hψ hδ

theorem injOn_chart (i : ι) : InjOn (ψ i) (squeezeBox δ) := (hψ i).2.2.1.mono hδ.2.1

theorem collapse_apply (i : ι) {z : EuclideanHalfSpace 2} (hz : z ∈ squeezeBox δ) :
    collapse ψ δ w (ψ i z) = ψ i (halfSegmentSqueeze δ (smoothTransition w) z) :=
  Manifold.implantFamily_apply (injOn_chart hψ hδ) hδ.2.2 _ i hz

theorem collapse_of_notMem_support {x : S} (hx : ∀ i, x ∉ ψ i '' squeezeSupport δ) :
    collapse ψ δ w x = x :=
  Manifold.implantFamily_of_notMem_image (injOn_chart hψ hδ) hδ.2.2
    (fun _ hz => halfSegmentSqueeze_of_notMem hδ.1 hz) hx

theorem collapse_mem_image {i : ι} {x : S} (hx : x ∈ ψ i '' squeezeBox δ) :
    collapse ψ δ w x ∈ ψ i '' squeezeBox δ :=
  Manifold.implantFamily_mem_image (injOn_chart hψ hδ) hδ.2.2
    (mapsTo_halfSegmentSqueeze_squeezeBox (smoothTransition_mem_Icc w)) hx

omit hδ in
theorem isOpen_image_squeezeBox (i : ι) : IsOpen (ψ i '' squeezeBox δ) :=
  Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt isOpen_squeezeBox
    fun z _ => (hψ i).isLocalDiffeomorphAt z

theorem eventuallyEq_id [Finite ι] [T2Space S] {x : S}
    (hx : ∀ i, x ∉ ψ i '' squeezeBox δ) :
    ∀ᶠ p : ℝ × S in 𝓝 (w, x), collapse ψ δ p.1 p.2 = p.2 := by
  have hcl : IsClosed (⋃ i, ψ i '' squeezeSupport δ) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_squeezeSupport hδ.1).image (hψ i).1.continuous).isClosed
  have hxC : x ∉ ⋃ i, ψ i '' squeezeSupport δ := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hx i (image_mono (squeezeSupport_subset_squeezeBox hδ.1) hi)
  filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
    (show (w, x) ∈ Prod.snd ⁻¹' (⋃ i, ψ i '' squeezeSupport δ)ᶜ from hxC)] with p hp
  exact collapse_of_notMem_support hψ hδ fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)

theorem mem_boundary_collapse_iff (x : S) :
    collapse ψ δ w x ∈ (𝓡∂ 2).boundary S ↔ x ∈ (𝓡∂ 2).boundary S := by
  by_cases hx : ∃ i, x ∈ ψ i '' squeezeBox δ
  · obtain ⟨i, z, hz, rfl⟩ := hx
    rw [collapse_apply hψ hδ i hz, (hψ i).2.2.2, (hψ i).2.2.2, halfSegmentSqueeze_val,
      segmentSqueeze_zero_coord]
  · rw [collapse_of_notMem_support hψ hδ fun i hi =>
      hx ⟨i, image_mono (squeezeSupport_subset_squeezeBox hδ.1) hi⟩]

theorem notMem_segments_iff {i : ι} {z : EuclideanHalfSpace 2} (hz : z ∈ squeezeBox δ) :
    ψ i z ∉ segments ψ ↔ z ∉ boundarySegment := by
  refine not_congr ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩⟩
  obtain ⟨j, z', hz', e⟩ := mem_iUnion.1 h
  have hz'W := squeezeSupport_subset_squeezeBox hδ.1
    (boundarySegment_subset_squeezeSupport hδ.1 hz')
  obtain rfl : j = i := by
    by_contra hne
    exact (hδ.2.2 hne).le_bot ⟨⟨z', hz'W, e⟩, mem_image_of_mem _ hz⟩
  exact injOn_chart hψ hδ j hz'W hz e ▸ hz'

theorem injOn_collapse : InjOn (collapse ψ δ w) (segments ψ)ᶜ := by
  have hsep : ∀ {i : ι} {x y : S}, x ∈ ψ i '' squeezeBox δ →
      (∀ j, y ∉ ψ j '' squeezeBox δ) → collapse ψ δ w x ≠ collapse ψ δ w y := by
    intro i x y hx hy h
    rw [collapse_of_notMem_support hψ hδ (x := y) fun j hj =>
      hy j (image_mono (squeezeSupport_subset_squeezeBox hδ.1) hj)] at h
    exact hy i (h ▸ collapse_mem_image hψ hδ hx)
  intro x hx y hy h
  by_cases hxW : ∃ i, x ∈ ψ i '' squeezeBox δ
  · obtain ⟨i, hxi⟩ := hxW
    by_cases hyW : ∃ i, y ∈ ψ i '' squeezeBox δ
    · obtain ⟨j, hyj⟩ := hyW
      obtain rfl : i = j := by
        by_contra hne
        exact (hδ.2.2 hne).le_bot
          ⟨collapse_mem_image hψ hδ hxi, h ▸ collapse_mem_image hψ hδ hyj⟩
      obtain ⟨z, hz, rfl⟩ := hxi
      obtain ⟨z', hz', rfl⟩ := hyj
      rw [collapse_apply hψ hδ i hz, collapse_apply hψ hδ i hz'] at h
      have hτ := smoothTransition_mem_Icc w
      rw [injOn_halfSegmentSqueeze hδ.1 hτ
        (Or.inr ((notMem_segments_iff hψ hδ hz).1 hx))
        (Or.inr ((notMem_segments_iff hψ hδ hz').1 hy))
        (injOn_chart hψ hδ i (mapsTo_halfSegmentSqueeze_squeezeBox hτ hz)
          (mapsTo_halfSegmentSqueeze_squeezeBox hτ hz') h)]
    · exact absurd h (hsep hxi fun j hj => hyW ⟨j, hj⟩)
  · by_cases hyW : ∃ i, y ∈ ψ i '' squeezeBox δ
    · obtain ⟨j, hyj⟩ := hyW
      exact absurd h.symm (hsep hyj fun j hj => hxW ⟨j, hj⟩)
    · rwa [collapse_of_notMem_support hψ hδ fun j hj =>
        hxW ⟨j, image_mono (squeezeSupport_subset_squeezeBox hδ.1) hj⟩,
        collapse_of_notMem_support hψ hδ fun j hj =>
        hyW ⟨j, image_mono (squeezeSupport_subset_squeezeBox hδ.1) hj⟩] at h

theorem contMDiff_collapse [Finite ι] [T2Space S] :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S => collapse ψ δ p.1 p.2 := by
  rintro ⟨w, x⟩
  by_cases hx : ∃ i, x ∈ ψ i '' squeezeBox δ
  · obtain ⟨i, z, hz, rfl⟩ := hx
    have hinv : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFunOn (ψ i) (squeezeBox δ)) (ψ i z) :=
      (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_squeezeBox (injOn_chart hψ hδ i) hz
        ((hψ i).isLocalDiffeomorphAt z)).contMDiffAt
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        (fun p : ℝ × S => (smoothTransition p.1, invFunOn (ψ i) (squeezeBox δ) p.2))
        (w, ψ i z) :=
      ((smoothTransition.contDiff.contMDiff).comp contMDiff_fst).contMDiffAt.prodMk
        (hinv.comp (w, ψ i z) contMDiff_snd.contMDiffAt)
    have h2 := ((hψ i).1.comp (contMDiff_halfSegmentSqueeze (δ := δ))).contMDiffAt.comp
      (w, ψ i z) h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_image_squeezeBox hψ i).preimage continuous_snd).mem_nhds
      (show (w, ψ i z) ∈ Prod.snd ⁻¹' (ψ i '' squeezeBox δ) from mem_image_of_mem _ hz)] with p hp
    obtain ⟨z', hz', e⟩ := hp
    simp only [Function.comp_apply, ← e, collapse_apply hψ hδ i hz',
      (injOn_chart hψ hδ i).leftInvOn_invFunOn hz']
  · exact contMDiffAt_snd.congr_of_eventuallyEq
      (eventuallyEq_id hψ hδ fun i hi => hx ⟨i, hi⟩)

theorem contMDiff_collapse_left [Finite ι] [T2Space S] :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (collapse ψ δ w) := by
  have h := (contMDiff_collapse hψ hδ).comp
    ((contMDiff_const (c := w) (I := 𝓡∂ 2) (M := S)).prodMk contMDiff_id)
  exact h

theorem collapse_comp_eventuallyEq (i : ι) {z : EuclideanHalfSpace 2} (hz : z ∈ squeezeBox δ) :
    collapse ψ δ w ∘ ψ i =ᶠ[𝓝 z] ψ i ∘ halfSegmentSqueeze δ (smoothTransition w) := by
  filter_upwards [isOpen_squeezeBox.mem_nhds hz] with y hy
  exact collapse_apply hψ hδ i hy

theorem preservesAt_collapse [Finite ι] [T2Space S] {x : S} (hx : x ∉ segments ψ) :
    o.PreservesAt o (collapse ψ δ w) x := by
  have hsm := contMDiff_collapse_left (w := w) hψ hδ
  by_cases hxW : ∃ i, x ∈ ψ i '' squeezeBox δ
  · obtain ⟨i, z, hz, rfl⟩ := hxW
    have hd : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (ψ i) y :=
      (hψ i).1.mdifferentiable (by simp)
    have h : halfPlaneOrientation.PreservesAt o
        (ψ i ∘ halfSegmentSqueeze δ (smoothTransition w)) z :=
      Manifold.Orientation.PreservesAt.comp (f := halfSegmentSqueeze δ (smoothTransition w))
        (g := ψ i) ((hψ i).2.1 _)
        (preservesAt_halfSegmentSqueeze hδ.1 (smoothTransition_mem_Icc w)
          (Or.inr ((notMem_segments_iff hψ hδ hz).1 hx)))
        (hd _) ((contMDiff_halfSegmentSqueeze_left z).mdifferentiableAt (by simp))
    have hc : halfPlaneOrientation.PreservesAt o (collapse ψ δ w ∘ ψ i) z :=
      h.congr_of_eventuallyEq (collapse_comp_eventuallyEq hψ hδ i hz).symm
    have hj : halfPlaneOrientation.PreservesAt o (ψ i) z := (hψ i).2.1 z
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := ψ i) (ψ := collapse ψ δ w) hj hc
      (hsm.mdifferentiable (by simp) _) (hd z)
  · have hev : (fun y => collapse ψ δ w y) =ᶠ[𝓝 x] id :=
      ((continuous_const.prodMk continuous_id).tendsto x).eventually
        (eventuallyEq_id hψ hδ fun i hi => hxW ⟨i, hi⟩)
    exact (Manifold.Orientation.preservesAt_id o x).congr_of_eventuallyEq hev.symm

theorem transverse_collapse [Finite ι] [T2Space S] {x : S} (hx : x ∈ (𝓡∂ 2).boundary S)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 0) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) (collapse ψ δ w) x v) 0 ≠ 0 := by
  by_cases hxW : ∃ i, x ∈ ψ i '' squeezeBox δ
  · obtain ⟨i, z, hz, rfl⟩ := hxW
    have hz0 : z.1 0 = 0 := ((hψ i).2.2.2 z).1 hx
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2),
        (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ i) z u) = v :=
      (Surface.AnnulusExtension.bijective_mfderiv_of_preserves (hψ i).2.1 z).2 v
    have hu0 : u 0 ≠ 0 := fun h => hv (hu ▸ (mfderiv_zero_coord_eq_zero_iff (hψ i) hz0 u).2 h)
    have hsm := contMDiff_collapse_left (w := w) hψ hδ
    have hd : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (ψ i) y :=
      (hψ i).1.mdifferentiable (by simp)
    have hk : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2)
        (halfSegmentSqueeze δ (smoothTransition w)) z :=
      (contMDiff_halfSegmentSqueeze_left z).mdifferentiableAt (by simp)
    have e := (collapse_comp_eventuallyEq (w := w) hψ hδ i hz).mfderiv_eq
      (I := 𝓡∂ 2) (I' := 𝓡∂ 2)
    rw [mfderiv_comp z (hsm.mdifferentiable (by simp) _) (hd z),
      mfderiv_comp z (hd _) hk] at e
    have e' := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L u) e
    intro h
    rw [← hu] at h
    have hz1 : (halfSegmentSqueeze δ (smoothTransition w) z).1 0 = 0 := by
      rw [halfSegmentSqueeze_val, segmentSqueeze_zero_coord, hz0]
    have h2 := (mfderiv_zero_coord_eq_zero_iff (hψ i) hz1
      (fderiv ℝ (segmentSqueeze δ (smoothTransition w)) z.1 u)).1 (by
        rw [← mfderiv_halfSegmentSqueeze]
        exact (congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) e').symm.trans h)
    exact hu0 ((fderiv_segmentSqueeze_zero_coord _ _).symm.trans h2)
  · have hev : (fun y => collapse ψ δ w y) =ᶠ[𝓝 x] id :=
      ((continuous_const.prodMk continuous_id).tendsto x).eventually
        (eventuallyEq_id hψ hδ fun i hi => hxW ⟨i, hi⟩)
    rw [hev.mfderiv_eq, mfderiv_id]
    exact hv

theorem connectedComponentIn_segments [Finite ι] [T2Space S] {i : ι} {x : S}
    (hx : x ∈ ψ i '' boundarySegment) :
    connectedComponentIn (segments ψ) x = ψ i '' boundarySegment := by
  refine (Subset.antisymm ?_ ((isPreconnected_boundarySegment.image _
    (hψ i).1.continuous.continuousOn).subset_connectedComponentIn hx
    (subset_iUnion (fun j => ψ j '' boundarySegment) i)))
  set B : Set S := ⋃ j ∈ ({i}ᶜ : Set ι), ψ j '' boundarySegment
  have hcl : ∀ j, IsClosed (ψ j '' boundarySegment) := fun j =>
    (isCompact_boundarySegment.image (hψ j).1.continuous).isClosed
  have hB : IsClosed B := (toFinite _).isClosed_biUnion fun j _ => hcl j
  have hsub : boundarySegment ⊆ squeezeBox δ := (boundarySegment_subset_squeezeSupport hδ.1).trans
    (squeezeSupport_subset_squeezeBox hδ.1)
  have hiB : Disjoint (ψ i '' boundarySegment) B := disjoint_iUnion₂_right.2 fun j hj =>
    (hδ.2.2 (Ne.symm hj)).mono (image_mono hsub) (image_mono hsub)
  have hcover : connectedComponentIn (segments ψ) x ⊆ ψ i '' boundarySegment ∪ B := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (mem_biUnion e hj)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    _ _ (hcl i) hB hcover (by rw [hiB.inter_eq, inter_empty])).resolve_right fun h => ?_
  exact hiB.le_bot ⟨hx, h (mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩))⟩

theorem collapse_mem_image_segment {i : ι} {x : S} (hx : x ∈ ψ i '' boundarySegment) :
    collapse ψ δ w x ∈ ψ i '' boundarySegment := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [collapse_apply hψ hδ i (squeezeSupport_subset_squeezeBox hδ.1
    (boundarySegment_subset_squeezeSupport hδ.1 hz))]
  exact mem_image_of_mem _ (mapsTo_halfSegmentSqueeze_segment (smoothTransition_mem_Icc w) hz)

/-- **The implanted squeeze is a collapse.** -/
theorem isIntervalCollapse_collapse [Finite ι] [T2Space S] :
    IsIntervalCollapse o (segments ψ) (midpoints ψ) (collapse ψ δ) where
  contMDiff := contMDiff_collapse hψ hδ
  map_zero x := by
    by_cases hx : ∃ i, x ∈ ψ i '' squeezeBox δ
    · obtain ⟨i, z, hz, rfl⟩ := hx
      rw [collapse_apply hψ hδ i hz, smoothTransition.zero, halfSegmentSqueeze_zero]
    · exact collapse_of_notMem_support hψ hδ fun i hi =>
        hx ⟨i, image_mono (squeezeSupport_subset_squeezeBox hδ.1) hi⟩
  subset_boundary x hx := by
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact ((hψ i).2.2.2 z).2 hz.1
  subset := by
    rintro _ ⟨i, rfl⟩
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ segmentMidpoint_mem⟩
  eq_of_mem_component := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [connectedComponentIn_segments hψ hδ (mem_image_of_mem _ segmentMidpoint_mem)] at h
    obtain rfl : i = j := by
      by_contra hne
      have hsub : boundarySegment ⊆ squeezeBox δ :=
        (boundarySegment_subset_squeezeSupport hδ.1).trans
          (squeezeSupport_subset_squeezeBox hδ.1)
      exact (hδ.2.2 hne).le_bot
        ⟨image_mono hsub h, mem_image_of_mem _ (hsub segmentMidpoint_mem)⟩
    rfl
  map_eq_self w := by
    rintro _ ⟨i, rfl⟩
    rw [collapse_apply hψ hδ i (squeezeSupport_subset_squeezeBox hδ.1
      (boundarySegment_subset_squeezeSupport hδ.1 segmentMidpoint_mem))]
    refine congrArg (ψ i) (halfPlane_eq_of_coord (by simp [halfSegmentSqueeze_val]) ?_)
    rw [halfSegmentSqueeze_val, segmentCoord_segmentSqueeze]
    simp [segmentMidpoint, segmentCoord]
  mapsTo_component w x hx := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [connectedComponentIn_segments hψ hδ hi]
    exact collapse_mem_image_segment hψ hδ hi
  mem_boundary_iff _ := mem_boundary_collapse_iff hψ hδ
  injOn _ := injOn_collapse hψ hδ
  preservesAt _ _ hx := preservesAt_collapse hψ hδ hx
  transverse _ _ hx _ hv := transverse_collapse hψ hδ hx hv
  map_one_mem x hx := by
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    rw [collapse_apply hψ hδ i (squeezeSupport_subset_squeezeBox hδ.1
      (boundarySegment_subset_squeezeSupport hδ.1 hz)), smoothTransition.one,
      halfSegmentSqueeze_one_of_mem hδ.1 hz]
    exact mem_range_self i
  bijOn := by
    have hτ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hmid : segmentMidpoint ∈ squeezeBox δ :=
      squeezeSupport_subset_squeezeBox hδ.1
        (boundarySegment_subset_squeezeSupport hδ.1 segmentMidpoint_mem)
    refine ⟨fun x hx => ?_, injOn_collapse hψ hδ, fun y hy => ?_⟩
    · rintro ⟨j, hj⟩
      by_cases hxW : ∃ i, x ∈ ψ i '' squeezeBox δ
      · obtain ⟨i, z, hz, rfl⟩ := hxW
        rw [collapse_apply hψ hδ i hz, smoothTransition.one] at hj
        have hkz : halfSegmentSqueeze δ 1 z ∈ squeezeBox δ :=
          mapsTo_halfSegmentSqueeze_squeezeBox hτ hz
        obtain rfl : j = i := by
          by_contra hne
          exact (hδ.2.2 hne).le_bot ⟨⟨_, hmid, rfl⟩, ⟨_, hkz, hj.symm⟩⟩
        exact halfSegmentSqueeze_ne_midpoint hδ.1 hτ ((notMem_segments_iff hψ hδ hz).1 hx)
          (injOn_chart hψ hδ j hkz hmid hj.symm)
      · refine hxW ⟨j, segmentMidpoint, hmid, hj.trans ?_⟩
        exact collapse_of_notMem_support hψ hδ fun i hi =>
          hxW ⟨i, image_mono (squeezeSupport_subset_squeezeBox hδ.1) hi⟩
    · by_cases hyW : ∃ i, y ∈ ψ i '' squeezeBox δ
      · obtain ⟨i, z', hz', rfl⟩ := hyW
        obtain ⟨z, hzs, hz⟩ := exists_halfSegmentSqueeze_eq (δ := δ) hδ.1
          (y := z') fun e => hy ⟨i, congrArg (ψ i) e.symm⟩
        have hzW : z ∈ squeezeBox δ := by
          by_contra h
          rw [halfSegmentSqueeze_of_notMem hδ.1 fun hs =>
            h (squeezeSupport_subset_squeezeBox hδ.1 hs)] at hz
          exact h (hz ▸ hz')
        exact ⟨ψ i z, (notMem_segments_iff hψ hδ hzW).2 hzs,
          by rw [collapse_apply hψ hδ i hzW, smoothTransition.one, hz]⟩
      · refine ⟨y, fun h => ?_, collapse_of_notMem_support hψ hδ fun i hi =>
          hyW ⟨i, image_mono (squeezeSupport_subset_squeezeBox hδ.1) hi⟩⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hyW ⟨i, image_mono ((boundarySegment_subset_squeezeSupport hδ.1).trans
          (squeezeSupport_subset_squeezeBox hδ.1)) hi⟩

end

end Skein.IntervalCollapse
