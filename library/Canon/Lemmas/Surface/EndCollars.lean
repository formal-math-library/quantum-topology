/-
Collars of the ends of an open Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Collars of the ends of a surface

The ends of an open surface have collars when they are disjoint half open annuli with compact
complement.  A collar is given here by a periodic map of the strip `0 < re z < 1` that preserves
orientation; `re` is the depth and `im` the angle.

## Main definitions and results

* `Surface.EndCollars`: the collars.
* `Surface.EndCollars.glue`, `Surface.EndCollars.contMDiff_glue`: a periodic map on the collars
  that agrees at their inner side with a map of the surface extends it.
* `Surface.EndCollars.isClosed_upTo`: collars of depth less than one are closed.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Surface

/-- The strip of depths between zero and one. -/
def collarStrip : Set ℂ := {z | z.re ∈ Ioo 0 1}

theorem isOpen_collarStrip : IsOpen collarStrip := isOpen_Ioo.preimage Complex.continuous_re

/-- A turn. -/
def collarTurn : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I

@[simp] theorem collarTurn_re : collarTurn.re = 0 := by simp [collarTurn]

@[simp] theorem collarTurn_im : collarTurn.im = 2 * Real.pi := by simp [collarTurn]

/-- A map with period a turn depends on the depth and the angle up to turns. -/
theorem eq_of_periodic {X : Type*} {f : ℂ → X} (hf : ∀ z, f (z + collarTurn) = f z) {z w : ℂ}
    (hre : z.re = w.re) (him : Circle.exp z.im = Circle.exp w.im) : f z = f w := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 him
  have h : z = w + k • collarTurn := Complex.ext (by simp [hre]) (by simp [hk])
  rw [h]
  exact (show Periodic f collarTurn from hf).zsmul k w

/-- Collars of the ends of a surface, indexed by `ι`. -/
structure EndCollars (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] (ι : Type*) where
  /-- The point at a depth and angle. -/
  map : ι → ℂ → S
  /-- The collars are disjoint and injective up to turns. -/
  eq_iff : ∀ i j, ∀ z ∈ collarStrip, ∀ w ∈ collarStrip,
    map i z = map j w ↔ i = j ∧ z.re = w.re ∧ Circle.exp z.im = Circle.exp w.im
  /-- They are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (map i) collarStrip
  /-- They preserve orientation. -/
  det_pos : ∀ i, ∀ z ∈ collarStrip, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (map i) z : ℂ →L[ℝ] ℂ).det
  /-- What is deeper than a depth is compact. -/
  isCompact_compl : ∀ a ∈ Ioc (0 : ℝ) 1,
    IsCompact (⋃ i, map i '' {z | z.re ∈ Ioo 0 a})ᶜ
  /-- A compact set is deeper than some depth. -/
  exists_disjoint : ∀ K, IsCompact K →
    ∃ a ∈ Ioo (0 : ℝ) 1, Disjoint (⋃ i, map i '' {z | z.re ∈ Ioo 0 a}) K

namespace EndCollars

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*} (C : EndCollars S ι)

/-- The points of depth less than `a`. -/
def below (a : ℝ) : Set S := ⋃ i, C.map i '' {z | z.re ∈ Ioo 0 a}

/-- The points of depth at most `a`. -/
def upTo (a : ℝ) : Set S := ⋃ i, C.map i '' {z | z.re ∈ Ioc 0 a}

theorem below_subset_upTo (a : ℝ) : C.below a ⊆ C.upTo a :=
  iUnion_mono fun _ => image_mono fun z (hz : z.re ∈ Ioo 0 a) => (⟨hz.1, hz.2.le⟩ : z.re ∈ Ioc 0 a)

theorem upTo_subset_below {a b : ℝ} (hab : a < b) : C.upTo a ⊆ C.below b :=
  iUnion_mono fun _ => image_mono fun z (hz : z.re ∈ Ioc 0 a) =>
    (⟨hz.1, hz.2.trans_lt hab⟩ : z.re ∈ Ioo 0 b)

theorem mem_strip {a : ℝ} (ha : a ≤ 1) {z : ℂ} (hz : z.re ∈ Ioo 0 a) : z ∈ collarStrip :=
  ⟨hz.1, hz.2.trans_le ha⟩

theorem mem_below_iff {a : ℝ} (ha : a ≤ 1) {i : ι} {z : ℂ} (hz : z ∈ collarStrip) :
    C.map i z ∈ C.below a ↔ z.re < a := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hz.1, h⟩⟩⟩
  obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 h
  rw [← ((C.eq_iff j i w (mem_strip ha hw) z hz).1 he).2.1]
  exact hw.2

theorem mem_upTo_iff {a : ℝ} (ha : a < 1) {i : ι} {z : ℂ} (hz : z ∈ collarStrip) :
    C.map i z ∈ C.upTo a ↔ z.re ≤ a := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hz.1, h⟩⟩⟩
  obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 h
  rw [← ((C.eq_iff j i w ⟨hw.1, hw.2.trans_lt ha⟩ z hz).1 he).2.1]
  exact hw.2

variable [RiemannSurface S]

/-- Near each point of the strip a collar has a smooth orientation preserving inverse. -/
theorem exists_chart (i : ι) {z : ℂ} (hz : z ∈ collarStrip) :
    ∃ e : OpenPartialHomeomorph ℂ S, z ∈ e.source ∧ e.source ⊆ collarStrip ∧ ⇑e = C.map i ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
      ∀ p ∈ e.target, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm p : ℂ →L[ℝ] ℂ).det := by
  set U := collarStrip ∩ Complex.im ⁻¹' Ioo (z.im - 1) (z.im + 1)
  have hinj : InjOn (C.map i) U := by
    intro x hx y hy he
    obtain ⟨-, hre, him⟩ := (C.eq_iff i i x hx.1 y hy.1).1 he
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 him
    have h1 : x.im ∈ Ioo (z.im - 1) (z.im + 1) := hx.2
    have h2 : y.im ∈ Ioo (z.im - 1) (z.im + 1) := hy.2
    have hk0 : k = 0 := by
      have h4 : |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
        exact abs_lt.2 ⟨by linarith [h1.1, h2.2, Real.two_le_pi],
          by linarith [h1.2, h2.1, Real.two_le_pi]⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right h4 Real.two_pi_pos.le)
    exact Complex.ext hre (by simp [hk0] at hk; exact hk)
  have : Nonempty ℂ := ⟨0⟩
  obtain ⟨e, he, hec, hs, hd⟩ := FloerAnalysis.exists_openPartialHomeomorph_of_det_pos
    (isOpen_collarStrip.inter (isOpen_Ioo.preimage Complex.continuous_im))
    ((C.contMDiffOn i).mono inter_subset_left) hinj fun x hx => C.det_pos i x hx.1
  exact ⟨e, he ▸ ⟨hz, by simp⟩, he ▸ inter_subset_left, hec, hs, hd⟩

theorem isOpen_image {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ collarStrip) (i : ι) :
    IsOpen (C.map i '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨e, hze, -, hec, -⟩ := C.exists_chart i (hsub hz)
  refine mem_of_superset ((e.isOpen_image_of_subset_source (e.open_source.inter hU)
    inter_subset_left).mem_nhds ⟨z, ⟨hze, hz⟩, by rw [hec]⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.2, by rw [hec]⟩

theorem isOpen_below {a : ℝ} (ha : a ≤ 1) : IsOpen (C.below a) :=
  isOpen_iUnion fun i => C.isOpen_image (isOpen_Ioo.preimage Complex.continuous_re)
    (fun _ hz => mem_strip ha hz) i

/-- Collars of depth less than one are closed. -/
theorem isClosed_upTo [Finite ι] {a : ℝ} (ha : a < 1) : IsClosed (C.upTo a) := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  refine isClosed_iff_clusterPt.2 fun p hp => ?_
  obtain ⟨L, hL, hLp⟩ := exists_compact_mem_nhds p
  obtain ⟨b, hb, hdis⟩ := C.exists_disjoint L hL
  set T : Set ℂ := {z | z.re ∈ Icc b a ∧ z.im ∈ Icc 0 (2 * Real.pi)}
  have hT : IsCompact T := by
    have : T = (Icc b a) ×ℂ (Icc 0 (2 * Real.pi)) := rfl
    rw [this]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hTs : T ⊆ collarStrip := fun z hz => ⟨hb.1.trans_le hz.1.1, hz.1.2.trans_lt ha⟩
  have hcl : IsClosed (⋃ i, C.map i '' T) :=
    (isCompact_iUnion fun i => hT.image_of_continuousOn ((C.contMDiffOn i).continuousOn.mono hTs))
      |>.isClosed
  have hsub : C.upTo a ∩ L ⊆ ⋃ i, C.map i '' T := by
    rintro q ⟨hq, hqL⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hq
    have hbz : b ≤ z.re := le_of_not_gt fun h =>
      disjoint_left.1 hdis (mem_iUnion.2 ⟨i, z, ⟨hz.1, h⟩, rfl⟩) hqL
    set n := ⌊z.im / (2 * Real.pi)⌋
    have hn1 := Int.floor_le (z.im / (2 * Real.pi))
    have hn2 := Int.lt_floor_add_one (z.im / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at hn1
    rw [div_lt_iff₀ Real.two_pi_pos] at hn2
    refine mem_iUnion.2 ⟨i, z - n • collarTurn, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      (C.eq_iff i i _ (by simpa [collarStrip] using (⟨hz.1, hz.2.trans_lt ha⟩ : z.re ∈ Ioo 0 1)) z
        ⟨hz.1, hz.2.trans_lt ha⟩).2 ⟨rfl, by simp,
          Circle.exp_eq_exp.2 ⟨-n, by simp; ring⟩⟩⟩
    all_goals simp [n]
    all_goals linarith [hz.2]
  have : p ∈ closure (C.upTo a ∩ L) := by
    rw [mem_closure_iff_clusterPt]
    have := mem_closure_iff_clusterPt.2 hp
    refine mem_closure_iff_clusterPt.1 ?_
    rw [mem_closure_iff_nhds] at this ⊢
    intro V hV
    obtain ⟨q, hq, hqa⟩ := this (V ∩ L) (inter_mem hV hLp)
    exact ⟨q, hq.1, hqa, hq.2⟩
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (hcl.closure_subset_iff.2 hsub this)
  exact mem_iUnion.2 ⟨i, z, ⟨hb.1.trans_le hz.1.1, hz.1.2⟩, rfl⟩

section Glue

variable {X : Type*}

open Classical in
/-- The map that is `f` on the collars and `g` elsewhere. -/
def glue (f : ι → ℂ → X) (g : S → X) (p : S) : X :=
  if h : p ∈ C.below 1 then
    f (mem_iUnion.1 h).choose (mem_iUnion.1 h).choose_spec.choose
  else g p

omit [RiemannSurface S] in
theorem glue_map {f : ι → ℂ → X} (hf : ∀ i z, f i (z + collarTurn) = f i z) (g : S → X) (i : ι)
    {z : ℂ} (hz : z ∈ collarStrip) : C.glue f g (C.map i z) = f i z := by
  have h : C.map i z ∈ C.below 1 := (C.mem_below_iff le_rfl hz).2 hz.2
  rw [glue, dif_pos h]
  set j := (mem_iUnion.1 h).choose
  set w := (mem_iUnion.1 h).choose_spec.choose
  have hw := (mem_iUnion.1 h).choose_spec.choose_spec
  obtain ⟨hji, hre, him⟩ := (C.eq_iff j i w (mem_strip le_rfl hw.1) z hz).1 hw.2
  show f j w = f i z
  rw [eq_of_periodic (hf j) hre him, hji]

omit [RiemannSurface S] in
theorem glue_of_notMem {f : ι → ℂ → X} {g : S → X} {p : S} (hp : p ∉ C.below 1) :
    C.glue f g p = g p := dif_neg hp

omit [RiemannSurface S] in
/-- Where the two maps agree the glued map is the outer one. -/
theorem glue_of_notMem_upTo {f : ι → ℂ → X} (hf : ∀ i z, f i (z + collarTurn) = f i z) {g : S → X}
    {a : ℝ} (he : ∀ i, ∀ z ∈ collarStrip, a ≤ z.re → f i z = g (C.map i z)) {p : S}
    (hp : p ∉ C.upTo a) : C.glue f g p = g p := by
  by_cases h : p ∈ C.below 1
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
    rw [C.glue_map hf g i (mem_strip le_rfl hz)]
    refine he i z (mem_strip le_rfl hz) (le_of_not_gt fun hlt => hp ?_)
    exact mem_iUnion.2 ⟨i, z, ⟨hz.1, hlt.le⟩, rfl⟩
  · exact glue_of_notMem C h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- **Gluing.**  A periodic smooth map on the collars that agrees beyond a depth less than one
with a smooth map of the surface extends it smoothly. -/
theorem contMDiff_glue [Finite ι] {f : ι → ℂ → X} (hf : ∀ i z, f i (z + collarTurn) = f i z)
    (hfs : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) J ∞ (f i) collarStrip) {g : S → X}
    (hg : ContMDiff 𝓘(ℝ, ℂ) J ∞ g) {a : ℝ} (ha : a < 1)
    (he : ∀ i, ∀ z ∈ collarStrip, a ≤ z.re → f i z = g (C.map i z)) :
    ContMDiff 𝓘(ℝ, ℂ) J ∞ (C.glue f g) := by
  intro p
  by_cases h : p ∈ C.upTo a
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
    obtain ⟨e, hze, hes, hec, hs, -⟩ := C.exists_chart i (⟨hz.1, hz.2.trans_lt ha⟩ : z ∈ collarStrip)
    have hmem : C.map i z ∈ e.target := hec ▸ e.map_source hze
    refine (((hfs i).comp hs fun q hq => hes (e.map_target hq)).contMDiffAt
      (e.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hmem] with q hq
    show C.glue f g q = f i (e.symm q)
    conv_lhs => rw [← e.right_inv hq, hec]
    exact C.glue_map hf g i (hes (e.map_target hq))
  · refine (hg p).congr_of_eventuallyEq ?_
    filter_upwards [(C.isClosed_upTo ha).isOpen_compl.mem_nhds h] with q hq
    exact C.glue_of_notMem_upTo hf he hq

end Glue

end EndCollars

end Surface
