/-
The pieces of a cut space and the components of the complement of what it is cut along.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Pieces and components of the complement

A product neighbourhood `c : S × ℝ → M` of a compact set `S` leaves the cut space, the complement
of `c (S × (-1, 1))`.  Stretching the lines carries the complement of `S` onto the cut space less
the two ends `c (S × {±1})`, and pushing the ends inwards shows that a piece less the ends is
connected.  So each component of the complement of `S` is a piece less the ends, by a
homeomorphism that moves points of the band only.

## Main results

* `Manifold3.exists_homeomorph_component`: a component of the complement is a piece less its ends.
* `Manifold3.exists_component_homeomorph`: every piece less its ends is such a component.
* `Manifold3.connectedComponentIn_compl_inter`, `Manifold3.exists_mem_connectedComponentIn_compl`:
  each component of the complement meets the cut space, in one piece.
-/

noncomputable section

open Set Topology Function

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M} {c : ↥S × ℝ → M}

/-- Move the points of the band along their lines. -/
private def bandMove (c : ↥S × ℝ → M) (f : ℝ → ℝ) : M → M :=
  extend c (fun p => c (p.1, f p.2)) id

private theorem bandMove_apply (hc : IsOpenEmbedding c) (f : ℝ → ℝ) (p : ↥S × ℝ) :
    bandMove c f (c p) = c (p.1, f p.2) :=
  hc.injective.extend_apply _ _ p

omit [TopologicalSpace M] in
private theorem bandMove_of_notMem (f : ℝ → ℝ) {y : M} (hy : y ∉ range c) :
    bandMove c f y = y :=
  extend_apply' _ _ _ fun ⟨p, hp⟩ => hy ⟨p, hp⟩

private theorem bandMove_bandMove (hc : IsOpenEmbedding c) (f g : ℝ → ℝ) {y : M}
    (h : ∀ p, y = c p → g (f p.2) = p.2) : bandMove c g (bandMove c f y) = y := by
  by_cases hy : y ∈ range c
  · obtain ⟨p, rfl⟩ := hy
    rw [bandMove_apply hc, bandMove_apply hc, h p rfl]
  · rw [bandMove_of_notMem f hy, bandMove_of_notMem g hy]

private theorem notMem_middle (h0 : ∀ x : S, c (x, 0) = x) (hc : IsOpenEmbedding c) (p : ↥S × ℝ) :
    c p ∈ S ↔ p.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hc.injective ((h0 ⟨c p, h⟩).symm : c p = c (⟨c p, h⟩, 0))]
  · rw [show p = (p.1, 0) from Prod.ext rfl h, h0]
    exact p.1.2

private theorem continuousOn_bandMove [T2Space M] (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) {f : ℝ → ℝ} (hf : ContinuousOn f {0}ᶜ)
    (hid : ∀ t, 2 ≤ |t| → f t = t) : ContinuousOn (bandMove c f) Sᶜ := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hr : y ∈ range c
  · obtain ⟨p, rfl⟩ := hr
    refine hc.continuousAt_iff.1 ?_
    rw [show bandMove c f ∘ c = c ∘ fun q => (q.1, f q.2) from funext (bandMove_apply hc f)]
    refine hc.continuous.continuousAt.comp (continuous_fst.continuousAt.prodMk ?_)
    exact (hf.continuousAt (isOpen_compl_singleton.mem_nhds fun h =>
      hy ((notMem_middle h0 hc p).2 h))).comp continuous_snd.continuousAt
  · have hcl : IsClosed (c '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
      ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
    refine continuousAt_id.congr (Filter.eventually_of_mem (hcl.isOpen_compl.mem_nhds fun h =>
      hr (image_subset_range _ _ h)) fun z hz => ?_)
    show z = bandMove c f z
    by_cases hzr : z ∈ range c
    · obtain ⟨p, rfl⟩ := hzr
      have h2 : 2 ≤ |p.2| := le_of_not_gt fun hlt =>
        hz ⟨p, ⟨trivial, (abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩, rfl⟩
      rw [bandMove_apply hc, hid _ h2]
    · exact (bandMove_of_notMem f hzr).symm

/-- Stretch a line about zero. -/
private def stretch (t : ℝ) : ℝ := if 0 < t then max t (t / 2 + 1) else min t (t / 2 - 1)

/-- Shrink a line about zero. -/
private def shrink (t : ℝ) : ℝ := if 0 < t then min t (2 * t - 2) else max t (2 * t + 2)

/-- Push a line away from zero. -/
private def pushOut (t : ℝ) : ℝ := if 0 < t then max t (t / 3 + 4 / 3) else min t (t / 3 - 4 / 3)

private theorem continuousOn_ite_pos {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    ContinuousOn (fun t => if 0 < t then a t else b t) {0}ᶜ := fun t ht => by
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne (ht : t ≠ 0) with h | h
  · exact hb.continuousAt.congr (Filter.eventually_of_mem (Iio_mem_nhds h) fun s hs =>
      (if_neg (not_lt.2 (le_of_lt hs))).symm)
  · exact ha.continuousAt.congr (Filter.eventually_of_mem (Ioi_mem_nhds h) fun s hs =>
      (if_pos hs).symm)

private theorem continuousOn_stretch : ContinuousOn stretch {0}ᶜ :=
  continuousOn_ite_pos (by fun_prop) (by fun_prop)

private theorem continuousOn_shrink : ContinuousOn shrink {0}ᶜ :=
  continuousOn_ite_pos (by fun_prop) (by fun_prop)

private theorem continuousOn_pushOut : ContinuousOn pushOut {0}ᶜ :=
  continuousOn_ite_pos (by fun_prop) (by fun_prop)

private theorem stretch_id {t : ℝ} (h : 2 ≤ |t|) : stretch t = t := by
  unfold stretch
  split_ifs with ht
  · rw [abs_of_pos ht] at h
    exact max_eq_left (by linarith)
  · rw [abs_of_nonpos (not_lt.1 ht)] at h
    exact min_eq_left (by linarith)

private theorem shrink_id {t : ℝ} (h : 2 ≤ |t|) : shrink t = t := by
  unfold shrink
  split_ifs with ht
  · rw [abs_of_pos ht] at h
    exact min_eq_left (by linarith)
  · rw [abs_of_nonpos (not_lt.1 ht)] at h
    exact max_eq_left (by linarith)

private theorem pushOut_id {t : ℝ} (h : 2 ≤ |t|) : pushOut t = t := by
  unfold pushOut
  split_ifs with ht
  · rw [abs_of_pos ht] at h
    exact max_eq_left (by linarith)
  · rw [abs_of_nonpos (not_lt.1 ht)] at h
    exact min_eq_left (by linarith)

private theorem one_lt_abs_stretch {t : ℝ} (h : t ≠ 0) : 1 < |stretch t| := by
  unfold stretch
  split_ifs with ht
  · exact lt_abs.2 (.inl (lt_max_of_lt_right (by linarith)))
  · have : t < 0 := lt_of_le_of_ne (not_lt.1 ht) h
    exact lt_abs.2 (.inr (lt_neg.1 (min_lt_of_right_lt (by linarith))))

private theorem shrink_stretch {t : ℝ} (h : t ≠ 0) : shrink (stretch t) = t := by
  rcases lt_or_gt_of_ne h with ht | ht
  · have h1 : ¬ 0 < stretch t := by
      rw [stretch, if_neg ht.not_gt]; exact not_lt.2 ((min_le_left _ _).trans ht.le)
    rw [shrink, if_neg h1, stretch, if_neg ht.not_gt]
    rcases le_total t (t / 2 - 1) with h' | h'
    · rw [min_eq_left h', max_eq_left (by linarith)]
    · rw [min_eq_right h', max_eq_right (by linarith)]
      ring
  · have h1 : 0 < stretch t := by
      rw [stretch, if_pos ht]; exact lt_max_of_lt_left ht
    rw [shrink, if_pos h1, stretch, if_pos ht]
    rcases le_total t (t / 2 + 1) with h' | h'
    · rw [max_eq_right h', min_eq_right (by linarith)]
      ring
    · rw [max_eq_left h', min_eq_left (by linarith)]

private theorem stretch_shrink {t : ℝ} (h : 1 < |t|) : stretch (shrink t) = t ∧ shrink t ≠ 0 := by
  rcases lt_abs.1 h with ht | ht
  · have hp : 0 < shrink t := by
      rw [shrink, if_pos (by linarith)]; exact lt_min (by linarith) (by linarith)
    refine ⟨?_, hp.ne'⟩
    rw [stretch, if_pos hp, shrink, if_pos (by linarith)]
    rcases le_total t (2 * t - 2) with h' | h'
    · rw [min_eq_left h', max_eq_left (by linarith)]
    · rw [min_eq_right h', max_eq_right (by linarith)]
      ring
  · have hp : shrink t < 0 := by
      rw [shrink, if_neg (by linarith)]; exact max_lt (by linarith) (by linarith)
    refine ⟨?_, hp.ne⟩
    rw [stretch, if_neg hp.not_gt, shrink, if_neg (by linarith)]
    rcases le_total t (2 * t + 2) with h' | h'
    · rw [max_eq_right h', min_eq_right (by linarith)]
      ring
    · rw [max_eq_left h', min_eq_left (by linarith)]

/-- A partial push keeps the outside of the open band and leaves the ends at once. -/
private theorem segment_pushOut {t s : ℝ} (ht : 1 ≤ |t|) (hs : s ∈ Icc (0 : ℝ) 1) :
    1 ≤ |(1 - s) * t + s * pushOut t| ∧
      (1 < |t| ∨ 0 < s → 1 < |(1 - s) * t + s * pushOut t|) := by
  rcases le_abs.1 ht with h | h
  · have hp : t ≤ pushOut t ∧ 5 / 3 ≤ pushOut t := by
      rw [pushOut, if_pos (by linarith)]
      exact ⟨le_max_left _ _, le_max_of_le_right (by linarith)⟩
    refine ⟨le_abs.2 (.inl (by nlinarith [hs.1, hs.2, hp.1])), fun h' => lt_abs.2 (.inl ?_)⟩
    rcases h' with h' | h'
    · rw [abs_of_pos (by linarith)] at h'
      nlinarith [hs.1, hs.2, hp.1]
    · nlinarith [hs.1, hs.2, hp.2]
  · have hp : pushOut t ≤ t ∧ pushOut t ≤ -5 / 3 := by
      rw [pushOut, if_neg (by linarith)]
      exact ⟨min_le_left _ _, min_le_of_right_le (by linarith)⟩
    refine ⟨le_abs.2 (.inr (by nlinarith [hs.1, hs.2, hp.1])), fun h' => lt_abs.2 (.inr ?_)⟩
    rcases h' with h' | h'
    · rw [abs_of_neg (by linarith)] at h'
      nlinarith [hs.1, hs.2, hp.1]
    · nlinarith [hs.1, hs.2, hp.2]

/-- The space cut along the band. -/
private def cutBand (c : ↥S × ℝ → M) : Set M := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ

/-- The ends of the band. -/
private def bandEnd (c : ↥S × ℝ → M) : Set M := c '' {p | p.2 = 1 ∨ p.2 = -1}

private theorem apply_mem_cutBand_iff (hc : IsOpenEmbedding c) (p : ↥S × ℝ) :
    c p ∈ cutBand c ↔ 1 ≤ |p.2| := by
  rw [cutBand, mem_compl_iff, hc.injective.mem_set_image, mem_ofPred_eq, mem_Ioo, ← abs_lt, not_lt]

private theorem apply_mem_diff_iff (hc : IsOpenEmbedding c) (p : ↥S × ℝ) :
    c p ∈ cutBand c \ bandEnd c ↔ 1 < |p.2| := by
  rw [mem_sdiff, apply_mem_cutBand_iff hc, bandEnd, hc.injective.mem_set_image, mem_ofPred_eq,
    ← abs_eq zero_le_one]
  exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩

omit [TopologicalSpace M] in
private theorem mem_diff_of_notMem_range {y : M} (hy : y ∉ range c) :
    y ∈ cutBand c \ bandEnd c :=
  ⟨fun h => hy (image_subset_range _ _ h), fun h => hy (image_subset_range _ _ h)⟩

omit [TopologicalSpace M] in
private theorem cut_subset (h0 : ∀ x : S, c (x, 0) = x) :
    cutBand c ⊆ Sᶜ := fun y hy hyS => hy ⟨(⟨y, hyS⟩, 0), by simp, h0 ⟨y, hyS⟩⟩

private theorem mapsTo_stretch (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) :
    MapsTo (bandMove c stretch) Sᶜ (cutBand c \ bandEnd c) := by
  intro y hy
  by_cases hr : y ∈ range c
  · obtain ⟨p, rfl⟩ := hr
    rw [bandMove_apply hc]
    exact (apply_mem_diff_iff hc _).2 (one_lt_abs_stretch fun h =>
      hy ((notMem_middle h0 hc p).2 h))
  · rw [bandMove_of_notMem _ hr]
    exact mem_diff_of_notMem_range hr

private theorem mapsTo_shrink (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) :
    MapsTo (bandMove c shrink) (cutBand c \ bandEnd c) Sᶜ := by
  intro y hy
  by_cases hr : y ∈ range c
  · obtain ⟨p, rfl⟩ := hr
    rw [bandMove_apply hc, mem_compl_iff, notMem_middle h0 hc]
    exact (stretch_shrink ((apply_mem_diff_iff hc p).1 hy)).2
  · rw [bandMove_of_notMem _ hr]
    exact cut_subset h0 hy.1

private theorem shrink_bandMove (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {y : M}
    (hy : y ∉ S) : bandMove c shrink (bandMove c stretch y) = y :=
  bandMove_bandMove hc _ _ fun p hp => shrink_stretch fun h =>
    hy (hp ▸ (notMem_middle h0 hc p).2 h)

private theorem stretch_bandMove (hc : IsOpenEmbedding c) {y : M}
    (hy : y ∈ cutBand c \ bandEnd c) : bandMove c stretch (bandMove c shrink y) = y :=
  bandMove_bandMove hc _ _ fun p hp => (stretch_shrink ((apply_mem_diff_iff hc p).1 (hp ▸ hy))).1

/-- The track of a point that is pushed out. -/
private theorem exists_track (hc : IsOpenEmbedding c) {y : M} (hy : y ∈ cutBand c) :
    ∃ τ : ℝ → M, Continuous τ ∧ τ 0 = y ∧ τ 1 = bandMove c pushOut y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ cutBand c) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (y ∉ bandEnd c ∨ 0 < s) → τ s ∈ cutBand c \ bandEnd c := by
  by_cases hr : y ∈ range c
  · obtain ⟨p, rfl⟩ := hr
    have ht := (apply_mem_cutBand_iff hc p).1 hy
    refine ⟨fun s => c (p.1, (1 - s) * p.2 + s * pushOut p.2), hc.continuous.comp (by fun_prop),
      by simp, by simp [bandMove_apply hc], fun s hs =>
        (apply_mem_cutBand_iff hc _).2 (segment_pushOut ht hs).1, fun s hs h => ?_⟩
    refine (apply_mem_diff_iff hc _).2 ((segment_pushOut ht hs).2 (h.imp_left fun hp => ?_))
    exact (apply_mem_diff_iff hc p).1 ⟨hy, hp⟩
  · exact ⟨fun _ => y, continuous_const, rfl, (bandMove_of_notMem _ hr).symm, fun _ _ => hy,
      fun _ _ _ => mem_diff_of_notMem_range hr⟩

private theorem mapsTo_pushOut (hc : IsOpenEmbedding c) {y : M} (hy : y ∈ cutBand c) :
    bandMove c pushOut y ∈ connectedComponentIn (cutBand c) y \ bandEnd c := by
  obtain ⟨τ, hτ, h₀, h₁, hcut, hoff⟩ := exists_track hc hy
  have hmem : τ 1 ∈ connectedComponentIn (cutBand c) y :=
    (isPreconnected_Icc.image τ hτ.continuousOn).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, h₀⟩
      (show τ '' Icc (0 : ℝ) 1 ⊆ cutBand c from image_subset_iff.2 hcut)
      ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  exact h₁ ▸ ⟨hmem, (hoff 1 (right_mem_Icc.2 zero_le_one) (.inr one_pos)).2⟩

/-- **A piece less the ends** is a component of the cut space less the ends. -/
private theorem connectedComponentIn_diff [T2Space M] (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) {y : M} (hy : y ∈ cutBand c \ bandEnd c) :
    connectedComponentIn (cutBand c \ bandEnd c) y =
      connectedComponentIn (cutBand c) y \ bandEnd c := by
  refine subset_antisymm (fun z hz => ⟨connectedComponentIn_mono y sdiff_subset hz,
    (connectedComponentIn_subset _ _ hz).2⟩) ?_
  set K := connectedComponentIn (cutBand c) y
  have hK : bandMove c pushOut '' K ⊆ K \ bandEnd c := by
    rintro _ ⟨z, hz, rfl⟩
    have h := mapsTo_pushOut hc (connectedComponentIn_subset _ _ hz)
    rwa [← connectedComponentIn_eq hz] at h
  refine IsPreconnected.subset_connectedComponentIn ?_ ⟨mem_connectedComponentIn hy.1, hy.2⟩
    (sdiff_subset_sdiff_left (connectedComponentIn_subset _ _))
  refine isPreconnected_of_forall (bandMove c pushOut y) fun z hz => ?_
  obtain ⟨τ, hτ, h₀, h₁, hcut, hoff⟩ := exists_track hc (connectedComponentIn_subset _ _ hz.1)
  have hτK : τ '' Icc (0 : ℝ) 1 ⊆ K := by
    show _ ⊆ connectedComponentIn (cutBand c) y
    rw [connectedComponentIn_eq hz.1]
    exact (isPreconnected_Icc.image τ hτ.continuousOn).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, h₀⟩
      (show τ '' Icc (0 : ℝ) 1 ⊆ cutBand c from image_subset_iff.2 hcut)
  refine ⟨bandMove c pushOut '' K ∪ τ '' Icc (0 : ℝ) 1, union_subset hK fun w hw => ?_,
    .inl (mem_image_of_mem _ (mem_connectedComponentIn hy.1)),
    .inr ⟨0, left_mem_Icc.2 zero_le_one, h₀⟩,
    IsPreconnected.union (bandMove c pushOut z) (mem_image_of_mem _ hz.1)
      ⟨1, right_mem_Icc.2 zero_le_one, h₁⟩ ?_ (isPreconnected_Icc.image τ hτ.continuousOn)⟩
  · obtain ⟨s, hs, rfl⟩ := hw
    exact ⟨hτK ⟨s, hs, rfl⟩, (hoff s hs (.inl hz.2)).2⟩
  · exact isPreconnected_connectedComponentIn.image _ ((continuousOn_bandMove hS hc h0
      continuousOn_pushOut fun _ => pushOut_id).mono
      ((connectedComponentIn_subset _ _).trans (cut_subset h0)))

/-- The component of a point off the middle and the piece of the stretched point. -/
private theorem nonempty_homeomorph_component [T2Space M] (hS : IsCompact S)
    (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {x : M} (hx : x ∉ S) :
    ∃ h : ↥(connectedComponentIn Sᶜ x) ≃ₜ
        ↥(connectedComponentIn (cutBand c) (bandMove c stretch x) \ bandEnd c),
      ∀ z, (h z : M) = z ∨ ((z : M) ∈ range c ∧ (h z : M) ∈ range c) := by
  have hf := continuousOn_bandMove hS hc h0 continuousOn_stretch fun _ => stretch_id
  have hg := continuousOn_bandMove hS hc h0 continuousOn_shrink fun _ => shrink_id
  have hy := mapsTo_stretch hc h0 hx
  set y := bandMove c stretch x with hxy
  have hD := connectedComponentIn_diff hS hc h0 hy
  have hsub : cutBand c \ bandEnd c ⊆ Sᶜ := sdiff_subset.trans (cut_subset h0)
  have hfC : MapsTo (bandMove c stretch) (connectedComponentIn Sᶜ x)
      (connectedComponentIn (cutBand c \ bandEnd c) y) :=
    mapsTo_iff_image_subset.2 <| (isPreconnected_connectedComponentIn.image _
      (hf.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩
      (((mapsTo_stretch hc h0).mono_left (connectedComponentIn_subset _ _)).image_subset)
  have hgC : MapsTo (bandMove c shrink) (connectedComponentIn (cutBand c \ bandEnd c) y)
      (connectedComponentIn Sᶜ x) :=
    mapsTo_iff_image_subset.2 <| (isPreconnected_connectedComponentIn.image _
      (hg.mono ((connectedComponentIn_subset _ _).trans hsub))).subset_connectedComponentIn
      ⟨y, mem_connectedComponentIn hy, hxy ▸ shrink_bandMove hc h0 hx⟩
      (((mapsTo_shrink hc h0).mono_left (connectedComponentIn_subset _ _)).image_subset)
  let h : ↥(connectedComponentIn Sᶜ x) ≃ₜ ↥(connectedComponentIn (cutBand c \ bandEnd c) y) :=
    { toFun := hfC.restrict
      invFun := hgC.restrict
      left_inv := fun z => Subtype.ext
        (shrink_bandMove hc h0 (connectedComponentIn_subset _ _ z.2))
      right_inv := fun z => Subtype.ext
        (stretch_bandMove hc (connectedComponentIn_subset _ _ z.2))
      continuous_toFun := (hf.mono (connectedComponentIn_subset _ _)).mapsToRestrict hfC
      continuous_invFun :=
        (hg.mono ((connectedComponentIn_subset _ _).trans hsub)).mapsToRestrict hgC }
  refine ⟨h.trans (Homeomorph.setCongr hD), fun z => ?_⟩
  show bandMove c stretch z = z ∨ ((z : M) ∈ range c ∧ bandMove c stretch z ∈ range c)
  by_cases hr : (z : M) ∈ range c
  · obtain ⟨p, hp⟩ := id hr
    exact .inr ⟨hr, _, ((congrArg _ hp.symm).trans (bandMove_apply hc stretch p)).symm⟩
  · exact .inl (bandMove_of_notMem _ hr)

/-- **A component of the complement** of the middle of a band is a piece less the ends, by a
homeomorphism that moves points of the band only. -/
theorem exists_homeomorph_component [T2Space M] (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) {x : M} (hx : x ∉ S) :
    ∃ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ, ∃ h : ↥(connectedComponentIn Sᶜ x) ≃ₜ
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y \
          c '' {p | p.2 = 1 ∨ p.2 = -1}),
      ∀ z, (h z : M) = z ∨ ((z : M) ∈ range c ∧ (h z : M) ∈ range c) :=
  ⟨_, (mapsTo_stretch hc h0 hx).1, nonempty_homeomorph_component hS hc h0 hx⟩

private theorem pushOut_mem_cutBand (hc : IsOpenEmbedding c) (y : M) :
    bandMove c pushOut y ∈ cutBand c := by
  by_cases hr : y ∈ range c
  · obtain ⟨p, rfl⟩ := hr
    rw [bandMove_apply hc, apply_mem_cutBand_iff hc, pushOut]
    split_ifs with ht
    · exact le_abs.2 (.inl (le_max_of_le_right (by linarith)))
    · exact le_abs.2 (.inr (le_neg.1 (min_le_of_right_le (by linarith))))
  · rw [bandMove_of_notMem _ hr]
    exact (mem_diff_of_notMem_range hr).1

/-- **A component of the complement contains one piece**: the component of a point of the cut space
meets the cut space in the piece of that point. -/
theorem connectedComponentIn_compl_inter [T2Space M] (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    connectedComponentIn Sᶜ y ∩ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ =
      connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y := by
  refine subset_antisymm (fun z hz => ?_) fun z hz =>
    ⟨connectedComponentIn_mono y (cut_subset h0) hz, connectedComponentIn_subset _ _ hz⟩
  have hpre := isPreconnected_connectedComponentIn.image _ ((continuousOn_bandMove hS hc h0
    continuousOn_pushOut fun _ => pushOut_id).mono (connectedComponentIn_subset Sᶜ y))
  have h := hpre.subset_connectedComponentIn (F := cutBand c)
    (mem_image_of_mem _ (mem_connectedComponentIn (cut_subset h0 hy)))
    (image_subset_iff.2 fun w _ => pushOut_mem_cutBand hc w) (mem_image_of_mem _ hz.1)
  rw [← connectedComponentIn_eq (mapsTo_pushOut hc hy).1] at h
  exact ((connectedComponentIn_eq h).trans (connectedComponentIn_eq (mapsTo_pushOut hc hz.2).1).symm
    ) ▸ mem_connectedComponentIn hz.2

private theorem stretch_mem (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {x : M}
    (hx : x ∉ S) : bandMove c stretch x ∈ connectedComponentIn Sᶜ x := by
  by_cases hr : x ∈ range c
  · obtain ⟨p, rfl⟩ := hr
    have hline : ∀ {s : Set ℝ}, IsPreconnected s → p.2 ∈ s → stretch p.2 ∈ s → 0 ∉ s →
        bandMove c stretch (c p) ∈ connectedComponentIn Sᶜ (c p) := fun {s} hs hp hq h1 =>
      (hs.image (fun t => c (p.1, t)) (hc.continuous.comp
        (by fun_prop)).continuousOn).subset_connectedComponentIn (F := Sᶜ) ⟨p.2, hp, rfl⟩
        (image_subset_iff.2 fun t ht h => h1 ((notMem_middle h0 hc (p.1, t)).1 h ▸ ht))
        ⟨_, hq, (bandMove_apply hc stretch p).symm⟩
    rcases lt_or_gt_of_ne fun h => hx ((notMem_middle h0 hc p).2 h) with ht | ht
    · refine hline isPreconnected_Iio ht ?_ self_notMem_Iio
      rw [stretch, if_neg ht.not_gt]
      exact min_lt_of_left_lt ht
    · refine hline isPreconnected_Ioi ht ?_ self_notMem_Ioi
      rw [stretch, if_pos ht]
      exact lt_max_of_lt_left ht
  · rw [bandMove_of_notMem _ hr]
    exact mem_connectedComponentIn hx

/-- **Every component of the complement** of the middle meets the cut space. -/
theorem exists_mem_connectedComponentIn_compl (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) {x : M} (hx : x ∉ S) :
    ∃ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ, y ∈ connectedComponentIn Sᶜ x :=
  ⟨_, (mapsTo_stretch hc h0 hx).1, stretch_mem hc h0 hx⟩

/-- **The component of a point of the cut space** is the piece of that point less the ends, by a
homeomorphism that moves points of the band only. -/
theorem exists_homeomorph_piece [T2Space M] (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    ∃ h : ↥(connectedComponentIn Sᶜ y) ≃ₜ
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y \
          c '' {p | p.2 = 1 ∨ p.2 = -1}),
      ∀ z, (h z : M) = z ∨ ((z : M) ∈ range c ∧ (h z : M) ∈ range c) := by
  have h := nonempty_homeomorph_component hS hc h0 (cut_subset h0 hy)
  have hm : bandMove c stretch y ∈ connectedComponentIn (cutBand c) y :=
    (connectedComponentIn_compl_inter hS hc h0 hy).subset
      ⟨stretch_mem hc h0 (cut_subset h0 hy), (mapsTo_stretch hc h0 (cut_subset h0 hy)).1⟩
  rwa [← connectedComponentIn_eq hm] at h

/-- **Every piece less its ends** is a component of the complement of the middle. -/
theorem exists_component_homeomorph [T2Space M] (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    ∃ x ∉ S, ∃ h : ↥(connectedComponentIn Sᶜ x) ≃ₜ
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y \
          c '' {p | p.2 = 1 ∨ p.2 = -1}),
      ∀ z, (h z : M) = z ∨ ((z : M) ∈ range c ∧ (h z : M) ∈ range c) :=
  ⟨y, cut_subset h0 hy, exists_homeomorph_piece hS hc h0 hy⟩

end Manifold3
