/-
Classes of paths off a compact convex set.
-/
import Canon.Lemmas.FundamentalGroup.PathClasses
import Canon.Lemmas.Topology.ConvexPuncture
import Mathlib.Analysis.Convex.Gauge

/-!
# Classes of paths off a compact convex set

A convex open set of dimension at least three without a compact convex part is simply connected, as
it is homotopy equivalent to the set without a point.  Hence a space has the same homotopy classes
of paths as its complement of a compact convex set in a chart of dimension at least three.

## Main results

* `Supplements.isSimplyConnected_sdiff_of_isCompact`: the convex open set.
* `Supplements.bijective_quotient_map_sdiff`: the classes of paths.
-/

open Set Topology

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W S : Set E}

/-- The points of a convex open set can be moved outwards until they are off a compact convex part
about the origin. -/
private theorem exists_scale (hWo : IsOpen W) (hS : Convex ℝ S) (hSc : IsCompact S) (hSW : S ⊆ W)
    (h0 : (0 : E) ∈ S) : ∃ m : E → ℝ, ContinuousOn m {0}ᶜ ∧ (∀ x, 1 ≤ m x) ∧
      (∀ x, x ≠ 0 → m x • x ∉ S) ∧ ∀ x ∈ W, x ≠ 0 → m x • x ∈ W := by
  obtain ⟨δ, hδ, hK⟩ := hSc.exists_cthickening_subset_open hWo hSW
  set K := Metric.cthickening δ S
  have hKc : Convex ℝ K := hS.cthickening δ
  have hKk : IsCompact K := hSc.cthickening
  have hSK : S ⊆ interior K := (Metric.self_subset_thickening hδ _).trans
    (Metric.thickening_subset_interior_cthickening _ _)
  have hK0 : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 (hSK h0)
  have hpos : ∀ x : E, x ≠ 0 → 0 < gauge K x := fun x hx =>
    (gauge_pos (absorbent_nhds_zero hK0) (NormedSpace.isVonNBounded_of_isBounded _
      hKk.isBounded)).2 hx
  refine ⟨fun x => max 1 (gauge K x)⁻¹, continuousOn_const.sup
    ((continuous_gauge hKc hK0).continuousOn.inv₀ fun x hx => (hpos x hx).ne'),
    fun x => le_max_left _ _, fun x hx h => ?_, fun x hxW hx => ?_⟩
  · have h1 := (gauge_lt_one_iff_mem_interior hKc hK0).2 (hSK h)
    rw [gauge_smul_of_nonneg (zero_le_one.trans (le_max_left _ _)), smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (gauge K x)⁻¹) (hpos x hx).le
    rw [inv_mul_cancel₀ (hpos x hx).ne'] at h2
    exact absurd h1 h2.not_gt
  · rcases le_total (gauge K x)⁻¹ 1 with h | h
    · simpa only [max_eq_left h, one_smul]
    · have h1 : gauge K ((gauge K x)⁻¹ • x) = 1 := by
        rw [gauge_smul_of_nonneg (zero_le_one.trans h), smul_eq_mul,
          inv_mul_cancel₀ (hpos x hx).ne']
      have h2 := (gauge_le_one_iff_mem_closure hKc hK0).1 h1.le
      rw [hKk.isClosed.closure_eq] at h2
      simpa only [max_eq_right h] using hK h2

/-- A convex open set without a compact convex part about the origin is homotopy equivalent to the
set without the origin. -/
private theorem nonempty_homotopyEquiv (hW : Convex ℝ W) (hWo : IsOpen W) (hS : Convex ℝ S)
    (hSc : IsCompact S) (hSW : S ⊆ W) (h0 : (0 : E) ∈ S) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(W \ S) ↥(W \ {0})) := by
  obtain ⟨m, hm, hm1, hmS, hmW⟩ := exists_scale hWo hS hSc hSW h0
  have hle (x : E) (t : unitInterval) : 1 ≤ 1 + t * (m x - 1) :=
    le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 (hm1 x)))
  have hHW (x : E) (t : unitInterval) (hx : x ≠ 0) (hxW : x ∈ W) :
      (1 + t * (m x - 1)) • x ∈ W := by
    have h := hW hxW (hmW x hxW hx) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    rw [smul_smul, ← add_smul] at h
    convert h using 2
    ring
  have hHS (x : E) (t : unitInterval) (hx : x ∉ S) : (1 + t * (m x - 1)) • x ∉ S := fun h => by
    have h1 := (hS.starConvex h0).smul_mem h (inv_nonneg.2 (zero_le_one.trans (hle x t)))
      (inv_le_one_of_one_le₀ (hle x t))
    rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le (hle x t)).ne', one_smul] at h1
    exact hx h1
  have hY : W \ S ⊆ {0}ᶜ := fun x hx h => hx.2 (mem_singleton_iff.1 h ▸ h0)
  have hY' : W \ {0} ⊆ {0}ᶜ := fun x hx => hx.2
  have hc {Y : Set E} (hY : Y ⊆ {0}ᶜ) : Continuous fun x : Y => m x :=
    hm.comp_continuous continuous_subtype_val fun x => hY x.2
  have hf {Y : Set E} (hY : Y ⊆ {0}ᶜ) : Continuous fun p : unitInterval × Y =>
      (1 + (unitInterval.symm p.1 : ℝ) * (m p.2 - 1)) • (p.2 : E) :=
    (continuous_const.add ((continuous_subtype_val.comp (unitInterval.continuous_symm.comp
      continuous_fst)).mul (((hc hY).comp continuous_snd).sub continuous_const))).smul
        (continuous_subtype_val.comp continuous_snd)
  let r : C(↥(W \ {0}), ↥(W \ S)) := ⟨fun x => ⟨m x • x, hmW x x.2.1 x.2.2, hmS x x.2.2⟩,
    ((hc hY').smul continuous_subtype_val).subtype_mk _⟩
  let i : C(↥(W \ S), ↥(W \ {0})) := ⟨fun x => ⟨x, x.2.1, hY x.2⟩, by fun_prop⟩
  exact ⟨i, r,
    ⟨⟨⟨fun p => ⟨_, hHW _ _ (hY p.2.2) p.2.2.1, hHS _ _ p.2.2.2⟩, (hf hY).subtype_mk _⟩,
      fun x => Subtype.ext (by simp [r, i]), fun x => Subtype.ext (by simp)⟩⟩,
    ⟨⟨⟨fun p => ⟨_, hHW _ _ p.2.2.2 p.2.2.1, smul_ne_zero (zero_lt_one.trans_le (hle _ _)).ne'
        p.2.2.2⟩, (hf hY').subtype_mk _⟩,
      fun x => Subtype.ext (by simp [r, i]), fun x => Subtype.ext (by simp)⟩⟩⟩

/-- A convex open set without a compact convex part is simply connected in dimension at least
three. -/
theorem isSimplyConnected_sdiff_of_isCompact (hE : 2 < Module.finrank ℝ E) (hW : Convex ℝ W)
    (hWo : IsOpen W) (hS : Convex ℝ S) (hSc : IsCompact S) (hSW : S ⊆ W) (hne : S.Nonempty) :
    IsSimplyConnected (W \ S) := by
  obtain ⟨d, hd⟩ := hne
  let e := Homeomorph.addRight d
  have hW' : Convex ℝ (e ⁻¹' W) := hW.translate_preimage_left d
  have hWo' : IsOpen (e ⁻¹' W) := hWo.preimage e.continuous
  have hd' : (0 : E) ∈ e ⁻¹' S := by simpa [e] using hd
  obtain ⟨f⟩ := nonempty_homotopyEquiv hW' hWo' (hS.translate_preimage_left d)
    (e.isCompact_preimage.2 hSc) (preimage_mono hSW) hd'
  have h := (hW'.isSimplyConnected_diff_singleton hE hWo'
    (preimage_mono hSW hd')).simplyConnectedSpace
  have h' : IsSimplyConnected (e ⁻¹' (W \ S)) := f.simplyConnectedSpace
  rwa [← e.isEmbedding.isSimplyConnected_image, e.image_preimage] at h'

/-- A space has the same classes of paths as its complement of a compact convex set in a chart of
dimension at least three. -/
theorem bijective_quotient_map_sdiff (hE : 2 < Module.finrank ℝ E) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [LocallyPathConnectedSpace Y] (e : OpenPartialHomeomorph E Y) (hS : Convex ℝ S)
    (hSc : IsCompact S) (hne : S.Nonempty) (hSe : S ⊆ e.source) {O : Set Y} (hO : IsOpen O)
    (hSO : e '' S ⊆ O) (a b : ↥(O \ e '' S)) :
    Function.Bijective fun γ : Path.Homotopic.Quotient a b => γ.map (.inclusion sdiff_subset) := by
  have hO' : IsOpen (e.source ∩ e ⁻¹' O) := e.isOpen_inter_preimage hO
  obtain ⟨δ, hδ, hW⟩ := hSc.exists_thickening_subset_open hO' fun p hp =>
    ⟨hSe hp, hSO (mem_image_of_mem e hp)⟩
  set W := Metric.thickening δ S
  have hSW : S ⊆ W := Metric.self_subset_thickening hδ _
  have hWe : W ⊆ e.source := hW.trans inter_subset_left
  have hWO : e '' W ⊆ O := image_subset_iff.2 (hW.trans inter_subset_right)
  have hWo : IsOpen W := Metric.isOpen_thickening
  have hi {A : Set E} (hA : A ⊆ W) (h : IsSimplyConnected A) :
      IsSimplyConnected (Subtype.val ⁻¹' (e '' A) : Set O) := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 ((image_mono hA).trans hWO)]
    exact (e.homeomorphOfImageSubsetSource (hA.trans hWe)
      rfl).toHomotopyEquiv.simplyConnectedSpace_iff.1 h
  have := hO.locallyPathConnectedSpace
  have hs : O \ e '' S ⊆ O := sdiff_subset
  have hr : range (ContinuousMap.inclusion hs) = Subtype.val ⁻¹' (e '' S)ᶜ :=
    (range_inclusion hs).trans (Set.ext fun x => and_iff_right x.2)
  have hS' : IsClosed (e '' S) := (hSc.image_of_continuousOn (e.continuousOn.mono hSe)).isClosed
  have hWc := (hS.thickening δ).contractibleSpace (hne.mono hSW)
  refine FundamentalGroup.bijective_quotient_map_of_union (V := Subtype.val ⁻¹' (e '' W))
    (.inclusion hs ((hO.sdiff hS').preimage continuous_subtype_val))
    ((e.isOpen_image_of_subset_source hWo hWe).preimage continuous_subtype_val) ?_
    (hi subset_rfl (SimplyConnectedSpace.ofContractible _)) ?_ a b
  · rw [hr, ← preimage_union]
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : (x : Y) ∈ e '' S
    · exact Or.inr (image_mono hSW hx)
    · exact Or.inl hx
  · have h := hi sdiff_subset (isSimplyConnected_sdiff_of_isCompact hE (hS.thickening δ) hWo hS hSc
      hSW hne)
    rwa [(e.injOn.mono hWe).image_sdiff_subset hSW, sdiff_eq, inter_comm, preimage_inter,
      ← hr] at h

end Supplements
