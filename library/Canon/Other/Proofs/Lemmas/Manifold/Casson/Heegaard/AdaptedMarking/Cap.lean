import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusDisc
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Capping the outside of an embedded punctured torus

The part of a compact surface beyond the outer torus of an embedded punctured torus gets one
point at infinity. The ring next to the outer torus becomes a plane about that point.

## Main definitions

* `Canon.CassonHeegaard.beyond`, `Canon.CassonHeegaard.capMap`
-/

noncomputable section

open Set Function Metric Topology Filter OnePoint

namespace Canon.CassonHeegaard

variable {S : Type} [TopologicalSpace S] {e : Circle × Circle → S}
  (he : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => e z)

/-- The part of the space beyond the image of the outer torus. -/
def beyond (e : Circle × Circle → S) : Set S := (e '' outerTorus)ᶜ

open scoped Classical in
/-- The plane onto the ring next to the outer torus with the point at infinity in the middle. -/
def capMap (e : Circle × Circle → S) (z : ℂ) : OnePoint ↥(beyond e) :=
  if h : z ≠ 0 ∧ e (torusAngle (ringChart z)) ∈ beyond e then
    ((⟨_, h.2⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) else ∞

omit [TopologicalSpace S] in
/-- The origin goes to infinity. -/
theorem capMap_zero : capMap e 0 = ∞ := dif_neg fun h => h.1 rfl

/-- A point of the ring is off the puncture and off the outer torus. -/
theorem ring_notMem {w : ℂ} (hw : ‖w‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4)) :
    torusAngle w ∉ puncture ∧ torusAngle w ∉ outerTorus := by
  constructor
  · rw [puncture_eq, torusAngle_mem_image_iff (by linarith [hw.2])
      (closedBall_subset_closedBall (by norm_num)), mem_closedBall_zero_iff]
    linarith [hw.1]
  · rw [outerTorus_eq, notMem_compl_iff]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 hw.2)

include he

/-- The embedding is continuous off the puncture. -/
theorem continuousOn_torus : ContinuousOn e punctureᶜ :=
  continuousOn_iff_continuous_domRestrict.2 he.continuous

/-- The embedding is injective off the puncture. -/
theorem injOn_torus : InjOn e punctureᶜ :=
  injOn_iff_injective.2 he.injective

/-- The embedding is open off the puncture. -/
theorem isOpen_image_torus {V : Set (Circle × Circle)} (hV : IsOpen V) (hs : V ⊆ punctureᶜ) :
    IsOpen (e '' V) := by
  have := he.isOpenMap _ (hV.preimage continuous_subtype_val)
  rwa [show (fun z : ↥(punctureᶜ : Set (Circle × Circle)) => e z) = e ∘ Subtype.val from rfl,
    image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hs] at this

/-- The part beyond is open. -/
theorem isOpen_beyond [T2Space S] : IsOpen (beyond e) :=
  (((outerTorus_eq ▸ isCompact_compl_image_ball _ : IsCompact outerTorus)).image_of_continuousOn
    ((continuousOn_torus he).mono (outerTorus_eq ▸ compl_image_ball_subset (by norm_num))))
    |>.isClosed.isOpen_compl

/-- A point of the ring is beyond. -/
theorem ring_mem_beyond {w : ℂ} (hw : ‖w‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4)) :
    e (torusAngle w) ∈ beyond e := by
  rintro ⟨p, hp, hpe⟩
  have := injOn_torus he (outerTorus_eq ▸ compl_image_ball_subset (by norm_num) <| hp)
    (ring_notMem hw).1 hpe
  exact (ring_notMem hw).2 (this ▸ hp)

/-- The values off the origin. -/
theorem capMap_of_ne {z : ℂ} (hz : z ≠ 0) :
    ∃ h : e (torusAngle (ringChart z)) ∈ beyond e,
      capMap e z = ((⟨_, h⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) :=
  have h := ring_mem_beyond he (ringChart.map_source hz)
  ⟨h, dif_pos ⟨hz, h⟩⟩

/-- The cap is injective. -/
theorem injective_capMap : Injective (capMap e) := by
  intro z z' h
  rcases eq_or_ne z 0 with rfl | hz <;> rcases eq_or_ne z' 0 with rfl | hz'
  · rfl
  · obtain ⟨_, h'⟩ := capMap_of_ne he hz'
    rw [h', capMap_zero] at h
    exact absurd h (infty_ne_coe _)
  · obtain ⟨_, h'⟩ := capMap_of_ne he hz
    rw [h', capMap_zero] at h
    exact absurd h (coe_ne_infty _)
  · obtain ⟨_, h₁⟩ := capMap_of_ne he hz
    obtain ⟨_, h₂⟩ := capMap_of_ne he hz'
    rw [h₁, h₂, coe_eq_coe, Subtype.mk_eq_mk] at h
    have w1 : ‖ringChart z‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) := ringChart.map_source hz
    have w2 : ‖ringChart z'‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) := ringChart.map_source hz'
    exact ringChart.injOn hz hz' (injOn_torusAngle
      (mem_closedBall_zero_iff.2 (by linarith [w1.2]))
      (mem_closedBall_zero_iff.2 (by linarith [w2.2]))
      (injOn_torus he (ring_notMem w1).1 (ring_notMem w2).1 h))

/-- The outside of a closed disc about the puncture, of radius in the ring, is open. -/
theorem isOpen_image_compl {r : ℝ} (hr : 1 ≤ r) :
    IsOpen (e '' (torusAngle '' closedBall 0 r)ᶜ) :=
  isOpen_image_torus he (isClosed_image_closedBall r).isOpen_compl
    (compl_subset_compl.2 (puncture_eq ▸ image_mono (closedBall_subset_closedBall hr)))

/-- The image of a ball under the cap is all that is beyond a disc of the ring. -/
theorem capMap_image_ball {ε : ℝ} (hε : 0 < ε) :
    capMap e '' ball 0 ε = (((↑) : ↥(beyond e) → OnePoint ↥(beyond e)) ''
      (Subtype.val ⁻¹' (e '' (torusAngle '' closedBall 0 (ringRadius ε))ᶜ)ᶜ))ᶜ := by
  have hrε := ringRadius_mem hε
  have hmono : ∀ t, 0 < t → (ringRadius ε < ringRadius t ↔ t < ε) := fun t ht => by
    rw [ringRadius, ringRadius, add_lt_add_iff_left, one_div_lt_one_div (by positivity)
      (by positivity)]
    constructor <;> intro h <;> linarith
  ext y
  induction y using OnePoint.rec with
  | infty =>
    exact iff_of_true ⟨0, mem_ball_self hε, capMap_zero⟩ (by simp)
  | coe x =>
    simp only [mem_compl_iff, mem_image, coe_eq_coe, exists_eq_right, mem_preimage, not_not]
    constructor
    · rintro ⟨z, hz, h⟩
      have hz0 : z ≠ 0 := fun e0 => infty_ne_coe x (by rw [← h, e0, capMap_zero])
      obtain ⟨_, h'⟩ := capMap_of_ne he hz0
      rw [h', coe_eq_coe] at h
      have w1 : ‖ringChart z‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) := ringChart.map_source hz0
      refine ⟨torusAngle (ringChart z), ?_, congrArg Subtype.val h⟩
      rw [← mem_image, torusAngle_mem_image_iff (by linarith [w1.2])
        (closedBall_subset_closedBall (by linarith [hrε.2])), mem_closedBall_zero_iff, not_le,
        norm_ringChart hz0, hmono _ (norm_pos_iff.2 hz0)]
      exact mem_ball_zero_iff.1 hz
    · rintro ⟨p, hp, hpx⟩
      have hpo : p ∉ outerTorus := fun h => x.2 ⟨p, h, hpx⟩
      rw [outerTorus_eq, notMem_compl_iff] at hpo
      obtain ⟨w, hw, rfl⟩ := hpo
      rw [mem_ball_zero_iff] at hw
      have hw' : ringRadius ε < ‖w‖ := not_le.1 fun h =>
        hp ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
      have hwt : ‖w‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) := ⟨hrε.1.trans hw', hw⟩
      have hz : ringChart.symm w ≠ 0 := ringChart.map_target hwt
      obtain ⟨_, h'⟩ := capMap_of_ne he hz
      refine ⟨ringChart.symm w, mem_ball_zero_iff.2 ((hmono _ (norm_pos_iff.2 hz)).1 ?_), ?_⟩
      · rwa [← norm_ringChart hz, ringChart.right_inv hwt]
      · rw [h', coe_eq_coe]
        exact Subtype.ext ((congrArg (e ∘ torusAngle) (ringChart.right_inv hwt)).trans hpx)

/-- The cap is an open embedding of the plane. -/
theorem isOpenEmbedding_capMap [T2Space S] [CompactSpace S] : IsOpenEmbedding (capMap e) := by
  have hU := isOpen_beyond he
  refine .of_continuous_injective_isOpenMap ?_ (injective_capMap he) fun V hV => ?_
  · refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine continuousAt_def.2 fun O hO => ?_
      rw [capMap_zero] at hO
      obtain ⟨O', hO'O, hO', hi⟩ := _root_.mem_nhds_iff.1 hO
      have hC := ((OnePoint.isOpen_iff_of_mem hi).1 hO').2.image continuous_subtype_val
      set C := Subtype.val '' (((↑) : ↥(beyond e) → OnePoint ↥(beyond e)) ⁻¹' O')ᶜ
      set A : Set ℂ := closedBall 0 (5 / 4) ∩ {w | 19 / 16 ≤ ‖w‖}
      have hA : IsCompact A :=
        (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
      have hAm : MapsTo torusAngle A punctureᶜ := fun w hw h => by
        rw [puncture_eq, torusAngle_mem_image_iff (by linarith [mem_closedBall_zero_iff.1 hw.1])
          (closedBall_subset_closedBall (by norm_num)), mem_closedBall_zero_iff] at h
        linarith [hw.2.out]
      have hK : IsCompact (A ∩ (e ∘ torusAngle) ⁻¹' C) :=
        hA.of_isClosed_subset (((continuousOn_torus he).comp continuous_torusAngle.continuousOn
          hAm).preimage_isClosed_of_isClosed hA.isClosed hC.isClosed) inter_subset_left
      have hlt : ∀ w ∈ A ∩ (e ∘ torusAngle) ⁻¹' C, ‖w‖ < 5 / 4 := by
        rintro w ⟨hw, x, -, hx⟩
        refine (mem_closedBall_zero_iff.1 hw.1).lt_of_ne fun h5 => x.2 ⟨torusAngle w, ?_, hx.symm⟩
        rw [outerTorus_eq, mem_compl_iff, torusAngle_mem_image_iff (by linarith)
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))),
          mem_ball_zero_iff]
        linarith
      obtain ⟨m, hm, hKm⟩ : ∃ m < (5 / 4 : ℝ), ∀ w ∈ A ∩ (e ∘ torusAngle) ⁻¹' C, ‖w‖ ≤ m := by
        rcases (A ∩ (e ∘ torusAngle) ⁻¹' C).eq_empty_or_nonempty with h | h
        · exact ⟨1, by norm_num, by simp [h]⟩
        · obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
          exact ⟨‖w‖, hlt w hw, fun v hv => hmax hv⟩
      have ht : Tendsto (fun z : ℂ => ringRadius ‖z‖) (𝓝 0) (𝓝 (5 / 4)) := by
        have : ContinuousAt (fun z : ℂ => ringRadius ‖z‖) 0 := by
          unfold ringRadius
          exact continuousAt_const.add (continuousAt_const.div (by fun_prop) (by norm_num))
        convert this.tendsto using 2
        norm_num [ringRadius]
      filter_upwards [ht.eventually_const_lt (max_lt hm (by norm_num : (19 / 16 : ℝ) < 5 / 4))]
        with z hz
      refine hO'O ?_
      rcases eq_or_ne z 0 with rfl | hz0
      · rwa [capMap_zero]
      obtain ⟨h, h'⟩ := capMap_of_ne he hz0
      rw [h']
      by_contra hn
      rw [← norm_ringChart hz0] at hz
      have h5 : ‖ringChart z‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) := ringChart.map_source hz0
      have := hKm (ringChart z) ⟨⟨mem_closedBall_zero_iff.2 h5.2.le,
        (le_max_right _ _).trans hz.le⟩, ⟨_, h⟩, hn, rfl⟩
      linarith [(le_max_left m (19 / 16)).trans_lt hz]
    · refine ContinuousOn.continuousAt ?_ (isOpen_compl_singleton.mem_nhds hz)
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have h1 : Continuous fun w : ↥({0}ᶜ : Set ℂ) => (((⟨e (torusAngle (ringChart w)),
          ring_mem_beyond he (ringChart.map_source w.2)⟩ : ↥(beyond e)) :
            OnePoint ↥(beyond e))) := by
        refine OnePoint.continuous_coe.comp (Continuous.subtype_mk ?_ _)
        exact (continuousOn_torus he).comp_continuous
          (continuous_torusAngle.comp ringChart.continuousOn.domRestrict)
          fun w => (ring_notMem (ringChart.map_source w.2)).1
      exact h1.congr fun w => (capMap_of_ne he w.2).2.symm
  · have hoff : ∀ V' ⊆ ({0}ᶜ : Set ℂ), IsOpen V' → IsOpen (capMap e '' V') := by
      intro V' hs hV'
      have heq : capMap e '' V' = ((↑) : ↥(beyond e) → OnePoint ↥(beyond e)) ''
          (Subtype.val ⁻¹' (e '' (torusAngle '' (ringChart '' V')))) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨h, h'⟩ := capMap_of_ne he (hs hz)
          exact ⟨_, ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hz), rfl⟩, h'.symm⟩
        · rintro ⟨x, ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hx⟩, rfl⟩
          obtain ⟨h, h'⟩ := capMap_of_ne he (hs hz)
          exact ⟨z, hz, h'.trans (congrArg _ (Subtype.ext hx))⟩
      rw [heq, isOpen_image_coe]
      refine (isOpen_image_torus he (isOpenMap_torusAngle _
        (ringChart.isOpen_image_of_subset_source hV' hs)) ?_).preimage continuous_subtype_val
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact (ring_notMem (ringChart.map_source (hs hz))).1
    by_cases h0 : (0 : ℂ) ∈ V
    · obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 h0
      have hdec : V = V \ {0} ∪ ball 0 ε := by
        refine Subset.antisymm (fun z hz => ?_) (union_subset sdiff_subset hεV)
        rcases eq_or_ne z 0 with rfl | hne
        exacts [.inr (mem_ball_self hε), .inl ⟨hz, hne⟩]
      rw [hdec, image_union]
      refine (hoff _ (fun z hz => hz.2) (hV.sdiff isClosed_singleton)).union ?_
      rw [capMap_image_ball he hε]
      have hc : IsCompact (Subtype.val ⁻¹'
          (e '' (torusAngle '' closedBall 0 (ringRadius ε))ᶜ)ᶜ : Set ↥(beyond e)) := by
        refine IsInducing.subtypeVal.isCompact_preimage' (isOpen_image_compl he
          (by linarith [(ringRadius_mem hε).1])).isClosed_compl.isCompact ?_
        rw [Subtype.range_coe]
        exact compl_subset_compl.2 (image_mono (by
          rw [outerTorus_eq]
          exact compl_subset_compl.2 (image_mono (closedBall_subset_ball (ringRadius_mem hε).2))))
      exact isOpen_compl_image_coe.2 ⟨hc.isClosed, hc⟩
    · exact hoff V (fun z hz e0 => h0 (e0 ▸ hz)) hV

end Canon.CassonHeegaard

end
