/-
Rounds of changes of plane embeddings at points, on segments and in polygons.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.PL.Proofs.PlaneApproximation.Cells
import Canon.PL.Groupoid

/-!
# Rounds of changes

Embeddings of open sets of the plane are made piecewise affine by small motions: first the images of
segments become straight at their ends, then the map becomes piecewise affine on the segments.

## Main definitions

* `PL.StartsStraight h p q`: the image of the segment from `p` to `q` begins with a segment.

## Main results

* `PL.exists_motion_corners`, `PL.exists_motion_chords`
-/

open Set Metric Topology Geometry Canon Jordan Function
open scoped unitInterval

namespace PL

/-- The image of the segment from `p` to `q` begins with a segment. -/
def StartsStraight (h : ℂ → ℂ) (p q : ℂ) : Prop :=
  ∃ w ≠ h p, segment ℝ (h p) w ⊆ h '' segment ℝ p q

theorem StartsStraight.congr {h k : ℂ → ℂ} {p q : ℂ} (H : StartsStraight h p q)
    (hk : EqOn k h (segment ℝ p q)) : StartsStraight k p q := by
  rwa [StartsStraight, hk.image_eq, hk (left_mem_segment ℝ p q)]

theorem StartsStraight.mono {h : ℂ → ℂ} {p q q' : ℂ} (H : StartsStraight h p q)
    (hq : segment ℝ p q ⊆ segment ℝ p q') : StartsStraight h p q' :=
  H.imp fun _ h' => ⟨h'.1, h'.2.trans (image_mono hq)⟩

/-- Embeddings that are piecewise affine near a point take the segments from it to arcs that begin
with a segment. -/
theorem IsAffineSelectionAt.startsStraight {h : ℂ → ℂ} {p q : ℂ} (hpq : p ≠ q)
    (hc : ContinuousOn h (segment ℝ p q)) (hi : InjOn h (segment ℝ p q))
    (hp : IsAffineSelectionAt id h p) : StartsStraight h p q := by
  classical
  obtain ⟨U, hU, A, hA⟩ := hp
  let l : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap p q
  have hl : Continuous l := AffineMap.lineMap_continuous
  have hl0 : l 0 = p := AffineMap.lineMap_apply_zero p q
  have hlS : MapsTo l (Icc 0 1) (segment ℝ p q) := fun t ht => by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  obtain ⟨b, hb, hbU⟩ := Metric.mem_nhds_iff.1 (hl.continuousAt.preimage_mem_nhds (hl0.symm ▸ hU))
  have hb0 : 0 < min (b / 2) 1 := lt_min (half_pos hb) one_pos
  have hsub : Icc 0 (min (b / 2) 1) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (min_le_right _ _)
  obtain ⟨b', hb', u, hu⟩ := BordismPresentation.StringNets.exists_affine_germ_right hb0
    (hc.comp hl.continuousOn (hlS.mono_left hsub)) (A.image fun a => a.comp l) fun s hs => by
      obtain ⟨a, ha, h'⟩ := hA (l s) (hbU (by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]
        exact (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hb)))
      exact ⟨_, Finset.mem_image_of_mem _ ha, h'⟩
  have hb1 : b' ≤ 1 := hb'.2.trans (min_le_right _ _)
  refine ⟨h (l b'), fun e => hb'.1.ne' ?_, fun w hw => ?_⟩
  · have := hi (hlS ⟨hb'.1.le, hb1⟩) (left_mem_segment ℝ p q) e
    exact (AffineMap.lineMap_eq_left_iff.1 this).resolve_left hpq
  · rw [segment_eq_image'] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    have h0 := hu b' (right_mem_Icc.2 hb'.1.le)
    have hs' : s * b' ∈ Icc 0 b' := ⟨mul_nonneg hs.1 hb'.1.le, mul_le_of_le_one_left hb'.1.le hs.2⟩
    refine ⟨l (s * b'), hlS ⟨hs'.1, hs'.2.trans hb1⟩, (hu _ hs').trans ?_⟩
    simp only [comp_apply, hl0, sub_zero] at h0
    simp only [comp_apply, hl0, sub_zero, h0, add_sub_cancel_left, smul_smul]

variable {V : Set ℂ} {h : ℂ → ℂ} (hh : ContinuousOn h V) (hi : InjOn h V) {ι : Type*}
  (s : Finset ι) {c : ι → ℂ}

include hh hi

/-- **The round of the vertices.** -/
theorem exists_motion_corners {r : ℝ} (hr : 0 < r) (hc : ∀ i ∈ s, closedBall (c i) r ⊆ V)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r + r ≤ dist (c i) (c j)) {κ : Type*} [Finite κ] {u : κ → ℂ}
    (hu : ∀ k, ‖u k‖ = r) (hui : Injective u) :
    ∃ τ, IsPlaneMotion V τ ∧ (∀ i ∈ s, ∀ k, StartsStraight (h ∘ τ 1) (c i) (c i + u k)) ∧
      ∀ t z, τ t z = z ∨ ∃ i ∈ s, z ∈ ball (c i) r ∧ τ t z ∈ closedBall (c i) r := by
  choose! k hk hkc hks using fun i (hi' : i ∈ s) => exists_cellChange_corner hr (hh.mono (hc i hi'))
    (hi.mono (hc i hi')) (p := fun j => c i + u j) (fun j => by simp [hu])
    fun a b hab => hui (add_left_cancel hab)
  obtain ⟨τ, hτ, h1, hm, hf⟩ := exists_motion_of_cells s (fun i _ => convex_closedBall (c i) r)
    (fun i _ => isCompact_closedBall _ _) hc (fun i hi' j hj hij => by
      rw [interior_closedBall _ hr.ne']
      exact closedBall_disjoint_ball (hd i hi' j hj hij)) hh hi hk
  refine ⟨τ, hτ, fun i hi' j => ?_, fun t z => ?_⟩
  · have he : EqOn (h ∘ τ 1) (k i) (closedBall (c i) r) := h1 i hi'
    have hs : segment ℝ (c i) (c i + u j) ⊆ closedBall (c i) r :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self hr.le) (by simp [hu])
    refine StartsStraight.congr ?_ (he.mono hs)
    rw [StartsStraight, hkc i hi']
    exact hks i hi' j
  · by_cases hz : ∃ i ∈ s, z ∈ ball (c i) r
    · obtain ⟨i, hi', hz⟩ := hz
      exact .inr ⟨i, hi', hz, hm t i hi' z (ball_subset_closedBall hz)⟩
    · push Not at hz
      exact .inl (hf t z fun i hi' => by
        rw [interior_closedBall _ hr.ne']
        exact hz i hi')

/-- **The round of the edges** in one direction. -/
theorem exists_motion_chords {d : ℂ} (hd0 : d ≠ 0) (hc : ∀ i ∈ s, closedBall (c i) ‖d‖ ⊆ V)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖d‖ + ‖d‖ ≤ dist (c i) (c j))
    (h₁ : ∀ i ∈ s, StartsStraight h (c i - d) (c i + d))
    (h₂ : ∀ i ∈ s, StartsStraight h (c i + d) (c i - d)) :
    ∃ τ, IsPlaneMotion V τ ∧
      (∀ i ∈ s, IsPiecewiseAffineOn (h ∘ τ 1) (segment ℝ (c i - d) (c i + d))) ∧
      ∀ t z, τ t z = z ∨ ∃ i ∈ s, z ∈ ball (c i) ‖d‖ ∧ τ t z ∈ closedBall (c i) ‖d‖ := by
  have hr := norm_pos_iff.2 hd0
  have hne : ∀ i, c i - d ≠ c i + d := fun i e => hd0 (by
    have : (2 : ℂ) * d = 0 := by linear_combination -e
    simpa using this)
  have hp : ∀ i, c i - d ∈ closedBall (c i) ‖d‖ := fun i => by simp
  have hq : ∀ i, c i + d ∈ closedBall (c i) ‖d‖ := fun i => by simp
  choose! k hk hks using fun i (hi' : i ∈ s) => exists_cellChange_chord
    (convex_closedBall (c i) ‖d‖) (isCompact_closedBall _ _) (hne i)
    (by rw [frontier_closedBall _ hr.ne']; simp)
    (by rw [frontier_closedBall _ hr.ne']; simp)
    ((strictConvex_closedBall ℝ (c i) ‖d‖).openSegment_subset (hp i) (hq i) (hne i))
    (hh.mono (hc i hi')) (hi.mono (hc i hi')) (h₁ i hi') (by
      rw [segment_symm]
      exact h₂ i hi')
  obtain ⟨τ, hτ, h1, hm, hf⟩ := exists_motion_of_cells s (fun i _ => convex_closedBall (c i) ‖d‖)
    (fun i _ => isCompact_closedBall _ _) hc (fun i hi' j hj hij => by
      rw [interior_closedBall _ hr.ne']
      exact closedBall_disjoint_ball (hd i hi' j hj hij)) hh hi hk
  refine ⟨τ, hτ, fun i hi' => (hks i hi').congr fun z hz =>
    h1 i hi' z ((convex_closedBall _ _).segment_subset (hp i) (hq i) hz), fun t z => ?_⟩
  by_cases hz : ∃ i ∈ s, z ∈ ball (c i) ‖d‖
  · obtain ⟨i, hi', hz⟩ := hz
    exact .inr ⟨i, hi', hz, hm t i hi' z (ball_subset_closedBall hz)⟩
  · push Not at hz
    exact .inl (hf t z fun i hi' => by
      rw [interior_closedBall _ hr.ne']
      exact hz i hi')

end PL
