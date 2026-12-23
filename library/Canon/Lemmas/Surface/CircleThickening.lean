import Canon.Lemmas.Surface.CircleAnnulus
import Canon.Lemmas.Surface.TrainTrackThickening
import Canon.Lemmas.Surface.PlanarType

/-!
# An annulus around a closed branch

The annulus `3/4 ≤ ‖q‖ ≤ 5/4` is a thickening of the circle track.  It has genus `0` and two
pieces, and the track has no spike.

## Main results

* `CircleTrack.exists_thickening`, `CircleTrack.isEmpty_spike`, `CircleTrack.pieces_annulus`,
  `CircleTrack.isOfType_annulus`.
-/

open Filter Set Topology TopologicalSpace Real
open scoped InnerProductSpace

noncomputable section

namespace CircleTrack

open AxisTrack Surface Surface.TrackDouble Surface.TrainTrack

/-- The annulus is a thickening of the circle. -/
theorem exists_thickening (τ : TrainTrack space) (h : τ.carrier = carrier) :
    ∃ U : τ.Thickening, U.carrier = annulus := by
  obtain ⟨H, h0, h1, h2⟩ := exists_radial_deformation (A := annulus) fun x hx t ht => by
    have hn := norm_radial x ht
    have hb : 3 / 4 ≤ (1 - t) * ‖(x : Plane)‖ + t ∧ (1 - t) * ‖(x : Plane)‖ + t ≤ 5 / 4 := by
      constructor <;> nlinarith [hx.1, hx.2, ht.1, ht.2]
    rw [← hn] at hb
    exact ⟨mem_space_of_norm (by linarith [hb.1]) (by linarith [hb.2]), hb⟩
  exact ⟨⟨annulus, isCompact_annulus, h ▸ carrier_subset_interior_annulus,
    fun x hx => exists_halfPlane_chart_shell (by norm_num) hx, H, h0, h ▸ h1, h ▸ h2⟩, rfl⟩

/-- The annulus without the circle has two pieces, the inner and the outer one. -/
theorem pieces_annulus {τ : TrainTrack space} (h : τ.carrier = carrier) {U : τ.Thickening}
    (hU : U.carrier = annulus) :
    U.pieces = {annulus ∩ region 1, annulus ∩ region (-1)} := by
  rw [Thickening.pieces, h, hU, connectedComponentIn_image_annulus_diff]

/-- The annulus about the circle track has two pieces. -/
theorem ncard_pieces_annulus {τ : TrainTrack space} (h : τ.carrier = carrier) {U : τ.Thickening}
    (hU : U.carrier = annulus) : U.pieces.ncard = 2 := by
  rw [pieces_annulus h hU, ncard_pair inner_ne_outer]

/-- A closed branch has no spike: a radial segment points into each end at each of its points. -/
theorem isEmpty_spike {τ : TrainTrack space} (h : τ.carrier = carrier) : IsEmpty τ.Spike := by
  refine ⟨fun ⟨⟨x, g⟩, hx, hg, hspike⟩ => ?_⟩
  obtain ⟨y, hy, hgy⟩ := hg.1 ⊤
  have hyc : y ∉ carrier := h ▸ hy.2
  obtain ⟨σ, hσ, hyσ⟩ := exists_side hyc
  have h₀ : g ⊤ ⊆ region σ := by
    rw [← connectedComponentIn_compl hσ hyσ, ← h]
    exact hgy.trans_subset (connectedComponentIn_mono y inter_subset_right)
  have hxc : x ∈ carrier := h ▸ hx
  obtain ⟨W, hW⟩ := hspike (-σ • (x : Plane)) (h ▸ isTransverse_radial hσ hxc)
  refine hW (hg.startsIn (h ▸ region_subset_compl σ) h₀
    (fun W hW => exists_isPreconnected_inter_region hσ x hW) (startsIn_radial hσ ?_) W)
  rw [show ‖(x : Plane)‖ = 1 from hxc, sub_self, mul_zero]

/-- The annulus about the circle track has two pieces of even and none of odd count. -/
theorem numEven_annulus {τ : TrainTrack space} (h : τ.carrier = carrier) {U : τ.Thickening}
    (hU : U.carrier = annulus) : U.numEven = 2 ∧ U.numOdd = 0 := by
  have := isEmpty_spike h
  have h0 : ∀ C, τ.spikeCount C = 0 := fun C => Nat.card_of_isEmpty
  constructor
  · simp [Thickening.numEven, h0, ncard_pieces_annulus h hU]
  · simp [Thickening.numOdd, h0]

/-- The annulus is a surface of genus `0` with two boundary circles. -/
theorem isOfType_annulus : IsOfType ↥annulus 0 2 0 := by
  let e : ↥(Metric.closedBall (0 : Plane) 1 \ Metric.ball 0 (3 / 5)) ≃ₜ annulus :=
    (Homeomorph.trans ((Homeomorph.smulOfNeZero (5 / 4 : ℝ) (by norm_num)).image _)
      (Homeomorph.setCongr (show _ = Subtype.val '' annulus by
        rw [image_annulus]
        ext q
        constructor
        · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
          simp only [Metric.mem_ball, dist_zero_right, not_lt, Metric.mem_closedBall] at hp hp'
          show 3 / 4 ≤ ‖(5 / 4 : ℝ) • p‖ ∧ ‖(5 / 4 : ℝ) • p‖ ≤ 5 / 4
          rw [norm_smul]; norm_num; constructor <;> linarith
        · intro hq
          refine ⟨(4 / 5 : ℝ) • q, ⟨?_, ?_⟩, ?_⟩
          · simp [norm_smul]; linarith [hq.2]
          · simp [norm_smul]; linarith [hq.1]
          · show (5 / 4 : ℝ) • (4 / 5 : ℝ) • q = q
            rw [smul_smul]; norm_num))).trans
      (IsEmbedding.subtypeVal.homeomorphImage annulus).symm
  exact (isOfType_closedBall_diff_ball (by norm_num) (by norm_num)).of_homeomorph e

end CircleTrack
