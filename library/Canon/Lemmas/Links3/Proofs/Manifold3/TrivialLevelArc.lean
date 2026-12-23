import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Setting
import Canon.Published3.Manifold3.BoundaryParallelArc

/-!
# Trivial arcs on a level sphere

The proof of the theorem of Gordon and Luecke excludes that a disc in a level sphere is cut off from
the tube of the knot by an arc of a given set `A`.  Such an arc is boundary-parallel in the level
sphere, the tube taking the place of the boundary surface.

## Main results

* `Published3.Links.TrivialLevelArc.exists_isTrivialArc_iff`
-/

open Set Metric Topology
open Canon Canon.GordonLuecke

namespace Published3.Links.TrivialLevelArc

/-- **Trivial arcs.** An arc `a`, with its interior in `A`, cuts off a disc of the level sphere from
the tube of radius one half exactly when it lies in `A` off the tube and is parallel to an arc of
the tube. -/
theorem exists_isTrivialArc_iff {f : Circle × ℂ → SphereThree} (L : SphereLevel f)
    (A a : Set SphereThree) :
    (∃ D, L.IsTrivialArc A D ∧ D '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = a) ↔
      a \ f '' (univ ×ˢ closedBall 0 (1 / 2)) ⊆ A ∧
        IsBoundaryParallelArc {x | L.side x = 0} (f '' (univ ×ˢ closedBall 0 (1 / 2))) ∅ a := by
  have hc (x : closedBall (0 : ℂ) 1) : (starRingEnd ℂ) x ∈ closedBall (0 : ℂ) 1 := by
    simpa using mem_closedBall_zero_iff.1 x.2
  constructor
  · rintro ⟨D, hD, rfl⟩
    have hcont : Continuous fun x : closedBall (0 : ℂ) 1 => D ((starRingEnd ℂ) x) :=
      hD.continuousOn.comp_continuous (Complex.continuous_conj.comp continuous_subtype_val) hc
    refine ⟨?_, fun x => D ((starRingEnd ℂ) x), (hcont.isClosedEmbedding fun x y hxy =>
      Subtype.ext ((starRingEnd ℂ).injective (hD.injOn (hc x) (hc y) hxy))).isEmbedding, ?_,
      fun x => ?_, disjoint_empty _, ?_⟩
    · rintro _ ⟨⟨w, ⟨hw, -⟩, rfl⟩, h⟩
      refine hD.upper _ hw ?_
      rw [hD.mem_tube_iff _ (mem_closedBall_zero_iff.2 hw.le), not_and, not_le] at h
      exact h hw
    · rintro _ ⟨x, rfl⟩
      exact hD.side_eq_zero _ (hc x)
    · rw [hD.mem_tube_iff _ (hc x)]
      simp
    · ext y
      constructor
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨_, ⟨by simpa using hx, by simpa using hx'⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        exact ⟨⟨(starRingEnd ℂ) w, by simpa using hw.le⟩, ⟨by simpa using hw, by simpa using hw'⟩,
          by simp⟩
  · rintro ⟨ha, D, hD, hL, hS, -, rfl⟩
    let r : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x => ⟨_, hc x⟩
    have hr : Continuous r := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
    classical
    let F : ℂ → SphereThree := fun w => if h : w ∈ closedBall 0 1 then D (r ⟨w, h⟩) else D 0
    have hF (w) (h : w ∈ closedBall (0 : ℂ) 1) : F w = D (r ⟨w, h⟩) := dif_pos h
    refine ⟨F, ⟨?_, fun v hv w hw e => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw hw' => ?_⟩, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hD.continuous.comp hr).congr fun x => (hF x x.2).symm
    · rw [hF v hv, hF w hw] at e
      exact (starRingEnd ℂ).injective (congrArg Subtype.val (hD.injective e))
    · rw [hF w hw]
      exact hL (mem_range_self _)
    · rw [hF w hw, hS]
      simp [r]
    · have h := mem_closedBall_zero_iff.2 hw.le
      rw [hF w h]
      refine ha ⟨⟨_, ⟨by simpa [r] using hw, by simpa [r] using hw'.le⟩, rfl⟩, fun h' => ?_⟩
      have := ((hS _).1 h').2
      simp only [r, Complex.conj_im] at this
      linarith
    · ext y
      constructor
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        exact ⟨r ⟨w, mem_closedBall_zero_iff.2 hw.le⟩,
          ⟨by simpa [r] using hw, by simpa [r] using hw'⟩,
          (hF w (mem_closedBall_zero_iff.2 hw.le)).symm⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨r x, ⟨by simpa [r] using hx, by simpa [r] using hx'⟩,
          (hF (r x) (r x).2).trans (congrArg D (Subtype.ext (by simp [r])))⟩

end Published3.Links.TrivialLevelArc
