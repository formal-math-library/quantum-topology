/-
The arc of a crossing sequence.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.TriangleArc
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingSequence

/-!
# The arc of a crossing sequence

A crossing sequence of an arc outside the triangulation is the crossing record of a curve in the
surface glued from the triangles, which represents the arc.

## Main results

* `MarkedSurface.CrossingPath.IsCrossingSequence.exists_mem_recordedArcs`: the curve.
-/

open Set Metric Surface Surface.TriangleDisc
open scoped Manifold

namespace MarkedSurface

/-- A point of the closed disc at which the coordinate `k` vanishes lies on the side opposite to
the corner `k`. -/
theorem mem_image_sideArc {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {k : Fin 3}
    (h : coord z k = 0) : z ∈ sideArc (k + 1) '' Icc (0 : ℝ) 1 := by
  have hn := forall_coord_nonneg_iff.2 hz
  have hs := coord_sum z
  refine ⟨coord z (k + 2), ⟨hn _, ?_⟩, coord_injective (funext fun j => ?_)⟩
  · have h0 := hn (k + 1)
    fin_cases k <;> simp at h h0 ⊢ <;> linarith
  · rw [coord_sideArc]
    unfold sideAt
    fin_cases k <;> fin_cases j <;> simp at h ⊢ <;> linarith

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {γ : Arc (𝓡∂ 2) M}

/-- **A crossing sequence is the crossing record of a curve that represents the arc.** The curve is
simple and runs in the surface glued from the triangles, so without its ends. -/
theorem CrossingPath.IsCrossingSequence.exists_mem_recordedArcs [Finite ι] {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T) :
    ∃ a ∈ recordedArcs R.triangulation.side c.face c.exit c.entry, Function.Injective a ∧
      ∃ K, γ.IsRepresentative K ∧
        (range fun t => (R.triangulation.toHomeomorph (a t)).1) = K \ (↑M : Set S) := by
  obtain ⟨Q, rfl, hQ, hret, hface, hlink⟩ := h.exists_itinerary hγ
  have hM : (↑M : Set S).Finite := M.finite_toSet
  choose β hβc hβi hβim hβ0 hβ1 using fun j : Fin (Q.n + 1) => Q.isArc j (Nat.le_of_lt_succ j.2)
  have hcb : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, β j x ∈ closedBall (0 : ℂ) 1 := fun j x hx =>
    Q.arc_subset_closedBall (Nat.le_of_lt_succ j.2) (hβim j ▸ mem_image_of_mem _ hx)
  have hball : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, β j x ∈ ball (0 : ℂ) 1 := fun j x hx => by
    rcases Q.subset_disc j (Nat.le_of_lt_succ j.2)
      (hβim j ▸ mem_image_of_mem (β j) (Ioo_subset_Icc_self hx)) with h | h | h
    · exact h
    · exact absurd (hβi j (Ioo_subset_Icc_self hx) (left_mem_Icc.2 zero_le_one)
        (h.trans (hβ0 j).symm)) hx.1.ne'
    · exact absurd (hβi j (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one)
        (h.trans (hβ1 j).symm)) hx.2.ne
  -- the pieces in barycentric coordinates
  let y : Fin (Q.n + 1) → C(Unit × unitInterval, stdSimplex ℝ (Fin 3)) := fun j =>
    ⟨fun p => ⟨coord (β j p.2), forall_coord_nonneg_iff.2 (hcb j _ p.2.2), by
      rw [Fin.sum_univ_three]; exact coord_sum _⟩,
      (continuous_coord.comp (continuousOn_iff_continuous_domRestrict.1 (hβc j) |>.comp
        continuous_snd)).subtype_mk _⟩
  have hy0 : ∀ j, (y j ((), 0)).1 = coord (Q.start j) := fun j => congrArg coord (hβ0 j)
  have hy1 : ∀ j, (y j ((), 1)).1 = coord (Q.finish j) := fun j => congrArg coord (hβ1 j)
  have hexit : ∀ j : Fin Q.n, ∃ u : ℝ, 0 < u ∧ u < 1 ∧ Q.finish j = sideArc (c.exit j) u ∧
      Q.start (j + 1) = sideArc (c.entry j) (1 - u) := fun j => hlink j j.2
  obtain ⟨H, hH⟩ := exists_recordedArcs (side := R.triangulation.side) (U := Unit) (face := c.face)
    (exit := c.exit) (entry := c.entry) y
    (fun _ => by
      obtain ⟨i, hi⟩ := Q.start_mem
      refine ⟨i, ?_⟩
      rw [hy0, Fin.val_zero, ← hi, coord_corner, if_pos rfl])
    (fun _ => by
      obtain ⟨i, hi⟩ := Q.finish_mem
      refine ⟨i, ?_⟩
      rw [hy1, Fin.val_last, ← hi, coord_corner, if_pos rfl])
    (fun _ j => by
      obtain ⟨u, -, -, h1, h2⟩ := hexit j
      rw [hy1, hy0, Fin.val_castSucc, Fin.val_succ, h1, h2, coord_sideArc, coord_sideArc]
      exact ⟨sideAt_add_two _ _, sideAt_add_two _ _⟩)
    (fun _ j k h0 h1 => by
      rw [hy0] at h0
      rw [hy1] at h1
      have hj := Nat.le_of_lt_succ j.2
      exact (hret j hj ⟨k + 1,
        mem_image_sideArc (mem_closedBall_zero_iff.2 (Q.norm_start hj).le) h0,
        mem_image_sideArc (mem_closedBall_zero_iff.2 (Q.norm_finish hj).le) h1⟩).elim)
    (fun _ j s h0 h1 => forall_coord_pos_iff.2 (hball j s
      ⟨lt_of_le_of_ne s.2.1 fun e => h0 (Subtype.ext e.symm),
        lt_of_le_of_ne s.2.2 fun e => h1 (Subtype.ext e)⟩))
    (fun _ j => by
      have h1 := coord_mem_idealTriangle
        (mem_closedBall_zero_iff.2 (Q.norm_finish j.2.le).le) (Q.finish_mem_sphere_diff j.2).2
      have h0 := coord_mem_idealTriangle
        (mem_closedBall_zero_iff.2 (Q.norm_start j.2).le)
        (Q.start_mem_sphere_diff (Nat.succ_ne_zero j) j.2).2
      have e := Q.discMap_start_succ j.2
      rw [discMap_eq h1, discMap_eq h0, hface _ (Nat.succ_lt_succ j.2),
        hface _ (Nat.lt_succ_of_lt j.2)] at e
      refine ⟨by rwa [hy1], by rwa [hy0], ?_⟩
      simp only [hy1, hy0]
      exact R.triangulation.toHomeomorph.injective (Subtype.ext e.symm))
  -- the points of the curve
  have hpt : ∀ (j : Fin (Q.n + 1)) (s : unitInterval)
      (h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) ((Q.n : ℕ) + 1)),
      (R.triangulation.toHomeomorph (H () ⟨(j : ℕ) + s, h⟩)).1 =
        discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (β j s) := fun j s h => by
    obtain ⟨hx, e⟩ := (hH ()).2 j s h
    rw [e, discMap_eq (z := β j s) hx, hface j j.2]
    rfl
  refine ⟨H (), (hH ()).1, fun t t' e => ?_, Q.carrier, hQ, Subset.antisymm ?_ ?_⟩
  · have hrep : ∀ t : Ioo (0 : ℝ) ((Q.n : ℕ) + 1), ∃ (j : Fin (Q.n + 1)) (s : ℝ),
        t.1 = (j : ℕ) + s ∧ (s ∈ Ioo (0 : ℝ) 1 ∨ s = 1 ∧ (j : ℕ) < Q.n) ∧
        (R.triangulation.toHomeomorph (H () t)).1 =
          discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (β j s) := fun t => by
      obtain ⟨j, s, h, rfl⟩ := exists_piece_time t
      rcases eq_or_lt_of_le s.2.1 with h0 | h0
      · obtain ⟨i, rfl⟩ : ∃ i : Fin Q.n, i.succ = j := Fin.exists_succ_eq.2 fun hj => by
          rw [hj, ← h0] at h
          simp at h
        refine ⟨i.castSucc, 1, by simp [← h0], Or.inr ⟨rfl, i.2⟩, (hpt _ s h).trans ?_⟩
        rw [← h0, hβ0, hβ1]
        exact Q.discMap_start_succ i.2
      · refine ⟨j, s, rfl, (lt_or_eq_of_le s.2.2).imp (fun h1 => ⟨h0, h1⟩) fun h1 => ⟨h1, ?_⟩,
          hpt j s h⟩
        have h2 := h.2
        rw [h1, add_lt_add_iff_right] at h2
        exact_mod_cast h2
    obtain ⟨j, s, ht, hs, hz⟩ := hrep t
    obtain ⟨j', s', ht', hs', hz'⟩ := hrep t'
    have e1 := hz.symm.trans ((congrArg (fun x => (R.triangulation.toHomeomorph x).1) e).trans hz')
    -- the inner points of the pieces are no crossings
    have hne : ∀ (j i : Fin (Q.n + 1)) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
        discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (β j s) ≠
          discMap R.triangulation (Q.face i) (β i 1) := fun j i s hs e => by
      have h1 := hball j s hs
      rw [(eq_of_discMap_eq_of_mem_ball hM h1 (hcb i 1 ⟨zero_le_one, le_rfl⟩) e).2, hβ1,
        mem_ball_zero_iff, Q.norm_finish (Nat.le_of_lt_succ i.2)] at h1
      exact lt_irrefl _ h1
    rcases hs with hs | ⟨rfl, hj⟩ <;> rcases hs' with hs' | ⟨rfl, hj'⟩
    · obtain ⟨hf, hb⟩ := eq_of_discMap_eq_of_mem_ball hM (hball j s hs)
        (ball_subset_closedBall (hball j' s' hs')) e1
      obtain rfl : j = j' := by
        by_contra hjj
        have h1 := Q.inter_subset j (Nat.le_of_lt_succ j.2) j' (Nat.le_of_lt_succ j'.2)
          (fun h => hjj (Fin.ext h)) hf
          ⟨hβim j ▸ mem_image_of_mem (β j) (Ioo_subset_Icc_self hs),
            hb ▸ hβim j' ▸ mem_image_of_mem (β j') (Ioo_subset_Icc_self hs')⟩
        exact (mem_ball_zero_iff.1 (hball j s hs)).ne (mem_sphere_zero_iff_norm.1 h1)
      rw [Subtype.ext_iff, ht, ht', hβi j (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') hb]
    · exact absurd e1 (hne j j' s hs)
    · exact absurd e1.symm (hne j' j s' hs')
    · rw [hβ1, hβ1] at e1
      rw [Subtype.ext_iff, ht, ht', Q.crossing_injective j hj j' hj' e1]
  · rintro _ ⟨t, rfl⟩
    obtain ⟨j, s, h, rfl⟩ := exists_piece_time t
    refine ⟨?_, (R.triangulation.toHomeomorph _).2⟩
    simp only [hpt]
    exact mem_iUnion₂.2 ⟨j, Nat.le_of_lt_succ j.2, _, hβim j ▸ mem_image_of_mem _ s.2, rfl⟩
  · rintro x ⟨hx, hxM⟩
    obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨j, rfl⟩ : ∃ j : Fin (Q.n + 1), (j : ℕ) = i := ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (hβim j).symm ▸ hz
    have hc : β j s ∉ range corner := fun hc => hxM ((discMap_mem_iff hM (hcb j s hs)).2 hc)
    have hj : ((j : ℕ) : ℝ) ≤ Q.n := Nat.cast_le.2 hi
    have hmem : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) ((Q.n : ℕ) + 1) := by
      refine ⟨lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hs.1) fun e => hc ?_,
        lt_of_le_of_ne (add_le_add hj hs.2) fun e => hc ?_⟩
      · have h0 := (add_eq_zero_iff_of_nonneg (Nat.cast_nonneg (j : ℕ)) hs.1).1 e.symm
        rw [h0.2, hβ0, Nat.cast_eq_zero.1 h0.1]
        exact Q.start_mem
      · rw [show s = 1 by linarith [hs.2], hβ1,
          show (j : ℕ) = Q.n from Nat.cast_injective (R := ℝ) (by linarith [hs.2])]
        exact Q.finish_mem
    exact ⟨_, hpt j ⟨s, hs⟩ hmem⟩

end MarkedSurface
