/-
Curves cut into pieces by the edges of an ideal triangulation.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.CellMove
import Canon.Lemmas.MarkedSurface.ArcCurve.Chords
import Canon.Lemmas.MarkedSurface.ArcCurve.FaceDisc
import Canon.Lemmas.MarkedSurface.Isotopy

/-!
# Itineraries

An itinerary in an ideal triangulation of a compact surface without its marked points is a chain
of crosscuts of the closed face discs, the first beginning and the last ending at a corner, two
consecutive ones meeting at glued points of two sides.  Its carrier is the union of their images:
a curve between marked points which crosses the edges at finitely many points.

## Main definitions and results

* `MarkedSurface.Itinerary T`, `MarkedSurface.Itinerary.carrier`.
* `MarkedSurface.Itinerary.pair_ne`: no two pieces in one face have the same ends.
* `MarkedSurface.Itinerary.reverse`: the itinerary run backwards, with the same carrier.
* `MarkedSurface.Itinerary.exists_isStraight`: every itinerary is ambient isotopic to the one
  whose pieces are chords.
-/

open Set Metric Topology Surface Surface.TriangleDisc

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S} {F E : Type*}
  (T : Surface.IdealTriangulation {x : S // x ∉ M} F E)

/-- A chain of crosscuts of the closed faces from a corner to a corner, each joined to the next
at glued points of two sides, the crossing points being different. -/
structure Itinerary where
  /-- The number of crossings. -/
  n : ℕ
  /-- The faces of the pieces. -/
  face : ℕ → F
  /-- The first ends of the pieces. -/
  start : ℕ → ℂ
  /-- The last ends of the pieces. -/
  finish : ℕ → ℂ
  /-- The pieces. -/
  arc : ℕ → Set ℂ
  isArc : ∀ i ≤ n, Jordan.IsArc (arc i) (start i) (finish i)
  subset_disc : ∀ i ≤ n, arc i ⊆ ball (0 : ℂ) 1 ∪ {start i, finish i}
  start_mem : start 0 ∈ range corner
  finish_mem : finish n ∈ range corner
  exists_link : ∀ i < n, ∃ (k l : Fin 3) (t : ℝ), 0 < t ∧ t < 1 ∧
    (face i, k) ≠ (face (i + 1), l) ∧ T.side (face i) k = T.side (face (i + 1)) l ∧
    finish i = sideArc k t ∧ start (i + 1) = sideArc l (1 - t)
  inter_subset : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → face i = face j → arc i ∩ arc j ⊆ sphere (0 : ℂ) 1
  crossing_injective : ∀ i < n, ∀ j < n,
    discMap T (face i) (finish i) = discMap T (face j) (finish j) → i = j

variable {T}

namespace Itinerary

/-- The curve run through by the pieces. -/
noncomputable def carrier (P : Itinerary T) : Set S :=
  ⋃ i ≤ P.n, discMap T (P.face i) '' P.arc i

/-- The pieces are chords. -/
def IsStraight (P : Itinerary T) : Prop :=
  ∀ i ≤ P.n, P.arc i = segment ℝ (P.start i) (P.finish i)

variable (P : Itinerary T)

/-- A last end other than the very last is no corner and lies on the circle. -/
theorem finish_mem_sphere_diff {i : ℕ} (hi : i < P.n) :
    ‖P.finish i‖ = 1 ∧ P.finish i ∉ range corner := by
  obtain ⟨k, l, t, h0, h1, -, -, hk, -⟩ := P.exists_link i hi
  rw [hk]
  exact ⟨mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere k ⟨h0.le, h1.le⟩),
    sideArc_notMem_range_corner k h0 h1⟩

/-- A first end other than the very first is no corner and lies on the circle. -/
theorem start_mem_sphere_diff {i : ℕ} (h0 : i ≠ 0) (hi : i ≤ P.n) :
    ‖P.start i‖ = 1 ∧ P.start i ∉ range corner := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨k, l, t, ht0, ht1, -, -, -, hl⟩ := P.exists_link j hi
  rw [hl]
  exact ⟨mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere l ⟨by linarith, by linarith⟩),
    sideArc_notMem_range_corner l (by linarith) (by linarith)⟩

/-- The first ends lie on the circle. -/
theorem norm_start {i : ℕ} (hi : i ≤ P.n) : ‖P.start i‖ = 1 := by
  rcases eq_or_ne i 0 with rfl | h
  · obtain ⟨j, hj⟩ := P.start_mem
    rw [← hj, norm_corner]
  · exact (P.start_mem_sphere_diff h hi).1

/-- The last ends lie on the circle. -/
theorem norm_finish {i : ℕ} (hi : i ≤ P.n) : ‖P.finish i‖ = 1 := by
  rcases eq_or_lt_of_le hi with rfl | h
  · obtain ⟨j, hj⟩ := P.finish_mem
    rw [← hj, norm_corner]
  · exact (P.finish_mem_sphere_diff h).1

/-- The pieces lie in the closed disc. -/
theorem arc_subset_closedBall {i : ℕ} (hi : i ≤ P.n) : P.arc i ⊆ closedBall (0 : ℂ) 1 :=
  (P.subset_disc i hi).trans (union_subset ball_subset_closedBall
    (insert_subset_iff.2 ⟨mem_closedBall_zero_iff.2 (P.norm_start hi).le,
      singleton_subset_iff.2 (mem_closedBall_zero_iff.2 (P.norm_finish hi).le)⟩))

/-- Consecutive pieces meet. -/
theorem discMap_start_succ {i : ℕ} (hi : i < P.n) :
    discMap T (P.face (i + 1)) (P.start (i + 1)) = discMap T (P.face i) (P.finish i) := by
  obtain ⟨k, l, t, h0, h1, hne, hs, hk, hl⟩ := P.exists_link i hi
  rw [hk, hl]
  exact ((discMap_sideArc_eq_iff h0 h1 (by linarith) (by linarith)).2 (Or.inr ⟨hne, hs, rfl⟩)).symm

/-- Two pieces in one face have different last ends, corners apart. -/
theorem eq_of_finish_eq {i j : ℕ} (hi : i < P.n) (hj : j ≤ P.n) (hf : P.face i = P.face j)
    (h : P.finish i = P.finish j) : i = j := by
  rcases eq_or_lt_of_le hj with rfl | hj'
  · exact absurd (h ▸ P.finish_mem) (P.finish_mem_sphere_diff hi).2
  · exact P.crossing_injective i hi j hj' (by rw [hf, h])

/-- Two pieces in one face have different first ends, corners apart. -/
theorem eq_of_start_eq {i j : ℕ} (h0 : i ≠ 0) (hi : i ≤ P.n) (hj : j ≤ P.n)
    (hf : P.face i = P.face j) (h : P.start i = P.start j) : i = j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd (h ▸ P.start_mem) (P.start_mem_sphere_diff h0 hi).2
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  rw [P.crossing_injective a hi b hj]
  rw [← P.discMap_start_succ hi, ← P.discMap_start_succ hj]
  exact congrArg₂ (discMap T) hf h

/-- In one face a last end other than the very last is no first end. -/
theorem finish_ne_start {i j : ℕ} (hi : i < P.n) (hj : j ≤ P.n) (hf : P.face i = P.face j) :
    P.finish i ≠ P.start j := by
  intro h
  rcases eq_or_ne j 0 with rfl | hj0
  · exact (P.finish_mem_sphere_diff hi).2 (h ▸ P.start_mem)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hib : i = b := P.crossing_injective i hi b hj (by
    rw [← P.discMap_start_succ hj]
    exact congrArg₂ (discMap T) hf h)
  subst hib
  obtain ⟨k, l, t, h0, h1, hne, -, hk, hl⟩ := P.exists_link i hi
  rw [hk, hl] at h
  obtain ⟨rfl, -⟩ := sideArc_eq_sideArc h0 h1 h
  exact hne (by rw [hf])

/-- No two pieces in one face have the same pair of ends. -/
theorem pair_ne {i j : ℕ} (hi : i ≤ P.n) (hj : j ≤ P.n) (hij : i ≠ j) (hf : P.face i = P.face j) :
    ({P.start i, P.finish i} : Set ℂ) ≠ {P.start j, P.finish j} := by
  intro h
  rcases eq_or_ne i 0 with rfl | hi0
  · -- the first piece has a last end on a side
    have h1 : 0 < P.n := by omega
    have hm : P.finish 0 ∈ ({P.start j, P.finish j} : Set ℂ) := h ▸ Or.inr rfl
    rcases hm with hm | hm
    · exact P.finish_ne_start h1 hj hf hm
    · exact hij (P.eq_of_finish_eq h1 hj hf hm)
  · have hm : P.start i ∈ ({P.start j, P.finish j} : Set ℂ) := h ▸ Or.inl rfl
    rcases hm with hm | hm
    · exact hij (P.eq_of_start_eq hi0 hi hj hf hm)
    · rcases eq_or_lt_of_le hj with rfl | hj'
      · exact (P.start_mem_sphere_diff hi0 hi).2
          (by rw [show P.start i = P.finish P.n from hm]; exact P.finish_mem)
      · exact P.finish_ne_start hj' hi hf.symm hm.symm

/-- The itinerary run backwards. -/
noncomputable def reverse : Itinerary T where
  n := P.n
  face i := P.face (P.n - i)
  start i := P.finish (P.n - i)
  finish i := P.start (P.n - i)
  arc i := P.arc (P.n - i)
  isArc i _ := (P.isArc _ (Nat.sub_le _ _)).symm
  subset_disc i _ := by
    rw [pair_comm]
    exact P.subset_disc _ (Nat.sub_le _ _)
  start_mem := by simpa using P.finish_mem
  finish_mem := by simpa using P.start_mem
  exists_link i hi := by
    obtain ⟨k, l, t, h0, h1, hne, hs, hk, hl⟩ := P.exists_link (P.n - (i + 1)) (by omega)
    rw [show P.n - (i + 1) + 1 = P.n - i by omega] at hne hs hl
    exact ⟨l, k, 1 - t, by linarith, by linarith, hne.symm, hs.symm, hl,
      by rw [hk, sub_sub_cancel]⟩
  inter_subset i hi j hj hij hf :=
    P.inter_subset _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) (by omega) hf
  crossing_injective i hi j hj h := by
    have e : ∀ a, a < P.n → discMap T (P.face (P.n - a)) (P.start (P.n - a)) =
        discMap T (P.face (P.n - (a + 1))) (P.finish (P.n - (a + 1))) := fun a ha => by
      rw [show P.n - a = P.n - (a + 1) + 1 by omega]
      exact P.discMap_start_succ (by omega)
    rw [e i hi, e j hj] at h
    have := P.crossing_injective _ (by omega) _ (by omega) h
    omega

/-- Running backwards does not change the curve. -/
theorem carrier_reverse : P.reverse.carrier = P.carrier := by
  ext x
  simp only [carrier, reverse, mem_iUnion, exists_prop]
  refine ⟨fun ⟨i, _, hx⟩ => ⟨P.n - i, Nat.sub_le _ _, hx⟩, fun ⟨i, hi, hx⟩ => ⟨P.n - i, ?_, ?_⟩⟩
  · exact Nat.sub_le _ _
  · rwa [show P.n - (P.n - i) = i by omega]

/-- A straight itinerary stays straight backwards. -/
theorem isStraight_reverse {P : Itinerary T} (h : P.IsStraight) : P.reverse.IsStraight :=
  fun _ _ => (h _ (Nat.sub_le _ _)).trans (segment_symm ℝ _ _)

variable [CompactSpace S] [T2Space S]

/-- **Straightening an itinerary.**  The curve of an itinerary is ambient isotopic to the curve of
the itinerary with the same faces and ends whose pieces are chords. -/
theorem exists_isStraight (hM : M.Finite) :
    ∃ Q : Itinerary T, Q.n = P.n ∧ Q.face = P.face ∧ Q.start = P.start ∧ Q.finish = P.finish ∧
      Q.IsStraight ∧ AmbientIsotopic M P.carrier Q.carrier := by
  classical
  suffices key : ∀ s : Finset F, ∃ Q : Itinerary T, Q.n = P.n ∧ Q.face = P.face ∧
      Q.start = P.start ∧ Q.finish = P.finish ∧ AmbientIsotopic M P.carrier Q.carrier ∧
      ∀ i ≤ P.n, P.face i ∈ s → Q.arc i = segment ℝ (P.start i) (P.finish i) by
    obtain ⟨Q, hn, hf, hs, he, hiso, hseg⟩ := key ((Finset.range (P.n + 1)).image P.face)
    refine ⟨Q, hn, hf, hs, he, fun i hi => ?_, hiso⟩
    rw [hs, he]
    exact hseg i (hn ▸ hi)
      (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le (hn ▸ hi)), rfl⟩)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨P, rfl, rfl, rfl, rfl, exists_isotopy_refl M _,
      fun i _ hi => absurd hi (Finset.notMem_empty _)⟩
  | @insert f s _ ih =>
    obtain ⟨Q, hn, hf, hs, he, hiso, hseg⟩ := ih
    obtain ⟨H, hH, hHseg⟩ := exists_homeomorph_chords
      ((Finset.range (Q.n + 1)).filter fun i => Q.face i = f) Q.arc Q.start Q.finish
      (fun i hi => Q.isArc i (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)))
      (fun i hi =>
        Q.subset_disc i (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)))
      (fun i hi =>
        Q.norm_start (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)))
      (fun i hi =>
        Q.norm_finish (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)))
      (fun i hi j hj hij => Q.inter_subset i
        (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)) j
        (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)) hij
        ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm))
      (fun i hi j hj hij => Q.pair_ne
        (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hi).1))
        (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)) hij
        ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm))
    have hballne : ∀ g (w : ℂ), w ∈ closedBall (0 : ℂ) 1 →
        discMap T g w ∈ discMap T f '' ball (0 : ℂ) 1 → g = f := by
      rintro g w hw ⟨z, hz, e⟩
      exact (eq_of_discMap_eq_of_mem_ball hM hz hw e).1.symm
    have hdis : Disjoint (discMap T f '' ball (0 : ℂ) 1) (discMap T f '' sphere (0 : ℂ) 1) := by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      obtain ⟨-, rfl⟩ := eq_of_discMap_eq_of_mem_ball hM hz (sphere_subset_closedBall hw) e.symm
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw] at hz
      exact lt_irrefl _ hz
    have hdisM : Disjoint (discMap T f '' ball (0 : ℂ) 1) M := by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hm
      obtain ⟨i, rfl⟩ := (discMap_mem_iff hM (ball_subset_closedBall hz)).1 hm
      rw [mem_ball_zero_iff, norm_corner] at hz
      exact lt_irrefl _ hz
    obtain ⟨h, hψ, hoff, hhiso⟩ := exists_homeomorph_cellMove (continuousOn_discMap hM f)
      (fun z hz w hw e => (eq_of_discMap_eq_of_mem_ball hM hz (ball_subset_closedBall hw) e).2)
      (isOpen_image_discMap hM f isOpen_ball subset_rfl) hdis hdisM H hH
    have hHfix : ∀ z : ℂ, ‖z‖ = 1 → H z = z := fun z hz => hH z hz.ge
    let R : Itinerary T :=
      { n := Q.n
        face := Q.face
        start := Q.start
        finish := Q.finish
        arc := fun i => if Q.face i = f then H '' Q.arc i else Q.arc i
        isArc := fun i hi => by
          split_ifs
          · obtain ⟨γ, hγc, hγi, hγL, hγ0, hγ1⟩ := Q.isArc i hi
            exact ⟨H ∘ γ, H.continuous.comp_continuousOn hγc, H.injective.comp_injOn hγi,
              by rw [image_comp, hγL], by simp [hγ0, hHfix _ (Q.norm_start hi)],
              by simp [hγ1, hHfix _ (Q.norm_finish hi)]⟩
          · exact Q.isArc i hi
        subset_disc := fun i hi => by
          split_ifs
          · rintro _ ⟨z, hz, rfl⟩
            rcases Q.subset_disc i hi hz with hzb | rfl | rfl
            · exact Or.inl ((mapsTo_of_forall_eq H hH).2 hzb)
            · exact Or.inr (Or.inl (hHfix _ (Q.norm_start hi)))
            · exact Or.inr (Or.inr (hHfix _ (Q.norm_finish hi)))
          · exact Q.subset_disc i hi
        start_mem := Q.start_mem
        finish_mem := Q.finish_mem
        exists_link := Q.exists_link
        inter_subset := fun i hi j hj hij hfij => by
          split_ifs with h1 h2 h2
          · rw [← image_inter H.injective]
            rintro _ ⟨z, hz, rfl⟩
            have hz1 := Q.inter_subset i hi j hj hij hfij hz
            rwa [hHfix z (mem_sphere_zero_iff_norm.1 hz1)]
          · exact absurd (hfij ▸ h1) h2
          · exact absurd (hfij ▸ h2) h1
          · exact Q.inter_subset i hi j hj hij hfij
        crossing_injective := Q.crossing_injective }
    have himg : h '' Q.carrier = R.carrier := by
      simp only [carrier, image_iUnion]
      refine iUnion₂_congr fun i hi => ?_
      show h '' (discMap T (Q.face i) '' Q.arc i) =
        discMap T (Q.face i) '' (if Q.face i = f then H '' Q.arc i else Q.arc i)
      rw [image_image]
      split_ifs with hfi
      · rw [image_image, hfi]
        exact image_congr fun z hz => hψ z (Q.arc_subset_closedBall hi hz)
      · exact image_congr fun z hz =>
          hoff _ fun hb => hfi (hballne _ z (Q.arc_subset_closedBall hi hz) hb)
    refine ⟨R, hn, hf, hs, he, exists_isotopy_trans hiso (himg ▸ hhiso Q.carrier),
      fun i hi hif => ?_⟩
    show (if Q.face i = f then H '' Q.arc i else Q.arc i) = _
    rw [hf]
    split_ifs with hfi
    · rw [hHseg i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hn ▸ hi)),
        hf ▸ hfi⟩), hs, he]
    · exact hseg i hi ((Finset.mem_insert.1 hif).resolve_left hfi)

end Itinerary

end MarkedSurface
