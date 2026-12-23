import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ChainTimes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CornerDirections
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermTarget
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ImageParity

/-!
# The marks of the second reading

Along a component the visits of the other diagram cut a period of the schedule into intervals,
one for each edge of its link. Each of the first intervals holds one letter, and the last one,
which runs around to the first visit, holds as many endpoints as the degree, with letters
between, or one letter if the degree vanishes. At an over end the parity of the moved cells below
the link is that of the cells before the motion, zero.

## Main definitions

* `Canon.Flyping.GermSchedule.visitEnd`: the right end of the interval from a visit.

## Main results

* `Canon.Flyping.FrameCells.nonempty_trace_of_schedules`: the trace from the marks.
* `Canon.Flyping.FrameCells.IsImage.eventually_parity_start`: the parity at the over ends.
* `Canon.Flyping.FrameCells.meetsOnlyIn_space`, `Canon.Flyping.FrameCells.meetsInRay_space_white`,
  `Canon.Flyping.FrameCells.meetsInRay_space_black`: the germs of a fixed surface from those of
  the moved white and black ones.
-/

noncomputable section

namespace Canon.Flyping

open Finset TriangleSurface PLDisc Filter Topology
open scoped NNReal

/-- The next visit after visit `l`, the last one being followed by the first one of the next
period. -/
def GermSchedule.visitEnd (S : GermSchedule) (l : ℕ) : ℝ :=
  if l < S.lastVisit then S.z (l + 1) else S.z 0 + 1

/-- The interval from a visit to the next is proper. -/
theorem GermSchedule.z_lt_visitEnd (S : GermSchedule) {l : ℕ} (hl : l ≤ S.lastVisit) :
    S.z l < S.visitEnd l := by
  unfold visitEnd
  split_ifs with h
  · exact S.z_lt l h
  · have h1 := S.z_mem hl
    have h2 := S.z_mem (Nat.zero_le S.lastVisit)
    linarith [h1.2, h2.1, S.twistStart_lt, S.twistEnd_lt, S.close_lt_one]

/-- The interval from a visit to the next is at most a period. -/
theorem GermSchedule.visitEnd_le (S : GermSchedule) {l : ℕ} (hl : l ≤ S.lastVisit) :
    S.visitEnd l ≤ S.z l + 1 := by
  unfold visitEnd
  split_ifs with h
  · linarith [(S.z_mem (show l + 1 ≤ S.lastVisit from h)).2, (S.z_mem hl).1, S.twistStart_lt,
      S.twistEnd_lt, S.close_lt_one]
  · linarith [S.z_le (Nat.zero_le l) hl]

/-- A ray is the only new meeting with a further set that is met in `P` only. -/
theorem MeetsInRay.union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M W W' side P : Set E} {x : E} (h : MeetsInRay M W side P x) (h' : MeetsOnlyIn M W' P x) :
    MeetsInRay M (W ∪ W') side P x := by
  obtain ⟨u, hu, hnear⟩ := h
  exact ⟨u, hu, (hnear.and h').mono fun y hy hM hW => hW.elim (hy.1 hM) fun h => .inl (hy.2 hM h)⟩

namespace FrameCells

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (S : FrameCells F E)

/-- The white cells as a side near an inner point of an edge are those of the face beside it. -/
theorem meetsInRay_white_under (hred : F.IsReduced) {k : C × Bool} {x : E}
    (hx : ∃ t ∈ Set.Ioo (0 : ℝ) (S.linkLength k),
      chainPoint (S.link k) (S.linkLength k) t = x) {M W P : Set E}
    (h : MeetsInRay M W (⋃ s ∈ S.whiteTriangles, convexHull ℝ (s : Set E)) P x) :
    MeetsInRay M W (⋃ s ∈ S.white (F.under k), convexHull ℝ (s : Set E)) P x := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact h.mono (Eventually.of_forall fun y => id)
    ((S.eventually_mem_white_iff hred ht).mono fun y hy => hy.1)

/-- The black cells as a side near an inner point of an edge are those of the face beside it. -/
theorem meetsInRay_black (hred : F.IsReduced) {k : C × Bool} {x : E}
    (hx : ∃ t ∈ Set.Ioo (0 : ℝ) (S.linkLength k),
      chainPoint (S.link k) (S.linkLength k) t = x) {M W P : Set E}
    (h : MeetsInRay M W {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)} P x) :
    MeetsInRay M W (⋃ s ∈ S.black k, convexHull ℝ (s : Set E)) P x := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact h.mono (Eventually.of_forall fun y => id)
    ((S.eventually_mem_black_iff hred ht).mono fun y hy hys =>
      let ⟨s, hs, hmem⟩ := hy.1 hys
      Set.mem_biUnion hs hmem)

open Classical in
/-- **The trace from the marks of schedules.** Each edge of the link is swept in the interval
from a visit to the next. The surface meets the cells in a ray at one time in each of the first
intervals, into the black cells, and at increasing times in the last one, into white and black
cells in turn, white first, or black once if the degree vanishes, and elsewhere in the link
only. -/
theorem nonempty_trace_of_schedules (hred : F.IsReduced) {T : Finset (Finset E)}
    (hT : IsEmbedded T id) (hbd : (⋃ e ∈ boundary T, convexHull ℝ (e : Set E)) = S.linkSet)
    (hvert : ∀ k, S.link k 0 ∈ vertices (boundary T) ∧
      S.link k (S.linkLength k) ∈ vertices (boundary T))
    {ι : Type*} (σ : ι → GermSchedule) (γ : ι → ℝ → E) (hγ : ∀ i, Continuous (γ i))
    (place : C × Bool → Σ i, Fin ((σ i).lastVisit + 1)) (hplace : Function.Surjective place)
    (hsweep : ∀ k, Set.InjOn (γ (place k).1) (Set.Icc ((σ (place k).1).z ((place k).2 : ℕ))
        ((σ (place k).1).visitEnd ((place k).2 : ℕ))) ∧
      γ (place k).1 '' Set.Icc ((σ (place k).1).z ((place k).2 : ℕ))
          ((σ (place k).1).visitEnd ((place k).2 : ℕ)) =
        ⋃ e ∈ chainEdges (S.link k) (S.linkLength k), convexHull ℝ (e : Set E))
    (visitMark twistMark : ι → ℕ → ℝ)
    (hvisit : ∀ i, ∀ l < (σ i).lastVisit,
      visitMark i l ∈ Set.Ioo ((σ i).z l) ((σ i).z (l + 1)))
    (htwist : ∀ i, ∀ m < (σ i).twistSteps,
      twistMark i m ∈ Set.Ioo ((σ i).z (σ i).lastVisit) ((σ i).z 0 + 1))
    (htwist_mono : ∀ i, StrictMonoOn (twistMark i) (Set.Iio (σ i).twistSteps))
    (hvisit_ray : ∀ i, ∀ l < (σ i).lastVisit, γ i (visitMark i l) ∈ vertices (boundary T) ∧
      MeetsInRay (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space
        {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)} S.linkSet
        (γ i (visitMark i l)))
    (htwist_ray : ∀ i, ∀ m < (σ i).twistSteps, γ i (twistMark i m) ∈ vertices (boundary T) ∧
      MeetsInRay (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space
        (if Odd m ∨ (σ i).degree = 0 then {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)}
          else ⋃ s ∈ S.whiteTriangles, convexHull ℝ (s : Set E)) S.linkSet
        (γ i (twistMark i m)))
    (hplain : ∀ x ∈ S.linkSet, (∀ i, ∀ l < (σ i).lastVisit, γ i (visitMark i l) ≠ x) →
      (∀ i, ∀ m < (σ i).twistSteps, γ i (twistMark i m) ≠ x) →
      MeetsOnlyIn (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space S.linkSet x)
    (hstart : ∀ k, ∀ᶠ y in 𝓝 (S.link k 0), y ∈ (⋃ t ∈ T, convexHull ℝ (t : Set E)) →
      y ∉ S.space → S.parity y = 0)
    (M : Marks F) (hband : ∀ c, M.band c = false)
    (hn : M.numEnds = fun k => if ((place k).2 : ℕ) = (σ (place k).1).lastVisit
      then (σ (place k).1).degree else 0) :
    Nonempty (S.Trace T M) := by
  let endTime : M.Endpoint → ℝ := fun p => twistMark (place p.1).1 (2 * p.2)
  let letterTime : M.Letter → ℝ := fun q =>
    if ((place q.1).2 : ℕ) < (σ (place q.1).1).lastVisit then
      visitMark (place q.1).1 ((place q.1).2 : ℕ)
    else if (σ (place q.1).1).degree = 0 then twistMark (place q.1).1 0
      else twistMark (place q.1).1 (2 * q.2 + 1)
  have hsteps : ∀ i, (σ i).twistSteps = if (σ i).degree = 0 then 1 else 2 * (σ i).degree - 1 :=
    fun i => by
      simp only [GermSchedule.twistSteps]
      split_ifs <;> omega
  have hle : ∀ k, ((place k).2 : ℕ) ≤ (σ (place k).1).lastVisit := fun k =>
    Nat.lt_succ_iff.1 (place k).2.isLt
  have hletters : ∀ e, M.numLetters e = if M.numEnds e = 0 then 1 else M.numEnds e - 1 :=
    fun e => by simp [Marks.numLetters, Marks.listLength, hband]
  -- endpoints are on last intervals
  have hlastEnd : ∀ p : M.Endpoint, ((place p.1).2 : ℕ) = (σ (place p.1).1).lastVisit ∧
      2 * (p.2 : ℕ) < (σ (place p.1).1).twistSteps ∧ 0 < (σ (place p.1).1).degree := by
    intro p
    have h := p.2.isLt
    simp only [hn] at h
    split_ifs at h with hl
    · refine ⟨hl, ?_, by omega⟩
      rw [hsteps, if_neg (by omega)]
      omega
    · omega
  have hletter_cases : ∀ q : M.Letter,
      ((place q.1).2 : ℕ) < (σ (place q.1).1).lastVisit ∨
      ((place q.1).2 : ℕ) = (σ (place q.1).1).lastVisit ∧ ((σ (place q.1).1).degree = 0 ∨
        (σ (place q.1).1).degree ≠ 0 ∧ 2 * (q.2 : ℕ) + 1 < (σ (place q.1).1).twistSteps) := by
    intro q
    rcases (hle q.1).lt_or_eq with h | h
    · exact .inl h
    refine .inr ⟨h, ?_⟩
    by_cases hd : (σ (place q.1).1).degree = 0
    · exact .inl hd
    · refine .inr ⟨hd, ?_⟩
      have hq := q.2.isLt
      simp only [hletters, hn, if_pos h, if_neg hd] at hq
      rw [hsteps, if_neg hd]
      omega
  refine S.nonempty_trace_of_times hred hT hbd hvert M hband (fun k => γ (place k).1)
    (fun k => (σ (place k).1).z ((place k).2 : ℕ))
    (fun k => (σ (place k).1).visitEnd ((place k).2 : ℕ))
    (fun k => ⟨(σ _).z_lt_visitEnd (hle k), (hγ _).continuousOn, hsweep k⟩) endTime letterTime
    (fun e a b hab => ?_) (fun e a b hab => ?_) (fun p => ?_) (fun q => ?_) (fun x hx hp hq => ?_)
    hstart
  · obtain ⟨hl, hm, hd⟩ := hlastEnd ⟨e, a⟩
    rcases hletter_cases ⟨e, b⟩ with h | ⟨-, h | ⟨-, h⟩⟩
    · exact absurd hl h.ne
    · simp only at h hd; omega
    · simp only [endTime, letterTime, hl, lt_irrefl, if_false, hd.ne']
      exact htwist_mono _ hm h (show 2 * (a : ℕ) < 2 * (b : ℕ) + 1 by omega)
  · obtain ⟨hl, hm, hd⟩ := hlastEnd ⟨e, a⟩
    rcases hletter_cases ⟨e, b⟩ with h | ⟨-, h | ⟨-, h⟩⟩
    · exact absurd hl h.ne
    · simp only at h hd; omega
    · simp only [endTime, letterTime, hl, lt_irrefl, if_false, hd.ne']
      exact htwist_mono _ h hm (show 2 * (b : ℕ) + 1 < 2 * (a : ℕ) by omega)
  · obtain ⟨hl, hm, hd⟩ := hlastEnd p
    obtain ⟨hmem, hray⟩ := htwist_ray _ _ hm
    rw [if_neg (by simp [hd.ne'])] at hray
    have hIoo : endTime p ∈ Set.Ioo ((σ (place p.1).1).z ((place p.1).2 : ℕ))
        ((σ (place p.1).1).visitEnd ((place p.1).2 : ℕ)) := by
      rw [hl, GermSchedule.visitEnd, if_neg (lt_irrefl _)]
      exact htwist _ _ hm
    obtain ⟨φ, -, hφ, hφm⟩ := S.exists_chainTime p.1 ((σ _).z_lt_visitEnd (hle p.1))
      (hγ _).continuousOn (hsweep p.1).1 (hsweep p.1).2
    exact ⟨hIoo, hmem, S.meetsInRay_white_under hred
      ⟨_, hφm _ hIoo, hφ _ (Set.Ioo_subset_Icc_self hIoo)⟩ hray⟩
  · obtain ⟨hmem, hray, hIoo⟩ : γ (place q.1).1 (letterTime q) ∈ vertices (boundary T) ∧
        MeetsInRay (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space
          {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)} S.linkSet
          (γ (place q.1).1 (letterTime q)) ∧
        letterTime q ∈ Set.Ioo ((σ (place q.1).1).z ((place q.1).2 : ℕ))
          ((σ (place q.1).1).visitEnd ((place q.1).2 : ℕ)) := by
      rcases hletter_cases q with h | ⟨h, hd | ⟨hd, hm⟩⟩
      · simp only [letterTime, if_pos h, GermSchedule.visitEnd]
        exact ⟨(hvisit_ray _ _ h).1, (hvisit_ray _ _ h).2, hvisit _ _ h⟩
      · have hm : 0 < (σ (place q.1).1).twistSteps := GermSchedule.twistSteps_pos _
        obtain ⟨hmem, hray⟩ := htwist_ray _ _ hm
        rw [if_pos (.inr hd)] at hray
        simp only [letterTime, h, lt_irrefl, if_false, hd, if_true, GermSchedule.visitEnd]
        exact ⟨hmem, hray, htwist _ _ hm⟩
      · obtain ⟨hmem, hray⟩ := htwist_ray _ _ hm
        rw [if_pos (.inl ⟨_, rfl⟩)] at hray
        simp only [letterTime, h, lt_irrefl, if_false, hd, GermSchedule.visitEnd]
        exact ⟨hmem, hray, htwist _ _ hm⟩
    obtain ⟨φ, -, hφ, hφm⟩ := S.exists_chainTime q.1 ((σ _).z_lt_visitEnd (hle q.1))
      (hγ _).continuousOn (hsweep q.1).1 (hsweep q.1).2
    exact ⟨hIoo, hmem, S.meetsInRay_black hred
      ⟨_, hφm _ hIoo, hφ _ (Set.Ioo_subset_Icc_self hIoo)⟩ hray⟩
  · refine hplain x hx (fun i l hl => ?_) fun i m hm => ?_
    · obtain ⟨k, hk⟩ := hplace ⟨i, ⟨l, by omega⟩⟩
      have h₁ : (place k).1 = i := by rw [hk]
      have h₂ : ((place k).2 : ℕ) = l := by rw [hk]
      have hnum : M.numLetters k = 1 := by
        rw [hletters, hn]
        simp [h₁, h₂, hl.ne]
      have := hq ⟨k, ⟨0, by omega⟩⟩
      simpa [letterTime, h₁, h₂, hl] using this
    · obtain ⟨k, hk⟩ := hplace ⟨i, ⟨(σ i).lastVisit, by omega⟩⟩
      have h₁ : (place k).1 = i := by rw [hk]
      have h₂ : ((place k).2 : ℕ) = (σ i).lastVisit := by rw [hk]
      have hnum : M.numEnds k = (σ i).degree := by
        rw [hn]
        simp [h₁, h₂]
      rw [hsteps] at hm
      split_ifs at hm with hd
      · have hnum' : M.numLetters k = 1 := by rw [hletters, hnum, if_pos hd]
        obtain rfl : m = 0 := by omega
        have := hq ⟨k, ⟨0, by omega⟩⟩
        simpa [letterTime, h₁, h₂, hd] using this
      · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · have := hp ⟨k, ⟨j, by omega⟩⟩
          simpa [endTime, h₁] using this
        · have hnum' : M.numLetters k = (σ i).degree - 1 := by rw [hletters, hnum, if_neg hd]
          have := hq ⟨k, ⟨j, by omega⟩⟩
          simpa [letterTime, h₁, h₂, hd] using this

/-- The cells are the white and the black ones. -/
private theorem space_subset_colours : S.space ⊆
    (⋃ s ∈ S.whiteTriangles, convexHull ℝ (s : Set E)) ∪
    {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)} := fun y hy => by
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
  rcases (S.mem_triangles t).1 ht with h | ⟨k, h⟩
  exacts [.inl (Set.mem_biUnion (mem_whiteTriangles.2 h) hyt), .inr ⟨k, t, h, hyt⟩]

variable {W P : Set E} {x : E}

/-- **A plain point of a fixed surface**: neither the white nor the black cells meet it off `P`. -/
theorem meetsOnlyIn_space
    (hw : MeetsOnlyIn (⋃ s ∈ S.whiteTriangles, convexHull ℝ (s : Set E)) W P x)
    (hb : MeetsOnlyIn {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)} W P x) :
    MeetsOnlyIn W S.space P x :=
  ((hw.symm (.of_forall fun _ => id)).union (hb.symm (.of_forall fun _ => id))).mono
    (.of_forall fun _ hy => S.space_subset_colours hy)

/-- **An endpoint on a fixed surface**: the white cells meet it in a ray on a side of it, and the
black ones do not meet it off `P`. -/
theorem meetsInRay_space_white {side : Set E}
    (hw : MeetsInRay (⋃ s ∈ S.whiteTriangles, convexHull ℝ (s : Set E)) W side P x)
    (hside : ∀ᶠ y in 𝓝 x, y ∈ side → y ∈ W)
    (hb : MeetsOnlyIn {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)} W P x) :
    MeetsInRay W S.space (⋃ s ∈ S.whiteTriangles, convexHull ℝ (s : Set E)) P x :=
  ((hw.symm hside (.of_forall fun _ => id) (.of_forall fun _ => id)).union
    (hb.symm (.of_forall fun _ => id))).mono
    (.of_forall fun _ hy => S.space_subset_colours hy) (.of_forall fun _ => id)

/-- **A letter on a fixed surface**: the black cells meet it in a ray on a side of it, and the
white ones do not meet it off `P`. -/
theorem meetsInRay_space_black {side : Set E}
    (hb : MeetsInRay {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)} W side P x)
    (hside : ∀ᶠ y in 𝓝 x, y ∈ side → y ∈ W)
    (hw : MeetsOnlyIn (⋃ s ∈ S.whiteTriangles, convexHull ℝ (s : Set E)) W P x) :
    MeetsInRay W S.space {y | ∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)} P x :=
  ((hb.symm hside (.of_forall fun _ => id) (.of_forall fun _ => id)).union
    (hw.symm (.of_forall fun _ => id))).mono
    (.of_forall fun _ hy => (S.space_subset_colours hy).symm) (.of_forall fun _ => id)

variable {S}

/-- **The parity at an over end of moved cells.** A surface on the side of the link away from the
arc starts above. -/
theorem IsImage.eventually_parity_start {S' : FrameCells F E} {Φ : E ≃ₜ E}
    (himg : IsImage Φ S S') (hfix : Set.EqOn Φ id S.linkSet) {ε : ℝ≥0}
    (hlip : LipschitzWith ε fun y => Φ y - y) (hred : F.IsReduced) (k : C × Bool)
    (G : S.CornerGerm (S.axis k.1 0)) {w : E}
    (hε : (ε : ℝ) * (‖G.height.contLinear‖ * ‖w‖ - G.height.contLinear w) <
      -G.height.contLinear w)
    (hlink : ∀ᶠ z in 𝓝 (S.axis k.1 0), z ∈ S.linkSet → G.height z = 0)
    (hfree : MeetsOnlyIn S'.space {z | G.height z ≤ 0} S.linkSet (S.axis k.1 0)) {W : Set E}
    (hW : ∀ᶠ y in 𝓝 (S.axis k.1 0), y ∈ W → G.height y ≤ 0) :
    ∀ᶠ y in 𝓝 (S'.link k 0), y ∈ W → y ∉ S'.space → S'.parity y = 0 := by
  have hxl : S.axis k.1 0 ∈ S.linkSet :=
    Set.mem_iUnion.2 ⟨k, Set.mem_biUnion (mem_image.2 ⟨0, mem_range.2 (S.linkLength_pos k), rfl⟩)
      (subset_convexHull ℝ _ (by simp [S.link_zero]))⟩
  have hx : Φ (S.axis k.1 0) = S.axis k.1 0 := hfix hxl
  have hw : G.height.contLinear w < 0 := by
    by_contra h
    have h' := mul_nonneg ε.coe_nonneg (sub_nonneg.2 ((le_abs_self _).trans_eq
      (Real.norm_eq_abs _).symm |>.trans (G.height.contLinear.le_opNorm w)))
    linarith
  rw [S'.link_zero, himg.axis_zero, hx]
  have h := himg.eventually_parity_eq hfix G.height_self hw hxl
    (eventually_mem_nhdsWithin.mono fun t ht =>
      G.height_self ▸ symm_add_smul_lt hlip hx hε ht)
    hlink (G.eventually_parity_over_of_height hred hlink) hfree
  exact (h.and hW).mono fun y hy hyW hys => hy.1 (hy.2 hyW) hys

end FrameCells

end Canon.Flyping
