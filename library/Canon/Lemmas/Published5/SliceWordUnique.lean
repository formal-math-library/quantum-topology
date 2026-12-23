/-
A diagram of a coloured ribbon graph reads as at most one word of slices.
-/
import Canon.Published5.SliceWord

/-!
# A drawing determines its word

Two readings of a figure in slices (`Published5.IsSliceWord`) are compared from below.  Between two
heights without an elementary piece the strands are determined by the figure, because they are in
order over every height.  Therefore the elementary pieces of the lowest slices of the two readings
begin at the same height, and the rows below and above them and their position in these rows are
the same.

## Main results

* `Published5.SliceWith.eq`: two slices with the same lower level are equal.
* `Published5.IsSliceWord.isSliceStack`: a figure that reads as a word is a stack of parallel
  strands and of the slices of the word.
* `Published5.IsSliceWord.unique`: a figure reads as at most one word between two heights.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB Autonomous.WordCat

universe v u

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {F : Figure C}

namespace LevelStrand

/-- The places and the labels of strands over the height `h`. -/
def rowAt (L : List (LevelStrand C)) (h : ℝ) : List ((ℝ × ℝ) × (ribbonSig C).Label) :=
  L.map fun a => (a.place h, a.label)

/-- The part of a strand that lies between two heights. -/
def clip (s t : ℝ) (a : LevelStrand C) : LevelStrand C :=
  ⟨max a.lo s, min a.hi t, a.place, a.label⟩

/-- The part of a strand between two heights has its heights among those of the strand. -/
theorem Icc_clip_subset (s t : ℝ) (a : LevelStrand C) :
    Icc (a.clip s t).lo (a.clip s t).hi ⊆ Icc a.lo a.hi :=
  Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)

/-- A point of a strand lies on the part of the strand between two heights if its height does. -/
theorem Carries.clip {a : LevelStrand C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (h : a.Carries z) {s t : ℝ} (hz : z.1.2.2 ∈ Icc s t) : (a.clip s t).Carries z :=
  ⟨⟨max_le h.1.1 hz.1, le_min h.1.2 hz.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, fun h' => h.2.2.2.2
    ⟨(le_max_left _ _).trans_lt h'.1, h'.2.trans_le (min_le_left _ _)⟩⟩

/-- The parts of two strands between two heights are in the same order as the strands. -/
theorem LeftOf.clip {a b : LevelStrand C} (h : a.LeftOf b) (s t : ℝ) :
    (a.clip s t).LeftOf (b.clip s t) := fun x hx =>
  h x ⟨Icc_clip_subset s t a hx.1, Icc_clip_subset s t b hx.2⟩

end LevelStrand

open LevelStrand

/-- A box is a crossing or a coupon. -/
theorem RibbonBox.cases {motive : RibbonBox C → Prop}
    (crossing : ∀ front a b, motive (.crossing front a b))
    (coupon : ∀ X Y f, motive (.coupon X Y f)) (x : RibbonBox C) : motive x :=
  match x with
  | .crossing front a b => crossing front a b
  | .coupon X Y f => coupon X Y f

/-- A vector that is not horizontal has one sign. -/
theorem eq_of_outward_mul_pos {b b' : Bool} {x : ℝ} (h : 0 < outward b * x)
    (h' : 0 < outward b' * x) : b = b' := by
  cases b <;> cases b' <;> simp only [outward, if_true, Bool.false_eq_true, if_false] at h h' ⊢ <;>
    linarith

/-- Parallel strands are in order over every height. -/
theorem AreParallel.sorted {L : List (LevelStrand C)} {s t : ℝ} {X : List (ribbonSig C).Label}
    (hL : AreParallel L s t X) {h : ℝ} (hh : h ∈ Icc s t) :
    L.Pairwise fun a b => (a.place h).2 < (b.place h).2 := by
  refine hL.2.2.imp_of_mem fun {a b} ha hb hab => hab h ?_
  rw [(hL.2.1 a ha).1, (hL.2.1 a ha).2, (hL.2.1 b hb).1, (hL.2.1 b hb).2]
  exact ⟨hh, hh⟩

/-- Between the heights `s` and `t` the figure `F` consists of the parallel strands `L`. -/
def DrawsRow (F : Figure C) (s t : ℝ) (L : List (LevelStrand C)) : Prop :=
  AreParallel L s t (L.map label) ∧ IsDrawnBy F s t L ∅

/-- Parallel strands are determined by the figure that they draw. -/
theorem DrawsRow.rowAt_eq {L L' : List (LevelStrand C)} {s t s' t' : ℝ} (hL : DrawsRow F s t L)
    (hL' : DrawsRow F s' t' L') {h : ℝ} (hh : h ∈ Ioo s t) (hh' : h ∈ Ioo s' t') :
    rowAt L h = rowAt L' h := by
  have hsort : ∀ {L : List (LevelStrand C)} {s t : ℝ}, DrawsRow F s t L → h ∈ Ioo s t →
      (rowAt L h).Pairwise fun p q => p.1.2 < q.1.2 := by
    intro L s t hL hh
    rw [rowAt, List.pairwise_map]
    exact hL.1.sorted (Ioo_subset_Icc_self hh)
  have hsub : ∀ {L L' : List (LevelStrand C)} {s t s' t' : ℝ}, DrawsRow F s t L →
      DrawsRow F s' t' L' → h ∈ Ioo s t → h ∈ Ioo s' t' → rowAt L h ⊆ rowAt L' h := by
    intro L L' s t s' t' hL hL' hh hh' p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    have hla := hL.1.2.1 a ha
    obtain ⟨z, hz, hzh, hza⟩ := (hL.2.1 a ha).2 h (by
      rw [hla.1, hla.2]
      exact Ioo_subset_Icc_self hh)
    obtain ⟨b, hb, hzb⟩ := hL'.2.2.1 z hz (hzh ▸ Ioo_subset_Icc_self hh')
    have hlb := hL'.1.2.1 b hb
    have h1 : a.point h = b.point h := hzh ▸ hza.2.1.symm.trans hzb.2.1
    exact List.mem_map.2 ⟨b, hb, Prod.ext (Prod.ext (congrArg Prod.fst h1).symm
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1).symm) (ULift.ext _ _ (Prod.ext
        (hzb.2.2.1.symm.trans hza.2.2.1) (eq_of_outward_mul_pos
          (hzb.2.2.2.2 (by rw [hzh, hlb.1, hlb.2]; exact hh'))
          (hza.2.2.2.2 (by rw [hzh, hla.1, hla.2]; exact hh)))))⟩
  have : Std.Irrefl fun p q : (ℝ × ℝ) × (ribbonSig C).Label => p.1.2 < q.1.2 :=
    ⟨fun p => lt_irrefl _⟩
  have : Std.Antisymm fun p q : (ℝ × ℝ) × (ribbonSig C).Label => p.1.2 < q.1.2 :=
    ⟨fun p q h1 h2 => (lt_asymm h1 h2).elim⟩
  exact List.Subset.antisymm_of_pairwise (hsort hL hh) (hsort hL' hh')
    (hsub hL hL' hh hh') (hsub hL' hL hh' hh)

/-- The part of a drawing between two heights consists of parallel strands, if it has no coupons
and its strands run through and do not change their order there. -/
theorem IsDrawnBy.drawsRow {N M : List (LevelStrand C)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} {s t s' t' : ℝ} (hF : IsDrawnBy F s t N K)
    (hs : s ≤ s') (ht : t' ≤ t) (hM : ∀ a ∈ M, a ∈ N ∧ a.lo ≤ s' ∧ t' ≤ a.hi)
    (hN : ∀ a ∈ N, a ∈ M ∨ t' < a.lo ∨ a.hi < s') (hK : ∀ w ∈ K, ∀ q, (w.1 q).2.2 ∉ Icc s' t')
    (hsort : ∀ h ∈ Icc s' t', M.Pairwise fun a b => (a.place h).2 < (b.place h).2) :
    DrawsRow F s' t' (M.map (clip s' t')) := by
  have hM' : ∀ a ∈ M, (a.clip s' t').lo = s' ∧ (a.clip s' t').hi = t' := fun a ha =>
    ⟨max_eq_right (hM a ha).2.1, min_eq_right (hM a ha).2.2⟩
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hM' b hb
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij h hh
    have h1 := hM' _ (List.getElem_mem hi)
    have h2 := hh.1
    rw [h1.1, h1.2] at h2
    exact List.pairwise_iff_getElem.1 (hsort h h2) i j hi hj hij
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have hbN := hF.1 b (hM b hb).1
    refine ⟨hbN.1.mono (Icc_clip_subset s' t' b), fun h hh => ?_⟩
    obtain ⟨z, hz, hzh, hzb⟩ := hbN.2 h (Icc_clip_subset s' t' b hh)
    rw [(hM' b hb).1, (hM' b hb).2] at hh
    exact ⟨z, hz, hzh, hzb.clip (hzh ▸ hh)⟩
  · intro z hz hzh
    obtain ⟨a, ha, hza⟩ := hF.2.1 z hz (Icc_subset_Icc hs ht hzh)
    rcases hN a ha with h1 | h1 | h1
    · exact ⟨_, List.mem_map_of_mem h1, hza.clip hzh⟩
    · linarith [hza.1.1, hzh.2]
    · linarith [hza.1.2, hzh.1]
  · rw [eq_empty_iff_forall_notMem]
    rintro w ⟨hw, q, hq⟩
    refine hK w ?_ q hq
    rw [← hF.2.2]
    exact ⟨hw, q, Icc_subset_Icc hs ht hq⟩

/-- The row of parts of strands is the row of the strands. -/
theorem rowAt_map_clip (L : List (LevelStrand C)) (s t h : ℝ) :
    rowAt (L.map (clip s t)) h = rowAt L h := by
  rw [rowAt, List.map_map]
  rfl

/-- Rows that agree near a height agree at this height, for strands that are continuous there. -/
theorem rowAt_eq_of_closure {A M : List (LevelStrand C)} {S : Set ℝ} {c : ℝ} (hc : c ∈ closure S)
    (hA : ∀ a ∈ A, ContinuousWithinAt a.place S c) (hM : ∀ a ∈ M, ContinuousWithinAt a.place S c)
    (h : ∀ h ∈ S, rowAt A h = rowAt M h) : rowAt A c = rowAt M c := by
  have : (nhdsWithin c S).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
  obtain ⟨h₀, hh₀⟩ := closure_nonempty_iff.1 ⟨c, hc⟩
  have hlen : A.length = M.length := by simpa [rowAt] using congrArg List.length (h h₀ hh₀)
  refine List.ext_getElem (by simpa [rowAt] using hlen) fun i hi hi' => ?_
  have hiA : i < A.length := by simpa [rowAt] using hi
  have hiM : i < M.length := by simpa [rowAt] using hi'
  have key : ∀ h ∈ S, (A[i].place h, A[i].label) = (M[i].place h, M[i].label) := fun h' hh => by
    have := h h' hh
    simp only [rowAt] at this
    have h2 := List.getElem_of_eq this (i := i) (by simpa using hiA)
    simpa only [List.getElem_map] using h2
  simp only [rowAt, List.getElem_map]
  refine Prod.ext (tendsto_nhds_unique_of_eventuallyEq (hA _ (List.getElem_mem hiA))
    (hM _ (List.getElem_mem hiM)) ?_) (Prod.ext_iff.1 (key h₀ hh₀)).2
  exact Filter.eventually_of_mem self_mem_nhdsWithin fun h' hh => congrArg Prod.fst (key h' hh)

/-- The strands `B` below and the strands `T` above an elementary piece. -/
structure SliceEnds (N : List (LevelStrand C)) (K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C))
    (s c d t : ℝ) (g : Gen (ribbonSig C)) (B T : List (LevelStrand C)) : Prop where
  le : c ≤ d
  map_below : B.map label = g.dom
  map_above : T.map label = g.cod
  below : ∀ b ∈ B, b ∈ N ∧ b.lo = s ∧ c ≤ b.hi
  above : ∀ b ∈ T, b ∈ N ∧ b.lo ≤ d ∧ b.hi = t
  mem_below : ∀ n ∈ N, n ∈ B ∨ c ≤ n.lo
  mem_above : ∀ n ∈ N, n ∈ T ∨ n.hi ≤ d
  sorted_below : ∀ h ∈ Ico s c, B.Pairwise fun a b => (a.place h).2 < (b.place h).2
  sorted_above : ∀ h ∈ Ioc d t, T.Pairwise fun a b => (a.place h).2 < (b.place h).2
  coupons : ∀ w ∈ K, ∀ q, (w.1 q).2.2 ∈ Icc c d

/-- What happens to the strands `B` below and `T` above an elementary piece at the piece. -/
def MeetsAt (K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)) (c d : ℝ)
    (B T : List (LevelStrand C)) : Gen (ribbonSig C) → Prop
  | .box (.crossing front _ _) => c = d ∧ K = ∅ ∧ ∃ P Q : LevelStrand C, B = [P, Q] ∧ T = [Q, P] ∧
      (P.place c).2 = (Q.place c).2 ∧
      if front then (Q.place c).1 < (P.place c).1 else (P.place c).1 < (Q.place c).1
  | .cup _ => c = d ∧ K = ∅ ∧ B = [] ∧ ∃ P Q : LevelStrand C, T = [P, Q] ∧ P.place c = Q.place c
  | .cap _ => c = d ∧ K = ∅ ∧ T = [] ∧ ∃ P Q : LevelStrand C, B = [P, Q] ∧ P.place c = Q.place c
  | .box (.coupon _ _ f) => ∃ κ : unitSquare → ℝ × ℝ × ℝ, K = {(κ, Arrow.mk f)} ∧
      (∀ q, q.1.2 = 0 → (κ q).2.2 = c) ∧ (∀ q, q.1.2 = 1 → (κ q).2.2 = d) ∧
      ∀ a ∈ B, ∀ q : unitSquare, (q.1 = (0, 0) → (κ q).2.1 ≤ (a.place c).2) ∧
        (q.1 = (1, 0) → (a.place c).2 ≤ (κ q).2.1)

/-- Every elementary piece has strands below and above it. -/
theorem DrawsPiece.exists_ends {N : List (LevelStrand C)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} {s c d t : ℝ} {g : Gen (ribbonSig C)}
    (h : DrawsPiece N K s c d t g) (hsc : s < c) (hdt : d < t)
    (hN : ∀ a ∈ N, ContinuousOn a.place (Icc a.lo a.hi)) :
    ∃ B T, SliceEnds N K s c d t g B T ∧ MeetsAt K c d B T g := by
  match g with
  | .box (.crossing front a b) =>
    obtain ⟨rfl, rfl, P, Q, rfl, h1, h2, h3⟩ := h
    refine ⟨[⟨s, t, P, a⟩, ⟨s, t, Q, b⟩], [⟨s, t, Q, b⟩, ⟨s, t, P, a⟩],
      ⟨le_rfl, rfl, rfl, by simp [hdt.le], by simp [hsc.le],
        fun n hn => Or.inl hn, fun n hn => Or.inl (by simpa [or_comm] using hn),
        fun h hh => by simpa using h1 h hh, fun h hh => by simpa using h2 h hh, by simp⟩,
      rfl, rfl, _, _, rfl, rfl, ?_, h3⟩
    have hP : ContinuousOn (fun h => (P h).2) (Icc s t) :=
      continuous_snd.comp_continuousOn (hN ⟨s, t, P, a⟩ (by simp))
    have hQ : ContinuousOn (fun h => (Q h).2) (Icc s t) :=
      continuous_snd.comp_continuousOn (hN ⟨s, t, Q, b⟩ (by simp))
    have hc : c ∈ Icc s t := ⟨hsc.le, hdt.le⟩
    have hlow : Ico s c ⊆ Icc s t := fun h hh => ⟨hh.1, hh.2.le.trans hdt.le⟩
    have hup : Ioc c t ⊆ Icc s t := fun h hh => ⟨hsc.le.trans hh.1.le, hh.2⟩
    refine le_antisymm
      (ContinuousWithinAt.closure_le (by rw [closure_Ico hsc.ne]; exact ⟨hsc.le, le_rfl⟩)
        ((hP c hc).mono hlow) ((hQ c hc).mono hlow) fun h hh => (h1 h hh).le)
      (ContinuousWithinAt.closure_le (by rw [closure_Ioc hdt.ne]; exact ⟨le_rfl, hdt.le⟩)
        ((hQ c hc).mono hup) ((hP c hc).mono hup) fun h hh => (h2 h hh).le)
  | .cup a =>
    obtain ⟨rfl, rfl, P, Q, rfl, h1, h2⟩ := h
    exact ⟨[], [⟨c, t, P, a⟩, ⟨c, t, Q, (ribbonSig C).dual a⟩],
      ⟨le_rfl, rfl, rfl, by simp, by simp, fun n hn => Or.inr (by
        rcases List.mem_pair.1 hn with rfl | rfl <;> exact le_rfl), fun n hn => Or.inl hn,
        by simp, fun h hh => by simpa using h2 h hh, by simp⟩,
      rfl, rfl, rfl, _, _, rfl, h1⟩
  | .cap a =>
    obtain ⟨rfl, rfl, P, Q, rfl, h1, h2⟩ := h
    exact ⟨[⟨s, c, P, (ribbonSig C).dual a⟩, ⟨s, c, Q, a⟩], [],
      ⟨le_rfl, rfl, rfl, by simp, by simp, fun n hn => Or.inl hn, fun n hn => Or.inr (by
        rcases List.mem_pair.1 hn with rfl | rfl <;> exact le_rfl),
        fun h hh => by simpa using h2 h hh, by simp, by simp⟩,
      rfl, rfl, rfl, _, _, rfl, h1⟩
  | .box (.coupon X Y f) =>
    obtain ⟨hcd, κ, B, T, rfl, ⟨-, -, hκ, hκc, hκd, hκy⟩, rfl, hB, hB', hT, -⟩ := h
    refine ⟨B, T, ⟨hcd.le, hB.1, hT.1, fun b hb => ⟨List.mem_append_left _ hb, (hB.2.1 b hb).1,
      (hB.2.1 b hb).2.ge⟩, fun b hb => ⟨List.mem_append_right _ hb, (hT.2.1 b hb).1.le,
      (hT.2.1 b hb).2⟩, fun n hn => (List.mem_append.1 hn).imp id fun h =>
        hcd.le.trans (hT.2.1 n h).1.ge, fun n hn => (List.mem_append.1 hn).symm.imp id fun h =>
        (hB.2.1 n h).2.le.trans hcd.le, fun h hh => hB.sorted (Ico_subset_Icc_self hh),
        fun h hh => hT.sorted (Ioc_subset_Icc_self hh), ?_⟩, κ, rfl, hκc, hκd,
      fun a ha => ?_⟩
    · rintro w rfl q
      exact hκ q
    · obtain ⟨q, hq, hqa⟩ := hB' a ha
      have hy : (κ q).2.1 = (a.place c).2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hqa
      have hq1 : q.1.1 ∈ Icc (0 : ℝ) 1 := q.2.1
      have hmono : ∀ q q' : unitSquare, q.1.2 = 0 → q'.1.2 = 0 → q.1.1 ≤ q'.1.1 →
          (κ q).2.1 ≤ (κ q').2.1 := by
        intro q q' hq hq' hle
        rcases hle.eq_or_lt with h1 | h1
        · rw [show q = q' from Subtype.ext (Prod.ext h1 (hq.trans hq'.symm))]
        · exact (hκy q q' (hq.trans hq'.symm) (Or.inl hq) h1).le
      rw [← hy]
      exact fun p => ⟨fun hp => hmono _ _ (by rw [hp]) hq (by rw [hp]; exact hq1.1),
        fun hp => hmono _ _ hq (by rw [hp]) (by rw [hp]; exact hq1.2)⟩

/-- The strands `L`, `N`, `R` and the coupons `K` of a slice, with its elementary piece between the
heights `c` and `d`. -/
structure SliceWith (F : Figure C) (s c d t : ℝ) (σ : Slab (ribbonSig C))
    (L N R : List (LevelStrand C)) (K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)) : Prop where
  lt_low : s < c
  top_lt : d < t
  drawn : IsDrawnBy F s t (L ++ N ++ R) K
  left : AreParallel L s t σ.left
  piece : DrawsPiece N K s c d t σ.gen
  right : AreParallel R s t σ.right
  left_lt : ∀ a ∈ L, ∀ b ∈ N ++ R, a.LeftOf b
  lt_right : ∀ a ∈ N, ∀ b ∈ R, a.LeftOf b
  coupons : ∀ w ∈ K, ∀ q, (∀ a ∈ L, (a.place (w.1 q).2.2).2 < (w.1 q).2.1) ∧
    ∀ a ∈ R, (w.1 q).2.1 < (a.place (w.1 q).2.2).2

/-- A slice has strands and coupons. -/
theorem IsSlice.exists_sliceWith {s t : ℝ} {σ : Slab (ribbonSig C)} (h : IsSlice F s t σ) :
    ∃ c d L N R K, SliceWith F s c d t σ L N R K := by
  obtain ⟨L, N, R, K, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c, d, L, N, R, K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

namespace SliceWith

variable {s c d t : ℝ} {σ : Slab (ribbonSig C)} {L N R : List (LevelStrand C)}
  {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} {B T : List (LevelStrand C)}

/-- Below its elementary piece a slice consists of parallel strands. -/
theorem below (h : SliceWith F s c d t σ L N R K) (hB : SliceEnds N K s c d t σ.gen B T) {s' t' : ℝ}
    (hs : s ≤ s') (ht : t' < c) :
    DrawsRow F s' t' ((L ++ (B ++ R)).map (clip s' t')) := by
  have ht' : t' ≤ t := ht.le.trans (hB.le.trans h.top_lt.le)
  refine h.drawn.drawsRow hs ht' ?_ ?_ ?_ ?_
  · simp only [List.mem_append]
    rintro a (ha | ha | ha)
    · exact ⟨Or.inl (Or.inl ha), (h.left.2.1 a ha).1.le.trans hs, ht'.trans (h.left.2.1 a ha).2.ge⟩
    · exact ⟨Or.inl (Or.inr (hB.below a ha).1), (hB.below a ha).2.1.le.trans hs,
        ht.le.trans (hB.below a ha).2.2⟩
    · exact ⟨Or.inr ha, (h.right.2.1 a ha).1.le.trans hs, ht'.trans (h.right.2.1 a ha).2.ge⟩
  · simp only [List.mem_append]
    rintro a ((ha | ha) | ha)
    · exact Or.inl (Or.inl ha)
    · rcases hB.mem_below a ha with h1 | h1
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inl (ht.trans_le h1))
    · exact Or.inl (Or.inr (Or.inr ha))
  · exact fun w hw q hq => (hq.2.trans_lt ht).not_ge (hB.coupons w hw q).1
  · intro h' hh
    have hh1 : h' ∈ Icc s t := ⟨hs.trans hh.1, hh.2.trans ht'⟩
    have hh2 : h' ∈ Ico s c := ⟨hs.trans hh.1, hh.2.trans_lt ht⟩
    have hL : ∀ a ∈ L, h' ∈ Icc a.lo a.hi := fun a ha => by
      rwa [(h.left.2.1 a ha).1, (h.left.2.1 a ha).2]
    have hR : ∀ a ∈ R, h' ∈ Icc a.lo a.hi := fun a ha => by
      rwa [(h.right.2.1 a ha).1, (h.right.2.1 a ha).2]
    have hBh : ∀ a ∈ B, h' ∈ Icc a.lo a.hi := fun a ha =>
      ⟨(hB.below a ha).2.1.le.trans hh2.1, hh2.2.le.trans (hB.below a ha).2.2⟩
    refine List.pairwise_append.2 ⟨h.left.sorted hh1, List.pairwise_append.2
      ⟨hB.sorted_below h' hh2, h.right.sorted hh1, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · exact h.lt_right a (hB.below a ha).1 b hb h' ⟨hBh a ha, hR b hb⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact h.left_lt a ha b (List.mem_append_left _ (hB.below b hb).1) h' ⟨hL a ha, hBh b hb⟩
      · exact h.left_lt a ha b (List.mem_append_right _ hb) h' ⟨hL a ha, hR b hb⟩

/-- Above its elementary piece a slice consists of parallel strands. -/
theorem above (h : SliceWith F s c d t σ L N R K) (hB : SliceEnds N K s c d t σ.gen B T) {s' t' : ℝ}
    (hs : d < s') (ht : t' ≤ t) :
    DrawsRow F s' t' ((L ++ (T ++ R)).map (clip s' t')) := by
  have hs' : s ≤ s' := h.lt_low.le.trans (hB.le.trans hs.le)
  refine h.drawn.drawsRow hs' ht ?_ ?_ ?_ ?_
  · simp only [List.mem_append]
    rintro a (ha | ha | ha)
    · exact ⟨Or.inl (Or.inl ha), (h.left.2.1 a ha).1.le.trans hs', ht.trans (h.left.2.1 a ha).2.ge⟩
    · exact ⟨Or.inl (Or.inr (hB.above a ha).1), (hB.above a ha).2.1.trans hs.le,
        ht.trans (hB.above a ha).2.2.ge⟩
    · exact ⟨Or.inr ha, (h.right.2.1 a ha).1.le.trans hs', ht.trans (h.right.2.1 a ha).2.ge⟩
  · simp only [List.mem_append]
    rintro a ((ha | ha) | ha)
    · exact Or.inl (Or.inl ha)
    · rcases hB.mem_above a ha with h1 | h1
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (h1.trans_lt hs))
    · exact Or.inl (Or.inr (Or.inr ha))
  · exact fun w hw q hq => (hs.trans_le hq.1).not_ge (hB.coupons w hw q).2
  · intro h' hh
    have hh1 : h' ∈ Icc s t := ⟨hs'.trans hh.1, hh.2.trans ht⟩
    have hh2 : h' ∈ Ioc d t := ⟨hs.trans_le hh.1, hh.2.trans ht⟩
    have hL : ∀ a ∈ L, h' ∈ Icc a.lo a.hi := fun a ha => by
      rwa [(h.left.2.1 a ha).1, (h.left.2.1 a ha).2]
    have hR : ∀ a ∈ R, h' ∈ Icc a.lo a.hi := fun a ha => by
      rwa [(h.right.2.1 a ha).1, (h.right.2.1 a ha).2]
    have hBh : ∀ a ∈ T, h' ∈ Icc a.lo a.hi := fun a ha =>
      ⟨(hB.above a ha).2.1.trans hh2.1.le, hh2.2.trans (hB.above a ha).2.2.ge⟩
    refine List.pairwise_append.2 ⟨h.left.sorted hh1, List.pairwise_append.2
      ⟨hB.sorted_above h' hh2, h.right.sorted hh1, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · exact h.lt_right a (hB.above a ha).1 b hb h' ⟨hBh a ha, hR b hb⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact h.left_lt a ha b (List.mem_append_left _ (hB.above b hb).1) h' ⟨hL a ha, hBh b hb⟩
      · exact h.left_lt a ha b (List.mem_append_right _ hb) h' ⟨hL a ha, hR b hb⟩

/-- The strands of a slice are continuous. -/
theorem continuousWithinAt (h : SliceWith F s c d t σ L N R K) {a : LevelStrand C}
    (ha : a ∈ L ++ N ++ R) {S : Set ℝ} (hS : S ⊆ Icc a.lo a.hi) {x : ℝ} (hx : x ∈ Icc a.lo a.hi) :
    ContinuousWithinAt a.place S x :=
  ((h.drawn.1 a ha).1 x hx).mono hS

/-- The strands below the elementary piece are continuous up to the piece. -/
theorem continuousWithinAt_below (h : SliceWith F s c d t σ L N R K)
    (hB : SliceEnds N K s c d t σ.gen B T) :
    ∀ a ∈ L ++ (B ++ R), ContinuousWithinAt a.place (Ioo s c) c := by
  have key : ∀ a ∈ L ++ N ++ R, a.lo = s → c ≤ a.hi → ContinuousWithinAt a.place (Ioo s c) c :=
    fun a ha hs hc => h.continuousWithinAt ha
      (fun x hx => ⟨hs.le.trans hx.1.le, hx.2.le.trans hc⟩) ⟨hs.le.trans h.lt_low.le, hc⟩
  have hct : c ≤ t := hB.le.trans h.top_lt.le
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact key a (by simp [ha]) (h.left.2.1 a ha).1 (hct.trans (h.left.2.1 a ha).2.ge)
  · rcases List.mem_append.1 ha with ha | ha
    · exact key a (by simp [(hB.below a ha).1]) (hB.below a ha).2.1 (hB.below a ha).2.2
    · exact key a (by simp [ha]) (h.right.2.1 a ha).1 (hct.trans (h.right.2.1 a ha).2.ge)

/-- The strands above the elementary piece are continuous down to the piece. -/
theorem continuousWithinAt_above (h : SliceWith F s c d t σ L N R K)
    (hB : SliceEnds N K s c d t σ.gen B T) {r : ℝ} (hr : r ≤ t) (hdr : d < r) :
    ∀ a ∈ L ++ (T ++ R), ContinuousWithinAt a.place (Ioo d r) d := by
  have key : ∀ a ∈ L ++ N ++ R, a.lo ≤ d → a.hi = t → ContinuousWithinAt a.place (Ioo d r) d :=
    fun a ha hs hc => h.continuousWithinAt ha
      (fun x hx => ⟨hs.trans hx.1.le, hx.2.le.trans (hr.trans hc.ge)⟩)
      ⟨hs, hdr.le.trans (hr.trans hc.ge)⟩
  have hsd : s ≤ d := h.lt_low.le.trans hB.le
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact key a (by simp [ha]) ((h.left.2.1 a ha).1.le.trans hsd) (h.left.2.1 a ha).2
  · rcases List.mem_append.1 ha with ha | ha
    · exact key a (by simp [(hB.above a ha).1]) (hB.above a ha).2.1 (hB.above a ha).2.2
    · exact key a (by simp [ha]) ((h.right.2.1 a ha).1.le.trans hsd) (h.right.2.1 a ha).2

/-- The elementary piece of a slice has strands below and above it. -/
theorem exists_ends (h : SliceWith F s c d t σ L N R K) :
    ∃ B T, SliceEnds N K s c d t σ.gen B T ∧ MeetsAt K c d B T σ.gen :=
  h.piece.exists_ends h.lt_low h.top_lt fun a ha => (h.drawn.1 a (by simp [ha])).1

/-- If a slab that begins together with a slice consists of parallel strands, it ends below the
elementary piece of the slice. -/
theorem lt_of_drawsRow (h : SliceWith F s c d t σ L N R K) {M : List (LevelStrand C)} {r : ℝ}
    (hM : DrawsRow F s r M) : r < c := by
  obtain ⟨B, T, hB, hmeet⟩ := h.exists_ends
  by_contra! hcr
  have hct : c ≤ t := hB.le.trans h.top_lt.le
  have hcM : c ∈ Icc s r := ⟨h.lt_low.le, hcr⟩
  have hrow : rowAt (L ++ (B ++ R)) c = rowAt M c := by
    refine rowAt_eq_of_closure (S := Ioo s c) ?_ (h.continuousWithinAt_below hB) (fun a ha => ?_)
      fun x hx => ?_
    · rw [closure_Ioo h.lt_low.ne]
      exact ⟨h.lt_low.le, le_rfl⟩
    · have h1 := (hM.2.1 a ha).1
      rw [(hM.1.2.1 a ha).1, (hM.1.2.1 a ha).2] at h1
      exact (h1 c hcM).mono fun x hx => ⟨hx.1.le, hx.2.le.trans hcr⟩
    · obtain ⟨r', hr', hr'c⟩ := exists_between hx.2
      have h1 := (h.below hB le_rfl hr'c).rowAt_eq hM ⟨hx.1, hr'⟩ ⟨hx.1, hx.2.trans_le hcr⟩
      rwa [rowAt_map_clip] at h1
  have hsort : (rowAt (L ++ (B ++ R)) c).Pairwise fun p q => p.1.2 < q.1.2 := by
    rw [hrow, rowAt, List.pairwise_map]
    exact hM.1.sorted hcM
  rw [rowAt, List.pairwise_map, List.pairwise_append, List.pairwise_append] at hsort
  match σ.gen, hmeet with
  | .box (.crossing front a b), hmeet =>
    obtain ⟨-, -, P, Q, rfl, -, hy, -⟩ := hmeet
    exact ((List.pairwise_cons.1 hsort.2.1.1).1 Q (by simp)).ne hy
  | .cap a, hmeet =>
    obtain ⟨-, -, -, P, Q, rfl, hPQ⟩ := hmeet
    exact ((List.pairwise_cons.1 hsort.2.1.1).1 Q (by simp)).ne (congrArg Prod.snd hPQ)
  | .cup a, hmeet =>
    obtain ⟨rfl, -, rfl, P, Q, rfl, -⟩ := hmeet
    obtain ⟨hPN, hPc, hPt⟩ := hB.above P (by simp)
    have hcP : c ∈ Icc P.lo P.hi := ⟨hPc, hct.trans hPt.ge⟩
    obtain ⟨z, hz, hzc, hzP⟩ := (h.drawn.1 P (by simp [hPN])).2 c hcP
    obtain ⟨m, hm, hzm⟩ := hM.2.2.1 z hz (hzc ▸ hcM)
    have hPm : P.point c = m.point c := hzc ▸ hzP.2.1.symm.trans hzm.2.1
    have hy : (P.place c).2 = (m.place c).2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hPm
    have hmem : (m.place c, m.label) ∈ rowAt (L ++ ([] ++ R)) c :=
      hrow ▸ List.mem_map.2 ⟨m, hm, rfl⟩
    obtain ⟨a, ha, ham⟩ := List.mem_map.1 hmem
    have hya : (a.place c).2 = (P.place c).2 :=
      (congrArg (fun p : (ℝ × ℝ) × (ribbonSig C).Label => p.1.2) ham).trans hy.symm
    rcases List.mem_append.1 ha with ha | ha
    · refine (h.left_lt a ha P (by simp [hPN]) c ⟨?_, hcP⟩).ne hya
      rw [(h.left.2.1 a ha).1, (h.left.2.1 a ha).2]
      exact ⟨h.lt_low.le, hct⟩
    · refine (h.lt_right P hPN a (by simpa using ha) c ⟨hcP, ?_⟩).ne hya.symm
      rw [(h.right.2.1 a ha).1, (h.right.2.1 a ha).2]
      exact ⟨h.lt_low.le, hct⟩
  | .box (.coupon X Y f), hmeet =>
    obtain ⟨κ, hK, hκ, -⟩ := hmeet
    have hw : (κ, Arrow.mk f) ∈ K := hK ▸ mem_singleton _
    rw [← h.drawn.2.2] at hw
    have h1 : (κ, Arrow.mk f) ∈ {w ∈ F.2 | ∃ q, (w.1 q).2.2 ∈ Icc s r} :=
      ⟨hw.1, ⟨(0, 0), by simp [unitSquare]⟩, by rw [hκ _ rfl]; exact hcM⟩
    rw [hM.2.2.2] at h1
    exact h1

/-- The row of strands next to each other is made of their rows. -/
theorem _root_.Published5.rowAt_append (A B : List (LevelStrand C)) (h : ℝ) :
    rowAt (A ++ B) h = rowAt A h ++ rowAt B h :=
  List.map_append

/-- Only one pair of neighbours in a row can have the same second coordinate. -/
theorem _root_.Published5.length_le_of_row_eq {A A' B B' : List ((ℝ × ℝ) × (ribbonSig C).Label)}
    {p q p' q' : (ℝ × ℝ) × (ribbonSig C).Label} (h : A ++ (p :: q :: B) = A' ++ (p' :: q' :: B'))
    (hpq : p.1.2 = q.1.2) (hA : (A' ++ [p']).Pairwise fun a b => a.1.2 < b.1.2) :
    A'.length ≤ A.length := by
  by_contra! hlt
  have h1 : (A' ++ [p'])[A.length]? = some p := by
    have : ((A' ++ [p']) ++ (q' :: B'))[A.length]? = some p := by
      rw [List.append_assoc, List.singleton_append, ← h]
      simp
    rwa [List.getElem?_append_left (by simp; omega)] at this
  have h2 : (A' ++ [p'])[A.length + 1]? = some q := by
    have : ((A' ++ [p']) ++ (q' :: B'))[A.length + 1]? = some q := by
      rw [List.append_assoc, List.singleton_append, ← h]
      simp
    rwa [List.getElem?_append_left (by simp; omega)] at this
  obtain ⟨i1, h1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨i2, h2⟩ := List.getElem?_eq_some_iff.1 h2
  have := List.pairwise_iff_getElem.1 hA _ _ i1 i2 (Nat.lt_succ_self _)
  rw [h1, h2] at this
  exact this.ne hpq

/-- The strands on the left of the elementary piece are in order, together with one strand of the
piece. -/
theorem pairwise_left (h : SliceWith F s c d t σ L N R K) {n : LevelStrand C} (hn : n ∈ N) {x : ℝ}
    (hx : x ∈ Icc s t) (hx' : x ∈ Icc n.lo n.hi) :
    (rowAt L x ++ [(n.place x, n.label)]).Pairwise fun a b => a.1.2 < b.1.2 := by
  refine List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · rw [rowAt, List.pairwise_map]
    exact h.left.sorted hx
  · intro a ha b hb
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb]
    refine h.left_lt m hm n (List.mem_append_left _ hn) x ⟨?_, hx'⟩
    rwa [(h.left.2.1 m hm).1, (h.left.2.1 m hm).2]

/-- The elementary piece of a slice does not begin above that of another slice with the same lower
level. -/
theorem low_le {c' d' t' : ℝ} {σ' : Slab (ribbonSig C)} {L' N' R' : List (LevelStrand C)}
    {K' : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} (h : SliceWith F s c d t σ L N R K)
    (h' : SliceWith F s c' d' t' σ' L' N' R' K') : c ≤ c' := by
  obtain ⟨B, T, hB, -⟩ := h.exists_ends
  exact le_of_forall_lt fun x hx => h'.lt_of_drawsRow (h.below hB le_rfl hx)

/-- The coupon of a slice begins at the lower height of its piece. -/
theorem exists_height_eq (h : SliceWith F s c d t σ L N R K)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ K) :
    (∃ q, (w.1 q).2.2 = c) ∧ ∀ q : unitSquare, q.1.2 = 1 → (w.1 q).2.2 = d := by
  obtain ⟨B, T, hB, hmeet⟩ := h.exists_ends
  match σ.gen, hmeet with
  | .box (.crossing front a b), hmeet =>
    rw [hmeet.2.1] at hw
    exact hw.elim
  | .cap a, hmeet =>
    rw [hmeet.2.1] at hw
    exact hw.elim
  | .cup a, hmeet =>
    rw [hmeet.2.1] at hw
    exact hw.elim
  | .box (.coupon X Y f), hmeet =>
    obtain ⟨κ, rfl, h1, h2, -⟩ := hmeet
    rw [mem_singleton_iff.1 hw]
    exact ⟨⟨⟨(0, 0), by simp [unitSquare]⟩, h1 _ rfl⟩, h2⟩

/-- An elementary piece without a coupon lies at one height. -/
theorem low_eq_top (h : SliceWith F s c d t σ L N R K) (hK : K = ∅) : c = d := by
  obtain ⟨B, T, hB, hmeet⟩ := h.exists_ends
  match σ.gen, hmeet with
  | .box (.crossing front a b), hmeet => exact hmeet.1
  | .cap a, hmeet => exact hmeet.1
  | .cup a, hmeet => exact hmeet.1
  | .box (.coupon X Y f), hmeet =>
    obtain ⟨κ, rfl, -⟩ := hmeet
    exact (singleton_ne_empty _ hK).elim

/-- The corners of the lower base of a coupon separate its legs from the strands beside it. -/
theorem countP_row (h : SliceWith F s c d t σ L N R K) {κ : unitSquare → ℝ × ℝ × ℝ} {f : Arrow C}
    (hκ : K = {(κ, f)}) (h0 : ∀ q, q.1.2 = 0 → (κ q).2.2 = c)
    (hB : ∀ a ∈ B, ∀ q : unitSquare, (q.1 = (0, 0) → (κ q).2.1 ≤ (a.place c).2) ∧
      (q.1 = (1, 0) → (a.place c).2 ≤ (κ q).2.1)) {q q' : unitSquare} (hq : q.1 = (0, 0))
    (hq' : q'.1 = (1, 0)) :
    (rowAt L c ++ (rowAt B c ++ rowAt R c)).countP (fun p => p.1.2 < (κ q).2.1) = L.length ∧
      (rowAt L c ++ (rowAt B c ++ rowAt R c)).countP (fun p => (κ q').2.1 < p.1.2) = R.length := by
  have h1 := h.coupons (κ, f) (hκ ▸ mem_singleton _) q
  have h2 := h.coupons (κ, f) (hκ ▸ mem_singleton _) q'
  simp only [h0 q (by rw [hq]), h0 q' (by rw [hq'])] at h1 h2
  rw [List.countP_append, List.countP_append, List.countP_append, List.countP_append]
  simp only [rowAt, List.countP_map]
  rw [List.countP_eq_length.2 fun a ha => by simpa using h1.1 a ha,
    List.countP_eq_zero.2 fun a ha => by simpa using (hB a ha q).1 hq,
    List.countP_eq_zero.2 fun a ha => by simpa using (h1.2 a ha).le,
    List.countP_eq_zero.2 fun a ha => by simpa using (h2.1 a ha).le,
    List.countP_eq_zero.2 fun a ha => by simpa using (hB a ha q').2 hq',
    List.countP_eq_length.2 fun a ha => by simpa using h2.2 a ha]
  simp

/-- **Two slices with the same lower level are equal.** -/
theorem eq {c' d' t' : ℝ} {σ' : Slab (ribbonSig C)} {L' N' R' : List (LevelStrand C)}
    {K' : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} (h : SliceWith F s c d t σ L N R K)
    (h' : SliceWith F s c' d' t' σ' L' N' R' K') : d = d' ∧ σ = σ' := by
  obtain rfl : c = c' := le_antisymm (h.low_le h') (h'.low_le h)
  obtain ⟨B, T, hB, hmeet⟩ := h.exists_ends
  obtain ⟨B', T', hB', hmeet'⟩ := h'.exists_ends
  -- the coupons
  have hsub : ∀ {d d' t t' : ℝ} {σ σ' : Slab (ribbonSig C)} {L N R L' N' R' : List (LevelStrand C)}
      {K K' : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)}, SliceWith F s c d t σ L N R K →
      SliceWith F s c d' t' σ' L' N' R' K' → c ≤ d' → K ⊆ K' := by
    intro d d' t t' σ σ' L N R L' N' R' K K' h h' hc w hw
    obtain ⟨⟨q, hq⟩, -⟩ := h.exists_height_eq hw
    rw [← h.drawn.2.2] at hw
    rw [← h'.drawn.2.2]
    exact ⟨hw.1, q, hq ▸ ⟨h.lt_low.le, hc.trans h'.top_lt.le⟩⟩
  obtain rfl : K = K' := (hsub h h' hB'.le).antisymm (hsub h' h hB.le)
  obtain rfl : d = d' := by
    rcases K.eq_empty_or_nonempty with hK | ⟨w, hw⟩
    · exact (h.low_eq_top hK).symm.trans (h'.low_eq_top hK)
    · exact ((h.exists_height_eq hw).2 ⟨(0, 1), by simp [unitSquare]⟩ rfl).symm.trans
        ((h'.exists_height_eq hw).2 ⟨(0, 1), by simp [unitSquare]⟩ rfl)
  refine ⟨rfl, ?_⟩
  -- the rows below and above
  have hlow : rowAt (L ++ (B ++ R)) c = rowAt (L' ++ (B' ++ R')) c := by
    refine rowAt_eq_of_closure (S := Ioo s c) ?_ (h.continuousWithinAt_below hB)
      (h'.continuousWithinAt_below hB') fun x hx => ?_
    · rw [closure_Ioo h.lt_low.ne]
      exact ⟨h.lt_low.le, le_rfl⟩
    · obtain ⟨r, hr, hrc⟩ := exists_between hx.2
      have h1 := (h.below hB le_rfl hrc).rowAt_eq (h'.below hB' le_rfl hrc) ⟨hx.1, hr⟩ ⟨hx.1, hr⟩
      rwa [rowAt_map_clip, rowAt_map_clip] at h1
  have hup : rowAt (L ++ (T ++ R)) d = rowAt (L' ++ (T' ++ R')) d := by
    have hr : d < min t t' := lt_min h.top_lt h'.top_lt
    refine rowAt_eq_of_closure (S := Ioo d (min t t')) ?_
      (h.continuousWithinAt_above hB (min_le_left _ _) hr)
      (h'.continuousWithinAt_above hB' (min_le_right _ _) hr) fun x hx => ?_
    · rw [closure_Ioo hr.ne]
      exact ⟨le_rfl, hr.le⟩
    · obtain ⟨r, hr, hrc⟩ := exists_between hx.1
      have h1 := (h.above hB hr (min_le_left t t')).rowAt_eq (h'.above hB' hr (min_le_right t t'))
        ⟨hrc, hx.2⟩ ⟨hrc, hx.2⟩
      rwa [rowAt_map_clip, rowAt_map_clip] at h1
  rw [rowAt_append, rowAt_append, rowAt_append, rowAt_append] at hlow hup
  -- it is enough that there are equally many strands on the left
  have hlab : ∀ {A A' : List (LevelStrand C)} {x : ℝ}, rowAt A x = rowAt A' x →
      A.map label = A'.map label := fun {A A' x} h => by
    simpa [rowAt, Function.comp_def] using congrArg (List.map Prod.snd) h
  have hrlen : ∀ (A : List (LevelStrand C)) (x : ℝ), (rowAt A x).length = A.length := fun A x =>
    List.length_map _
  have hsplit : L.length = L'.length → σ.gen.dom.length = σ'.gen.dom.length →
      σ.gen.cod.length = σ'.gen.cod.length → σ.left = σ'.left ∧ σ.right = σ'.right ∧
      rowAt B c = rowAt B' c ∧ rowAt T d = rowAt T' d := by
    intro h1 h2 h3
    rw [← hB.map_below, ← hB'.map_below, List.length_map, List.length_map] at h2
    rw [← hB.map_above, ← hB'.map_above, List.length_map, List.length_map] at h3
    obtain ⟨h4, h5⟩ := List.append_inj hlow (by simpa [hrlen] using h1)
    obtain ⟨h6, h7⟩ := List.append_inj h5 (by simpa [hrlen] using h2)
    obtain ⟨h8, h9⟩ := List.append_inj hup (by simpa [hrlen] using h1)
    obtain ⟨h10, -⟩ := List.append_inj h9 (by simpa [hrlen] using h3)
    exact ⟨h.left.1.symm.trans ((hlab h4).trans h'.left.1),
      h.right.1.symm.trans ((hlab h7).trans h'.right.1), h6, h10⟩
  have hlow_len : L.length + (B.length + R.length) = L'.length + (B'.length + R'.length) := by
    simpa [hrlen] using congrArg List.length hlow
  have hup_len : L.length + (T.length + R.length) = L'.length + (T'.length + R'.length) := by
    simpa [hrlen] using congrArg List.length hup
  have hcs : ∀ {t : ℝ}, d < t → c ∈ Icc s t := fun ht => ⟨h.lt_low.le, hB.le.trans ht.le⟩
  have hds : ∀ {t : ℝ}, d < t → d ∈ Icc s t := fun ht => ⟨h.lt_low.le.trans hB.le, ht.le⟩
  obtain ⟨l, g, r⟩ := σ
  obtain ⟨l', g', r'⟩ := σ'
  have hdom := hB.map_below
  have hdom' := hB'.map_below
  have hcod := hB.map_above
  have hcod' := hB'.map_above
  simp only at hsplit hdom hdom' hcod hcod' hmeet hmeet'
  cases g with
  | cup a =>
    obtain ⟨rfl, hK, rfl, P, Q, rfl, hPQ⟩ := hmeet
    cases g' with
    | cup a' =>
      obtain ⟨-, -, rfl, P', Q', rfl, hPQ'⟩ := hmeet'
      have hP := hB.above P (by simp)
      have hP' := hB'.above P' (by simp)
      have h1 := length_le_of_row_eq hup (congrArg Prod.snd hPQ) (h'.pairwise_left hP'.1
        (hds h'.top_lt) ⟨hP'.2.1, h'.top_lt.le.trans hP'.2.2.ge⟩)
      have h2 := length_le_of_row_eq hup.symm (congrArg Prod.snd hPQ') (h.pairwise_left hP.1
        (hds h.top_lt) ⟨hP.2.1, h.top_lt.le.trans hP.2.2.ge⟩)
      rw [hrlen, hrlen] at h1 h2
      obtain ⟨rfl, rfl, -, h3⟩ := hsplit (h2.antisymm h1) rfl rfl
      have h4 := (hcod.symm.trans ((hlab h3).trans hcod'))
      rw [(List.cons_eq_cons.1 h4).1]
    | cap a' =>
      obtain ⟨-, -, rfl, P', Q', rfl, -⟩ := hmeet'
      simp at hlow_len hup_len
      omega
    | box x => cases x using RibbonBox.cases with
      | crossing front' a' b' =>
        obtain ⟨-, -, P', Q', rfl, rfl, -⟩ := hmeet'
        simp at hlow_len hup_len
        omega
      | coupon X' Y' f' =>
        obtain ⟨κ, hκ, -⟩ := hmeet'
        exact (singleton_ne_empty _ (hκ.symm.trans hK)).elim
  | cap a =>
    obtain ⟨rfl, hK, rfl, P, Q, rfl, hPQ⟩ := hmeet
    cases g' with
    | cup a' =>
      obtain ⟨-, -, rfl, P', Q', rfl, -⟩ := hmeet'
      simp at hlow_len hup_len
      omega
    | cap a' =>
      obtain ⟨-, -, rfl, P', Q', rfl, hPQ'⟩ := hmeet'
      have hP := hB.below P (by simp)
      have hP' := hB'.below P' (by simp)
      have h1 := length_le_of_row_eq hlow (congrArg Prod.snd hPQ) (h'.pairwise_left hP'.1
        (hcs h'.top_lt) ⟨hP'.2.1.le.trans h.lt_low.le, hP'.2.2⟩)
      have h2 := length_le_of_row_eq hlow.symm (congrArg Prod.snd hPQ') (h.pairwise_left hP.1
        (hcs h.top_lt) ⟨hP.2.1.le.trans h.lt_low.le, hP.2.2⟩)
      rw [hrlen, hrlen] at h1 h2
      obtain ⟨rfl, rfl, h3, -⟩ := hsplit (h2.antisymm h1) rfl rfl
      have h4 := (hdom.symm.trans ((hlab h3).trans hdom'))
      rw [(List.cons_eq_cons.1 (List.cons_eq_cons.1 h4).2).1]
    | box x => cases x using RibbonBox.cases with
      | crossing front' a' b' =>
        obtain ⟨-, -, P', Q', rfl, rfl, -⟩ := hmeet'
        simp at hlow_len hup_len
        omega
      | coupon X' Y' f' =>
        obtain ⟨κ, hκ, -⟩ := hmeet'
        exact (singleton_ne_empty _ (hκ.symm.trans hK)).elim
  | box x => cases x using RibbonBox.cases with
    | crossing front a b =>
      obtain ⟨rfl, hK, P, Q, rfl, rfl, hy, hf⟩ := hmeet
      cases g' with
      | cup a' =>
        obtain ⟨-, -, rfl, P', Q', rfl, -⟩ := hmeet'
        simp at hlow_len hup_len
        omega
      | cap a' =>
        obtain ⟨-, -, rfl, P', Q', rfl, -⟩ := hmeet'
        simp at hlow_len hup_len
        omega
      | box x => cases x using RibbonBox.cases with
        | crossing front' a' b' =>
          obtain ⟨-, -, P', Q', rfl, rfl, hy', hf'⟩ := hmeet'
          have hP := hB.below P (by simp)
          have hP' := hB'.below P' (by simp)
          have h1 := length_le_of_row_eq hlow hy (h'.pairwise_left hP'.1 (hcs h'.top_lt)
            ⟨hP'.2.1.le.trans h.lt_low.le, hP'.2.2⟩)
          have h2 := length_le_of_row_eq hlow.symm hy' (h.pairwise_left hP.1 (hcs h.top_lt)
            ⟨hP.2.1.le.trans h.lt_low.le, hP.2.2⟩)
          rw [hrlen, hrlen] at h1 h2
          obtain ⟨rfl, rfl, h3, -⟩ := hsplit (h2.antisymm h1) rfl rfl
          have h4 := (hdom.symm.trans ((hlab h3).trans hdom'))
          simp only [rowAt, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
            and_true] at h3
          rw [h3.1.1, h3.2.1] at hf
          obtain rfl : front = front' := by
            cases front <;> cases front' <;> simp only [if_true, Bool.false_eq_true, if_false]
              at hf hf' ⊢ <;> exact (lt_asymm hf hf').elim
          rw [(List.cons_eq_cons.1 h4).1, (List.cons_eq_cons.1 (List.cons_eq_cons.1 h4).2).1]
        | coupon X' Y' f' =>
          obtain ⟨κ, hκ, -⟩ := hmeet'
          exact (singleton_ne_empty _ (hκ.symm.trans hK)).elim
    | coupon X Y f =>
      obtain ⟨κ, hκ, h1, h2, h3⟩ := hmeet
      cases g' with
      | cup a' => exact (singleton_ne_empty _ (hκ.symm.trans hmeet'.2.1)).elim
      | cap a' => exact (singleton_ne_empty _ (hκ.symm.trans hmeet'.2.1)).elim
      | box x => cases x using RibbonBox.cases with
        | crossing front' a' b' =>
          exact (singleton_ne_empty _ (hκ.symm.trans hmeet'.2.1)).elim
        | coupon X' Y' f' =>
          obtain ⟨κ', hκ', -, -, h3'⟩ := hmeet'
          have hκκ := singleton_eq_singleton_iff.1 (hκ.symm.trans hκ')
          obtain rfl : κ = κ' := congrArg Prod.fst hκκ
          have h4 := h.countP_row hκ h1 h3 (q := ⟨(0, 0), by simp [unitSquare]⟩)
            (q' := ⟨(1, 0), by simp [unitSquare]⟩) rfl rfl
          have h4' := h'.countP_row hκ' h1 h3' (q := ⟨(0, 0), by simp [unitSquare]⟩)
            (q' := ⟨(1, 0), by simp [unitSquare]⟩) rfl rfl
          rw [hlow] at h4
          have hL := h4.1.symm.trans h4'.1
          have hR := h4.2.symm.trans h4'.2
          obtain ⟨rfl, rfl, h5, h6⟩ := hsplit hL
            (by rw [← hdom, ← hdom', List.length_map, List.length_map]; omega)
            (by rw [← hcod, ← hcod', List.length_map, List.length_map]; omega)
          obtain rfl : X = X' := hdom.symm.trans ((hlab h5).trans hdom')
          obtain rfl : Y = Y' := hcod.symm.trans ((hlab h6).trans hcod')
          have hf : Arrow.mk f = Arrow.mk f' := congrArg Prod.snd hκκ
          rw [Arrow.mk_injective _ _ hf]

end SliceWith

/-! ### Smaller slabs -/

/-- The parts of parallel strands between two heights are parallel. -/
theorem AreParallel.clip {L : List (LevelStrand C)} {s t : ℝ} {X : List (ribbonSig C).Label}
    (h : AreParallel L s t X) {s' t' u v : ℝ} (hu : max s s' = u) (hv : min t t' = v) :
    AreParallel (L.map (clip s' t')) u v X := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.1, List.map_map]
    rfl
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨by rw [← hu, ← (h.2.1 b hb).1]; rfl, by rw [← hv, ← (h.2.1 b hb).2]; rfl⟩
  · rw [List.pairwise_map]
    exact h.2.2.imp fun hab => hab.clip s' t'

/-- An elementary piece is seen in every slab around it. -/
theorem DrawsPiece.clip {N : List (LevelStrand C)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} {s c d t : ℝ} {g : Gen (ribbonSig C)}
    (h : DrawsPiece N K s c d t g) {s' t' : ℝ} (hs : s ≤ s') (hsc : s' < c) (hdt : d < t')
    (ht : t' ≤ t) : DrawsPiece (N.map (clip s' t')) K s' c d t' g := by
  match g with
  | .box (.crossing front a b) =>
    obtain ⟨rfl, hK, P, Q, rfl, h1, h2, h3⟩ := h
    refine ⟨rfl, hK, P, Q, ?_, fun x hx => h1 x ⟨hs.trans hx.1, hx.2⟩,
      fun x hx => h2 x ⟨hx.1, hx.2.trans ht⟩, h3⟩
    simp [LevelStrand.clip, hs, ht]
  | .cup a =>
    obtain ⟨rfl, hK, P, Q, rfl, h1, h2⟩ := h
    refine ⟨rfl, hK, P, Q, ?_, h1, fun x hx => h2 x ⟨hx.1, hx.2.trans ht⟩⟩
    simp [LevelStrand.clip, hsc.le, ht]
  | .cap a =>
    obtain ⟨rfl, hK, P, Q, rfl, h1, h2⟩ := h
    refine ⟨rfl, hK, P, Q, ?_, h1, fun x hx => h2 x ⟨hs.trans hx.1, hx.2⟩⟩
    simp [LevelStrand.clip, hs, hdt.le]
  | .box (.coupon X Y f) =>
    obtain ⟨hcd, κ, B, T, hK, hκ, rfl, hB, hB', hT, hT'⟩ := h
    refine ⟨hcd, κ, B.map (LevelStrand.clip s' t'), T.map (LevelStrand.clip s' t'), hK, hκ,
      List.map_append, hB.clip (max_eq_right hs) (min_eq_left (hcd.trans hdt).le), ?_,
      hT.clip (max_eq_left (hsc.trans hcd).le) (min_eq_right ht), ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hB' b hb
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hT' b hb

/-- A slice is seen in every slab around its elementary piece. -/
theorem SliceWith.isSlice {s c d t : ℝ} {σ : Slab (ribbonSig C)} {L N R : List (LevelStrand C)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} (h : SliceWith F s c d t σ L N R K) {s' t' : ℝ}
    (hs : s ≤ s') (hsc : s' < c) (hdt : d < t') (ht : t' ≤ t) : IsSlice F s' t' σ := by
  obtain ⟨B, T, hB, -⟩ := h.exists_ends
  refine ⟨L.map (clip s' t'), N.map (clip s' t'), R.map (clip s' t'), K, c, d, hsc, hdt,
    ⟨?_, ?_, ?_⟩, h.left.clip (max_eq_right hs) (min_eq_right ht), h.piece.clip hs hsc hdt ht,
    h.right.clip (max_eq_right hs) (min_eq_right ht), ?_, ?_, ?_⟩
  · rw [← List.map_append, ← List.map_append]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    refine ⟨(h.drawn.1 b hb).1.mono (Icc_clip_subset s' t' b), fun x hx => ?_⟩
    obtain ⟨z, hz, hzx, hzb⟩ := (h.drawn.1 b hb).2 x (Icc_clip_subset s' t' b hx)
    exact ⟨z, hz, hzx, hzb.clip (hzx ▸ ⟨(le_max_right _ _).trans hx.1,
      hx.2.trans (min_le_right _ _)⟩)⟩
  · rw [← List.map_append, ← List.map_append]
    intro z hz hzx
    obtain ⟨b, hb, hzb⟩ := h.drawn.2.1 z hz ⟨hs.trans hzx.1, hzx.2.trans ht⟩
    exact ⟨_, List.mem_map_of_mem hb, hzb.clip hzx⟩
  · rw [← h.drawn.2.2]
    ext w
    constructor
    · rintro ⟨hw, q, hq⟩
      exact ⟨hw, q, hs.trans hq.1, hq.2.trans ht⟩
    · intro hw
      have hwK : w ∈ K := h.drawn.2.2 ▸ hw
      have hq := hB.coupons w hwK ⟨(0, 0), by simp [unitSquare]⟩
      exact ⟨hw.1, _, hsc.le.trans hq.1, hq.2.trans hdt.le⟩
  · rw [← List.map_append]
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact (h.left_lt a' ha' b' hb').clip s' t'
  · intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact (h.lt_right a' ha' b' hb').clip s' t'
  · intro w hw q
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (h.coupons w hw q).1 b hb
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (h.coupons w hw q).2 b hb

/-- Parallel strands are seen in every smaller slab. -/
theorem DrawsRow.clip {L : List (LevelStrand C)} {s t s' t' : ℝ} (h : DrawsRow F s t L)
    (hs : s ≤ s') (ht : t' ≤ t) : DrawsRow F s' t' (L.map (LevelStrand.clip s' t')) :=
  h.2.drawsRow hs ht (fun a ha => ⟨ha, (h.1.2.1 a ha).1.le.trans hs, ht.trans (h.1.2.1 a ha).2.ge⟩)
    (fun a ha => Or.inl ha) (by simp) fun x hx => h.1.sorted ⟨hs.trans hx.1, hx.2.trans ht⟩

/-! ### Words -/

/-- Between the heights `s` and `t` the figure `F` is a stack of parallel strands and of slices, and
`w` is the list of the slices, from bottom to top. -/
inductive IsSliceStack (F : Figure C) : ℝ → ℝ → List (ribbonSig C).Label →
    List (Slab (ribbonSig C)) → List (ribbonSig C).Label → Prop
  | nil (t : ℝ) (X : List (ribbonSig C).Label) : IsSliceStack F t t X [] X
  | strands {s r t : ℝ} {L : List (LevelStrand C)} {X Y : List (ribbonSig C).Label}
      {w : List (Slab (ribbonSig C))} (hsr : s < r) (hL : AreParallel L s r X)
      (hF : IsDrawnBy F s r L ∅) (hw : IsSliceStack F r t X w Y) : IsSliceStack F s t X w Y
  | slice {s r t : ℝ} {σ : Slab (ribbonSig C)} {w : List (Slab (ribbonSig C))}
      {Y : List (ribbonSig C).Label} (hσ : IsSlice F s r σ) (hw : IsSliceStack F r t σ.tgt w Y) :
      IsSliceStack F s t σ.src (σ :: w) Y

/-- A word is read upwards. -/
theorem IsSliceStack.le {s t : ℝ} {X Y : List (ribbonSig C).Label} {w : List (Slab (ribbonSig C))}
    (h : IsSliceStack F s t X w Y) : s ≤ t := by
  induction h with
  | nil => exact le_rfl
  | strands hsr _ _ _ ih => exact hsr.le.trans ih
  | slice hσ _ ih =>
    obtain ⟨c, d, L, N, R, K, h⟩ := hσ.exists_sliceWith
    obtain ⟨B, T, hB, -⟩ := h.exists_ends
    exact (h.lt_low.le.trans (hB.le.trans h.top_lt.le)).trans ih

/-- Parallel strands at the bottom can be cut off. -/
theorem IsSliceStack.of_drawsRow {s t : ℝ} {X Y : List (ribbonSig C).Label}
    {w : List (Slab (ribbonSig C))} (h : IsSliceStack F s t X w Y) {M : List (LevelStrand C)}
    {r : ℝ} (hM : DrawsRow F s r M) (hsr : s < r) (hrt : r ≤ t) :
    X = M.map label ∧ IsSliceStack F r t X w Y := by
  induction h generalizing M r with
  | nil => exact (hsr.not_ge hrt).elim
  | @strands s r' t L X Y w hsr' hL hF hw ih =>
    have hL' : DrawsRow F s r' L := ⟨hL.1.symm ▸ hL, hF⟩
    have hX : X = M.map label := by
      obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hsr hsr')
      have h1 := hL'.rowAt_eq hM ⟨hx, hx'.trans_le (min_le_right _ _)⟩
        ⟨hx, hx'.trans_le (min_le_left _ _)⟩
      rw [← hL.1]
      simpa [rowAt, Function.comp_def] using congrArg (List.map Prod.snd) h1
    refine ⟨hX, ?_⟩
    rcases lt_trichotomy r r' with hlt | rfl | hlt
    · have h1 := hL'.clip hsr.le (le_refl r')
      refine .strands hlt ?_ h1.2 hw
      have h2 := h1.1
      rw [List.map_map] at h2
      exact hL.1 ▸ h2
    · exact hw
    · exact (ih (hM.clip hsr'.le le_rfl) hlt hrt).2
  | @slice s r' t σ w Y hσ hw ih =>
    obtain ⟨c, d, L, N, R, K, h⟩ := hσ.exists_sliceWith
    obtain ⟨B, T, hB, -⟩ := h.exists_ends
    have hrc := h.lt_of_drawsRow hM
    refine ⟨?_, .slice (h.isSlice hsr.le hrc h.top_lt le_rfl) hw⟩
    obtain ⟨x, hx, hx'⟩ := exists_between hsr
    have h1 := (h.below hB le_rfl hrc).rowAt_eq hM ⟨hx, hx'⟩ ⟨hx, hx'⟩
    rw [rowAt_map_clip] at h1
    have h2 : (L ++ (B ++ R)).map label = M.map label := by
      simpa [rowAt, Function.comp_def] using congrArg (List.map Prod.snd) h1
    rw [← h2, List.map_append, List.map_append, h.left.1, hB.map_below, h.right.1]
    rfl

/-- Above its elementary piece a slice has the row of its target. -/
theorem SliceWith.map_above {s c d t : ℝ} {σ : Slab (ribbonSig C)} {L N R : List (LevelStrand C)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} (h : SliceWith F s c d t σ L N R K)
    {B T : List (LevelStrand C)} (hB : SliceEnds N K s c d t σ.gen B T) (s' t' : ℝ) :
    ((L ++ (T ++ R)).map (LevelStrand.clip s' t')).map label = σ.tgt := by
  rw [List.map_map, List.map_append, List.map_append]
  exact congrArg₂ _ h.left.1 (congrArg₂ _ hB.map_above h.right.1)

/-- A slice at the bottom is the first letter of the word. -/
theorem IsSliceStack.of_isSlice {s t : ℝ} {X Y : List (ribbonSig C).Label}
    {w : List (Slab (ribbonSig C))} (h : IsSliceStack F s t X w Y) {σ : Slab (ribbonSig C)} {r : ℝ}
    (hσ : IsSlice F s r σ) (hrt : r ≤ t) :
    X = σ.src ∧ ∃ w', w = σ :: w' ∧ IsSliceStack F r t σ.tgt w' Y := by
  induction h with
  | nil =>
    obtain ⟨c, d, L, N, R, K, hσ⟩ := hσ.exists_sliceWith
    obtain ⟨B, T, hB, -⟩ := hσ.exists_ends
    exact ((hσ.lt_low.trans_le (hB.le.trans hσ.top_lt.le)).not_ge hrt).elim
  | @strands s r' t L' X Y w hsr' hL hF hw ih =>
    obtain ⟨c, d, L, N, R, K, hσ⟩ := hσ.exists_sliceWith
    exact ih (hσ.isSlice hsr'.le (hσ.lt_of_drawsRow (M := L') ⟨hL.1.symm ▸ hL, hF⟩) hσ.top_lt
      le_rfl) hrt
  | @slice s r' t σ' w Y hσ' hw ih =>
    obtain ⟨c, d, L, N, R, K, hσ⟩ := hσ.exists_sliceWith
    obtain ⟨B, T, hB, -⟩ := hσ.exists_ends
    obtain ⟨c', d', L', N', R', K', hσ'⟩ := hσ'.exists_sliceWith
    obtain ⟨B', T', hB', -⟩ := hσ'.exists_ends
    obtain ⟨rfl, rfl⟩ := hσ.eq hσ'
    refine ⟨rfl, w, rfl, ?_⟩
    rcases lt_trichotomy r r' with hlt | rfl | hlt
    · have h1 := hσ'.above hB' hσ.top_lt (le_refl r')
      exact .strands hlt (hσ'.map_above hB' r r' ▸ h1.1) h1.2 hw
    · exact hw
    · exact (hw.of_drawsRow (hσ.above hB hσ'.top_lt (le_refl r)) hlt hrt).2

/-- A word between a height and itself is empty. -/
theorem IsSliceStack.eq_nil {s t : ℝ} {X Y : List (ribbonSig C).Label}
    {w : List (Slab (ribbonSig C))} (h : IsSliceStack F s t X w Y) (hts : t ≤ s) :
    w = [] ∧ X = Y := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | strands hsr _ _ hw => exact ((hsr.trans_le hw.le).not_ge hts).elim
  | slice hσ hw =>
    obtain ⟨c, d, L, N, R, K, h⟩ := hσ.exists_sliceWith
    obtain ⟨B, T, hB, -⟩ := h.exists_ends
    exact ((h.lt_low.trans_le (hB.le.trans (h.top_lt.le.trans hw.le))).not_ge hts).elim

/-- A figure is a stack of slices in at most one way, between two different heights. -/
theorem IsSliceStack.unique {s t : ℝ} {X Y X' Y' : List (ribbonSig C).Label}
    {w w' : List (Slab (ribbonSig C))} (h : IsSliceStack F s t X w Y)
    (h' : IsSliceStack F s t X' w' Y') (hst : s < t) : X = X' ∧ w = w' ∧ Y = Y' := by
  induction h generalizing X' w' with
  | nil => exact hst.false.elim
  | @strands s r t L X Y w hsr hL hF hw ih =>
    obtain ⟨h1, h2⟩ := h'.of_drawsRow ⟨hL.1.symm ▸ hL, hF⟩ hsr hw.le
    have hX : X = X' := hL.1.symm.trans h1.symm
    rcases hw.le.eq_or_lt with h3 | h3
    · obtain ⟨rfl, rfl⟩ := hw.eq_nil h3.ge
      obtain ⟨rfl, rfl⟩ := h2.eq_nil h3.ge
      exact ⟨hX, rfl, hX⟩
    · exact ⟨hX, (ih h2 h3).2⟩
  | @slice s r t σ w Y hσ hw ih =>
    obtain ⟨rfl, w', rfl, h2⟩ := h'.of_isSlice hσ hw.le
    rcases hw.le.eq_or_lt with h3 | h3
    · obtain ⟨rfl, rfl⟩ := hw.eq_nil h3.ge
      obtain ⟨rfl, rfl⟩ := h2.eq_nil h3.ge
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨-, rfl, rfl⟩ := ih h2 h3
      exact ⟨rfl, rfl, rfl⟩

/-- Two stacks of slices on top of each other are one stack. -/
theorem IsSliceStack.append {r s t : ℝ} {X Y Z : List (ribbonSig C).Label}
    {w w' : List (Slab (ribbonSig C))} (h : IsSliceStack F r s X w Y)
    (h' : IsSliceStack F s t Y w' Z) : IsSliceStack F r t X (w ++ w') Z := by
  induction h with
  | nil => exact h'
  | strands hsr hL hF _ ih => exact .strands hsr hL hF (ih h')
  | slice hσ _ ih => exact .slice hσ (ih h')

/-- A figure that reads as a word is a stack of slices. -/
theorem IsSliceWord.isSliceStack {s t : ℝ} {X Y : List (ribbonSig C).Label}
    {w : List (Slab (ribbonSig C))} (h : IsSliceWord F s t X w Y) : IsSliceStack F s t X w Y := by
  induction h with
  | strands hst hL hF => exact .strands hst hL hF (.nil _ _)
  | slice hσ => exact .slice hσ (.nil _ _)
  | append _ _ _ _ _ _ ih ih' => exact ih.append ih'

/-- A word is read upwards, between two different heights. -/
theorem IsSliceWord.lt {s t : ℝ} {X Y : List (ribbonSig C).Label} {w : List (Slab (ribbonSig C))}
    (h : IsSliceWord F s t X w Y) : s < t := by
  induction h with
  | strands hst => exact hst
  | slice hσ =>
    obtain ⟨c, d, L, N, R, K, h⟩ := hσ.exists_sliceWith
    obtain ⟨B, T, hB, -⟩ := h.exists_ends
    exact h.lt_low.trans_le (hB.le.trans h.top_lt.le)
  | append _ _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A drawing determines its word**: a figure reads as at most one word between two heights, and
it determines the rows of labels at the two heights. -/
theorem IsSliceWord.unique {s t : ℝ} {X Y X' Y' : List (ribbonSig C).Label}
    {w w' : List (Slab (ribbonSig C))} (h : IsSliceWord F s t X w Y)
    (h' : IsSliceWord F s t X' w' Y') : X = X' ∧ w = w' ∧ Y = Y' :=
  h.isSliceStack.unique h'.isSliceStack h.lt

end Published5
