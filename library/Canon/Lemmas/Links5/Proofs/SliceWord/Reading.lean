import Canon.Lemmas.Links5.Proofs.SliceWord.Part
import Canon.Lemmas.Links5.Proofs.SliceWord.Row
import Canon.Lemmas.Links5.Proofs.SliceWord.Sides

/-!
# Slices of the figure of a layout

A slab of the figure with one elementary piece reads as a slice, and a slab without one as no slice.

## Main statements

* `Links5.SliceWord.isSliceWord_of_isPiece`: the slice of a piece.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 Autonomous.WordCat
open RibbonGraphB (unitSquare outward)
open RibbonSkein.OtherBridge (labelArrow)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

variable (C) in
/-- The labels of strands. -/
def labels (l : List (Fin C.size)) : List (ribbonSig V).Label := l.map fun i => ⟨C.strandEnd i⟩

/-- Strands that are in order at every height between two levels are parallel. -/
theorem areParallel_part {l : List (Fin C.size)} {p q : ℝ} (h : ∀ y ∈ Icc p q, C.IsOrdered y l) :
    AreParallel (l.map (part C p q)) p q (labels C l) := by
  refine ⟨by simp [labels, part, Function.comp_def], fun a ha => ?_, List.pairwise_map.2
    (List.pairwise_iff_getElem.2 fun i j hi hj hij y hy =>
      List.pairwise_iff_getElem.1 (h y hy.1) i j hi hj hij)⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact ⟨rfl, rfl⟩

/-- A slab with one elementary piece reads as one slice. The piece has the strands `D` at its lower
level and the strands `U` at its upper level. -/
theorem isSliceWord_of_isPiece (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
    (hfar : ∀ c n, n ≠ .inr (.inl c) → 2 * ε < |L.pos n 1 - L.coupon c 1|)
    {s c e d t x : ℝ} {N : Set (Fin C.size)} (hS : IsSlab C s e t) (hN : IsPiece C e x N)
    (hε : ∀ b, L.coupon b 1 ≠ e → ∀ y ∈ Icc s t, ε ≤ |y - L.coupon b 1|)
    {P : List (LevelStrand V)} {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)}
    {g : Gen (ribbonSig V)} (hg : DrawsPiece P K s c d t g) (hsc : s < c) (hdt : d < t)
    (hP : ∀ a ∈ P, ∃ p q, ∃ i ∈ N, a = part C p q i ∧ C.lo i ≤ p ∧ q ≤ C.hi i ∧ s ≤ p ∧ q ≤ t ∧
      ∀ y ∈ Icc p q, IsShown L C ε i y)
    (hPN : ∀ i ∈ N, ∀ y ∈ Icc s t, y ∈ Icc (C.lo i) (C.hi i) → IsShown L C ε i y →
      ∃ p q, part C p q i ∈ P ∧ y ∈ Icc p q)
    (hK : K = {w | ∃ b, w = (κ b, labelArrow (S.label b)) ∧ ∃ q, (κ b q).2.2 ∈ Icc s t})
    (hside : ∀ w ∈ K, ∀ q, ∀ i, e ∈ Icc (C.lo i) (C.hi i) →
      (C.place i e 0 < x → C.place i (w.1 q).2.2 0 < (w.1 q).2.1) ∧
      (x < C.place i e 0 → (w.1 q).2.1 < C.place i (w.1 q).2.2 0))
    {D U : List (Fin C.size)} (hD : ∀ i, i ∈ D ↔ i ∈ N ∧ C.lo i < e) (hDs : C.IsOrdered s D)
    (hDg : g.dom = labels C D) (hU : ∀ i, i ∈ U ↔ i ∈ N ∧ e < C.hi i) (hUt : C.IsOrdered t U)
    (hUg : g.cod = labels C U) :
    ∃ l w l', IsRow C s l ∧ IsRow C t l' ∧
      IsSliceWord (figure L κ ε) s t (labels C l) w (labels C l') := by
  obtain ⟨A, B, hAB, hA, hB⟩ := hN.exists_sides
  have hlt := hC.lo_lt_hi
  have hsA : ∀ i ∈ A ++ B, e ∈ Icc (C.lo i) (C.hi i) ∧ C.lo i ≤ s ∧ t ≤ C.hi i := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact ⟨((hA i).1 hi).1, hN.lo_le_and_le_hi hS ((hA i).1 hi).1 ((hA i).1 hi).2.ne⟩
    · exact ⟨((hB i).1 hi).1, hN.lo_le_and_le_hi hS ((hB i).1 hi).1 ((hB i).1 hi).2.ne'⟩
  have hst := hS.lt.trans hS.gt
  -- the strands beside the piece keep their order
  have hABy : ∀ y ∈ Icc s t, C.IsOrdered y (A ++ B) := fun y hy =>
    (List.Pairwise.and_mem.1 hAB).imp fun {i j} ⟨hi, hj, hij⟩ =>
      hS.place_lt hC.isGraphs hy ⟨(hsA i hi).2.1.trans hy.1, hy.2.trans (hsA i hi).2.2⟩
        ⟨(hsA j hj).2.1.trans hy.1, hy.2.trans (hsA j hj).2.2⟩ (hsA i hi).1 (hsA j hj).1 hij
  -- the strands of the piece are between them
  have hbetween : ∀ i ∈ N, ∀ y ∈ Icc s t, y ∈ Icc (C.lo i) (C.hi i) →
      (∀ a ∈ A, C.place a y 0 < C.place i y 0) ∧ ∀ b ∈ B, C.place i y 0 < C.place b y 0 :=
    fun i hi y hy hiy => by
      have hi' := (hN.mem_iff i).1 hi
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · have := hsA a (List.mem_append_left _ ha)
        exact hS.place_lt hC.isGraphs hy ⟨this.2.1.trans hy.1, hy.2.trans this.2.2⟩ hiy this.1 hi'.1
          (hi'.2 ▸ ((hA a).1 ha).2)
      · have := hsA b (List.mem_append_right _ hb)
        exact hS.place_lt hC.isGraphs hy hiy ⟨this.2.1.trans hy.1, hy.2.trans this.2.2⟩ hi'.1 this.1
          (hi'.2 ▸ ((hB b).1 hb).2)
  have hrow : ∀ {y : ℝ} {D : List (Fin C.size)}, y ∈ Icc s t → C.IsOrdered y D →
      (∀ i, i ∈ D ↔ i ∈ N ∧ y ∈ Icc (C.lo i) (C.hi i)) → IsRow C y (A ++ (D ++ B)) :=
    fun {y D} hy hDy hDN => by
      refine ⟨List.pairwise_append.2 ⟨(List.pairwise_append.1 (hABy y hy)).1,
        List.pairwise_append.2 ⟨hDy, (List.pairwise_append.1 (hABy y hy)).2.1, fun i hi j hj =>
          (hbetween i ((hDN i).1 hi).1 y hy ((hDN i).1 hi).2).2 j hj⟩, fun i hi j hj => ?_⟩,
        fun i => ?_⟩
      · rcases List.mem_append.1 hj with hj | hj
        · exact (hbetween j ((hDN j).1 hj).1 y hy ((hDN j).1 hj).2).1 i hi
        · exact (List.pairwise_append.1 (hABy y hy)).2.2 i hi j hj
      · constructor
        · intro hi
          rcases List.mem_append.1 hi with hi | hi
          · have := hsA i (List.mem_append_left _ hi)
            exact ⟨this.2.1.trans hy.1, hy.2.trans this.2.2⟩
          rcases List.mem_append.1 hi with hi | hi
          · exact ((hDN i).1 hi).2
          · have := hsA i (List.mem_append_right _ hi)
            exact ⟨this.2.1.trans hy.1, hy.2.trans this.2.2⟩
        · intro hi
          have he := hS.mem hy hi
          rcases lt_trichotomy (C.place i e 0) x with h | h | h
          · exact List.mem_append_left _ ((hA i).2 ⟨he, h⟩)
          · exact List.mem_append_right _ (List.mem_append_left _ ((hDN i).2
              ⟨(hN.mem_iff i).2 ⟨he, h⟩, hi⟩))
          · exact List.mem_append_right _ (List.mem_append_right _ ((hB i).2 ⟨he, h⟩))
  have hshown : ∀ i ∈ A ++ B, ∀ y ∈ Icc s t, IsShown L C ε i y := fun i hi y hy b hb =>
    hε b (fun hbe => by
      have hiN := hN.of_end i (by rwa [hbe] at hb)
      have hx := ((hN.mem_iff i).1 hiN).2
      rcases List.mem_append.1 hi with hi | hi
      exacts [((hA i).1 hi).2.ne hx, ((hB i).1 hi).2.ne' hx]) y hy
  refine ⟨A ++ (D ++ B), [⟨labels C A, g, labels C B⟩], A ++ (U ++ B),
    hrow (left_mem_Icc.2 hst.le) hDs fun i => ?_, hrow (right_mem_Icc.2 hst.le) hUt fun i => ?_, ?_⟩
  · rw [hD]
    refine and_congr_right fun hi => ⟨fun h => ⟨?_, hS.lt.le.trans ((hN.mem_iff i).1 hi).1.2⟩,
      fun h => h.1.trans_lt hS.lt⟩
    by_contra! h'
    exact h.ne (hS.lo i ⟨h', h.le.trans hS.gt.le⟩)
  · rw [hU]
    refine and_congr_right fun hi => ⟨fun h => ⟨((hN.mem_iff i).1 hi).1.1.trans hS.gt.le, ?_⟩,
      fun h => hS.gt.trans_le h.2⟩
    by_contra! h'
    exact h.ne' (hS.hi i ⟨hS.lt.le.trans h.le, h'⟩)
  · have hsrc : ∀ {D : List (Fin C.size)} {X}, X = labels C D →
        labels C (A ++ (D ++ B)) = labels C A ++ (X ++ labels C B) := fun h => by
      simp [labels, h]
    rw [hsrc hDg, hsrc hUg]
    refine .slice (σ := ⟨labels C A, g, labels C B⟩) ⟨A.map (part C s t), P, B.map (part C s t), K,
      c, d, hsc, hdt, ?_, areParallel_part fun y hy => (List.pairwise_append.1 (hABy y hy)).1, hg,
      areParallel_part fun y hy => (List.pairwise_append.1 (hABy y hy)).2.1, ?_, ?_, ?_⟩
    · rw [hK]
      refine isDrawnBy_of_parts hs hC hfar (fun a ha => ?_) fun i y hy hi hv => ?_
      · simp only [List.mem_append, List.mem_map] at ha
        rcases ha with (⟨i, hi, rfl⟩ | ha) | ⟨i, hi, rfl⟩
        · have hi := List.mem_append_left B hi
          exact ⟨s, t, i, rfl, (hsA i hi).2.1, (hsA i hi).2.2, hshown i hi⟩
        · obtain ⟨p, q, i, -, rfl, h₁, h₂, -, -, h₃⟩ := hP a ha
          exact ⟨p, q, i, rfl, h₁, h₂, h₃⟩
        · have hi := List.mem_append_right A hi
          exact ⟨s, t, i, rfl, (hsA i hi).2.1, (hsA i hi).2.2, hshown i hi⟩
      · have he := hS.mem hy hi
        simp only [List.mem_append]
        rcases lt_trichotomy (C.place i e 0) x with h | h | h
        · exact ⟨s, t, .inl (.inl (List.mem_map_of_mem ((hA i).2 ⟨he, h⟩))), hy⟩
        · obtain ⟨p, q, hpq, h⟩ := hPN i ((hN.mem_iff i).2 ⟨he, h⟩) y hy hi hv
          exact ⟨p, q, .inl (.inr hpq), h⟩
        · exact ⟨s, t, .inr (List.mem_map_of_mem ((hB i).2 ⟨he, h⟩)), hy⟩
    · rintro _ ha' b hb'' y ⟨hy, hyb⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      rcases List.mem_append.1 hb'' with hb | hb'
      · obtain ⟨p, q, i, hi, rfl, h₁, h₂, -⟩ := hP b hb
        exact (hbetween i hi y hy ⟨h₁.trans hyb.1, hyb.2.trans h₂⟩).1 a ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
        exact (List.pairwise_append.1 (hABy y hy)).2.2 a ha b hb
    · rintro b hb _ ha' y ⟨hyb, hy⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      obtain ⟨p, q, i, hi, rfl, h₁, h₂, -⟩ := hP b hb
      exact (hbetween i hi y hy ⟨h₁.trans hyb.1, hyb.2.trans h₂⟩).2 a ha
    · refine fun w hw q => ⟨fun _ ha' => ?_, fun _ ha' => ?_⟩ <;>
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      · exact (hside w hw q a ((hA a).1 ha).1).1 ((hA a).1 ha).2
      · exact (hside w hw q a ((hB a).1 ha).1).2 ((hB a).1 ha).2

end Links5.SliceWord
