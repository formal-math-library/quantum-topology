/-
Two graph strands at the boundary of a stated tangle, moved in a smooth family.
-/
import Canon.Lemmas.Skein.Wall.GraphStrands
import Canon.Lemmas.Skein.Wall.EndRibbonMove

/-!
# Moving two graph strands at the boundary

A stated tangle which inside the image of the standard half-ball under a chart `ψ` at the
boundary and a change of heights `f` consists of two graph ribbons
(`Skein.KRel.graphRibbon`) has a parametrisation with the two ribbons as end windows
(`Skein.KRel.exists_param_graphStrands`).  The engine for end windows then moves the two ribbons
in a smooth family.  This file reads the result in terms of the pictures: the new tangle is the
new pair of graph ribbons inside the half-ball, the old tangle outside, and its states are the
old ones, the two ends of the ribbons keeping their labels.

## Main results

* `Skein.KRel.exists_isotopicB_graphRibbons`: two graph strands moving in a smooth family with
  fixed end heights give an isotopic stated tangle.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KRel

/-! ### The points of a graph ribbon in window coordinates -/

section Points

variable {Y Z : ℝ → ℝ}

/-- The point of a graph ribbon over `x₀ = 20 τ` at the height `s / 4` above the middle line
lies on the ribbon and in the half-ball. -/
theorem halfZonePt_graph_mem (hYb : ∀ x ∈ Icc (0 : ℝ) 3, |Y x| < 3)
    (hZb : ∀ x ∈ Icc (0 : ℝ) 3, |Z x| < 11 / 4) {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 8))
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    halfZonePt ((20 * τ, Y (20 * τ)), Z (20 * τ) + s / 4) ∈
        graphRibbon Y Z ∩ standardHalfBall ∧
      (halfZonePt ((20 * τ, Y (20 * τ)), Z (20 * τ) + s / 4)).1.val 0 = 20 * τ := by
  have hx : 20 * τ ∈ Icc (0 : ℝ) 3 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h0 : (halfZonePt ((20 * τ, Y (20 * τ)), Z (20 * τ) + s / 4)).1.val 0 = 20 * τ := by
    change (halfPlanePt (20 * τ) (Y (20 * τ))).val 0 = _
    rw [halfPlanePt_val_zero, max_eq_left hx.1]
  have hz := abs_lt.1 (hZb _ hx)
  refine ⟨⟨⟨?_, ?_⟩, halfPlanePt_mem_standardHalfDisc hx.2 (hYb _ hx).le, ?_, ?_⟩, h0⟩
  · change (halfPlanePt (20 * τ) (Y (20 * τ))).val 1 =
      Y ((halfZonePt ((20 * τ, Y (20 * τ)), Z (20 * τ) + s / 4)).1.val 0)
    rw [h0]
    rfl
  · change |Z (20 * τ) + s / 4 -
      Z ((halfZonePt ((20 * τ, Y (20 * τ)), Z (20 * τ) + s / 4)).1.val 0)| ≤ 1 / 4
    rw [h0, add_sub_cancel_left, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · change -3 ≤ Z (20 * τ) + s / 4
    linarith [hs.1, hz.1]
  · change Z (20 * τ) + s / 4 ≤ 3
    linarith [hs.2, hz.2]

/-- A point of a graph ribbon over `x₀ ≤ 20 β` in window coordinates. -/
theorem exists_halfZonePt_graph_eq {q : EuclideanHalfSpace 2 × ℝ} (hq : q ∈ graphRibbon Y Z)
    {β : ℝ} (hq3 : q.1.val 0 ≤ 20 * β) :
    ∃ τ ∈ Icc (0 : ℝ) β, ∃ s ∈ Icc (-1 : ℝ) 1,
      halfZonePt ((20 * τ, Y (20 * τ)), Z (20 * τ) + s / 4) = q := by
  have hq0 : 0 ≤ q.1.val 0 := q.1.property
  obtain ⟨hqY, hqZ⟩ := hq
  have hqZ' := abs_le.1 hqZ
  have hmul : 20 * (q.1.val 0 / 20) = q.1.val 0 := by ring
  refine ⟨q.1.val 0 / 20, ⟨by positivity, by linarith⟩, 4 * (q.2 - Z (q.1.val 0)),
    ⟨by linarith, by linarith⟩, ?_⟩
  rw [hmul]
  refine Prod.ext (halfPlane_ext ?_ ?_) ?_
  · change (halfPlanePt (q.1.val 0) (Y (q.1.val 0))).val 0 = _
    rw [halfPlanePt_val_zero, max_eq_left hq0]
  · change (halfPlanePt (q.1.val 0) (Y (q.1.val 0))).val 1 = _
    rw [halfPlanePt_val_one]
    exact hqY.symm
  · change Z (q.1.val 0) + 4 * (q.2 - Z (q.1.val 0)) / 4 = q.2
    ring

/-- A point of a graph ribbon over `x₀ ≤ 3` lies in the half-ball. -/
theorem mem_standardHalfBall_of_mem_graphRibbon (hYb : ∀ x ∈ Icc (0 : ℝ) 3, |Y x| < 3)
    (hZb : ∀ x ∈ Icc (0 : ℝ) 3, |Z x| < 11 / 4) {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ graphRibbon Y Z) (hq3 : q.1.val 0 ≤ 3) : q ∈ standardHalfBall := by
  obtain ⟨p, hp, rfl⟩ := exists_modelGraphStrand_eq hq hq3
  exact modelGraphStrand_mem_standardHalfBall hYb hZb hp

/-- The other end of a rectangle is at the distance `1` from an end. -/
theorem fromEnd_endParam_of_ne {e b : Bool} (h : e ≠ b) : fromEnd e (endParam b) = 1 := by
  cases e <;> cases b <;> simp [fromEnd, endParam] at h ⊢

end Points

/-! ### Replacing the moving parts of two end windows -/

section Replace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a a₁ : Fin m → ℝ × ℝ → S × ℝ}
  {j : Fin 2 → Fin m} {e : Fin 2 → Bool} {Y Z Y' Z' : Fin 2 → ℝ → ℝ}

omit [IsManifold I ∞ S] in
/-- The points of a system of bands in which the parts of two rectangles at the distance at
most `1/10` from two of their ends have been replaced: the old points off the old parts, and
the points of the new parts. -/
theorem mem_bandSystemSet_replace_iff (hp : IsTangleParam I X c a)
    (hoff : ∀ j' p, (∀ k, j k = j' → fromEnd (e k) p.1 ∉ Icc (0 : ℝ) (1 / 10)) →
      a₁ j' p = a j' p) {y : S × ℝ} :
    y ∈ bandSystemSet c a₁ ↔
      (y ∈ bandSystemSet c a ∧ ¬ ∃ k, ∃ τ ∈ Icc (0 : ℝ) (1 / 10), ∃ s ∈ Icc (-1 : ℝ) 1,
        a (j k) (fromEnd (e k) τ, s) = y) ∨
      ∃ k, ∃ τ ∈ Icc (0 : ℝ) (1 / 10), ∃ s ∈ Icc (-1 : ℝ) 1,
        a₁ (j k) (fromEnd (e k) τ, s) = y := by
  have hmemR : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (1 / 10), ∀ s ∈ Icc (-1 : ℝ) 1,
      ((fromEnd (e k) τ, s) : ℝ × ℝ) ∈ bandRect := fun k τ hτ s hs =>
    ⟨fromEnd_mem_Icc (e k) ⟨hτ.1, hτ.2.trans (by norm_num)⟩, hs⟩
  constructor
  · rintro (hy | hy)
    · refine Or.inl ⟨Or.inl hy, ?_⟩
      rintro ⟨k, τ, hτ, s, hs, rfl⟩
      exact Set.disjoint_left.1 hp.1.2.2.2.2.2 hy
        (mem_iUnion.2 ⟨j k, _, hmemR k τ hτ s hs, rfl⟩)
    · obtain ⟨j', p, hpR, rfl⟩ := mem_iUnion.1 hy
      by_cases hmov : ∃ k, j k = j' ∧ fromEnd (e k) p.1 ∈ Icc (0 : ℝ) (1 / 10)
      · obtain ⟨k, rfl, hk⟩ := hmov
        exact Or.inr ⟨k, _, hk, p.2, hpR.2, by rw [fromEnd_fromEnd]⟩
      · have hoff' := hoff j' p fun k hk hmem => hmov ⟨k, hk, hmem⟩
        refine Or.inl ⟨Or.inr (mem_iUnion.2 ⟨j', p, hpR, hoff'.symm⟩), ?_⟩
        rintro ⟨k, τ, hτ, s, hs, heq⟩
        rw [hoff'] at heq
        obtain ⟨hj, hpp⟩ := hp.1.2.2.2.1 (j k) j' _ (hmemR k τ hτ s hs) p hpR heq
        refine hmov ⟨k, hj, ?_⟩
        rw [← hpp]
        change fromEnd (e k) (fromEnd (e k) τ) ∈ _
        rw [fromEnd_fromEnd]
        exact hτ
  · rintro (⟨hy, hnot⟩ | ⟨k, τ, hτ, s, hs, rfl⟩)
    · rcases hy with hy | hy
      · exact Or.inl hy
      · obtain ⟨j', p, hpR, rfl⟩ := mem_iUnion.1 hy
        refine Or.inr (mem_iUnion.2 ⟨j', p, hpR, hoff j' p fun k hk hmem =>
          hnot ⟨k, _, hmem, p.2, hpR.2, ?_⟩⟩)
        rw [fromEnd_fromEnd, hk]
    · exact Or.inr (mem_iUnion.2 ⟨j k, _, hmemR k τ hτ s hs, rfl⟩)

omit [IsManifold I ∞ S] [ChartedSpace H S] [TopologicalSpace S] in
/-- The parts at the distance at most `1/10` from the ends of two end windows along graph
ribbons are the points of the two ribbons over `x₀ ≤ 2`. -/
theorem exists_window_eq_iff
    (hwin : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
      a (j k) (fromEnd (e k) τ, s) =
        halfChart ψ f ((20 * τ, Y k (20 * τ)), Z k (20 * τ) + s / 4))
    (hYb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Y k x| < 3)
    (hZb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Z k x| < 11 / 4) {y : S × ℝ} :
    (∃ k, ∃ τ ∈ Icc (0 : ℝ) (1 / 10), ∃ s ∈ Icc (-1 : ℝ) 1,
        a (j k) (fromEnd (e k) τ, s) = y) ↔
      ∃ q ∈ graphRibbon (Y 0) (Z 0) ∪ graphRibbon (Y 1) (Z 1),
        q.1.val 0 ≤ 2 ∧ Prod.map ψ f q = y := by
  have hunion : ∀ (k : Fin 2) (q : EuclideanHalfSpace 2 × ℝ), q ∈ graphRibbon (Y k) (Z k) →
      q ∈ graphRibbon (Y 0) (Z 0) ∪ graphRibbon (Y 1) (Z 1) := by
    intro k q hq
    fin_cases k
    · exact Or.inl hq
    · exact Or.inr hq
  constructor
  · rintro ⟨k, τ, hτ, s, hs, rfl⟩
    have hτ8 : τ ∈ Icc (0 : ℝ) (1 / 8) := ⟨hτ.1, hτ.2.trans (by norm_num)⟩
    obtain ⟨⟨hq, -⟩, hq0⟩ := halfZonePt_graph_mem (hYb k) (hZb k) hτ8 hs
    exact ⟨_, hunion k _ hq, by rw [hq0]; linarith [hτ.2], (hwin k τ hτ8 s hs).symm⟩
  · rintro ⟨q, hq, hq2, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, q ∈ graphRibbon (Y k) (Z k) := by
      rcases hq with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨τ, hτ, s, hs, hpt⟩ := exists_halfZonePt_graph_eq (β := 1 / 10) hk (by linarith)
    refine ⟨k, τ, hτ, s, hs, ?_⟩
    rw [hwin k τ ⟨hτ.1, hτ.2.trans (by norm_num)⟩ s hs, ← hpt]
    rfl

/-- **The picture after a replacement of two graph ribbons.**  If the parts of two end windows
along the graph ribbons `(Y, Z)` at the distance at most `1/10` from the ends are replaced by
the parts of the graph ribbons `(Y', Z')`, which agree with the old ones where `x₀ ≥ 2`, the
new bands are the new ribbons inside the half-ball and the old bands outside. -/
theorem inter_image_standardHalfBall_of_replace (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hp : IsTangleParam I X c a)
    (hwin : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
      a (j k) (fromEnd (e k) τ, s) =
        halfChart ψ f ((20 * τ, Y k (20 * τ)), Z k (20 * τ) + s / 4))
    (hwin₁ : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
      a₁ (j k) (fromEnd (e k) τ, s) =
        halfChart ψ f ((20 * τ, Y' k (20 * τ)), Z' k (20 * τ) + s / 4))
    (hoff : ∀ j' p, (∀ k, j k = j' → fromEnd (e k) p.1 ∉ Icc (0 : ℝ) (1 / 10)) →
      a₁ j' p = a j' p)
    (hYb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Y k x| < 3)
    (hZb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Z k x| < 11 / 4)
    (hYb' : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Y' k x| < 3)
    (hZb' : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Z' k x| < 11 / 4)
    (hfix : ∀ k x, 2 ≤ x → Y' k x = Y k x ∧ Z' k x = Z k x)
    (hT : bandSystemSet c a ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
      ((graphRibbon (Y 0) (Z 0) ∪ graphRibbon (Y 1) (Z 1)) ∩ standardHalfBall)) :
    bandSystemSet c a₁ ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
        ((graphRibbon (Y' 0) (Z' 0) ∪ graphRibbon (Y' 1) (Z' 1)) ∩ standardHalfBall) ∧
      bandSystemSet c a₁ \ Prod.map ψ f '' standardHalfBall =
        bandSystemSet c a \ Prod.map ψ f '' standardHalfBall := by
  have hD := fun y : S × ℝ => exists_window_eq_iff (y := y) hwin hYb hZb
  have hD' := fun y : S × ℝ => exists_window_eq_iff (y := y) hwin₁ hYb' hZb'
  have hHB : ∀ q ∈ graphRibbon (Y 0) (Z 0) ∪ graphRibbon (Y 1) (Z 1), q.1.val 0 ≤ 3 →
      q ∈ standardHalfBall := by
    rintro q (hq | hq) hq3
    · exact mem_standardHalfBall_of_mem_graphRibbon (hYb 0) (hZb 0) hq hq3
    · exact mem_standardHalfBall_of_mem_graphRibbon (hYb 1) (hZb 1) hq hq3
  have hHB' : ∀ q ∈ graphRibbon (Y' 0) (Z' 0) ∪ graphRibbon (Y' 1) (Z' 1), q.1.val 0 ≤ 3 →
      q ∈ standardHalfBall := by
    rintro q (hq | hq) hq3
    · exact mem_standardHalfBall_of_mem_graphRibbon (hYb' 0) (hZb' 0) hq hq3
    · exact mem_standardHalfBall_of_mem_graphRibbon (hYb' 1) (hZb' 1) hq hq3
  have hcongr : ∀ q : EuclideanHalfSpace 2 × ℝ, 2 ≤ q.1.val 0 →
      (q ∈ graphRibbon (Y 0) (Z 0) ∪ graphRibbon (Y 1) (Z 1) ↔
        q ∈ graphRibbon (Y' 0) (Z' 0) ∪ graphRibbon (Y' 1) (Z' 1)) := by
    intro q hq2
    have h : ∀ k, q ∈ graphRibbon (Y k) (Z k) ↔ q ∈ graphRibbon (Y' k) (Z' k) := fun k => by
      obtain ⟨h1, h2⟩ := hfix k _ hq2
      change (q.1.val 1 = Y k (q.1.val 0) ∧ |q.2 - Z k (q.1.val 0)| ≤ 1 / 4) ↔
        (q.1.val 1 = Y' k (q.1.val 0) ∧ |q.2 - Z' k (q.1.val 0)| ≤ 1 / 4)
      rw [h1, h2]
    exact or_congr (h 0) (h 1)
  constructor
  · ext y
    constructor
    · rintro ⟨hy, q₀, hq₀, rfl⟩
      rcases (mem_bandSystemSet_replace_iff hp hoff).1 hy with ⟨hya, hnot⟩ | hmov
      · have hmem : Prod.map ψ f q₀ ∈ Prod.map ψ f ''
            ((graphRibbon (Y 0) (Z 0) ∪ graphRibbon (Y 1) (Z 1)) ∩ standardHalfBall) := by
          rw [← hT]
          exact ⟨hya, mem_image_of_mem _ hq₀⟩
        obtain ⟨q, ⟨hqR, hqH⟩, hqe⟩ := hmem
        have hq2 : 2 < q.1.val 0 := by
          by_contra hle
          exact hnot ((hD _).2 ⟨q, hqR, not_lt.1 hle, hqe⟩)
        exact ⟨q, ⟨(hcongr q hq2.le).1 hqR, hqH⟩, hqe⟩
      · obtain ⟨q, hqR, hq2, hqe⟩ := (hD' _).1 hmov
        exact ⟨q, ⟨hqR, hHB' q hqR (by linarith)⟩, hqe⟩
    · rintro ⟨q, ⟨hqR, hqH⟩, rfl⟩
      refine ⟨(mem_bandSystemSet_replace_iff hp hoff).2 ?_, mem_image_of_mem _ hqH⟩
      rcases le_or_gt (q.1.val 0) 2 with hq2 | hq2
      · exact Or.inr ((hD' _).2 ⟨q, hqR, hq2, rfl⟩)
      · have hqR0 := (hcongr q hq2.le).2 hqR
        refine Or.inl ⟨?_, fun hmov => ?_⟩
        · have hmem : Prod.map ψ f q ∈
              bandSystemSet c a ∩ Prod.map ψ f '' standardHalfBall := by
            rw [hT]
            exact mem_image_of_mem _ ⟨hqR0, hqH⟩
          exact hmem.1
        · obtain ⟨q', hq'R, hq'2, hq'e⟩ := (hD _).1 hmov
          have hqq := injOn_prodMap hψ hf (hHB q' hq'R (by linarith)) hqH hq'e
          rw [hqq] at hq'2
          linarith
  · ext y
    constructor
    · rintro ⟨hy, hny⟩
      rcases (mem_bandSystemSet_replace_iff hp hoff).1 hy with ⟨hya, -⟩ | hmov
      · exact ⟨hya, hny⟩
      · obtain ⟨q, hqR, hq2, rfl⟩ := (hD' _).1 hmov
        exact absurd (mem_image_of_mem _ (hHB' q hqR (by linarith))) hny
    · rintro ⟨hy, hny⟩
      refine ⟨(mem_bandSystemSet_replace_iff hp hoff).2 (Or.inl ⟨hy, fun hmov => ?_⟩), hny⟩
      obtain ⟨q, hqR, hq2, rfl⟩ := (hD _).1 hmov
      exact hny (mem_image_of_mem _ (hHB q hqR (by linarith)))

omit [IsManifold I ∞ S] [ChartedSpace H S] [TopologicalSpace S] in
/-- The image of the end of a graph ribbon, in window coordinates. -/
theorem mem_image_graphRibbonEnd_iff {y z : ℝ} {p : S × ℝ} :
    p ∈ Prod.map ψ f '' graphRibbonEnd y z ↔
      ∃ s ∈ Icc (-1 : ℝ) 1, halfChart ψ f ((0, y), z + s / 4) = p := by
  constructor
  · rintro ⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩
    have hq2' := abs_le.1 hq2
    refine ⟨4 * (q.2 - z), ⟨by linarith, by linarith⟩, ?_⟩
    change (ψ (halfPlanePt 0 y), f (z + 4 * (q.2 - z) / 4)) = (ψ q.1, f q.2)
    have h1 : halfPlanePt 0 y = q.1 := by
      refine halfPlane_ext ?_ ?_
      · rw [halfPlanePt_val_zero, max_self]
        exact hq0.symm
      · rw [halfPlanePt_val_one]
        exact hq1.symm
    have h2 : z + 4 * (q.2 - z) / 4 = q.2 := by ring
    rw [h1, h2]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨halfZonePt ((0, y), z + s / 4), ⟨?_, ?_, ?_⟩, rfl⟩
    · change (halfPlanePt 0 y).val 0 = 0
      rw [halfPlanePt_val_zero, max_self]
    · rfl
    · change |z + s / 4 - z| ≤ 1 / 4
      rw [add_sub_cancel_left, abs_le]
      constructor <;> linarith [hs.1, hs.2]

omit [IsManifold I ∞ S] in
/-- **The states after a replacement of two ends.**  Let the state of a parametrisation be a
state `E` off the half-ball together with the two ends of two graph ribbons, which are the ends
`(j k, e k)` of the rectangles.  If these two ends are replaced by the ends of two other graph
ribbons, the other ends and their labels being kept, the new state is `E` together with the two
new ends, with the labels they have been given. -/
theorem bandEnds_eq_addEnds_of_endWindows {L : Type*} (hp : IsTangleParam I X c a)
    {y z y' z' : Fin 2 → ℝ} (hy : ∀ k, |y k| ≤ 3) (hz : ∀ k, |z k| ≤ 11 / 4)
    (hend : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1,
      a (j k) (endParam (e k), s) = halfChart ψ f ((0, y k), z k + s / 4))
    (hend₁ : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1,
      a₁ (j k) (endParam (e k), s) = halfChart ψ f ((0, y' k), z' k + s / 4))
    (hoff : ∀ j' b, (∀ k, (j k, e k) ≠ (j', b)) → ∀ s ∈ Icc (-1 : ℝ) 1,
      a₁ j' (endParam b, s) = a j' (endParam b, s))
    {σ σ' : Fin m → Bool → L} (hσ' : ∀ j' b, (∀ k, (j k, e k) ≠ (j', b)) → σ' j' b = σ j' b)
    {E : L → Set (S × ℝ)} (hE : ∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall))
    {μ ν : L}
    (hσ : bandEnds a σ = addEnds E (Prod.map ψ f '' graphRibbonEnd (y 0) (z 0))
      (Prod.map ψ f '' graphRibbonEnd (y 1) (z 1)) μ ν) :
    bandEnds a₁ σ' = addEnds E (Prod.map ψ f '' graphRibbonEnd (y' 0) (z' 0))
      (Prod.map ψ f '' graphRibbonEnd (y' 1) (z' 1)) (σ' (j 0) (e 0)) (σ' (j 1) (e 1)) := by
  -- the old ends lie in the half-ball
  have hUH : ∀ k, Prod.map ψ f '' graphRibbonEnd (y k) (z k) ⊆
      Prod.map ψ f '' standardHalfBall := by
    intro k
    refine image_mono ?_
    rintro q ⟨hq0, hq1, hq2⟩
    have hq2' := abs_le.1 hq2
    have hz' := abs_le.1 (hz k)
    refine ⟨fun i => ?_, ⟨by linarith, by linarith⟩⟩
    fin_cases i
    · change |q.1.val 0| ≤ 3
      rw [hq0]
      norm_num
    · change |q.1.val 1| ≤ 3
      rw [hq1]
      exact hy k
  -- the old ends are ends of the rectangles
  have hUe : ∀ k, ∀ p ∈ Prod.map ψ f '' graphRibbonEnd (y k) (z k),
      p ∈ endSegment a (j k, e k) := by
    intro k p hpU
    obtain ⟨s, hs, rfl⟩ := mem_image_graphRibbonEnd_iff.1 hpU
    exact ⟨s, hs, hend k s hs⟩
  funext l
  ext p
  constructor
  · intro hpl
    obtain ⟨⟨j', b⟩, hl, s, hs, rfl⟩ := mem_bandEnds_iff.1 hpl
    by_cases hr : ∃ k, (j k, e k) = (j', b)
    · obtain ⟨k, hk⟩ := hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      have hpU : a₁ (j k) (endParam (e k), s) ∈
          Prod.map ψ f '' graphRibbonEnd (y' k) (z' k) :=
        mem_image_graphRibbonEnd_iff.2 ⟨s, hs, (hend₁ k s hs).symm⟩
      fin_cases k
      · exact Or.inl (Or.inr ⟨hpU, hl⟩)
      · exact Or.inr ⟨hpU, hl⟩
    · have hne : ∀ k, (j k, e k) ≠ (j', b) := fun k hk => hr ⟨k, hk⟩
      have hpa : a₁ j' (endParam b, s) = a j' (endParam b, s) := hoff j' b hne s hs
      have hmem : a j' (endParam b, s) ∈ bandEnds a σ l :=
        mem_bandEnds_iff.2 ⟨(j', b), (hσ' j' b hne).symm.trans hl, s, hs, rfl⟩
      rw [hσ] at hmem
      rw [hpa]
      rcases hmem with (hmem | ⟨hmem, -⟩) | ⟨hmem, -⟩
      · exact Or.inl (Or.inl hmem)
      · exact absurd (hp.eq_of_mem_endSegment (hUe 0 _ hmem) ⟨s, hs, rfl⟩) (hne 0)
      · exact absurd (hp.eq_of_mem_endSegment (hUe 1 _ hmem) ⟨s, hs, rfl⟩) (hne 1)
  · rintro ((hpE | ⟨hpU, hl⟩) | ⟨hpU, hl⟩)
    · have hmem : p ∈ bandEnds a σ l := by
        rw [hσ]
        exact Or.inl (Or.inl hpE)
      obtain ⟨⟨j', b⟩, hl, s, hs, rfl⟩ := mem_bandEnds_iff.1 hmem
      have hne : ∀ k, (j k, e k) ≠ (j', b) := by
        intro k hk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        refine Set.disjoint_left.1 (hE l) hpE (hUH k ?_)
        exact mem_image_graphRibbonEnd_iff.2 ⟨s, hs, (hend k s hs).symm⟩
      exact mem_bandEnds_iff.2 ⟨(j', b), (hσ' j' b hne).trans hl, s, hs, hoff j' b hne s hs⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image_graphRibbonEnd_iff.1 hpU
      exact mem_bandEnds_iff.2 ⟨(j 0, e 0), hl, s, hs, hend₁ 0 s hs⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image_graphRibbonEnd_iff.1 hpU
      exact mem_bandEnds_iff.2 ⟨(j 1, e 1), hl, s, hs, hend₁ 1 s hs⟩

end Replace

/-! ### Moving two graph strands -/

section Move

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- Two different elements of `Fin 2` are `0` and `1`. -/
private theorem fin_two_of_ne : ∀ k k' : Fin 2, k ≠ k' → (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) := by
  decide

/-- **Two graph strands moving in a smooth family.**  `Y k u x`, `Z k u x` jointly smooth in
the time `u` and `x = x₀`; the tangle `T` is the picture of the time `0` inside the half-ball;
for `u ∈ [0, 1]` the family is fixed where `x₀ ≥ 2`, stays strictly inside the box, keeps the
heights of the two ends, and the two ribbons stay disjoint.  Then there is a stated tangle
`T₁`, isotopic to `T`, which is the picture of the time `1` inside the half-ball, equals `T`
outside, carries the states of `T` (the two ends keep their labels), and has a parametrisation
with the two new ribbons as lengthwise windows with vertical transversals. -/
theorem exists_isotopicB_graphRibbons [T2Space S] {L : Type} (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {Y Z : Fin 2 → ℝ → ℝ → ℝ}
    (hY : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => Y k q.1 q.2)
    (hZ : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => Z k q.1 q.2)
    (hfix : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, 2 ≤ x → Y k u x = Y k 0 x ∧ Z k u x = Z k 0 x)
    (hYb : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 3, |Y k u x| < 3)
    (hZb : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 3, |Z k u x| < 11 / 4)
    (hZ0 : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, Z k u 0 = Z k 0 0)
    (hdisj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 3, Y 0 u x = Y 1 u x →
      1 / 2 < |Z 0 u x - Z 1 u x|)
    {T : StatedTangle I (I.boundary S) L}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
      ((graphRibbon (Y 0 0) (Z 0 0) ∪ graphRibbon (Y 1 0) (Z 1 0)) ∩ standardHalfBall)) :
    ∃ T₁ : StatedTangle I (I.boundary S) L, T.IsotopicB T₁ ∧
      T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
        ((graphRibbon (Y 0 1) (Z 0 1) ∪ graphRibbon (Y 1 1) (Z 1 1)) ∩ standardHalfBall) ∧
      T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      (∀ (E : L → Set (S × ℝ)) (μ ν : L),
        (∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall)) →
        T.1.2 = addEnds E (Prod.map ψ f '' graphRibbonEnd (Y 0 0 0) (Z 0 0 0))
          (Prod.map ψ f '' graphRibbonEnd (Y 1 0 0) (Z 1 0 0)) μ ν →
        T₁.1.2 = addEnds E (Prod.map ψ f '' graphRibbonEnd (Y 0 1 0) (Z 0 1 0))
          (Prod.map ψ f '' graphRibbonEnd (Y 1 1 0) (Z 1 1 0)) μ ν) ∧
      ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a₁ : Fin m → ℝ × ℝ → S × ℝ)
        (σ : Fin m → Bool → L) (h₁ : IsTangleParam I (I.boundary S) c a₁) (j : Fin 2 → Fin m)
        (e : Fin 2 → Bool), T₁ = StatedTangle.ofParam h₁ σ ∧
        ∀ k, ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a₁ (j k) (fromEnd (e k) τ, s) =
          halfChart ψ f ((20 * τ, Y k 1 (20 * τ)), Z k 1 (20 * τ) + s / 4) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hYs : ∀ k u, ContDiff ℝ ∞ (Y k u) := fun k u =>
    (hY k).comp (contDiff_const.prodMk contDiff_id)
  have hZs : ∀ k u, ContDiff ℝ ∞ (Z k u) := fun k u =>
    (hZ k).comp (contDiff_const.prodMk contDiff_id)
  -- the normal form of the tangle
  obtain ⟨n, m, c, a, σ, hp, j, e, hTeq, hje, hwin⟩ := exists_param_graphStrands hψ hf
    (fun k => hYs k 0) (fun k => hZs k 0) (fun k => hYb k 0 h0) (fun k => hZb k 0 h0)
    (hdisj 0 h0) hT
  have hB : T.1.1 = bandSystemSet c a := by rw [hTeq]; rfl
  have hT' : bandSystemSet c a ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
      ((graphRibbon (Y 0 0) (Z 0 0) ∪ graphRibbon (Y 1 0) (Z 1 0)) ∩ standardHalfBall) := by
    rw [← hB]
    exact hT
  -- the hypotheses of the engine
  have hx3 : ∀ τ ∈ Icc (0 : ℝ) (1 / 8), 20 * τ ∈ Icc (0 : ℝ) 3 := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hbox : ∀ k : Fin 2, ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) (1 / 8),
      ∀ s ∈ Icc (-1 : ℝ) 1, curveRibbon (fun τ => 20 * τ) (fun τ => Y k u (20 * τ))
        (fun τ => Z k u (20 * τ)) (τ, s) ∈ halfBox := by
    intro k u hu τ hτ s hs
    have hz := abs_lt.1 (hZb k u hu _ (hx3 τ hτ))
    exact ⟨(hx3 τ hτ).1, (hx3 τ hτ).2, (hYb k u hu _ (hx3 τ hτ)).le,
      ⟨by change -3 ≤ Z k u (20 * τ) + s / 4; linarith [hs.1, hz.1],
        by change Z k u (20 * τ) + s / 4 ≤ 3; linarith [hs.2, hz.2]⟩⟩
  have hemb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k k' : Fin 2, ∀ τ ∈ Icc (0 : ℝ) (1 / 8),
      ∀ τ' ∈ Icc (0 : ℝ) (1 / 8), 20 * τ = 20 * τ' → Y k u (20 * τ) = Y k' u (20 * τ') →
      |Z k u (20 * τ) - Z k' u (20 * τ')| ≤ 1 / 2 → k = k' ∧ τ = τ' := by
    intro u hu k k' τ hτ τ' hτ' hX hYe hZe
    obtain rfl : τ = τ' := by linarith
    refine ⟨?_, rfl⟩
    by_contra hkk
    have key := hdisj u hu (20 * τ) (hx3 τ hτ)
    rcases fin_two_of_ne k k' hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hZe (not_le.2 (key hYe))
    · exact absurd hZe (not_le.2 (by rw [abs_sub_comm]; exact key hYe.symm))
  have hfree : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : Fin 2, ∀ τ ∈ Icc (0 : ℝ) (1 / 8),
      ∀ s ∈ Icc (-1 : ℝ) 1,
      halfChart ψ f (curveRibbon (fun τ => 20 * τ) (fun τ => Y k u (20 * τ))
        (fun τ => Z k u (20 * τ)) (τ, s)) ∈ bandSystemSet c a →
      ∃ k' τ' s', τ' ∈ Icc (0 : ℝ) (1 / 8) ∧ s' ∈ Icc (-1 : ℝ) 1 ∧
        halfChart ψ f (curveRibbon (fun τ => 20 * τ) (fun τ => Y k u (20 * τ))
          (fun τ => Z k u (20 * τ)) (τ, s)) = a (j k') (fromEnd (e k') τ', s') := by
    intro u hu k τ hτ s hs hmem
    obtain ⟨⟨-, hqH⟩, hq0⟩ := halfZonePt_graph_mem (hYb k u hu) (hZb k u hu) hτ hs
    have hmem' : Prod.map ψ f (halfZonePt ((20 * τ, Y k u (20 * τ)), Z k u (20 * τ) + s / 4)) ∈
        Prod.map ψ f '' ((graphRibbon (Y 0 0) (Z 0 0) ∪ graphRibbon (Y 1 0) (Z 1 0)) ∩
          standardHalfBall) := by
      rw [← hT']
      exact ⟨hmem, mem_image_of_mem _ hqH⟩
    obtain ⟨q', ⟨hq'R, hq'H⟩, hq'e⟩ := hmem'
    have hqq := injOn_prodMap hψ hf hq'H hqH hq'e
    rw [hqq] at hq'R
    obtain ⟨k', hk'⟩ : ∃ k', halfZonePt ((20 * τ, Y k u (20 * τ)), Z k u (20 * τ) + s / 4) ∈
        graphRibbon (Y k' 0) (Z k' 0) := by
      rcases hq'R with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨τ', hτ', s', hs', hpt⟩ := exists_halfZonePt_graph_eq (β := 1 / 8) hk'
      (by rw [hq0]; linarith [hτ.2])
    refine ⟨k', τ', s', hτ', hs', ?_⟩
    rw [hwin k' τ' hτ' s' hs']
    change Prod.map ψ f (halfZonePt ((20 * τ, Y k u (20 * τ)), Z k u (20 * τ) + s / 4)) =
      Prod.map ψ f (halfZonePt ((20 * τ', Y k' 0 (20 * τ')), Z k' 0 (20 * τ') + s' / 4))
    rw [hpt]
  have hderiv : ∀ τ : ℝ, deriv (fun τ : ℝ => 20 * τ) τ = 20 := fun τ => by
    simp
  -- the moving windows
  obtain ⟨a₁, h₁, hiso, hwin₁, hoff⟩ := IsTangleParam.exists_isotopicB_endWindows hψ hf hp
    (ι := Fin 2) (j := j) (e := e) (w := fun _ => 1 / 8) (v := fun _ => 1 / 10)
    (X := fun _ _ τ => 20 * τ) (Y := fun k u τ => Y k u (20 * τ))
    (Z := fun k u τ => Z k u (20 * τ)) hje
    (fun _ => ⟨by norm_num, by norm_num, by norm_num⟩) (fun _ _ _ _ => by norm_num)
    (fun k τ hτ s hs => hwin k τ hτ s hs)
    (fun _ => contDiff_const.mul contDiff_snd)
    (fun k => (hY k).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    (fun k => (hZ k).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    (fun k u hu τ hτ => ⟨rfl, hfix k u hu _ (by linarith [hτ.1])⟩)
    (fun _ _ _ => mul_zero 20) (fun _ _ _ τ hτ => by linarith [hτ.1])
    (fun k u hu => by
      rw [mul_zero]
      exact hZ0 k u hu)
    (fun _ _ _ τ _ => Or.inl (by
      rw [hderiv]
      norm_num))
    hbox hemb hfree
  have hwin₁' : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
      a₁ (j k) (fromEnd (e k) τ, s) =
        halfChart ψ f ((20 * τ, Y k 1 (20 * τ)), Z k 1 (20 * τ) + s / 4) :=
    fun k τ hτ s hs => hwin₁ k τ hτ s hs
  have hset := inter_image_standardHalfBall_of_replace hψ hf hp hwin hwin₁' hoff
    (fun k => hYb k 0 h0) (fun k => hZb k 0 h0) (fun k => hYb k 1 h1) (fun k => hZb k 1 h1)
    (fun k x hx => hfix k 1 h1 x hx) hT'
  refine ⟨StatedTangle.ofParam h₁ σ, ?_, hset.1, ?_, fun E μ ν hE hσ => ?_, n, m, c, a₁, σ, h₁,
    j, e, rfl, hwin₁'⟩
  · rw [hTeq]
    exact hiso σ
  · rw [hB]
    exact hset.2
  · -- the states
    have hσ' : bandEnds a σ = addEnds E (Prod.map ψ f '' graphRibbonEnd (Y 0 0 0) (Z 0 0 0))
        (Prod.map ψ f '' graphRibbonEnd (Y 1 0 0) (Z 1 0 0)) μ ν := by
      rw [← hσ, hTeq]
      rfl
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := ⟨le_rfl, by norm_num⟩
    have h03 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
    have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    have hend : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, a (j k) (endParam (e k), s) =
        halfChart ψ f ((0, Y k 0 0), Z k 0 0 + s / 4) := by
      intro k s hs
      have := hwin k 0 h00 s hs
      rw [fromEnd_zero, mul_zero] at this
      exact this
    have hend₁ : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, a₁ (j k) (endParam (e k), s) =
        halfChart ψ f ((0, Y k 1 0), Z k 1 0 + s / 4) := by
      intro k s hs
      have := hwin₁' k 0 h00 s hs
      rw [fromEnd_zero, mul_zero] at this
      exact this
    have hoffe : ∀ j' b, (∀ k, (j k, e k) ≠ (j', b)) → ∀ s ∈ Icc (-1 : ℝ) 1,
        a₁ j' (endParam b, s) = a j' (endParam b, s) := by
      intro j' b hne s _
      refine hoff j' (endParam b, s) fun k hk hmem => ?_
      have h2 : fromEnd (e k) (endParam b) = 1 :=
        fromEnd_endParam_of_ne fun h => hne k (Prod.ext hk h)
      have h3 : (1 : ℝ) ≤ 1 / 10 := h2 ▸ hmem.2
      norm_num at h3
    have hres := bandEnds_eq_addEnds_of_endWindows (σ := σ) (σ' := σ) hp
      (y := fun k => Y k 0 0) (z := fun k => Z k 0 0) (y' := fun k => Y k 1 0)
      (z' := fun k => Z k 1 0) (fun k => (hYb k 0 h0 0 h03).le) (fun k => (hZb k 0 h0 0 h03).le)
      hend hend₁ hoffe (fun _ _ _ => rfl) hE hσ'
    have hlab : ∀ k, ∀ l : L, a (j k) (endParam (e k), 0) ∈
        addEnds E (Prod.map ψ f '' graphRibbonEnd (Y 0 0 0) (Z 0 0 0))
          (Prod.map ψ f '' graphRibbonEnd (Y 1 0 0) (Z 1 0 0)) μ ν l → σ (j k) (e k) = l :=
      fun k l hl => hp.label_eq_of_mem_addEnds hσ' (e := (j k, e k)) ⟨0, hs0, rfl⟩ hl
    have hU : ∀ k, a (j k) (endParam (e k), 0) ∈
        Prod.map ψ f '' graphRibbonEnd (Y k 0 0) (Z k 0 0) := fun k =>
      mem_image_graphRibbonEnd_iff.2 ⟨0, hs0, (hend k 0 hs0).symm⟩
    have hμ : σ (j 0) (e 0) = μ := hlab 0 μ (Or.inl (Or.inr ⟨hU 0, rfl⟩))
    have hν : σ (j 1) (e 1) = ν := hlab 1 ν (Or.inr ⟨hU 1, rfl⟩)
    rw [hμ, hν] at hres
    exact hres

end Move

end KRel

end Skein
