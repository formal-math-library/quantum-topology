/-
The leg tangles of the lifts of a cup move in normal form, and their exchange of states.
-/
import Canon.Lemmas.Skein.Cut.CapLift

/-!
# The leg tangles of a lifted cup move and the exchange of states

Let `X` and `Y μ ν` be lifts of the two members of a cup move in normal form, in the charts
`ψp`, `ψm` at the boundary (`Skein.IsCapMoveLift`).  A *leg tangle* is a stated tangle `L` whose
bands are those of `Y μ ν` outside the half-box of `ψp`: the lift of the finger without its
returning arc.  This file describes the leg tangles in the chart `ψm`.

## Main statements

* `Skein.IsCapMoveLift.disjoint_halfBalls`: the two half-boxes are disjoint.
* `Skein.IsCapMoveLift.fst_eq`: the lifts `Y μ ν` of the second member have the same bands.
* `Skein.IsCapMoveLift.leg_inter_neg`, `Skein.IsCapMoveLift.leg_diff_neg`: in the half-box of
  `ψm` a leg tangle is the turned half of the finger, and outside it is `X`.
* `Skein.IsCapMoveLift.noEndBetween_neg`: no end of `X` lies between the heights of the two new
  ends in the half-box of `ψm`.
* `Skein.IsCapMoveLift.isStateExchange`: for the sign `1`, the leg tangles with the states
  `(-, +)` and `(+, -)` on the higher and the lower new end, and the tangle `X`, are related by
  an exchange of states (`Skein.StatedTangle.IsStateExchange`) in the chart `ψm`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψp ψm : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {ε : ℝ} {X : StatedSurfaceTangle (𝓡∂ 2) S}
  {Y : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S}

/-- The half-boxes of the two charts of a lifted cup move are disjoint. -/
theorem IsCapMoveLift.disjoint_halfBalls (h : IsCapMoveLift o ψp ψm f ε X Y) :
    Disjoint (Prod.map ψp f '' standardHalfBall) (Prod.map ψm f '' standardHalfBall) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  exact h.ne p.1 hp.1 q.1 hq.1 (congrArg Prod.fst he).symm

/-- The lifts `Y μ ν` of the second member of a cup move have the same bands for all states
`μ`, `ν` of the new ends: they differ in their states only. -/
theorem IsCapMoveLift.fst_eq (h : IsCapMoveLift o ψp ψm f ε X Y) (μ ν μ' ν' : ℤˣ) :
    (Y μ ν).1.1 = (Y μ' ν').1.1 := by
  have key : ∀ A : Set (S × ℝ), A = A ∩ Prod.map ψp f '' standardHalfBall ∪
      A ∩ Prod.map ψm f '' standardHalfBall ∪
      A \ (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) := fun A => by
    rw [← Set.inter_union_distrib_left, Set.inter_union_sdiff]
  rw [key (Y μ ν).1.1, key (Y μ' ν').1.1, h.inter_pos' μ ν, h.inter_pos' μ' ν', h.inter_neg' μ ν,
    h.inter_neg' μ' ν', ← h.diff_eq μ ν, ← h.diff_eq μ' ν']

/-- A leg tangle in the half-box of `ψm`: the half `x₀ ≤ 0` of the finger, turned. -/
theorem IsCapMoveLift.leg_inter_neg (h : IsCapMoveLift o ψp ψm f ε X Y) {μ ν : ℤˣ}
    {L : StatedSurfaceTangle (𝓡∂ 2) S}
    (hL : L.1.1 = (Y μ ν).1.1 \ Prod.map ψp f '' standardHalfBall) :
    L.1.1 ∩ Prod.map ψm f '' standardHalfBall = Prod.map ψm f ''
      ({p | ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallCapFinger ε} ∩
        standardHalfBall) := by
  rw [hL, ← h.inter_neg' μ ν]
  ext q
  constructor
  · rintro ⟨⟨hq, -⟩, hM⟩
    exact ⟨hq, hM⟩
  · rintro ⟨hq, hM⟩
    exact ⟨⟨hq, fun hP => Set.disjoint_left.1 h.disjoint_halfBalls hP hM⟩, hM⟩

/-- A leg tangle outside the half-box of `ψm`: there it is the tangle `X`. -/
theorem IsCapMoveLift.leg_diff_neg (h : IsCapMoveLift o ψp ψm f ε X Y) {μ ν : ℤˣ}
    {L : StatedSurfaceTangle (𝓡∂ 2) S}
    (hL : L.1.1 = (Y μ ν).1.1 \ Prod.map ψp f '' standardHalfBall) :
    L.1.1 \ Prod.map ψm f '' standardHalfBall = X.1.1 \ Prod.map ψm f '' standardHalfBall := by
  rw [hL]
  ext q
  constructor
  · rintro ⟨⟨hq, hP⟩, hM⟩
    have hq' : q ∈ (Y μ ν).1.1 \
        (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) :=
      ⟨hq, fun h' => h'.elim hP hM⟩
    rw [← h.diff_eq μ ν] at hq'
    exact ⟨hq'.1, hM⟩
  · rintro ⟨hq, hM⟩
    have hP : q ∉ Prod.map ψp f '' standardHalfBall := fun hP =>
      Set.disjoint_left.1 h.disjoint_pos hP hq
    have hq' : q ∈ X.1.1 \
        (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) :=
      ⟨hq, fun h' => h'.elim hP hM⟩
    rw [h.diff_eq μ ν] at hq'
    exact ⟨⟨hq'.1, hP⟩, hM⟩

/-- No end of `X` lies between the two new ends in the half-box of `ψm`: the heights between
them are heights that the ends of `X` over this boundary component avoid. -/
theorem IsCapMoveLift.noEndBetween_neg (h : IsCapMoveLift o ψp ψm f ε X Y) (η : ℝ) :
    NoEndBetween (𝓡∂ 2) X.1.1 (ψm 0) (Prod.map ψm f '' turnEndLower η)
      (Prod.map ψm f '' turnEndUpper η) := by
  rintro p hp hb hc _ ⟨a, ⟨-, -, ha⟩, rfl⟩ _ ⟨b, ⟨-, -, hb'⟩, rfl⟩ hmem
  have ha' := abs_le.1 ha
  have hb'' := abs_le.1 hb'
  have hab : a.2 ≤ b.2 := by linarith
  obtain ⟨t, ht, hft⟩ :=
    intermediate_value_Icc hab h.isHeightChange.1.continuous.continuousOn hmem
  exact h.notMem_heights p hp hb (Or.inr hc)
    ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hft⟩

/-- **The exchange of states of the legs.**  For the sign `1`, the leg tangles with the states
`(-, +)` and `(+, -)` on the higher and the lower new end in the half-box of `ψm`, and the
tangle `X`, are related by an exchange of states, in the chart `ψm`: there the legs are the two
standard strands and `X` is the standard cap. -/
theorem IsCapMoveLift.isStateExchange (h : IsCapMoveLift o ψp ψm f 1 X Y)
    {L : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S}
    (hL : ∀ μ ν, (L μ ν).1.1 = (Y μ ν).1.1 \ Prod.map ψp f '' standardHalfBall)
    (hLs : ∀ μ ν, (L μ ν).1.2 = addEnds X.1.2 (Prod.map ψm f '' turnEndUpper (-1))
      (Prod.map ψm f '' turnEndLower (-1)) μ ν) :
    StatedTangle.IsStateExchange o (-1) 1 (L (-1) 1) (L 1 (-1)) X := by
  have hlow : turnEndLower (-1) = lowerEnd := by
    ext p
    simp only [mem_ofPred_eq, neg_neg]
  have hstr : {p : EuclideanHalfSpace 2 × ℝ |
      ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallCapFinger 1} = endStrands :=
    Set.ext fun p => mem_wallCapFinger_one_neg_iff p
  have hset : ∀ μ ν, (L μ ν).1.1 = Prod.map ψm f '' (endStrands ∩ standardHalfBall) ∪
      X.1.1 \ Prod.map ψm f '' standardHalfBall := fun μ ν => by
    rw [← hstr, ← h.leg_inter_neg (hL μ ν), ← h.leg_diff_neg (hL μ ν)]
    exact (Set.inter_union_sdiff _ _).symm
  refine ⟨ψm, f, h.isOrientedHalfDisc_neg, h.isHeightChange, ?_, h.inter_neg,
    h.leg_diff_neg (hL _ _), ?_, ?_, ?_, ?_⟩
  · rw [h.leg_inter_neg (hL _ _), hstr]
  · rw [hset, hset]
  · rw [← hlow]
    exact h.noEndBetween_neg (-1)
  · rw [hLs, hlow]
  · rw [hLs, hlow]

end Skein
