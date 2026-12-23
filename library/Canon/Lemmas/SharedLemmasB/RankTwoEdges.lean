import Canon.Khovanov.EdgeMap
import Canon.Khovanov.RankTwoCube
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Khovanov.RankTwoSpecialisation

/-!
# The edge maps of the Khovanov cube and the cube of a rank two Frobenius system

The maps along the edges of the cube of smoothings of a link diagram are written twice:
`KhovanovB.edgeMap` has Khovanov's algebra `R[X]/(X²)` built in and no signs, and
`KhovanovB.rankTwoIncidence` is the signed sum of these maps for `R[X]/(X² - hX - t)`.  The second
is the signed sum of the first when `h = t = 0`, and, for a diagram with a crossing, only then.

## Main results

* `SharedLemmasB.RankTwoEdges.rankTwoIncidence_zero_zero`: for `h = t = 0` the matrix is the signed
  sum of the edge maps;
* `SharedLemmasB.RankTwoEdges.rankTwoIncidence_eq_iff`: for a diagram with a crossing this happens
  for no other `h` and `t`.
-/

namespace SharedLemmasB.RankTwoEdges

open Diagram KhovanovB

variable {R : Type*} [CommRing R] {D : PD}

/-- The entry at `x`, `y` of the edge map of a crossing. -/
theorem edgeMap_single (c : D.Crossing) (x y : EnhancedState D) :
    edgeMap R D c (Pi.single x 1) y = (edgeIncidence mulCoeff comulCoeff D c x y : R) :=
  congrFun (Matrix.single_one_vecMul x _) y

/-- The edge map of a crossing in Khovanov's cube is that of the rank two system with
`h = t = 0`. -/
theorem edgeMap_single_eq_rankTwoEdgeCoeff (c : D.Crossing) (x y : EnhancedState D) :
    edgeMap R D c (Pi.single x 1) y = rankTwoEdgeCoeff 0 0 D c x y := by
  rw [edgeMap_single, rankTwoEdgeCoeff, edgeIncidence]
  simp only [apply_ite (Int.cast : ℤ → R), Int.cast_zero, (RankTwo.table_zero_zero _ _ _).1,
    (RankTwo.table_zero_zero _ _ _).2]
  rfl

/-- **The two forms of the edge maps agree.**  For `h = t = 0` the matrix of the cube of the rank
two system, with any signs `σ` of its edges, is the sum of the edge maps of Khovanov's cube with
these signs. -/
theorem rankTwoIncidence_zero_zero {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ)
    (x y : EnhancedState D) :
    rankTwoIncidence (0 : R) 0 D σ hσ x y =
      ∑ c, (σ x.state c : R) * edgeMap R D c (Pi.single x 1) y :=
  Finset.sum_congr rfl fun c _ =>
    congrArg ((σ x.state c : R) * ·) (edgeMap_single_eq_rankTwoEdgeCoeff c x y).symm

/-- Between two states that differ at the crossing `c` alone the matrix of the cube is, up to
the sign of the edge, the matrix of the edge maps of `c`. -/
theorem rankTwoIncidence_of_update {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ)
    (h t : R) {c : D.Crossing} {x y : EnhancedState D}
    (hy : y.state = Function.update x.state c true) :
    rankTwoIncidence h t D σ hσ x y = (σ x.state c : R) * rankTwoEdgeCoeff h t D c x y := by
  refine Finset.sum_eq_single c (fun b _ hb => ?_) fun hc => absurd (Finset.mem_univ c) hc
  rw [rankTwoEdgeCoeff, if_neg, mul_zero]
  rintro ⟨hb', h', -⟩
  have := congrFun (hy.symm.trans h') b
  rw [Function.update_self, Function.update_of_ne hb, hb'] at this
  exact absurd this (by decide)

/-- At a crossing with the 0-smoothing one of the entries of the edge map is `h` or `-h`, and
one is `t`. -/
theorem exists_rankTwoEdgeCoeff {s : D.State} {c : D.Crossing} (hs : s c = false) :
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ ℓ ℓ', ∀ h t : R, rankTwoEdgeCoeff h t D c ⟨s, ℓ⟩
        ⟨Function.update s c true, ℓ'⟩ = ε * h) ∧
      ∃ ℓ ℓ', ∀ h t : R, rankTwoEdgeCoeff h t D c ⟨s, ℓ⟩ ⟨Function.update s c true, ℓ'⟩ = t := by
  rcases D.isPlanar.circleOf_merge_or_split s c hs with ⟨k₁, k₂, -⟩ | ⟨k₁, k₂, -⟩
  · have key : ∀ (w : Bool) (h t : R), rankTwoEdgeCoeff h t D c
        ⟨s, fun C => if C = D.dartCircle s (c, 0) ∨ C = D.dartCircle s (c, 2) then true else w⟩
        ⟨Function.update s c true, fun _ => w⟩ = if w then h else t := fun w h t => by
      rw [rankTwoEdgeCoeff, if_pos, if_pos ⟨k₁, k₂⟩]
      · simp [rankTwoMulCoeff]
      · refine ⟨hs, rfl, fun d h₀ h₂ => (if_neg (not_or.2 ⟨h₀, h₂⟩)).symm, fun l => ?_⟩
        have h₀ := (D.dartCircle_ne_loopCircle s (c, 0) l).symm
        have h₂ := (D.dartCircle_ne_loopCircle s (c, 2) l).symm
        simp only [h₀, h₂, or_self, if_false]
    exact ⟨⟨1, Or.inl rfl, _, _, fun h t => by simpa using key true h t⟩, _, _,
      fun h t => by simpa using key false h t⟩
  · have key : ∀ (w : Bool) (h t : R), rankTwoEdgeCoeff h t D c
        ⟨s, fun C => if C = D.dartCircle s (c, 0) then w else false⟩
        ⟨Function.update s c true, fun _ => false⟩ = if w then t else -h := fun w h t => by
      rw [rankTwoEdgeCoeff, if_pos, if_neg fun h' => h'.1 k₁, if_pos ⟨k₁, k₂⟩]
      · simp [rankTwoComulCoeff]
      · refine ⟨hs, rfl, fun d h₀ _ => (if_neg h₀).symm, fun l => ?_⟩
        simp only [(D.dartCircle_ne_loopCircle s (c, 0) l).symm, if_false]
    exact ⟨⟨-1, Or.inr rfl, _, _, fun h t => by simpa using key false h t⟩, _, _,
      fun h t => by simpa using key true h t⟩

/-- **The two forms agree only for Khovanov's algebra.**  Let the diagram have a crossing.  Then
the matrix of the cube of the rank two system of `h` and `t` is the signed sum of the edge maps of
Khovanov's cube exactly when `h = t = 0`. -/
theorem rankTwoIncidence_eq_iff {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ)
    (c : D.Crossing) (h t : R) :
    (∀ x y, rankTwoIncidence h t D σ hσ x y =
      ∑ c, (σ x.state c : R) * edgeMap R D c (Pi.single x 1) y) ↔ h = 0 ∧ t = 0 := by
  refine ⟨fun H => ?_, ?_⟩
  · have key : ∀ ℓ ℓ', rankTwoEdgeCoeff h t D c ⟨fun _ => false, ℓ⟩
        ⟨Function.update (fun _ => false) c true, ℓ'⟩ = rankTwoEdgeCoeff 0 0 D c
          ⟨fun _ => false, ℓ⟩ ⟨Function.update (fun _ => false) c true, ℓ'⟩ := fun ℓ ℓ' => by
      have := (H ⟨fun _ => false, ℓ⟩ ⟨Function.update (fun _ => false) c true, ℓ'⟩).trans
        (rankTwoIncidence_zero_zero hσ _ _).symm
      rw [rankTwoIncidence_of_update hσ h t (c := c) rfl,
        rankTwoIncidence_of_update hσ 0 0 (c := c) rfl] at this
      exact ((Int.isUnit_iff.2 (hσ.1 _ c)).map (Int.castRingHom R)).mul_left_cancel this
    obtain ⟨⟨ε, hε, ℓ₁, ℓ₁', h₁⟩, ℓ₂, ℓ₂', h₂⟩ :=
      exists_rankTwoEdgeCoeff (R := R) (s := fun _ => false) (c := c) rfl
    refine ⟨((Int.isUnit_iff.2 hε).map (Int.castRingHom R)).mul_left_cancel ?_, ?_⟩
    · exact (h₁ h t).symm.trans ((key _ _).trans (h₁ 0 0))
    · exact (h₂ h t).symm.trans ((key _ _).trans (h₂ 0 0))
  · rintro ⟨rfl, rfl⟩ x y
    exact rankTwoIncidence_zero_zero hσ x y

end SharedLemmasB.RankTwoEdges
