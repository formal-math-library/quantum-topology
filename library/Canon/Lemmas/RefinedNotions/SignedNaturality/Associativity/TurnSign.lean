/-
The signs of the turns of a framed quadruple, one for each four corners.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.OuterValues
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurnedStrip
import Canon.Lemmas.RefinedNotions.SignedNaturality.Associativity.TurnParity

/-!
# The signs of the turns at the corners

Normalised orientations of rectangles give each four corners of a framed quadruple one sign, that
of the turn of the rectangles with these corners.  It is the sign of the turn of their gauged
readings at every shift, the signs of one turn after the other multiply to that of two turns, and a
disc at the first or last corner keeps its orientation under the half turn next to the two signs at
its ends (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, §8.4.3, with signs).

## Main definitions

* `RefinedNotions.SignedNaturality.turnSign`: the sign of the turn at four corners.

## Main results

* `RefinedNotions.SignedNaturality.IsNormalisedSystem.isTurnModelSign`,
  `RefinedNotions.SignedNaturality.IsNormalisedSystem.isDoubleTurnModelSign`: one turn and two.
* `RefinedNotions.SignedNaturality.IsNormalisedSystem.diskSign_halfTurn`: **a half turned disc**.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerTheory.RectangleSigns
open FarFloer.Signs
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}

open Classical in
/-- The sign of the turn of the rectangles with the corners `x`, `y`, `z`, `v`. -/
def turnSign (F : FramedQuadruple (d := d) Ta Tb Tc Td)
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ) (x y z v : X) : ℤ :=
  if h : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ IsTurnAt sgn (F.abc.ab.angle x) (F.abc.bc.angle y)
    (F.acd.bc.angle z) (F.acd.ac.angle v) η then h.choose else 1

variable {F : FramedQuadruple (d := d) Ta Tb Tc Td}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

theorem turnSign_eq_one_or (x y z v : X) :
    turnSign F sgn x y z v = 1 ∨ turnSign F sgn x y z v = -1 := by
  unfold turnSign
  split_ifs with h
  exacts [h.choose_spec.1, Or.inl rfl]

theorem turnSign_mul_self (x y z v : X) : turnSign F sgn x y z v * turnSign F sgn x y z v = 1 := by
  rcases turnSign_eq_one_or (F := F) (sgn := sgn) x y z v with h | h <;> rw [h] <;> rfl

namespace IsNormalisedSystem

variable (h : IsNormalisedSystem s t sgn)
include h

/-- **The sign of a turn is unique.** -/
theorem turnAt_unique {a b c e : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (he : IsGeneric e) {η η' : ℤ} (hη : IsTurnAt sgn a b c e η)
    (hη' : IsTurnAt sgn a b c e η') : η' = η := by
  have e := h.second_mul_eq ha hb hb hc he hη hη'
  rw [CharTwo.add_self_eq_zero, mul_zero, ZMod.val_zero, pow_zero] at e
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **Rotations of the first and last ends** keep the orientations. -/
theorem sgn_rotated (φ : Fin 4 → Fin d → ℝ) (n : ℤ) (hφ : IsGenericEnds φ) (H : ℝ)
    (hH : 1 / 5 ≤ H) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : RectangleBorder d hH)
    (hB : IsRectanglePotential H φ B) (hb : IsRectangleFraming b (rectangleModelMap hH B)) :
    sgn (rotatedEnds n φ) H hH (rotatedTerm n B)
      (gaugeBorder hH (isInvertibleGauge_rotationField H d n) b) = sgn φ H hH B b :=
  sgn_rotated_eq h.triangle h.rectangle h.neck hφ n hH hB hb

variable {x y z v : X} (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td)
  (hv : v ∈ Ta ∩ Td)
include hx hy hz hv

theorem isTurnAt_turnSign : IsTurnAt sgn (F.abc.ab.angle x) (F.abc.bc.angle y)
    (F.acd.bc.angle z) (F.acd.ac.angle v) (turnSign F sgn x y z v) := by
  have hex := h.exists_isTurnAt (F.abc.ab.isGeneric x hx) (F.abc.bc.isGeneric y hy)
    (F.acd.bc.isGeneric z hz) (F.acd.ac.isGeneric v hv)
  rw [turnSign, dif_pos hex]
  exact hex.choose_spec.2

/-- **The second corner.** -/
theorem turnSign_second {y' : X} (hy' : y' ∈ Tb ∩ Tc) :
    turnSign F sgn x y' z v * turnSign F sgn x y z v = (-1) ^ (endParity (F.abc.ab.angle x) *
      (endParity (F.abc.bc.angle y') + endParity (F.abc.bc.angle y))).val :=
  h.second_mul_eq (F.abc.ab.isGeneric x hx) (F.abc.bc.isGeneric y hy) (F.abc.bc.isGeneric y' hy')
    (F.acd.bc.isGeneric z hz) (F.acd.ac.isGeneric v hv) (h.isTurnAt_turnSign hx hy hz hv)
    (h.isTurnAt_turnSign hx hy' hz hv)

/-- **The third corner.** -/
theorem turnSign_third {z' : X} (hz' : z' ∈ Tc ∩ Td) :
    turnSign F sgn x y z' v * turnSign F sgn x y z v =
      (-1) ^ ((endParity (F.abc.ab.angle x) + d) *
        (endParity (F.acd.bc.angle z') + endParity (F.acd.bc.angle z))).val :=
  h.third_mul_eq (F.abc.ab.isGeneric x hx) (F.abc.bc.isGeneric y hy) (F.acd.bc.isGeneric z hz)
    (F.acd.bc.isGeneric z' hz') (F.acd.ac.isGeneric v hv) (h.isTurnAt_turnSign hx hy hz hv)
    (h.isTurnAt_turnSign hx hy hz' hv)

/-- **Four turns.** -/
theorem turnSign_round : turnSign F sgn x y z v * turnSign F.turned sgn y z v x *
    (turnSign F.turned.turned sgn z v x y * turnSign F.turned.turned.turned sgn v x y z) = 1 := by
  refine h.round_eq (F.abc.ab.isGeneric x hx) (F.abc.bc.isGeneric y hy) (F.acd.bc.isGeneric z hz)
    (F.acd.ac.isGeneric v hv) (h.isTurnAt_turnSign hx hy hz hv)
    (h.isTurnAt_turnSign (F := F.turned) hy hz ⟨hv.2, hv.1⟩ ⟨hx.2, hx.1⟩) ?_ ?_
  · have k := h.isTurnAt_turnSign (F := F.turned.turned) hz ⟨hv.2, hv.1⟩ hx ⟨hy.2, hy.1⟩
    rwa [show F.turned.turned.acd.bc.angle x = F.abc.ab.angle x from neg_neg _] at k
  · have k := h.isTurnAt_turnSign (F := F.turned.turned.turned) ⟨hv.2, hv.1⟩ hx hy ⟨hz.2, hz.1⟩
    rwa [show F.turned.turned.turned.abc.bc.angle x = F.abc.ab.angle x from neg_neg _,
      show F.turned.turned.turned.acd.bc.angle y = F.abc.bc.angle y from neg_neg _] at k

variable (hins : IsNormalised s) [NeZero d]
include hins

/-- **One turn** of the gauged readings at any shift. -/
theorem isTurnModelSign (n : ℤ) : IsTurnModelSign n (F.angles x y z v n)
    (sgn (F.angles x y z v n)) (sgn (F.turned.angles y z v x n)) (turnSign F sgn x y z v) := by
  have hg := F.isGenericEnds_angles hx hy hz hv n
  obtain ⟨σ, -, hσ⟩ := exists_isTurnModelSign hg (h.rectangle _ hg)
    (h.rectangle _ (isGenericEnds_rotatedEnds n hg))
    (h.rectangle _ (isGenericEnds_turnedEnds (isGenericEnds_rotatedEnds n hg)))
  have ga := F.abc.ab.isGeneric x hx
  have gb := F.abc.bc.isGeneric y hy
  have gc := F.acd.bc.isGeneric z hz
  have ge := F.acd.ac.isGeneric v hv
  have e := h.turnAt_unique ga gb gc ge (h.isTurnAt_turnSign hx hy hz hv)
    (h.isTurnAt_of_model hins ga gb gc ge rfl rfl hσ)
  rwa [turnedEnds_rotatedEnds_angles, e] at hσ

/-- **Two turns** of the gauged readings at any shift. -/
theorem isDoubleTurnModelSign (n : ℤ) : IsDoubleTurnModelSign n (F.angles x y z v n)
    (sgn (F.angles x y z v n)) (sgn (F.turned.turned.angles z v x y n))
    (turnSign F sgn x y z v * turnSign F.turned sgn y z v x) := by
  have hg := F.isGenericEnds_angles hx hy hz hv n
  have h₂ := isGenericEnds_turnedEnds (isGenericEnds_turnedEnds
    (isGenericEnds_cornerRotatedEnds n hg))
  obtain ⟨σ, -, hσ⟩ := exists_isDoubleTurnModelSign hg (h.rectangle _ hg)
    (h.rectangle _ (isGenericEnds_cornerRotatedEnds n hg)) (h.rectangle _ h₂)
  rw [turnedEnds_cornerRotatedEnds_angles] at hσ
  have e : F.turned.turned.angles z v x y n = ![F.acd.bc.angle z, -F.acd.ac.angle v,
      F.abc.ab.angle x, shiftEnd n (-F.abc.bc.angle y)] := by
    funext j
    fin_cases j <;> simp [FramedQuadruple.angles, FramedQuadruple.turned, FramedQuadruple.bcd,
      reversedTori]
  rwa [h.doubleTurn_eq hins (F.abc.ab.isGeneric x hx) (F.abc.bc.isGeneric y hy)
    (F.acd.bc.isGeneric z hz) (F.acd.ac.isGeneric v hv) rfl e (h.isTurnAt_turnSign hx hy hz hv)
    (h.isTurnAt_turnSign (F := F.turned) hy hz ⟨hv.2, hv.1⟩ ⟨hx.2, hx.1⟩) hσ] at hσ

omit hx hy hz hv

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
  {P P' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **A half turned disc.**  The half turn of a disc from the first corner `x` to the first corner
`x'` of isolated rectangles multiplies its sign by the signs of the turns at the two corners. -/
theorem diskSign_halfTurn (hF : F.ExtendsLocally) {x x' : ↥(Ta ∩ Tb)} {y z v : X}
    (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td)
    (hrigid : endParity (F.abc.ab.angle x') + endParity (F.abc.bc.angle y) +
      endParity (F.acd.bc.angle z) + endParity (F.acd.ac.angle v) = 1)
    (hodd : endParity (F.abc.ab.angle x) + endParity (F.abc.ab.angle x') = 1)
    (hP : ∀ J ∈ P, IsTamedPath Ta Tb J) (hP' : ∀ J ∈ P', IsTamedPath Tb Ta J)
    (h' : MapsTo revPath P' P) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P)
    (hJ' : revPath J ∈ P') (φ : WhitneyClass Ta Tb (x : X) x')
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns h.strip hins (F := reversedTori F.abc.ab) hF.1.1.symm hP').diskSign
        (x := swapPoint Ta Tb x') (y := swapPoint Ta Tb x) (revPath J) (Duality.classEquiv φ)
        (Duality.halfTurn '' O) =
      turnSign F sgn x y z v * turnSign F sgn x' y z v *
        (orientationOfSigns h.strip hins hF.1.1 hP).diskSign J φ O := by
  have gx := F.abc.ab.isGeneric x x.2
  have gx' := F.abc.ab.isGeneric x' x'.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, levelSum F.abc.ab (x' : X) - levelSum F.abc.ab (x : X) + 2 * k = 1 := by
    have e : ((levelSum F.abc.ab (x : X) + levelSum F.abc.ab (x' : X) - 1 : ℤ) : ZMod 2) = 0 := by
      push_cast
      exact sub_eq_zero.2 hodd
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_zero_iff_even).1 e
    exact ⟨levelSum F.abc.ab (x : X) - m, by omega⟩
  have gk := isGeneric_shiftEnd k gx'
  obtain ⟨c, hc, hflip⟩ := exists_flipSign gx gk (h.strip.isModelSign _ _ gx gk)
    (h.strip.isModelSign _ _ (isGeneric_neg gk) (isGeneric_neg gx))
  have T := h.isTurnAt_turnSign (F := F) x.2 hy hz hv
  have T' := h.isTurnAt_turnSign (F := F) x'.2 hy hz hv
  have gy := F.abc.bc.isGeneric y hy
  have gz := F.acd.bc.isGeneric z hz
  have gv := F.acd.ac.isGeneric v hv
  have T'' := h.isTurnAt_shiftEnd hins gk gy gz gv (-k) (η := turnSign F sgn x' y z v)
    (by rwa [shiftEnd_add, neg_add_cancel, shiftEnd_zero])
  have key := h.first_mul_eq gk gx gy gz gv T'' T hflip
  rw [FarFloer.Signs.endParity_shiftEnd, hrigid, hodd, mul_one,
    show ((1 : ZMod 2)).val = 1 from rfl, pow_one] at key
  have hc' : -c = turnSign F sgn x y z v * turnSign F sgn x' y z v := by
    rcases hc with rfl | rfl <;> linarith
  rw [← hc']
  exact diskSign_halfTurn_eq h.strip hins (F := F.abc.ab) hF.1.1 hF.1.1.symm hP hP' h' hk hc hflip
    hJ hJ' φ O

/-- **A half turned disc at the last corner**, with the signs of the turns that end the round of
four. -/
theorem diskSign_halfTurn_last (hF : F.ExtendsLocally) {v' v : ↥(Ta ∩ Td)} {x y z : X}
    (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td)
    (hrigid : endParity (F.abc.ab.angle x) + endParity (F.abc.bc.angle y) +
      endParity (F.acd.bc.angle z) + endParity (F.acd.ac.angle v') = 1)
    (hodd : endParity (F.acd.ac.angle v') + endParity (F.acd.ac.angle v) = 1)
    (hP : ∀ J ∈ P, IsTamedPath Ta Td J) (hP' : ∀ J ∈ P', IsTamedPath Td Ta J)
    (h' : MapsTo revPath P' P) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P)
    (hJ' : revPath J ∈ P') (φ : WhitneyClass Ta Td (v' : X) v)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns h.strip hins (F := reversedTori F.acd.ac) hF.2.1.2.2.symm hP').diskSign
        (x := swapPoint Ta Td v) (y := swapPoint Ta Td v') (revPath J) (Duality.classEquiv φ)
        (Duality.halfTurn '' O) =
      turnSign F.turned.turned.turned sgn v x y z * turnSign F.turned.turned.turned sgn v' x y z *
        (orientationOfSigns h.strip hins hF.2.1.2.2 hP).diskSign J φ O := by
  have gv := F.acd.ac.isGeneric v v.2
  have gv' := F.acd.ac.isGeneric v' v'.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, levelSum F.acd.ac (v : X) - levelSum F.acd.ac (v' : X) + 2 * k = 1 := by
    have e : ((levelSum F.acd.ac (v' : X) + levelSum F.acd.ac (v : X) - 1 : ℤ) : ZMod 2) = 0 := by
      push_cast
      exact sub_eq_zero.2 hodd
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_zero_iff_even).1 e
    exact ⟨levelSum F.acd.ac (v' : X) - m, by omega⟩
  have gk := isGeneric_shiftEnd k gv
  obtain ⟨c, hc, hflip⟩ := exists_flipSign gv' gk (h.strip.isModelSign _ _ gv' gk)
    (h.strip.isModelSign _ _ (isGeneric_neg gk) (isGeneric_neg gv'))
  have T := h.isTurnAt_turnSign (F := F.turned.turned.turned) ⟨v.2.2, v.2.1⟩ hx hy ⟨hz.2, hz.1⟩
  have T' := h.isTurnAt_turnSign (F := F.turned.turned.turned) ⟨v'.2.2, v'.2.1⟩ hx hy ⟨hz.2, hz.1⟩
  rw [show F.turned.turned.turned.abc.bc.angle x = F.abc.ab.angle x from neg_neg _,
    show F.turned.turned.turned.acd.bc.angle y = F.abc.bc.angle y from neg_neg _] at T T'
  have gx := F.abc.ab.isGeneric x hx
  have gy := F.abc.bc.isGeneric y hy
  have gz := F.acd.bc.isGeneric z hz
  have T'' := h.isTurnAt_shiftEnd hins (isGeneric_neg gk) gx gy (isGeneric_neg gz) k
    (η := turnSign F.turned.turned.turned sgn v x y z)
    (by rwa [← shiftEnd_neg_neg, shiftEnd_add, add_neg_cancel, shiftEnd_zero])
  have key := h.first_mul_eq (isGeneric_neg gv') (isGeneric_neg gk) gx gy (isGeneric_neg gz) T' T''
    (by simpa only [neg_neg] using flipSign_symm gv' gk hc hflip)
  have h₂ : (2 : ZMod 2) = 0 := rfl
  rw [endParity_neg gv', endParity_neg gk, endParity_neg gz, FarFloer.Signs.endParity_shiftEnd,
    show endParity (F.acd.ac.angle v') + d + endParity (F.abc.ab.angle x) +
      endParity (F.abc.bc.angle y) + (endParity (F.acd.bc.angle z) + d) = 1 by
        linear_combination hrigid + (d : ZMod 2) * h₂,
    show endParity (F.acd.ac.angle v) + d + (endParity (F.acd.ac.angle v') + d) = 1 by
        linear_combination hodd + (d : ZMod 2) * h₂, mul_one,
    show ((1 : ZMod 2)).val = 1 from rfl, pow_one] at key
  have hc' : -c = turnSign F.turned.turned.turned sgn v x y z *
      turnSign F.turned.turned.turned sgn v' x y z := by
    rcases hc with rfl | rfl <;> linarith
  rw [← hc']
  exact diskSign_halfTurn_eq h.strip hins (F := F.acd.ac) hF.2.1.2.2 hF.2.1.2.2.symm hP hP' h' hk
    hc hflip hJ hJ' φ O

end IsNormalisedSystem

end RefinedNotions.SignedNaturality

end
