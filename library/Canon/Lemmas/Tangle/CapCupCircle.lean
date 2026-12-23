import Canon.Lemmas.Tangle.Flip
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.ProductCongruence
import Canon.Lemmas.Tangle.ProductIsotopy
import Canon.Lemmas.Tangle.WordStack

/-!
# The unknot as a product of a cap and a cup

The simplest link cut into elementary tangles: the cap directed leftwards on top of the cup
directed rightwards is a closed curve, the round circle up to isotopy.

The two half circles of radius `1/2` that make up the round circle are fixed-end isotopic to the
cap and the cup; the product is well defined on fixed-end isotopy classes, and the numbers of
components of a tangle are read off from its image.

## Main results

* `TangleB.FixedEndIsotopic.flip`: reflections of the box keep fixed-end isotopy.
* `TangleB.exists_circle_isProduct_cap_cup`: the cap can be put on top of the cup, and the
  product has no arc and one closed curve.
* `TangleB.eq_zero_and_eq_one_of_isProduct_cap_cup`: every product of the two has no arc and one
  closed curve.
* `TangleB.fixedEndIsotopic_roundCircle_of_isProduct_cap_cup`: every product of the two is
  fixed-end isotopic to the round circle.
-/

open Set

namespace TangleB

variable {a c : ℕ} {T T' : TangleB a c}

/-! ### Reflections and fixed-end isotopy -/

/-- A change of parametrisation between two tangles gives one between the reflected tangles. -/
theorem IsReparam.flip (h : T.IsReparam T') (fx fz : Bool) :
    (T.flip fx fz).IsReparam (T'.flip fx fz) := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  exact ⟨σ, τ, φ, ψ, h.flip fx fz⟩

/-- The reflections of the tangles of a smooth family with fixed end points have fixed end
points. -/
theorem HasFixedEnds.flip {F : ℝ → TangleB a c} (hE : HasFixedEnds F) (hF : IsSmoothFamily F)
    (fx fz : Bool) : HasFixedEnds fun s => (F s).flip fx fz := fun s i => by
  have hw : (F s).width = (F 0).width := hF.1 s
  have hh : (F s).height = (F 0).height := hF.2.1 s
  constructor
  · show flipPoint fx fz (F s).width (F s).height ((F s).arc i 0) =
      flipPoint fx fz (F 0).width (F 0).height ((F 0).arc i 0)
    rw [hw, hh, (hE s i).1]
  · show flipPoint fx fz (F s).width (F s).height ((F s).arc i 1) =
      flipPoint fx fz (F 0).width (F 0).height ((F 0).arc i 1)
    rw [hw, hh, (hE s i).2]

/-- The reflections of two fixed-end isotopic tangles are fixed-end isotopic. -/
theorem FixedEndIsotopic.flip (h : T.FixedEndIsotopic T') (fx fz : Bool) :
    (T.flip fx fz).FixedEndIsotopic (T'.flip fx fz) := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  exact ⟨fun s => (F s).flip fx fz, hF.flip fx fz, hE.flip hF fx fz, h0.flip fx fz,
    h1.flip fx fz⟩

/-! ### The half circles are the cap and the cup -/

/-- The upper half circle of radius `1/2` about `(1, 0, 0)`, run from left to right, is
fixed-end isotopic to the cap directed rightwards. -/
theorem halfCircleCap_fixedEndIsotopic_cap :
    (halfCircleCap 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).FixedEndIsotopic (cap true) := by
  refine fixedEndIsotopic_cap _ rfl rfl ?_ ?_ fun t ht => ?_
  · change Curve.arch 1 0 (signedRadius true (1 / 2)) (1 / 2) 0 = _
    rw [Curve.arch_zero]
    simp [signedRadius]
    norm_num
  · change Curve.arch 1 0 (signedRadius true (1 / 2)) (1 / 2) 1 = _
    rw [Curve.arch_one]
    simp [signedRadius]
    norm_num
  · change 0 < deriv (fun u => (Curve.arch 1 0 (signedRadius true (1 / 2)) (1 / 2) u).1) t
    rw [← Curve.deriv_fst ((Curve.contDiff_arch _ _ _ _).differentiable (by simp) t),
      Curve.deriv_arch]
    have hs : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        (by nlinarith [Real.pi_pos, ht.2])
    have hr : signedRadius true (1 / 2) = 1 / 2 := by simp [signedRadius]
    rw [hr]
    exact mul_pos (mul_pos Real.pi_pos (by norm_num)) hs

/-- The upper half circle of radius `1/2` about `(1, 0, 0)`, run from right to left, is
fixed-end isotopic to the cap directed leftwards. -/
theorem halfCircleCap_fixedEndIsotopic_cap_false :
    (halfCircleCap 2 1 1 (1 / 2) false (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).FixedEndIsotopic (cap false) := by
  have h := halfCircleCap_fixedEndIsotopic_cap.flip true false
  rw [flip_false_cap] at h
  have e : (halfCircleCap 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).flip true false =
      halfCircleCap 2 1 1 (1 / 2) false (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) := by
    refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
    show flipPoint true false 2 1 (Curve.arch 1 0 (signedRadius true (1 / 2)) (1 / 2) t) =
      Curve.arch 1 0 (signedRadius false (1 / 2)) (1 / 2) t
    simp only [flipPoint, flipCoord, Curve.arch, signedRadius, if_true, Bool.false_eq_true,
      if_false, Prod.mk.injEq, and_true]
    ring
  rw [e] at h
  exact h

/-- The lower half circle of radius `1/2` about `(1, 0, 1)`, run from left to right, is
fixed-end isotopic to the cup directed rightwards. -/
theorem halfCircleCup_fixedEndIsotopic_cup :
    (halfCircleCup 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).FixedEndIsotopic (cup true) := by
  refine fixedEndIsotopic_cup _ rfl rfl ?_ ?_ fun t ht => ?_
  · change Curve.arch 1 1 (signedRadius true (1 / 2)) (-(1 / 2)) 0 = _
    rw [Curve.arch_zero]
    simp [signedRadius]
    norm_num
  · change Curve.arch 1 1 (signedRadius true (1 / 2)) (-(1 / 2)) 1 = _
    rw [Curve.arch_one]
    simp [signedRadius]
    norm_num
  · change 0 < deriv (fun u => (Curve.arch 1 1 (signedRadius true (1 / 2)) (-(1 / 2)) u).1) t
    rw [← Curve.deriv_fst ((Curve.contDiff_arch _ _ _ _).differentiable (by simp) t),
      Curve.deriv_arch]
    have hs : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        (by nlinarith [Real.pi_pos, ht.2])
    have hr : signedRadius true (1 / 2) = 1 / 2 := by simp [signedRadius]
    rw [hr]
    exact mul_pos (mul_pos Real.pi_pos (by norm_num)) hs

/-! ### The cap on top of the cup -/

/-- A product of the cap directed leftwards on top of the cup directed rightwards is, up to a
fixed-end isotopy of the round circle of radius `1/2` about `(1, 0, 1)`, a tangle with no arc and
one closed curve that has the oriented image of the product. -/
theorem exists_fixedEndIsotopic_roundCircle_of_isProduct_cap_cup {m n : ℕ} {U : TangleB m n}
    (hU : (cap false).IsProduct (cup true) U) :
    ∃ V : TangleB 0 1,
      (roundCircle 2 (1 + 1) 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).FixedEndIsotopic V ∧ V.orientedCarrier = U.orientedCarrier := by
  obtain ⟨R₁, R₂, R, j₁, j₂, j, hR, hv₁, hv₂⟩ := isProduct_halfCircles.exists_hasVerticalEnds
  obtain ⟨V, hV, hoc⟩ := hR.exists_fixedEndIsotopic hU hv₁
    (hasVerticalEnds_of_isUpright (isUpright_cap_arc false)) hv₂
    (hasVerticalEnds_of_isUpright (isUpright_cup_arc true))
    (j₁.symm.trans halfCircleCap_fixedEndIsotopic_cap_false)
    (j₂.symm.trans halfCircleCup_fixedEndIsotopic_cup)
  exact ⟨V, j.trans hV, hoc⟩

/-- Every product of the cap directed leftwards on top of the cup directed rightwards has no arc
and exactly one closed curve. -/
theorem eq_zero_and_eq_one_of_isProduct_cap_cup {m n : ℕ} {U : TangleB m n}
    (hU : (cap false).IsProduct (cup true) U) : m = 0 ∧ n = 1 := by
  obtain ⟨V, hV, hoc⟩ := exists_fixedEndIsotopic_roundCircle_of_isProduct_cap_cup hU
  have hw : V.width = U.width := by
    rw [← hV.width_eq, hU.2.1]
    rfl
  have hh : V.height = U.height := by
    rw [← hV.height_eq, hU.2.2.1]
    rfl
  have hc : V.carrier = U.carrier := by
    rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, hoc]
  obtain ⟨h1, h2⟩ := eq_and_eq_of_carrier_eq hw hh hc
  exact ⟨h1.symm, h2.symm⟩

/-- Every product of the cap directed leftwards on top of the cup directed rightwards is
fixed-end isotopic to the round circle of radius `1/2` about `(1, 0, 1)` in the box of width and
height `2`. -/
theorem fixedEndIsotopic_roundCircle_of_isProduct_cap_cup {U : TangleB 0 1}
    (hU : (cap false).IsProduct (cup true) U) :
    U.FixedEndIsotopic (roundCircle 2 (1 + 1) 1 1 (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)) := by
  obtain ⟨V, hV, hoc⟩ := exists_fixedEndIsotopic_roundCircle_of_isProduct_cap_cup hU
  have hw : V.width = U.width := by
    rw [← hV.width_eq, hU.2.1]
    rfl
  have hh : V.height = U.height := by
    rw [← hV.height_eq, hU.2.2.1]
    rfl
  exact (hV.trans (isReparam_of_orientedCarrier_eq hw hh hoc).fixedEndIsotopic).symm

/-- The cap directed leftwards can be put on top of the cup directed rightwards, and the product
has no arc and one closed curve. -/
theorem exists_circle_isProduct_cap_cup :
    ∃ U : TangleB 0 1, (cap false).IsProduct (cup true) U := by
  obtain ⟨m, n, U, hU, -⟩ :=
    (isWordPiece_cap false 0).exists_isProduct (isWordPiece_cup true 0) rfl
  obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_one_of_isProduct_cap_cup hU
  exact ⟨U, hU⟩

/-! ### The other direction -/

/-- Every product of the cap directed rightwards on top of the cup directed leftwards has no arc
and exactly one closed curve. -/
theorem eq_zero_and_eq_one_of_isProduct_cap_cup_true {m n : ℕ} {U : TangleB m n}
    (hU : (cap true).IsProduct (cup false) U) : m = 0 ∧ n = 1 := by
  have h := hU.flip_false true
  rw [flip_false_cap, flip_false_cup] at h
  exact eq_zero_and_eq_one_of_isProduct_cap_cup h

/-- Every product of the cap directed rightwards on top of the cup directed leftwards is
fixed-end isotopic to the round circle of radius `1/2` about `(1, 0, 1)` with left and right
exchanged, that is, run in the other direction. -/
theorem fixedEndIsotopic_flip_roundCircle_of_isProduct_cap_cup {U : TangleB 0 1}
    (hU : (cap true).IsProduct (cup false) U) :
    U.FixedEndIsotopic ((roundCircle 2 (1 + 1) 1 1 (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).flip true false) := by
  have h := hU.flip_false true
  rw [flip_false_cap, flip_false_cup] at h
  have h' := (fixedEndIsotopic_roundCircle_of_isProduct_cap_cup h).flip true false
  rwa [flip_flip] at h'

/-- The cap directed rightwards can be put on top of the cup directed leftwards, and the product
has no arc and one closed curve. -/
theorem exists_circle_isProduct_cap_cup_true :
    ∃ U : TangleB 0 1, (cap true).IsProduct (cup false) U := by
  obtain ⟨m, n, U, hU, -⟩ :=
    (isWordPiece_cap true 0).exists_isProduct (isWordPiece_cup false 0) rfl
  obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_one_of_isProduct_cap_cup_true hU
  exact ⟨U, hU⟩

end TangleB
