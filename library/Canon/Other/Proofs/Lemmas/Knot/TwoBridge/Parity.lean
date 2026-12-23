import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.KnotGroup
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianTube

/-!
# Reflections at the ends of a rational tangle

Two reflections put on the free pair of a rational tangle with the value `n / d` colour its four
ends by reflections, whose places differ along the sides by `± n` and `± d` times the difference
of the pair. So two reflections satisfy the relation of the two-bridge code exactly when `d` times
that difference vanishes. Modulo two this shows that the denominator of a two-bridge knot is odd.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.twoBridgeRelation_sr`
* `Canon.UnorientedVirtualTangleDiagram.odd_of_represents_denominatorClosure`
-/

noncomputable section

open DihedralGroup

namespace Canon.UnorientedVirtualTangleDiagram

variable {q : ℕ}

/-- A half twist turns two reflections about each other by their difference. -/
theorem halfTwist_zpow_sr (k : ℤ) (a b : ZMod q) :
    (halfTwist ^ k) ((sr a, sr b) : DihedralGroup q × DihedralGroup q) =
      (sr (a + (k : ZMod q) * (b - a)), sr (b + (k : ZMod q) * (b - a))) := by
  induction k using Int.induction_on generalizing a b with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply,
      show halfTwist ((sr a, sr b) : DihedralGroup q × DihedralGroup q) = (sr b, sr (2 * b - a)) by
        simp [halfTwist]; ring, ih]
    push_cast
    simp only [Prod.mk.injEq, sr.injEq]
    constructor <;> ring
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      show halfTwist.symm ((sr a, sr b) : DihedralGroup q × DihedralGroup q) =
        (sr (2 * a - b), sr a) by simp [halfTwist]; ring, ih]
    push_cast
    simp only [Prod.mk.injEq, sr.injEq]
    constructor <;> ring

/-- A band moves the two right ends by its number of crossings times their difference. -/
theorem addBand_sr (k : ℤ) (c P Q : ZMod q) :
    addBand k (fun i => sr (![c, c + P, c + P + Q, c + Q] i)) =
      fun i => sr (![c, c + (P - k * Q), c + (P - k * Q) + Q, c + Q] i) := by
  funext i
  simp only [addBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    halfTwist_zpow_sr]
  fin_cases i <;> simp <;> ring

/-- The reflections at the ends of a rational tangle with the value `n / d`. -/
theorem exists_pairEnds_sr (a b : ZMod q) : ∀ (h : Bool) (l : List ℤ), ∃ (c : ZMod q) (ε : ℤˣ),
    pairEnds h l ((sr a, sr b) : DihedralGroup q × DihedralGroup q) = fun i =>
      sr (![c, c + -((ε : ℤ) * (if h then (continuedFractionPair l).1
            else (continuedFractionPair l).2) : ℤ) * (b - a),
          c + -((ε : ℤ) * (if h then (continuedFractionPair l).1
            else (continuedFractionPair l).2) : ℤ) * (b - a) +
            ((ε : ℤ) * (if h then (continuedFractionPair l).2
              else (continuedFractionPair l).1) : ℤ) * (b - a),
          c + ((ε : ℤ) * (if h then (continuedFractionPair l).2
            else (continuedFractionPair l).1) : ℤ) * (b - a)] i)
  | true, [] => ⟨a, -1, funext fun i => by
      fin_cases i <;> simp [pairEnds, continuedFractionPair]⟩
  | false, [] => ⟨a, 1, funext fun i => by
      fin_cases i <;> simp [pairEnds, continuedFractionPair]⟩
  | true, k :: l => by
    obtain ⟨c, ε, h⟩ := exists_pairEnds_sr a b false l
    refine ⟨c, ε, ?_⟩
    rw [pairEnds, h, addBand_sr]
    funext i
    fin_cases i <;> simp [continuedFractionPair] <;> ring
  | false, k :: l => by
    obtain ⟨c, ε, h⟩ := exists_pairEnds_sr a b true l
    set P : ZMod q := -((ε : ℤ) * (continuedFractionPair l).1 : ℤ) * (b - a) with hP
    set Q : ZMod q := ((ε : ℤ) * (continuedFractionPair l).2 : ℤ) * (b - a) with hQ
    simp only [if_true, ← hP, ← hQ] at h
    refine ⟨c, ε, ?_⟩
    have he : pairEnds true l ((sr a, sr b) : DihedralGroup q × DihedralGroup q) ∘ (· + 1) =
        fun i => sr (![c + P, c + P + Q, c + P + Q + -P, c + P + -P] i) := by
      rw [h]
      funext i
      fin_cases i <;> simp
      ring
    rw [pairEnds, he, addBand_sr]
    funext i
    fin_cases i <;> simp [continuedFractionPair, hP, hQ] <;> ring

/-- Two reflections satisfy the relation of a two-bridge code exactly when the denominator times
their difference is zero. -/
theorem twoBridgeRelation_sr (l : List ℤ) (a b : ZMod q) :
    TwoBridgeRelation l ((sr a, sr b) : DihedralGroup q × DihedralGroup q) ↔
      ((continuedFractionPair l).2 : ZMod q) * (b - a) = 0 := by
  obtain ⟨c, ε, h⟩ := exists_pairEnds_sr a b true l
  rw [TwoBridgeRelation, h]
  simp only [inv_sr, sr.injEq, if_true, Matrix.cons_val, Matrix.cons_val_zero, add_eq_left,
    Int.cast_mul]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The denominator of a knot drawn by the denominator closure of a rational tangle with a
crossing is odd. -/
theorem odd_of_represents_denominatorClosure {l : List ℤ} {K : Knot}
    (h : (denominatorClosure (rationalTangle l)).Represents K.1)
    (hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings) :
    Odd (continuedFractionPair l).2 := by
  refine Int.not_even_iff_odd.1 fun he => ?_
  obtain ⟨D, x₀, hD, hiso, -⟩ := UnorientedDiagram.exists_tube_arcGen K.2 h hc
  obtain ⟨a, b, -, hconj, -, hlift⟩ := D.exists_pair_of_denominatorClosure hD x₀ hiso
  obtain ⟨φ, ha, hb⟩ := hlift (DihedralGroup 2) (sr 0) (sr 1) ((twoBridgeRelation_sr l 0 1).2 (by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast he.two_dvd), zero_mul]))
  have hall : ∀ x y : DihedralGroup 2, IsConj x y → x = y := by
    intro x y hxy
    obtain ⟨c, rfl⟩ := isConj_iff.1 hxy
    revert x c
    decide
  have key : ∀ z, IsConj z (D.arcGen x₀) ∨ IsConj z (D.arcGen x₀)⁻¹ → φ z = φ (D.arcGen x₀) := by
    intro z hz
    rcases hz with hz | hz
    · exact hall _ _ (φ.map_isConj hz)
    · rw [hall _ _ (φ.map_isConj hz), map_inv]
      generalize φ (D.arcGen x₀) = y
      revert y
      decide
  have := (ha.symm.trans (key a (hconj a (by simp)))).trans
    ((key b (hconj b (by simp))).symm.trans hb)
  simp at this

end Canon.UnorientedVirtualTangleDiagram

end
