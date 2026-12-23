/-
Tests of the skein relation of quantum sl(n).
-/
import Canon.LinkPoly.SlNSkein
import Canon.LinkPoly.Homfly
import Canon.LinkPoly.Jones
import Canon.Diagram.Witnesses.SkeinTriples
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.LoopsAmong
import Canon.Lemmas.LinkPoly.DescentInvariance
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.SkeinVanishing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the skein relation of quantum `sl(n)`

The relation over the integer Laurent polynomials in `q`, as the source writes it; the relation
as the skein relation of the HOMFLY-PT polynomial at `a = q⁻ⁿ`, `z = q⁻¹ - q`; the functions
that do and do not satisfy it (the constant `1` for `n = 1`, the powers of `q ^ (n - 1)` with the
writhe as exponent, the Jones polynomial at `t ^ (1 / 2) = -q` for `n = 2` and not for `n = 3`);
the existence of an invariant of oriented links with the relation for every `n`, and its
uniqueness; the values that the relation forces on two circles, on the Hopf link and on the
right-handed trefoil.
-/

namespace LinkPoly

namespace SlNSkeinSanity

open Diagram Diagram.PD Diagram.Example

section Forms

variable {R : Type*} [CommRing R]

open LaurentPolynomial in
/-- The source's ring: over the integer Laurent polynomials, with `q` the variable, the relation
reads `q ^ n * f D₋ - q ^ (-n) * f D₊ = (q - q⁻¹) * f D₀`. -/
theorem isQuantumSlNSkein_laurent_iff (n : ℕ) (f : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹]) :
    IsQuantumSlNSkein n (isUnit_T (R := ℤ) 1).unit f ↔
      ∀ Dp Dm D0 : Σ D : PD, D.Orientation, IsSkeinTriple Dp Dm D0 →
        T (n : ℤ) * f Dm - T (-(n : ℤ)) * f Dp = (T 1 - T (-1)) * f D0 := by
  have h1 : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ n = T (n : ℤ) := by
    rw [IsUnit.unit_spec, T_pow, mul_one]
  have h2 : ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ n = T (-(n : ℤ)) := by
    rw [inv_unit_T, T_pow, mul_neg, mul_one]
  unfold IsQuantumSlNSkein
  rw [h1, h2, inv_unit_T, IsUnit.unit_spec]

/-- The relation is the skein relation `a * P L₊ - a⁻¹ * P L₋ = z * P L₀` of the HOMFLY-PT
polynomial at `a = q⁻ⁿ` and `z = q⁻¹ - q`. -/
theorem isQuantumSlNSkein_iff_homflySkein (n : ℕ) (q : Rˣ)
    (f : (Σ D : PD, D.Orientation) → R) :
    IsQuantumSlNSkein n q f ↔ HomflySkein (q⁻¹ ^ n) (((q⁻¹ : Rˣ) : R) - (q : R)) f := by
  have h1 : ((q⁻¹ ^ n : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) ^ n := Units.val_pow_eq_pow_val _ _
  have h2 : (((q⁻¹ ^ n)⁻¹ : Rˣ) : R) = (q : R) ^ n := by
    rw [inv_pow, inv_inv]
    exact Units.val_pow_eq_pow_val _ _
  constructor
  · intro h Dp Dm D0
    intros
    rw [h1, h2]
    linear_combination -h Dp Dm D0 ‹IsSkeinTriple Dp Dm D0›
  · intro h Dp Dm D0 ht
    have := Dp.1.planar.out
    have e : ((q⁻¹ ^ n : Rˣ) : R) * f Dp - (((q⁻¹ ^ n)⁻¹ : Rˣ) : R) * f Dm =
        (((q⁻¹ : Rˣ) : R) - (q : R)) * f D0 := by
      apply h
      all_goals assumption
    rw [h1, h2] at e
    linear_combination -e

/-- The HOMFLY-PT polynomial at `a = q⁻ⁿ` and `z = q⁻¹ - q` satisfies the relation of quantum
`sl(n)`. -/
theorem isQuantumSlNSkein_of_isHomflyPT {n : ℕ} {q : Rˣ} {f : (Σ D : PD, D.Orientation) → R}
    (h : IsHomflyPT (q⁻¹ ^ n) (((q⁻¹ : Rˣ) : R) - (q : R)) f) : IsQuantumSlNSkein n q f :=
  (isQuantumSlNSkein_iff_homflySkein n q f).2 h.skein

/-- The relation with the two crossings exchanged is the relation at `q⁻¹`. -/
theorem isQuantumSlNSkein_inv_iff (n : ℕ) (q : Rˣ) (f : (Σ D : PD, D.Orientation) → R) :
    IsQuantumSlNSkein n q⁻¹ f ↔
      ∀ Dp Dm D0 : Σ D : PD, D.Orientation, IsSkeinTriple Dp Dm D0 →
        (q : R) ^ n * f Dp - ((q⁻¹ : Rˣ) : R) ^ n * f Dm =
          ((q : R) - ((q⁻¹ : Rˣ) : R)) * f D0 := by
  unfold IsQuantumSlNSkein
  rw [inv_inv]
  exact forall₄_congr fun Dp Dm D0 _ =>
    ⟨fun e => by linear_combination -e, fun e => by linear_combination -e⟩

/-- At `q = 1` the relation says that a crossing change does not change the value. -/
theorem isQuantumSlNSkein_one_iff (n : ℕ) (f : (Σ D : PD, D.Orientation) → R) :
    IsQuantumSlNSkein n 1 f ↔
      ∀ Dp Dm D0 : Σ D : PD, D.Orientation, IsSkeinTriple Dp Dm D0 → f Dm = f Dp := by
  unfold IsQuantumSlNSkein
  simp only [inv_one, Units.val_one, one_pow, one_mul, sub_self, zero_mul, sub_eq_zero]

end Forms

section Models

variable {R : Type*} [CommRing R]

/-- The relation is linear: the zero function satisfies it. -/
theorem isQuantumSlNSkein_zero (n : ℕ) (q : Rˣ) :
    IsQuantumSlNSkein n q (fun _ => (0 : R)) := fun _ _ _ _ => by
  simp only [mul_zero, sub_self]

/-- The sum of two functions with the relation satisfies it. -/
theorem isQuantumSlNSkein_add {n : ℕ} {q : Rˣ} {f g : (Σ D : PD, D.Orientation) → R}
    (hf : IsQuantumSlNSkein n q f) (hg : IsQuantumSlNSkein n q g) :
    IsQuantumSlNSkein n q (fun D => f D + g D) := fun Dp Dm D0 ht => by
  linear_combination hf Dp Dm D0 ht + hg Dp Dm D0 ht

/-- A multiple of a function with the relation satisfies it: the value of the round circle can be
changed from `1` to the quantum integer `[n]`, the quantum dimension of the defining
representation. -/
theorem isQuantumSlNSkein_smul {n : ℕ} {q : Rˣ} {f : (Σ D : PD, D.Orientation) → R} (c : R)
    (hf : IsQuantumSlNSkein n q f) : IsQuantumSlNSkein n q (fun D => c * f D) :=
  fun Dp Dm D0 ht => by linear_combination c * hf Dp Dm D0 ht

/-- The constant function `1` satisfies the relation exactly when `q ^ n - q⁻ⁿ = q - q⁻¹`. -/
theorem isQuantumSlNSkein_const_one_iff (n : ℕ) (q : Rˣ) :
    IsQuantumSlNSkein n q (fun _ => (1 : R)) ↔
      (q : R) ^ n - ((q⁻¹ : Rˣ) : R) ^ n = (q : R) - ((q⁻¹ : Rˣ) : R) := by
  constructor
  · intro h
    obtain ⟨P, M, Z, hs, -⟩ := exists_isSkeinTriple_isPlanar
    have h1 := h P M Z hs
    linear_combination h1
  · intro h Dp Dm D0 _
    linear_combination h

/-- For `n = 1` the invariant is trivial: the constant function `1` satisfies the relation, for
every `q`. -/
theorem isQuantumSlNSkein_one_const_one (q : Rˣ) : IsQuantumSlNSkein 1 q (fun _ => (1 : R)) :=
  (isQuantumSlNSkein_const_one_iff 1 q).2 (by rw [pow_one, pow_one])

/-- Over the rationals with `q = 2` the constant function `1` does not satisfy the relation for
`n = 2`: `4 - 1 / 4 ≠ 2 - 1 / 2`. -/
theorem not_isQuantumSlNSkein_two_const_one :
    ¬ IsQuantumSlNSkein 2 (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => (1 : ℚ)) := by
  rw [isQuantumSlNSkein_const_one_iff, Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num

/-- The powers of `q ^ (n - 1)` with the writhe as exponent satisfy the relation. -/
theorem isQuantumSlNSkein_zpow_writhe (n : ℕ) (q : Rˣ) :
    IsQuantumSlNSkein n q (fun D => (((q ^ ((n : ℤ) - 1)) ^ D.1.writhe D.2 : Rˣ) : R)) := by
  intro Dp Dm D0 ht
  have e := ht.zpow_writhe (q⁻¹ ^ n) (q ^ ((n : ℤ) - 1))
  have h1 : ((q⁻¹ ^ n : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) ^ n := Units.val_pow_eq_pow_val _ _
  have h2 : (((q⁻¹ ^ n)⁻¹ : Rˣ) : R) = (q : R) ^ n := by
    rw [inv_pow, inv_inv]
    exact Units.val_pow_eq_pow_val _ _
  have h3 : (q⁻¹ ^ n : Rˣ) * q ^ ((n : ℤ) - 1) = q⁻¹ := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add,
      show -(n : ℤ) + ((n : ℤ) - 1) = -1 by ring, zpow_neg_one]
  have h4 : ((q⁻¹ ^ n)⁻¹ : Rˣ) * (q ^ ((n : ℤ) - 1))⁻¹ = q := by
    rw [← mul_inv, h3, inv_inv]
  have h5 : ((q⁻¹ ^ n : Rˣ) : R) * ((q ^ ((n : ℤ) - 1) : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul, h3]
  have h6 : (((q⁻¹ ^ n)⁻¹ : Rˣ) : R) * (((q ^ ((n : ℤ) - 1))⁻¹ : Rˣ) : R) = (q : R) := by
    rw [← Units.val_mul, h4]
  rw [h5, h6, h1, h2] at e
  linear_combination -e

/-- The powers of `2` with the writhe as exponent satisfy the relation for `n = 2` at `q = 2`
but not at `q = 1 / 2`: the relation tells the positive crossing from the negative one. -/
theorem not_isQuantumSlNSkein_inv_zpow_writhe :
    ¬ IsQuantumSlNSkein 2 (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹
      (fun D => (((Units.mk0 (2 : ℚ) two_ne_zero) ^ D.1.writhe D.2 : ℚˣ) : ℚ)) := by
  intro h
  obtain ⟨P, M, Z, hs, -, hw⟩ := exists_isSkeinTriple_isPlanar
  have h1 := h P M Z hs
  beta_reduce at h1
  rw [hs.writhe_minus, hs.writhe_zero, hw] at h1
  norm_num at h1

/-- For `n = 2` the invariant is the Jones polynomial: the Jones state sum at
`t ^ (1 / 2) = -q` satisfies the relation of quantum `sl(2)`. -/
theorem isQuantumSlNSkein_two_jonesAt (q : Rˣ) :
    IsQuantumSlNSkein 2 q (fun D => jonesAt (-q) D.1 D.2) := by
  intro Dp Dm D0 ht
  have e := jonesAt_skein (-q) ht
  rw [inv_neg, Units.val_neg, Units.val_neg] at e
  linear_combination -e

/-- The Jones polynomial does not satisfy the relation of quantum `sl(3)`: over the rationals at
`q = 2`, the skein triple of the diagram of the unknot with one crossing would give
`(2 - 1 / 2) * (2 + 1 / 2) = 8 - 1 / 8`. -/
theorem not_isQuantumSlNSkein_three_jonesAt :
    ¬ IsQuantumSlNSkein 3 (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun D => jonesAt (-(Units.mk0 (2 : ℚ) two_ne_zero)) D.1 D.2) := by
  intro h
  have h1 := h ⟨kink, kinkOrientation⟩ _ _ isSkeinTriple_kink
  have h2 := jonesAt_eq_of_isOrientedMove (-(Units.mk0 (2 : ℚ) two_ne_zero))
    (isOrientedMove_unknot_kink fun _ => true)
  have h3 := jonesAt_eq_of_isOrientedMove (-(Units.mk0 (2 : ℚ) two_ne_zero))
    (isOrientedMove_unknot_kinkChanged fun _ => true)
  have h4 := jonesAt_of_crossingless (-(Units.mk0 (2 : ℚ) two_ne_zero)) (unlink 1)
    (unlinkOrientation 1 fun _ => true) rfl
  have h5 := jonesAt_of_crossingless (-(Units.mk0 (2 : ℚ) two_ne_zero))
    (kink.resolve (0 : Fin 1) false) kinkSmoothed kinkSmoothed_data.1
  rw [kinkSmoothed_data.2] at h5
  simp only at h1 h2 h3
  rw [← h2, ← h3, h4, h5] at h1
  have h6 : (unlink 1).loops = 1 := rfl
  rw [h6, inv_neg, Units.val_neg, Units.val_neg, Units.val_inv_eq_inv_val,
    Units.val_mk0] at h1
  norm_num at h1

/-- Base change: the image of a function with the relation under a ring homomorphism satisfies
the relation at the image of `q`. -/
theorem isQuantumSlNSkein_map {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ} {q : Rˣ}
    {f : (Σ D : PD, D.Orientation) → R} (h : IsQuantumSlNSkein n q f) :
    IsQuantumSlNSkein n (Units.map (φ : R →* S) q) (fun D => φ (f D)) := by
  intro Dp Dm D0 ht
  have h1 := congrArg φ (h Dp Dm D0 ht)
  simpa only [map_sub, map_mul, map_pow, ← map_inv, Units.coe_map, MonoidHom.coe_coe] using h1

end Models

section Invariant

variable {R : Type*} [CommRing R]

/-- **The invariant of quantum `sl(n)` exists.**  For every `n` and every unit `q` there is a
function on oriented diagrams that satisfies the relation, takes the same value on two diagrams
that differ by a relabelling or by a Reidemeister move, and is `1` on the round circle. -/
theorem exists_isQuantumSlNSkein_invariant (n : ℕ) (q : Rˣ) :
    ∃ f : (Σ D : PD, D.Orientation) → R, IsQuantumSlNSkein n q f ∧
      (∀ D D' : Σ D : PD, D.Orientation,
        (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
          f D = f D') ∧
      ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → f D = 1 := by
  have h1 : ((q⁻¹ ^ n : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) ^ n := Units.val_pow_eq_pow_val _ _
  have h2 : (((q⁻¹ ^ n)⁻¹ : Rˣ) : R) = (q : R) ^ n := by
    rw [inv_pow, inv_inv]
    exact Units.val_pow_eq_pow_val _ _
  have hδ : (((q⁻¹ : Rˣ) : R) - (q : R)) *
      (∑ i ∈ Finset.range n, (q : R) ^ i * ((q⁻¹ : Rˣ) : R) ^ (n - 1 - i)) =
        ((q⁻¹ ^ n : Rˣ) : R) - (((q⁻¹ ^ n)⁻¹ : Rˣ) : R) := by
    have e := geom_sum₂_mul (q : R) ((q⁻¹ : Rˣ) : R) n
    rw [h1, h2]
    linear_combination -e
  refine ⟨Descent.homflyValue (q⁻¹ ^ n) (((q⁻¹ : Rˣ) : R) - (q : R))
    (∑ i ∈ Finset.range n, (q : R) ^ i * ((q⁻¹ : Rˣ) : R) ^ (n - 1 - i)), ?_, fun X Y h => ?_,
    Descent.homflyValue_unknot⟩
  · intro Dp Dm D0 ht
    have e := Descent.homflyValue_skein hδ Dp Dm D0 Dp.1.isPlanar ht
    rw [h1, h2] at e
    linear_combination -e
  · rcases h with h | ⟨τ, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact Descent.homflyValue_eq_of_move hδ X Y X.1.isPlanar Y.1.isPlanar (Or.inl h)
    · exact Descent.homflyValue_eq_of_move hδ X Y X.1.isPlanar Y.1.isPlanar (Or.inr ⟨τ, h⟩)
    · exact (Descent.homflyValue_eq_of_move hδ Y X Y.1.isPlanar X.1.isPlanar (Or.inr ⟨τ, h⟩)).symm

variable {n : ℕ} {q : Rˣ} {f g : (Σ D : PD, D.Orientation) → R}

/-- **The relation determines the invariant.**  Two functions that satisfy the relation, with
`q - q⁻¹` regular, are invariant under relabellings and Reidemeister moves and agree on the round
circle agree on every diagram other than the empty one. -/
theorem eq_of_isQuantumSlNSkein (hq : IsLeftRegular ((q : R) - ((q⁻¹ : Rˣ) : R)))
    (hf : IsQuantumSlNSkein n q f) (hg : IsQuantumSlNSkein n q g)
    (hfi : ∀ D D' : Σ D : PD, D.Orientation,
      (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
        f D = f D')
    (hgi : ∀ D D' : Σ D : PD, D.Orientation,
      (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
        g D = g D')
    (hu : ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → f D = g D)
    (D : PD) (o : D.Orientation) (hne : 0 < D.numCrossings + D.loops) :
    f ⟨D, o⟩ = g ⟨D, o⟩ := by
  have hz : IsLeftRegular (((q⁻¹ : Rˣ) : R) - (q : R)) := fun x y hxy =>
    hq (by
      change ((q : R) - ((q⁻¹ : Rˣ) : R)) * x = ((q : R) - ((q⁻¹ : Rˣ) : R)) * y
      have hxy' : (((q⁻¹ : Rˣ) : R) - (q : R)) * x = (((q⁻¹ : Rˣ) : R) - (q : R)) * y := hxy
      linear_combination -hxy')
  have h1 : ((q⁻¹ ^ n : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) ^ n := Units.val_pow_eq_pow_val _ _
  have h2 : (((q⁻¹ ^ n)⁻¹ : Rˣ) : R) = (q : R) ^ n := by
    rw [inv_pow, inv_inv]
    exact Units.val_pow_eq_pow_val _ _
  refine sub_eq_zero.mp (eq_zero_of_isPlanar_of_skein hz (a := q⁻¹ ^ n)
    (Q := fun X => f X - g X) (fun X Y _ _ hm => ?_) (fun X h0 hl => ?_)
    (fun Dp Dm D0 _ ht => ?_) D o D.isPlanar hne)
  · rw [PD.eq_of_isoCarrying_or_isOrientedMove hfi hm, PD.eq_of_isoCarrying_or_isOrientedMove hgi hm]
  · rw [hu X h0 hl, sub_self]
  · rw [h1, h2]
    linear_combination hg Dp Dm D0 ht - hf Dp Dm D0 ht

end Invariant

section Values

variable {R : Type*} [CommRing R] {n : ℕ} {q : Rˣ} {f : (Σ D : PD, D.Orientation) → R}

/-- A further circle multiplies the value by the quantum integer `[n]`: for an invariant function
with the relation, `(q - q⁻¹) * f(two circles) = (q ^ n - q⁻ⁿ) * f(circle)`. -/
theorem unlink_two_value (h : IsQuantumSlNSkein n q f)
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
        f D = f D')
    (E : Σ D : PD, D.Orientation) (hE : E.1.numCrossings = 0) (hl : E.1.loops = 2) :
    ((q : R) - ((q⁻¹ : Rˣ) : R)) * f E =
      ((q : R) ^ n - ((q⁻¹ : Rˣ) : R) ^ n) * f ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ := by
  have h1 := h ⟨kink, kinkOrientation⟩ _ _ isSkeinTriple_kink
  have h2 := hinv ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ ⟨kink, kinkOrientation⟩
    (Or.inr ⟨_, (isOrientedMove_unknot_kink _).isOrientedReidemeisterMove_of_loops rfl⟩)
  have h3 := hinv ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ _
    (Or.inr ⟨_, (isOrientedMove_unknot_kinkChanged _).isOrientedReidemeisterMove_of_loops rfl⟩)
  have h4 : f ⟨kink.resolve (0 : Fin 1) false, kinkSmoothed⟩ = f E :=
    hinv _ _ (Or.inl (isoCarrying_of_numCrossings_eq_zero _ _ kinkSmoothed_data.1 hE
      (kinkSmoothed_data.2.trans hl.symm) _ _))
  rw [← h2, ← h3, h4] at h1
  linear_combination -h1

/-- The Hopf link with two positive crossings:
`q⁻ⁿ * f(Hopf) = q ^ n * f(two circles) - (q - q⁻¹) * f(circle)`. -/
theorem hopf_value (h : IsQuantumSlNSkein n q f)
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
        f D = f D') :
    ((q⁻¹ : Rˣ) : R) ^ n * f ⟨hopf, hopfOrientation⟩ =
      (q : R) ^ n * f ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ -
        ((q : R) - ((q⁻¹ : Rˣ) : R)) * f ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ := by
  have h1 := h ⟨hopf, hopfOrientation⟩ _ _ isSkeinTriple_hopf
  have h2 := hinv ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ _
    (Or.inr ⟨_, (isOrientedMove_unlink_hopfChanged _).isOrientedReidemeisterMove_of_loops rfl⟩)
  have h3 := hinv ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ _
    (Or.inr ⟨_, (isOrientedMove_unknot_hopfSmoothed _).isOrientedReidemeisterMove_of_loops rfl⟩)
  rw [← h2, ← h3] at h1
  linear_combination -h1

/-- The case `n = 2` with the round circle of value `q + q⁻¹`, the unnormalised Jones polynomial:
the Hopf link with two positive crossings has the value `1 + q ^ 2 + q ^ 4 + q ^ 6`. -/
theorem hopf_value_two (hq : IsLeftRegular ((q : R) - ((q⁻¹ : Rˣ) : R)))
    (h : IsQuantumSlNSkein 2 q f)
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
        f D = f D')
    (hu : f ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ = (q : R) + ((q⁻¹ : Rˣ) : R)) :
    f ⟨hopf, hopfOrientation⟩ = 1 + (q : R) ^ 2 + (q : R) ^ 4 + (q : R) ^ 6 := by
  have hq' : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have h1 := unlink_two_value h hinv ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ rfl rfl
  have h2 : f ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ =
      ((q : R) + ((q⁻¹ : Rˣ) : R)) ^ 2 := by
    refine hq ?_
    change ((q : R) - ((q⁻¹ : Rˣ) : R)) * f ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ =
      ((q : R) - ((q⁻¹ : Rˣ) : R)) * ((q : R) + ((q⁻¹ : Rˣ) : R)) ^ 2
    rw [h1, hu]
    ring
  have h3 := hopf_value h hinv
  rw [h2, hu] at h3
  linear_combination (q : R) ^ 2 * h3 +
    (-(f ⟨hopf, hopfOrientation⟩) * ((q : R) * ((q⁻¹ : Rˣ) : R) + 1) + 2 * (q : R) ^ 4 +
      ((q : R) ^ 2 + 1) * ((q : R) * ((q⁻¹ : Rˣ) : R) + 1)) * hq'

/-- The right-handed trefoil:
`q⁻ⁿ * f(trefoil) = q ^ n * f(circle) - (q - q⁻¹) * f(Hopf)`, the Hopf link having two positive
crossings. -/
theorem trefoilRight_value (h : IsQuantumSlNSkein n q f)
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
        f D = f D') :
    ((q⁻¹ : Rˣ) : R) ^ n * f ⟨trefoilRight, trefoilRightOrientation⟩ =
      (q : R) ^ n * f ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ -
        ((q : R) - ((q⁻¹ : Rˣ) : R)) * f ⟨hopf, hopfOrientation⟩ := by
  have h1 := h ⟨trefoilRight, trefoilRightOrientation⟩ _ _ isSkeinTriple_trefoilRight
  have h2 := hinv ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ ⟨kink, kinkOrientation⟩
    (Or.inr ⟨_, (isOrientedMove_unknot_kink _).isOrientedReidemeisterMove_of_loops rfl⟩)
  have h3 := hinv ⟨kink, kinkOrientation⟩ _
    (Or.inr ⟨_, isOrientedMove_kink_trefoilRightChanged.isOrientedReidemeisterMove_of_loops rfl⟩)
  have h4 := hinv ⟨trefoilRight.resolve (0 : Fin 3) false, trefoilRightSmoothed⟩
    ⟨hopf, hopfOrientation⟩ (Or.inl isoCarrying_trefoilRightSmoothed)
  rw [← h3, ← h2, h4] at h1
  linear_combination -h1

/-- The case `n = 2` with the round circle of value `q + q⁻¹`: the right-handed trefoil has the
value `q + q ^ 3 + q ^ 5 - q ^ 9`, its unnormalised Jones polynomial. -/
theorem trefoilRight_value_two (hq : IsLeftRegular ((q : R) - ((q⁻¹ : Rˣ) : R)))
    (h : IsQuantumSlNSkein 2 q f)
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
        f D = f D')
    (hu : f ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ = (q : R) + ((q⁻¹ : Rˣ) : R)) :
    f ⟨trefoilRight, trefoilRightOrientation⟩ =
      (q : R) + (q : R) ^ 3 + (q : R) ^ 5 - (q : R) ^ 9 := by
  have hq' : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have h1 := trefoilRight_value h hinv
  rw [hopf_value_two hq h hinv hu, hu] at h1
  linear_combination (q : R) ^ 2 * h1 +
    (-(f ⟨trefoilRight, trefoilRightOrientation⟩) * ((q : R) * ((q⁻¹ : Rˣ) : R) + 1) +
      (q : R) ^ 3 + (q : R) * (1 + (q : R) ^ 2 + (q : R) ^ 4 + (q : R) ^ 6)) * hq'

end Values

end SlNSkeinSanity

end LinkPoly
