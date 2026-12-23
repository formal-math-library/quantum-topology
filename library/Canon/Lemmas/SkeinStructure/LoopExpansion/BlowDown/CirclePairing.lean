import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Kernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.OpenCircle

/-!
# The pairing with struts at one of several circles

For a surgery circle `x` beside other circles, the pairing with `n` struts is: open the circle,
undo the symmetrization on the strand and glue the struts.

## Main definitions

* `SkeinStructure.LoopExpansion.plainAt x`, `SkeinStructure.LoopExpansion.strandAt x`: a colour,
  respectively a strand, beside circles.
* `SkeinStructure.LoopExpansion.circlePairing k x n`: the pairing at the circle `x`.

## Main statements

* `SkeinStructure.LoopExpansion.circlePairing_closeStrands`: on a strand, it is the left inverse of
  the symmetrization followed by the gluing.
* `SkeinStructure.LoopExpansion.circlePairing_symmetrizationAt`: on a symmetrized colour, it is
  the gluing.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {S : Type}

/-- The kinds of circles alone. -/
abbrev allCircles (S : Type) : S → SiteKind := fun _ => SiteKind.circle

variable [DecidableEq S]

/-- A plain colour at `x` beside circles. -/
def plainAt (x : S) : S → SiteKind :=
  Function.update (fun _ => SiteKind.circle) x SiteKind.asterisk

/-- A strand at `x` beside circles. -/
def strandAt (x : S) : S → SiteKind :=
  Function.update (fun _ => SiteKind.circle) x SiteKind.interval

/-- The site `x` is a colour. -/
theorem plainAt_self (x : S) : plainAt x x = SiteKind.asterisk :=
  Function.update_self _ _ _

/-- The other sites are circles. -/
theorem plainAt_of_ne {x t : S} (h : t ≠ x) : plainAt x t = SiteKind.circle :=
  Function.update_of_ne h _ _

/-- Closing the strand gives circles alone. -/
theorem isOpening_strandAt (x : S) : IsOpening x (strandAt x) (allCircles S) where
  strand := Function.update_self _ _ _
  circle := rfl
  others _ ht := ⟨Function.update_of_ne ht _ _, rfl⟩

/-- Off `x` the strand and the colour have the same neighbours. -/
theorem strandAt_eq_plainAt {x t : S} (ht : t ≠ x) : strandAt x t = plainAt x t := by
  rw [strandAt, plainAt, Function.update_of_ne ht, Function.update_of_ne ht]

/-- Beside circles a strand carries no link relations. -/
theorem strandAt_ne_circledAsterisk (x t : S) : strandAt x t ≠ SiteKind.circledAsterisk := by
  by_cases h : t = x
  · rw [h, strandAt, Function.update_self]
    exact fun e => by cases e
  · rw [strandAt, Function.update_of_ne h]
    exact fun e => by cases e

variable (k : Type*) [Field k] [CharZero k]

/-- The pairing with `n` struts at the circle `x` beside circles. -/
def circlePairing (x : S) (n : ℕ) :
    TangleSpace k (allCircles S) →ₗ[k] TangleSpace k (plainAt x) :=
  strutPairing (plainAt x) x (Or.inl (plainAt_self x)) n ∘ₗ
    pbwLift k x (plainAt x) (strandAt x) (plainAt_self x) (isOpening_strandAt x).strand
        (fun _ ht => strandAt_eq_plainAt ht) (strandAt_ne_circledAsterisk x) ∘ₗ
      openCircle k (isOpening_strandAt x)

variable {k}

/-- The pairing at a circle, read on the strand. -/
theorem circlePairing_closeStrands (x : S) (n : ℕ) (f : TangleSpace k (strandAt x)) :
    circlePairing k x n (closeStrands k _ _ (isOpening_strandAt x).closable f) =
      strutPairing (plainAt x) x (Or.inl (plainAt_self x)) n
        (pbwLift k x (plainAt x) (strandAt x) (plainAt_self x) (isOpening_strandAt x).strand
          (fun _ ht => strandAt_eq_plainAt ht) (strandAt_ne_circledAsterisk x) f) := by
  rw [circlePairing, LinearMap.comp_apply, LinearMap.comp_apply, openCircle_closeStrands]

/-- Closing the symmetrization on a strand gives the symmetrization on a circle. -/
theorem closeStrands_symmetrizationAt (x : S) (f : TangleSpace k (plainAt x)) :
    closeStrands k _ _ (isOpening_strandAt x).closable
        (symmetrizationAt k x (plainAt x) (strandAt x)
          (Or.inl ⟨plainAt_self x, (isOpening_strandAt x).strand⟩)
          (fun _ ht => strandAt_eq_plainAt ht) f) =
      symmetrizationAt k x (plainAt x) (allCircles S) (Or.inr ⟨Or.inl (plainAt_self x), rfl⟩)
        (fun _ ht => (plainAt_of_ne ht).symm) f := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    refine (congrArg _ (lift_of _ _ _ _ _ _ D)).trans
      (Eq.trans ?_ (lift_of _ _ _ _ _ _ D).symm)
    rw [map_smul, map_list_sum, List.map_map]
    congr 2
    exact List.map_congr_left fun l _ => closeStrands_of k _ _ _ _
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- **The pairing at a symmetrized colour is the gluing of the struts.** -/
theorem circlePairing_symmetrizationAt (x : S) (n : ℕ) (f : TangleSpace k (plainAt x)) :
    circlePairing k x n
        (symmetrizationAt k x (plainAt x) (allCircles S) (Or.inr ⟨Or.inl (plainAt_self x), rfl⟩)
          (fun _ ht => (plainAt_of_ne ht).symm) f) =
      strutPairing (plainAt x) x (Or.inl (plainAt_self x)) n f := by
  rw [← closeStrands_symmetrizationAt, circlePairing_closeStrands]
  congr 1
  exact LinearMap.congr_fun (pbwLift_comp_symmetrizationAt (plainAt_self x)
    (isOpening_strandAt x).strand (fun _ ht => strandAt_eq_plainAt ht)
    (strandAt_ne_circledAsterisk x)) f

end SkeinStructure.LoopExpansion

end
