import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignSteps
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.TaylorMap
import Mathlib.RingTheory.LaurentSeries

/-!
# Two points moving apart on a disc of power series

Over a field with a derivation the constants and the Taylor map are two maps to power series that
agree at the point, and an element with derivative one separates them elsewhere.

## Main definitions

* `SatakeTheory.discLift`: the two maps.

## Main results

* `SatakeTheory.isPair_discLift`, `SatakeTheory.isUnit_discLift`: an element with derivative one
  separates them.
-/

noncomputable section

universe u

open CategoryTheory PowerSeries LaurentSeries

namespace SatakeTheory

variable (k L : Type u) [Field k] [Field L] [Algebra k L]

/-- The value of a power series. -/
def discEval : CommAlgCat.of k L⟦X⟧ ⟶ CommAlgCat.of k L :=
  CommAlgCat.ofHom { constantCoeff (R := L) with
    commutes' := fun c => by simp [PowerSeries.algebraMap_apply] }

theorem discEval_surjective : Function.Surjective (discEval k L).hom :=
  fun a => ⟨C a, constantCoeff_C a⟩

theorem ker_discEval : RingHom.ker (discEval k L).hom = Ideal.span {(X : L⟦X⟧)} :=
  Ideal.ext fun _ => X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm

/-- Power series as Laurent series. -/
def discRestrict : CommAlgCat.of k L⟦X⟧ ⟶ CommAlgCat.of k L⸨X⸩ :=
  CommAlgCat.ofHom { HahnSeries.ofPowerSeries ℤ L with commutes' := fun _ => rfl }

theorem discRestrict_injective : Function.Injective (discRestrict k L).hom :=
  HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := L)

theorem isLocalization_discRestrict : letI := (discRestrict k L).hom.toRingHom.toAlgebra
    IsLocalization.Away (X : L⟦X⟧) L⸨X⸩ :=
  LaurentSeries.of_powerSeries_localization (R := L)

variable {k L} [CharZero L] (D : Derivation k L L)

/-- The constants and the Taylor map. -/
def discLift (a : Fin 2) : CommAlgCat.of k L ⟶ CommAlgCat.of k L⟦X⟧ :=
  match a with
  | 0 => CommAlgCat.ofHom (IsScalarTower.toAlgHom k L L⟦X⟧)
  | 1 => CommAlgCat.ofHom (taylorMap D)

theorem discLift_eval (a : Fin 2) : discLift D a ≫ discEval k L = 𝟙 _ := by
  match a with
  | 0 => exact CommAlgCat.hom_ext (AlgHom.ext fun x => constantCoeff_C x)
  | 1 => exact CommAlgCat.hom_ext (AlgHom.ext fun x => constantCoeff_taylorMap D x)

theorem discLift_sub_mem (i j : Fin 2) (a : L) :
    (discLift D i).hom a - (discLift D j).hom a ∈ Ideal.span {(X : L⟦X⟧)} := by
  have h : ∀ i, constantCoeff (R := L) ((discLift D i).hom a) = a := fun i =>
    congrArg (fun f => f.hom a) (discLift_eval D i)
  exact Ideal.mem_span_singleton.2 (X_dvd_iff.2 ((map_sub (constantCoeff (R := L)) _ _).trans
    (sub_eq_zero.2 ((h i).trans (h j).symm))))

variable {D} {t : L} (ht : D t = 1)
include ht

/-- The Taylor map moves an element with derivative one by the variable. -/
theorem discLift_sub : (discLift D 1).hom t - (discLift D 0).hom t = (X : L⟦X⟧) :=
  sub_eq_iff_eq_add'.2 (taylorMap_of_eq_one D ht)

theorem isPair_discLift : SpacedSteps.IsPair (K := CommAlgCat.of k L) t (discLift D) := by
  have h := discLift_sub ht
  have h' : (discLift D 0).hom t - (discLift D 1).hom t = -(X : L⟦X⟧) := by
    rw [← h, neg_sub]
  intro i j a
  have key := discLift_sub_mem D i j a
  match i, j with
  | 0, 0 => simp
  | 0, 1 => rwa [h', Ideal.span_singleton_neg]
  | 1, 0 => rwa [h]
  | 1, 1 => simp

/-- Away from the point the element has values with an invertible difference. -/
theorem isUnit_discLift (i j : Fin 2) (h : i ≠ j) :
    IsUnit ((discLift D i ≫ discRestrict k L).hom t - (discLift D j ≫ discRestrict k L).hom t) := by
  have key : IsUnit ((discLift D 1 ≫ discRestrict k L).hom t -
      (discLift D 0 ≫ discRestrict k L).hom t) := by
    refine isUnit_iff_ne_zero (G₀ := L⸨X⸩).2 fun e => X_ne_zero (R := L) ?_
    refine discRestrict_injective k L ?_
    rw [map_zero, ← discLift_sub ht, map_sub]
    exact e
  match i, j with
  | 0, 0 => exact absurd rfl h
  | 0, 1 => exact neg_sub ((discLift D 1 ≫ discRestrict k L).hom t) _ ▸ key.neg
  | 1, 0 => exact key
  | 1, 1 => exact absurd rfl h

end SatakeTheory
