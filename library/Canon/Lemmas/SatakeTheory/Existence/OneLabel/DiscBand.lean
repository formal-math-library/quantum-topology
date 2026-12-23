import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Band
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscChange
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Maps of formal discs on bands of Laurent vectors

A map of formal discs keeps the orders of Laurent series, and acts on bands of Laurent vectors by
invertible matrices.

## Main results

* `SatakeTheory.OneLabel.DiscChange.isFiltered`: orders are kept.
* `SatakeTheory.OneLabel.DiscChange.isUnit_det_bandMatrix`: the matrices are invertible.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries LaurentSeries Matrix

namespace SatakeTheory.OneLabel

variable {k : Type u} [CommRing k]

theorem exists_ofPowerSeries {R : Type u} [CommRing R] {x : R⸨X⸩} {m : ℤ}
    (hx : ∀ i < m, x.coeff i = 0) :
    ∃ y : R⟦X⟧, x = HahnSeries.single m 1 * HahnSeries.ofPowerSeries ℤ R y := by
  refine ⟨PowerSeries.mk fun i => x.coeff (i + m), HahnSeries.ext (funext fun i => ?_)⟩
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split
  · exact hx i (by omega)
  · rw [PowerSeries.coeff_mk]
    congr 1
    omega

namespace DiscChange

variable {R S : CommAlgCat.{u} k} (c : DiscChange R S)

theorem laurent_coe (f : (R : Type u)⟦X⟧) : c.laurent (HahnSeries.ofPowerSeries ℤ R f) =
    HahnSeries.ofPowerSeries ℤ S (c.disc f) :=
  c.laurent_ofPowerSeries f

/-- The image of the variable is a unit times the variable, and so are its powers. -/
theorem exists_laurent_single : ∃ w : ((S : Type u)⟦X⟧)ˣ, ∀ m : ℤ,
    c.laurent (HahnSeries.single m 1) =
      HahnSeries.single m 1 * HahnSeries.ofPowerSeries ℤ S ((w ^ m : ((S : Type u)⟦X⟧)ˣ)) := by
  obtain ⟨w, hw⟩ := c.associated_X.symm
  refine ⟨w, fun m => ?_⟩
  let f : Multiplicative ℤ →* (S : Type u)⸨X⸩ :=
    { toFun := fun m => c.laurent (HahnSeries.single m.toAdd 1)
      map_one' := map_one c.laurent
      map_mul' := fun a b => by
        rw [← map_mul, HahnSeries.single_mul_single, mul_one]
        rfl }
  let g : Multiplicative ℤ →* (S : Type u)⸨X⸩ :=
    { toFun := fun m => HahnSeries.single m.toAdd 1 *
        HahnSeries.ofPowerSeries ℤ S ((w ^ m.toAdd : ((S : Type u)⟦X⟧)ˣ))
      map_one' := by simp
      map_mul' := fun a b => by
        rw [toAdd_mul, zpow_add, Units.val_mul, map_mul, mul_mul_mul_comm,
          HahnSeries.single_mul_single, mul_one] }
  refine DFunLike.congr_fun (MonoidHom.ext_mint (f := f) (g := g) ?_) (Multiplicative.ofAdd m)
  have h := c.laurent_coe PowerSeries.X
  rw [← hw, HahnSeries.ofPowerSeries_X, map_mul, HahnSeries.ofPowerSeries_X] at h
  refine h.trans ?_
  change _ = HahnSeries.single 1 1 *
    HahnSeries.ofPowerSeries ℤ S ((w ^ (1 : ℤ) : ((S : Type u)⟦X⟧)ˣ))
  rw [zpow_one]

theorem laurent_C (r : R) : c.laurent (HahnSeries.C r) = HahnSeries.C (c.base.hom r) := by
  have h := c.laurent_coe (PowerSeries.C r)
  rwa [c.disc_C, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C] at h

theorem coeff_laurent_eq_zero {x : (R : Type u)⸨X⸩} {m : ℤ} (hx : ∀ i < m, x.coeff i = 0) :
    ∀ i < m, (c.laurent x).coeff i = 0 := by
  obtain ⟨y, rfl⟩ := exists_ofPowerSeries hx
  obtain ⟨w, hw⟩ := c.exists_laurent_single
  intro i hi
  rw [map_mul, hw, c.laurent_coe, mul_assoc, ← map_mul, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, if_pos (by omega)]

theorem isFiltered (n : ℕ) : IsFiltered (n := n) c.base.hom.toRingHom 0
    fun v a => c.laurent (v a) where
  map_add v w := funext fun a => map_add _ _ _
  map_smul r v := funext fun a => by
    simp only [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, map_mul, c.laurent_C]
    rfl
  map_mem {m v} hv a := by
    rw [add_zero]
    exact c.coeff_laurent_eq_zero (hv a)

/-- **A map of formal discs acts on bands by invertible matrices.** -/
theorem isUnit_det_bandMatrix (n L : ℕ) (m : ℤ) :
    IsUnit (bandMatrix (n := n) L m m fun v a => c.laurent (v a)).det := by
  obtain ⟨w, hw⟩ := c.exists_laurent_single
  have key (p q : ULift.{u} (Fin n × Fin L)) (h : q.down.2 ≤ p.down.2) :
      bandMatrix L m m (fun v a => c.laurent (v a)) p q =
        if p = q then PowerSeries.constantCoeff
          ((w ^ (p.down.2 + m : ℤ) : ((S : Type u)⟦X⟧)ˣ) : S⟦X⟧) else 0 := by
    change (c.laurent (bandVec R m p q.down.1)).coeff (q.down.2 + m) = _
    rw [bandVec, Pi.single_apply]
    by_cases h1 : q.down.1 = p.down.1
    · rw [if_pos h1, hw, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
      by_cases h2 : q.down.2 = p.down.2
      · rw [if_pos (ULift.ext _ _ (Prod.ext h1.symm h2.symm)), h2, sub_self, if_neg (lt_irrefl _),
          Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff]
      · have := lt_of_le_of_ne h h2
        rw [if_pos (by omega), if_neg fun e => h2 (by rw [e])]
    · rw [if_neg h1, if_neg fun e => h1 (by rw [e]), map_zero, HahnSeries.coeff_zero]
  have htri : Matrix.BlockTriangular (bandMatrix (n := n) L m m fun v a => c.laurent (v a))
      fun p => p.down.2 := fun p q h => by
    rw [key p q h.le, if_neg fun e => h.ne (by rw [e])]
  rw [htri.det]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun s _ => ?_
  have : Matrix.toSquareBlock (bandMatrix (n := n) L m m fun v a => c.laurent (v a))
      (fun p => p.down.2) s = Matrix.diagonal fun _ => PowerSeries.constantCoeff
        ((w ^ (s + m : ℤ) : ((S : Type u)⟦X⟧)ˣ) : S⟦X⟧) := by
    ext p q
    refine (key p q (q.2.trans p.2.symm).le).trans ?_
    rw [Matrix.diagonal_apply, p.2]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  rw [this, Matrix.det_diagonal, Finset.prod_const]
  exact ((Units.isUnit _).map _).pow _

end DiscChange

end SatakeTheory.OneLabel
