/-
The circle and the wavy circle around it as a singular link with many double points.
-/
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.WavyCurves
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Vassiliev.LinkingInvariant

/-!
# A singular link with `k + 1` double points on two components

The unit circle and the wavy circle with `k + 1` waves (`Knot.wavyFamily`) meet at `k + 1` points.

* `Vassiliev.wavyLink k`: the two curves as a singular link with two components and `k + 1`
  double points.
* `Vassiliev.isUnfolding_wavyFamily`: the family `Knot.wavyFamily (k + 1)` unfolds it, one
  parameter for each double point, and on every wall the two velocities and the velocity of
  separation form a positively oriented basis (`Vassiliev.tripleProduct_velocity_wavyFamily_pos`).
* `Vassiliev.wavyResolution k`: the complete resolution at the corners `± 1`; the linking number
  of the two components of the resolution `ε` is minus the number of entries false of `ε`
  (`Vassiliev.linkingNumber_wavyResolution`).
* `Vassiliev.not_isVassilievOfOrderLE_two_pow_linkingNumber`: the isotopy invariant
  `2 ^ linking number` is not a Vassiliev invariant of any order, and the linking number is not
  one of order `0` (`Vassiliev.not_isVassilievOfOrderLE_zero_linkingNumber`).
* `Vassiliev.exists_isVassilievOfOrderLE_succ_and_not`: for every `d` there is a Vassiliev
  invariant of order at most `d + 1` that is not of order at most `d`, a polynomial of degree
  `d + 1` in the linking number (`Vassiliev.isVassilievOfOrderLE_prod_linkingIntegral`,
  `Vassiliev.not_isVassilievOfOrderLE_prod_linkingIntegral`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Vassiliev

open Knot Knot.MarkedSingularLink

/-- The unit circle and the wavy circle with `k + 1` waves as a singular link with two
components and `k + 1` double points: the `j`-th double point is reached at the angle
`2πj/(k + 1)` of the circle (named `true`) and at the same angle of the wavy circle (named
`false`). -/
def wavyLink (k : ℕ) :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 (k + 1) :=
  ofContDiff (wavyFamily (k + 1) 0) (wavyBranch (k + 1)) (contDiff_wavyFamily 0)
    (deriv_wavyFamily_ne_zero 0) (wavyFamily_zero_eq_iff_branch k.succ_ne_zero)
    wavyBranch_injective (wavyFamily_pair_transversal 0)

/-- The curves of the circle and the wavy circle. -/
theorem wavyLink_toFun (k : ℕ) : (wavyLink k).toFun = wavyFamily (k + 1) 0 := rfl

/-- The preimages of the double points of the circle and the wavy circle. -/
theorem wavyLink_branch (k : ℕ) : (wavyLink k).branch = wavyBranch (k + 1) := rfl

/-- Changing the heights at which the wavy circle passes the circle, one parameter for each
common point, unfolds the `k + 1` double points independently. -/
theorem isUnfolding_wavyFamily (k : ℕ) : (wavyLink k).IsUnfolding (wavyFamily (k + 1)) :=
  isUnfolding_of_contDiff (wavyLink k) (wavyFamily (k + 1)) (contDiff_wavyFamily_uncurry (k + 1))
    (fun _ _ => rfl) deriv_wavyFamily_ne_zero (wavyFamily_eq_iff_branch k.succ_ne_zero)
    fun u j _ => wavyFamily_transversal u j

/-- On every wall of the unfolding of the circle and the wavy circle, the velocity of the
circle, the velocity of the wavy circle and the velocity at which the point of the circle moves
away from the point of the wavy circle form a positively oriented basis of `ℝ³`. -/
theorem tripleProduct_velocity_wavyFamily_pos (k : ℕ) (u : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    0 < tripleProduct
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (wavyFamily (k + 1) u ((wavyLink k).branch j true).1) ((wavyLink k).branch j true).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (wavyFamily (k + 1) u ((wavyLink k).branch j false).1) ((wavyLink k).branch j false).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => wavyFamily (k + 1) (Function.update u j s) ((wavyLink k).branch j true).1
            ((wavyLink k).branch j true).2) 0 -
        velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => wavyFamily (k + 1) (Function.update u j s) ((wavyLink k).branch j false).1
            ((wavyLink k).branch j false).2) 0) := by
  rw [velocity_eq_deriv, velocity_eq_deriv, velocity_eq_deriv, velocity_eq_deriv]
  exact tripleProduct_wavyFamily_pos u j

/-- The complete resolution of the circle and the wavy circle: at the `j`-th common point the
wavy circle passes above the circle if `ε j` is true, a positive crossing, and below it if
`ε j` is false, a negative crossing. -/
def wavyResolution (k : ℕ) (ε : Fin (k + 1) → Bool) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  (isUnfolding_wavyFamily k).link (fun j => if ε j then 1 else -1)
    (IsUnfolding.corner_ne_zero ε)

/-- The curves of the resolutions of the circle and the wavy circle. -/
theorem wavyResolution_apply (k : ℕ) (ε : Fin (k + 1) → Bool) (i : Fin 2) (t : ℝ) :
    wavyResolution k ε i t = wavyFamily (k + 1) (fun j => if ε j then 1 else -1) i t := rfl

/-- These links form a complete resolution of the circle and the wavy circle. -/
theorem isUnsignedResolution_wavyResolution (k : ℕ) : (wavyLink k).IsUnsignedResolution (wavyResolution k) :=
  (isUnfolding_wavyFamily k).isUnsignedResolution

/-- The Gauss linking integral of the resolution `ε` of the circle and the wavy circle is `-4π`
times the number of entries false of `ε`. -/
theorem linkingIntegral_wavyResolution (k : ℕ) (ε : Fin (k + 1) → Bool) :
    linkingIntegral (wavyResolution k ε 0) (wavyResolution k ε 1) =
      -(4 * Real.pi * ((Finset.univ.filter fun j => ε j = false).card : ℝ)) :=
  linkingIntegral_wavyFamily_corner k.succ_ne_zero ε

/-- The linking number of the two components of the resolution `ε` of the circle and the wavy
circle is minus the number of entries false of `ε`. -/
theorem linkingNumber_wavyResolution (k : ℕ) (ε : Fin (k + 1) → Bool) :
    (wavyResolution k ε).linkingNumber 0 1 =
      -((Finset.univ.filter fun j => ε j = false).card : ℤ) := by
  refine Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
  rw [linkingIntegral_wavyResolution]
  push_cast
  ring

/-- Each double point of the circle and the wavy circle that is resolved the positive way
raises the linking number of the two components by one: the linking number of the resolution
`ε` is that of the all negative resolution plus the number of entries true of `ε`. -/
theorem linkingNumber_wavyResolution_eq_add (k : ℕ) (ε : Fin (k + 1) → Bool) :
    (wavyResolution k ε).linkingNumber 0 1 =
      (wavyResolution k fun _ => false).linkingNumber 0 1 +
        ((Finset.univ.filter fun j => ε j = true).card : ℤ) := by
  rw [linkingNumber_wavyResolution, linkingNumber_wavyResolution]
  have h1 : (Finset.univ.filter fun j : Fin (k + 1) => ε j = true).card +
      (Finset.univ.filter fun j : Fin (k + 1) => ε j = false).card = k + 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
      (fun j => ε j = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have h2 : (Finset.univ.filter fun _ : Fin (k + 1) => false = false).card = k + 1 := by
    simp
  rw [h2]
  have h3 : (((Finset.univ.filter fun j : Fin (k + 1) => ε j = true).card : ℤ)) +
      ((Finset.univ.filter fun j : Fin (k + 1) => ε j = false).card : ℤ) = ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast h1
  linarith

/-- The function `2 ^ linking number` on links with two components in `ℝ³`, an isotopy
invariant, is not a Vassiliev invariant of any order: its alternating sum over the resolutions
of the circle and the wavy circle with `d + 1` double points is `(1 / 2) ^ (d + 1)`. -/
theorem not_isVassilievOfOrderLE_two_pow_linkingNumber (d : ℕ) :
    ¬ Link.IsVassilievOfOrderLE d
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        (2 : ℚ) ^ L.linkingNumber 0 1 := by
  intro h
  have h1 := h.2 (d + 1) (wavyLink d) (wavyResolution d) (Nat.lt_succ_self d)
    (isUnsignedResolution_wavyResolution d)
  have h2 : ∀ ε : Fin (d + 1) → Bool, (2 : ℚ) ^ (wavyResolution d ε).linkingNumber 0 1 =
      (2⁻¹ : ℚ) ^ (Finset.univ.filter fun j => ε j = false).card := by
    intro ε
    rw [linkingNumber_wavyResolution, zpow_neg, zpow_natCast, inv_pow]
  simp only [h2] at h1
  rw [sum_neg_one_pow_card_smul_pow] at h1
  exact pow_ne_zero _ (by norm_num) h1

/-- The linking number of links with two components in `ℝ³` is not a Vassiliev invariant of
order `0`: its alternating sum over the two resolutions of the circle and the wavy circle with
one double point is `1`. -/
theorem not_isVassilievOfOrderLE_zero_linkingNumber :
    ¬ Link.IsVassilievOfOrderLE 0
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        L.linkingNumber 0 1 := by
  intro h
  have h1 := h.2 1 (wavyLink 0) (wavyResolution 0) Nat.zero_lt_one (isUnsignedResolution_wavyResolution 0)
  simp only [linkingNumber_wavyResolution] at h1
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool] at h1
  simp at h1

/-- The product of the `d` numbers `x + 4πm`, `m < d`, formed with the Gauss linking integral `x`
of two different components of a link in `ℝ³`, is a Vassiliev invariant of order at most `d`. -/
theorem isVassilievOfOrderLE_prod_linkingIntegral {n : ℕ} {i i' : Fin n} (hi : i ≠ i') (d : ℕ) :
    Link.IsVassilievOfOrderLE d
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n =>
        ∏ m ∈ Finset.range d, (linkingIntegral (L i) (L i') + 4 * Real.pi * m) := by
  have h := Link.isVassilievOfOrderLE_eval_linkingIntegral hi (d := d)
    (∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C (4 * Real.pi * m)))
    ((Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun m _ => (Polynomial.natDegree_X_add_C _).le).trans
        (by simp)))
  simpa [Polynomial.eval_prod] using h

/-- The product of the `d + 1` numbers `x + 4πm`, `m ≤ d`, formed with the Gauss linking integral
`x` of the two components of a link in `ℝ³`, is not a Vassiliev invariant of order at most `d`:
its alternating sum over the resolutions of the circle and the wavy circle with `d + 1` double
points is `(4π) ^ (d + 1) (d + 1)!`. -/
theorem not_isVassilievOfOrderLE_prod_linkingIntegral (d : ℕ) :
    ¬ Link.IsVassilievOfOrderLE d
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        ∏ m ∈ Finset.range (d + 1), (linkingIntegral (L 0) (L 1) + 4 * Real.pi * m) := by
  intro h
  have h1 := h.2 (d + 1) (wavyLink d) (wavyResolution d) (Nat.lt_succ_self d)
    (isUnsignedResolution_wavyResolution d)
  have h2 := sum_neg_one_pow_card_smul_prod_linkingIntegral_wavyFamily (k := d + 1) d.succ_ne_zero
  have h3 : (4 * Real.pi) ^ (d + 1) * ((d + 1).factorial : ℝ) ≠ 0 := by positivity
  exact h3 (h2.symm.trans h1)

/-- **Vassiliev invariants of every order.**  For every `d` there is a Vassiliev invariant of
order at most `d + 1` of links with two components in `ℝ³` that is not of order at most `d`. -/
theorem exists_isVassilievOfOrderLE_succ_and_not (d : ℕ) :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 → ℝ,
      Link.IsVassilievOfOrderLE (d + 1) v ∧ ¬ Link.IsVassilievOfOrderLE d v :=
  ⟨_, isVassilievOfOrderLE_prod_linkingIntegral (by decide) (d + 1),
    not_isVassilievOfOrderLE_prod_linkingIntegral d⟩

end Vassiliev
