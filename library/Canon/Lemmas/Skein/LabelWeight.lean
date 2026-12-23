/-
The weight of a system of arcs whose ends carry labels in the ring of coefficients.
-/
import Canon.Lemmas.Skein.EndWeight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The weight of a system of arcs with labels in a ring

For `m` arcs whose ends have heights `h` and labels `x` in a commutative ring `R`, the *label
weight* is `∏ i, (x (i, false) - x (i, true))` times the sign of the Vandermonde product of the
heights, the ends being listed arc by arc.  The three term relation of these weights for four
ends is the identity `(a - b)(c - d) - (a - c)(b - d) + (a - d)(b - c) = 0`.

When `3 = 0` in `R` the label weight is the sum over all labellings `ε` of the ends by signs of
the weight `Skein.EndWeight.weight 2 m h ε` times the product over the ends of `x` where `ε` is
`1` and of `1` where it is `-1`.  So the rules of the weight pass to the label weight.

## Main definitions and statements

* `Skein.EndWeight.labelWeight m h x`: the label weight.
* `Skein.EndWeight.sum_weight_eq_labelWeight`: the label weight as a sum of weights.
* `Skein.EndWeight.labelWeight_comp_equiv`, `Skein.EndWeight.labelWeight_congr_order`,
  `Skein.EndWeight.labelWeight_add_swap_add_swap`: the rules that pass from the weight.
* `Skein.EndWeight.labelWeight_append`: the label weight of two systems put side by side.
-/

open Finset

noncomputable section

namespace Skein.EndWeight

variable {R : Type*} [CommRing R]

/-- The weight of `m` arcs whose ends have the heights `h` and the labels `x` in a ring. -/
def labelWeight (m : ℕ) (h : Fin m × Bool → ℝ) (x : Fin m × Bool → R) : R :=
  (∏ i : Fin m, (x (i, false) - x (i, true))) * ((vsign (h ∘ (endIdx m).symm) : ℤ) : R)

/-- The factor of an end with the label `x` in the expansion by signs. -/
def labelFactor (x : R) (ε : ℤˣ) : R :=
  if ε = 1 then x else 1

/-- **The label weight as a sum over the labellings by signs**, when `3 = 0`. -/
theorem sum_weight_eq_labelWeight (h3 : (3 : R) = 0) {m : ℕ} (h : Fin m × Bool → ℝ)
    (x : Fin m × Bool → R) :
    ∑ ε : Fin m × Bool → ℤˣ, (∏ e, labelFactor (x e) (ε e)) * weight 2 m h ε =
      labelWeight m h x := by
  classical
  let g : Fin m → (Bool → ℤˣ) → R := fun i p =>
    2 * (labelFactor (x (i, false)) (p false) * labelFactor (x (i, true)) (p true) *
      (((p false : ℤ) : R) - ((p true : ℤ) : R)))
  have hterm : ∀ ε : Fin m × Bool → ℤˣ,
      (∏ e, labelFactor (x e) (ε e)) * weight 2 m h ε =
        (∏ i, g i fun b => ε (i, b)) * ((vsign (h ∘ (endIdx m).symm) : ℤ) : R) := by
    intro ε
    simp only [g, weight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.prod_prod_type, Fintype.prod_bool]
    ring
  have harc : ∀ i, ∑ p : Bool → ℤˣ, g i p = x (i, false) - x (i, true) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.boolArrowEquivProd ℤˣ).symm, Fintype.sum_prod_type]
    simp [g, UnitsInt.univ, labelFactor, Equiv.boolArrowEquivProd]
    linear_combination (x (i, false) - x (i, true)) * h3
  rw [Finset.sum_congr rfl fun ε _ => hterm ε, ← Finset.sum_mul,
    ← Equiv.sum_comp (Equiv.curry (Fin m) Bool ℤˣ).symm]
  simp only [Equiv.curry_symm_apply, Function.uncurry_apply_pair]
  rw [← Fintype.prod_sum, Finset.prod_congr rfl fun i _ => harc i, labelWeight]

/-- A bijection of ends that respects all arcs but at most one, the heights and the labels
respects the label weight. -/
theorem labelWeight_comp_equiv (h3 : (3 : R) = 0) {m m' : ℕ} (h' : Fin m' × Bool → ℝ)
    (x' : Fin m' × Bool → R) (g : Fin m × Bool ≃ Fin m' × Bool)
    (hg : ∀ i j : Fin m, i ≠ j → (g (i, false)).1 = (g (i, true)).1 ∨
      (g (j, false)).1 = (g (j, true)).1) :
    labelWeight m (h' ∘ g) (x' ∘ g) = labelWeight m' h' x' := by
  rw [← sum_weight_eq_labelWeight h3, ← sum_weight_eq_labelWeight h3,
    ← Equiv.sum_comp (Equiv.arrowCongr g.symm (Equiv.refl ℤˣ))]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have he : Equiv.arrowCongr g.symm (Equiv.refl ℤˣ) ε = ε ∘ g := by
    funext e
    simp [Equiv.arrowCongr_apply]
  rw [he, weight_comp_equiv 2 h' ε g hg]
  congr 1
  exact Fintype.prod_equiv g _ _ fun e => rfl

/-- The label weight depends on the heights only through their order. -/
theorem labelWeight_congr_order (h3 : (3 : R) = 0) {m : ℕ} {h h' : Fin m × Bool → ℝ}
    (x : Fin m × Bool → R) (hh : ∀ e e', h e < h e' ↔ h' e < h' e') :
    labelWeight m h x = labelWeight m h' x := by
  rw [← sum_weight_eq_labelWeight h3, ← sum_weight_eq_labelWeight h3]
  exact Finset.sum_congr rfl fun ε _ => by rw [weight_congr_order 2 ε hh]

/-- The three ways of joining four ends in pairs. -/
theorem labelWeight_add_swap_add_swap (h3 : (3 : R) = 0) {m : ℕ} (h : Fin m × Bool → ℝ)
    (x : Fin m × Bool → R) {j k : Fin m} (hjk : j ≠ k) (b b' : Bool) :
    labelWeight m h x +
      labelWeight m (h ∘ Equiv.swap (j, !b) (k, b')) (x ∘ Equiv.swap (j, !b) (k, b')) +
      labelWeight m (h ∘ Equiv.swap (j, !b) (k, !b')) (x ∘ Equiv.swap (j, !b) (k, !b')) = 0 := by
  have hre : ∀ s : Equiv.Perm (Fin m × Bool),
      labelWeight m (h ∘ s) (x ∘ s) =
        ∑ ε, (∏ e, labelFactor (x e) (ε e)) * weight 2 m (h ∘ s) (ε ∘ s) := by
    intro s
    rw [← sum_weight_eq_labelWeight h3,
      ← Equiv.sum_comp (Equiv.arrowCongr s.symm (Equiv.refl ℤˣ))]
    refine Finset.sum_congr rfl fun ε _ => ?_
    have he : Equiv.arrowCongr s.symm (Equiv.refl ℤˣ) ε = ε ∘ s := by
      funext e
      simp [Equiv.arrowCongr_apply]
    rw [he]
    congr 1
    exact Fintype.prod_equiv s _ _ fun e => rfl
  rw [hre, hre, ← sum_weight_eq_labelWeight h3, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ε _ => ?_
  rw [← mul_add, ← mul_add, weight_add_swap_add_swap 2 h ε hjk b b', mul_zero]

/-- The sign of the Vandermonde product as a product over all pairs of indices. -/
theorem vsign_eq_prod_ite {n : ℕ} (v : Fin n → ℝ) :
    vsign v = ∏ i, ∏ j, if i < j then (SignType.sign (v j - v i) : ℤ) else 1 := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  exact Finset.prod_congr (by ext j; simp) fun j _ => rfl

/-- The sign of the Vandermonde product of two tuples put side by side. -/
theorem vsign_append {n n' : ℕ} (u : Fin n → ℝ) (v : Fin n' → ℝ) :
    vsign (Fin.append u v) =
      vsign u * vsign v * ∏ i, ∏ j, (SignType.sign (v j - u i) : ℤ) := by
  have h1 : ∀ i j, (Fin.castAdd n' i < Fin.castAdd n' j) ↔ (i : Fin n) < j := fun i j => Iff.rfl
  have h2 : ∀ i j, (Fin.natAdd n i < Fin.natAdd n j) ↔ (i : Fin n') < j := fun i j => by simp
  have h3 : ∀ (i : Fin n) (j : Fin n'), Fin.castAdd n' i < Fin.natAdd n j := fun i j => by
    simp [Fin.lt_def]
    omega
  have h4 : ∀ (i : Fin n) (j : Fin n'), ¬ Fin.natAdd n j < Fin.castAdd n' i := fun i j =>
    (h3 i j).not_gt
  simp only [vsign_eq_prod_ite, Fin.prod_univ_add, Fin.append_left, Fin.append_right, h1, h2, h3,
    h4, if_true, if_false, Finset.prod_const_one, Finset.prod_mul_distrib]
  ring

/-- The ends of two systems put side by side: of the first, and of the second. -/
theorem endIdx_append_symm (m m' : ℕ) :
    (∀ k : Fin (2 * m), (endIdx (m + m')).symm (Fin.cast (Nat.mul_add 2 m m').symm
        (Fin.castAdd (2 * m') k)) =
      (Fin.castAdd m' ((endIdx m).symm k).1, ((endIdx m).symm k).2)) ∧
    ∀ k : Fin (2 * m'), (endIdx (m + m')).symm (Fin.cast (Nat.mul_add 2 m m').symm
        (Fin.natAdd (2 * m) k)) =
      (Fin.natAdd m ((endIdx m').symm k).1, ((endIdx m').symm k).2) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · refine Prod.ext (Fin.ext ?_) ?_
    · simp [endIdx]
    · simp [endIdx]
  · refine Prod.ext (Fin.ext ?_) ?_
    · simp only [endIdx, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_natAdd]
      omega
    · simp only [endIdx, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_natAdd, decide_eq_decide]
      omega

/-- **The label weight of two systems put side by side**: the product of the two label weights
and of the signs of the differences of the heights of an end of the second and an end of the
first. -/
theorem labelWeight_append {m m' : ℕ} (h : Fin (m + m') × Bool → ℝ)
    (x : Fin (m + m') × Bool → R) :
    labelWeight (m + m') h x =
      labelWeight m (fun e => h (Fin.castAdd m' e.1, e.2))
          (fun e => x (Fin.castAdd m' e.1, e.2)) *
        labelWeight m' (fun e => h (Fin.natAdd m e.1, e.2))
          (fun e => x (Fin.natAdd m e.1, e.2)) *
        ((∏ e : Fin m × Bool, ∏ e' : Fin m' × Bool, (SignType.sign
          (h (Fin.natAdd m e'.1, e'.2) - h (Fin.castAdd m' e.1, e.2)) : ℤ) : ℤ) : R) := by
  have hcast : ∀ {n n' : ℕ} (hn : n' = n) (v : Fin n → ℝ),
      vsign (v ∘ Fin.cast hn) = vsign v := by
    rintro n n' rfl v
    rfl
  obtain ⟨e1, e2⟩ := endIdx_append_symm m m'
  have hv : (h ∘ (endIdx (m + m')).symm) ∘ Fin.cast (Nat.mul_add 2 m m').symm =
      Fin.append ((fun e => h (Fin.castAdd m' e.1, e.2)) ∘ (endIdx m).symm)
        ((fun e => h (Fin.natAdd m e.1, e.2)) ∘ (endIdx m').symm) := by
    funext k
    induction k using Fin.addCases with
    | left k => rw [Fin.append_left, Function.comp_apply, Function.comp_apply, e1]; rfl
    | right k => rw [Fin.append_right, Function.comp_apply, Function.comp_apply, e2]; rfl
  have hcross : ∏ k : Fin (2 * m), ∏ k' : Fin (2 * m'), (SignType.sign
        (((fun e => h (Fin.natAdd m e.1, e.2)) ∘ (endIdx m').symm) k' -
          ((fun e => h (Fin.castAdd m' e.1, e.2)) ∘ (endIdx m).symm) k) : ℤ) =
      ∏ e : Fin m × Bool, ∏ e' : Fin m' × Bool, (SignType.sign
        (h (Fin.natAdd m e'.1, e'.2) - h (Fin.castAdd m' e.1, e.2)) : ℤ) := by
    refine Fintype.prod_equiv (endIdx m).symm _ _ fun k => ?_
    exact Fintype.prod_equiv (endIdx m').symm _ _ fun k' => rfl
  rw [labelWeight, ← hcast (Nat.mul_add 2 m m').symm, hv, vsign_append, hcross, labelWeight,
    labelWeight, Fin.prod_univ_add]
  push_cast
  ring

end Skein.EndWeight
