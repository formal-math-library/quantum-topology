import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Values of symmetric polynomials on commuting families

Integer polynomials are evaluated on a commuting family of elements of a ring, not necessarily
commutative, by ring homomorphisms from `MvPolynomial ι ℤ`. A symmetric polynomial takes the same
value on two families that differ by a permutation, or that differ in two places with the same
sum and the same product there.

## Main results

* `Soergel.exists_ringHom_X`: the evaluation at a commuting family.
* `Soergel.map_symmetric_of_perm`, `Soergel.map_symmetric_of_swap`: equal values.
* `Soergel.mul_eq_mul_of_homotopy`: the products at two places of a crossing agree.
-/

open MvPolynomial

namespace Soergel

variable {ι A : Type*} [Ring A]

open scoped IsMulCommutative in
/-- A commuting family has an evaluation homomorphism. -/
theorem exists_ringHom_X {x : ι → A} (hx : ∀ i j, Commute (x i) (x j)) :
    ∃ φ : MvPolynomial ι ℤ →+* A, ∀ i, φ (X i) = x i := by
  have := Subring.isMulCommutative_closure (s := Set.range x)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hx i j)
  exact ⟨(Subring.closure (Set.range x)).subtype.comp
    (eval₂Hom (Int.castRingHom _) fun i => ⟨x i, Subring.subset_closure ⟨i, rfl⟩⟩),
    fun i => by simp⟩

/-- Homomorphisms with the same values on the variables are equal. -/
theorem ringHom_eq_of_X {φ ψ : MvPolynomial ι ℤ →+* A} (h : ∀ i, φ (X i) = ψ (X i)) : φ = ψ :=
  ringHom_ext' (RingHom.ext_int _ _) h

/-- Symmetric polynomials take equal values on families that differ by a permutation. -/
theorem map_symmetric_of_perm {x y : ι → A} (e : Equiv.Perm ι) (h : ∀ i, y i = x (e i))
    (φ ψ : MvPolynomial ι ℤ →+* A) (hφ : ∀ i, φ (X i) = x i) (hψ : ∀ i, ψ (X i) = y i)
    (p : MvPolynomial ι ℤ) (hp : p.IsSymmetric) : φ p = ψ p := by
  have he : ψ = φ.comp (rename e : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_eq_of_X fun i => by simp [hψ, hφ, h]
  rw [he]
  exact (congrArg φ (hp e)).symm

/-- Symmetric polynomials take equal values on two families that agree outside `i` and `j` and
have there the same sum and the same product. -/
theorem map_symmetric_of_swap [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) {x y : ι → A}
    (hne : ∀ q, q ≠ i → q ≠ j → x q = y q) (hsum : x i + x j = y i + y j)
    (hprod : x i * x j = y i * y j)
    (φ ψ : MvPolynomial ι ℤ →+* A) (hφ : ∀ q, φ (X q) = x q) (hψ : ∀ q, ψ (X q) = y q)
    (p : MvPolynomial ι ℤ) (hp : p.IsSymmetric) : φ p = ψ p := by
  set t : ι → Polynomial (MvPolynomial ι ℤ) := fun q => Polynomial.X + Polynomial.C (X q) with ht
  have key : ∀ (a b : A), (Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b) =
      Polynomial.X * Polynomial.X + Polynomial.C (a + b) * Polynomial.X +
        Polynomial.C (a * b) := fun a b => by
    rw [add_mul, mul_add, mul_add, Polynomial.X_mul_C, map_add, add_mul, map_mul]
    abel
  have hrest : ∀ s : Finset ι, i ∉ s → j ∉ s →
      Polynomial.map φ (∏ q ∈ s, t q) = Polynomial.map ψ (∏ q ∈ s, t q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hi hj
      rw [Finset.mem_insert, not_or] at hi hj
      rw [Finset.prod_insert ha, Polynomial.map_mul, Polynomial.map_mul, ih hi.2 hj.2]
      simp [ht, hφ, hψ, hne a (Ne.symm hi.1) (Ne.symm hj.1)]
  have hall : Polynomial.map φ (∏ q, t q) = Polynomial.map ψ (∏ q, t q) := by
    rw [← Finset.mul_prod_erase _ t (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ t (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc, Polynomial.map_mul, Polynomial.map_mul, hrest _ (by simp) (by simp)]
    rw [Polynomial.map_mul, Polynomial.map_mul]
    simp only [ht, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hφ, hψ]
    rw [key, key, hsum, hprod]
  obtain ⟨g, hg⟩ := esymmAlgHom_surjective (σ := ι) (n := Fintype.card ι) ℤ le_rfl ⟨p, hp⟩
  have hg' : aeval (fun q : Fin (Fintype.card ι) => esymm ι ℤ (q + 1)) g = p :=
    (esymmAlgHom_apply _).symm.trans (congrArg Subtype.val hg)
  set Φ : MvPolynomial (Fin (Fintype.card ι)) ℤ →ₐ[ℤ] MvPolynomial ι ℤ :=
    aeval fun q : Fin (Fintype.card ι) => esymm ι ℤ (q + 1) with hΦ
  have hh : φ.comp Φ.toRingHom = ψ.comp Φ.toRingHom := by
    refine ringHom_eq_of_X fun q => ?_
    have hc := congrArg (fun P => Polynomial.coeff P (Fintype.card ι - (q + 1))) hall
    simp only [Polynomial.coeff_map, ht, MvPolynomial.prod_X_add_C_coeff _ _ _ (Nat.sub_le _ _),
      Nat.sub_sub_self (Nat.succ_le_of_lt q.isLt)] at hc
    simpa [hΦ] using hc
  rw [← hg']
  exact RingHom.congr_fun hh g

/-- If `d β + β d = x i - y j` with both sums at `i` and `j` equal, and `x j` and `y j` act
alike on `β`, then the products at `i` and `j` agree. -/
theorem mul_eq_mul_of_homotopy {xi xj yi yj d β : A} (hxx : Commute xi xj) (hyy : Commute yi yj)
    (hxy : Commute xj yj) (hxd : Commute xj d) (hyd : Commute yj d) (hxβ : Commute xj β)
    (hyβ : Commute yj β) (hβ : β * xj = β * yj) (hdβ : d * β + β * d = xi - yj)
    (hsum : xi + xj = yi + yj) :
    xi * xj = yi * yj := by
  have h1 : yi = xi + xj - yj := by rw [hsum, add_sub_cancel_right]
  have h2 : (xj - yj) * β = 0 := by rw [sub_mul, hxβ.eq, hyβ.eq, hβ, sub_self]
  have h3 : (xj - yj) * (xi - yj) = 0 := by
    rw [← hdβ, mul_add, ← mul_assoc, ← mul_assoc, (hxd.sub_left hyd).eq, mul_assoc, h2, mul_zero,
      zero_mul, add_zero]
  rw [← sub_eq_zero, hxx.eq, hyy.eq, ← h3, h1, sub_mul, mul_sub xj, mul_sub yj, mul_sub yj,
    mul_add, hxy.eq]
  abel

end Soergel
