/-
Ring maps that kill the powers of the generators of a quantum group of rank one, and two-sided
ideals spanned inside the kernel of a ring map.
-/
import Canon.Lemmas.QuantumGroup.PowerCenter
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Kernels that contain the powers of the root vectors

* `QuantumGroup.span_le_ker`, `QuantumGroup.map_val_eq_zero_of_mem_span`: a two-sided ideal, of a
  ring or of a subalgebra, spanned by elements that a ring map kills lies in the kernel of the
  map.
* `QuantumGroup.qFactorial_ne_zero_of_lt`: `[r]_v! ≠ 0` for `r < p` when `v ^ (2 m) ≠ 1` for
  `0 < m < p`; `QuantumGroup.pow_two_mul_ne_one_of_isPrimitiveRoot`: this holds for `v = q ^ d`
  when `q` is a primitive `p`-th root of unity, `p` is odd and `d` is prime to `p`.
* `QuantumGroup.Sl2Weyl.rootLatticeRep_E_pow_ne_zero`,
  `QuantumGroup.Sl2Weyl.rootLatticeRep_F_pow_ne_zero`: on the Weyl module of dimension `n + 1` of
  a quantum group of rank one the powers `E ^ r` and `F ^ r`, `r ≤ n`, act by a non-zero matrix
  when `[r]! ≠ 0`; `rootLatticeRep_E_pow_self`, `rootLatticeRep_F_pow_self`: `E ^ (n + 1)` and
  `F ^ (n + 1)` act by zero.
-/

namespace QuantumGroup

section Span

/-- A two-sided ideal spanned by elements that a ring map kills lies in the kernel of the
map. -/
theorem span_le_ker {A B : Type*} [Ring A] [Ring B] (f : A →+* B) {s : Set A}
    (h : ∀ x ∈ s, f x = 0) : TwoSidedIdeal.span s ≤ TwoSidedIdeal.ker f :=
  TwoSidedIdeal.span_le.mpr fun x hx => (TwoSidedIdeal.mem_ker f).mpr (h x hx)

/-- A ring map out of an algebra kills every element of a two-sided ideal of a subalgebra
spanned by elements that the map kills. -/
theorem map_val_eq_zero_of_mem_span {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B]
    (S : Subalgebra k A) (f : A →+* B) {s : Set S} (h : ∀ x ∈ s, f (x : A) = 0) {x : S}
    (hx : x ∈ TwoSidedIdeal.span s) : f (x : A) = 0 :=
  (TwoSidedIdeal.mem_ker (f.comp S.val.toRingHom)).mp (span_le_ker _ h hx)

end Span

section QNumber

variable {k : Type*} [Field k]

/-- If `v ^ (2 m) ≠ 1` for `0 < m < p` then `[r]_v! ≠ 0` for `r < p`. -/
theorem qFactorial_ne_zero_of_lt (v : kˣ) {p : ℕ}
    (hv : ∀ m : ℕ, 0 < m → m < p → v ^ (2 * m) ≠ 1) {r : ℕ} (hr : r < p) :
    qFactorial v r ≠ 0 := by
  induction r with
  | zero => simp
  | succ n ih =>
    have h2 : v ^ 2 ≠ 1 := by
      have := hv 1 Nat.one_pos (by omega)
      simpa using this
    have h0 : (v : k) - (v : k)⁻¹ ≠ 0 := by
      have := Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one v h2
      rwa [Units.val_inv_eq_inv_val] at this
    rw [qFactorial_succ]
    refine mul_ne_zero (ih (by omega)) ?_
    rw [Ne, qInt_eq_zero_iff v h0]
    intro h
    refine hv (n + 1) (Nat.succ_pos n) hr ?_
    rw [← zpow_natCast]
    convert h using 2
    push_cast
    ring

/-- For a primitive `p`-th root of unity `q`, with `p` odd and `d` prime to `p`, the power
`(q ^ d) ^ (2 m)` is not `1` for `0 < m < p`. -/
theorem pow_two_mul_ne_one_of_isPrimitiveRoot {M : Type*} [CommMonoid M] {q : M} {p d : ℕ}
    (hq : IsPrimitiveRoot q p) (hodd : Odd p) (hd : d.Coprime p) {m : ℕ} (h0 : 0 < m)
    (hm : m < p) : (q ^ d) ^ (2 * m) ≠ 1 := by
  intro h
  rw [← pow_mul] at h
  have h1 : p ∣ d * (2 * m) := (hq.pow_eq_one_iff_dvd _).mp h
  have h2 : p ∣ 2 * m := hd.symm.dvd_of_dvd_mul_left h1
  have h3 : p ∣ m := hodd.coprime_two_right.dvd_of_dvd_mul_left h2
  exact absurd (Nat.le_of_dvd h0 h3) (by omega)

end QNumber

namespace Sl2Weyl

variable {I : Type*} [Unique I] {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I} (n : ℕ)
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)

/-- On the Weyl module of dimension `n + 1` the power `E ^ r`, `r ≤ n`, acts by a non-zero
matrix when `[r]! ≠ 0`. -/
theorem rootLatticeRep_E_pow_ne_zero (i : I) {r : ℕ} (hr : r ≤ n)
    (h : qFactorial (q ^ C.d default) r ≠ 0) :
    rootLatticeRep q n hv (Uq.E k q (RootDatum.rootLattice C) i ^ r) ≠ 0 := by
  intro h0
  rw [map_pow, rootLatticeRep_E, E_pow] at h0
  have h1 := congrFun (congrFun h0 ⟨n - r, by omega⟩) (Fin.last n)
  rw [Matrix.zero_apply, Matrix.smul_apply, EDiv_apply, if_pos (by simp; omega), smul_eq_mul]
    at h1
  have h2 : n - (n - r) = r := by omega
  simp only [h2, qBinomial_self, mul_one] at h1
  exact h h1

/-- On the Weyl module of dimension `n + 1` the power `F ^ r`, `r ≤ n`, acts by a non-zero
matrix when `[r]! ≠ 0`. -/
theorem rootLatticeRep_F_pow_ne_zero (i : I) {r : ℕ} (hr : r ≤ n)
    (h : qFactorial (q ^ C.d default) r ≠ 0) :
    rootLatticeRep q n hv (Uq.F k q (RootDatum.rootLattice C) i ^ r) ≠ 0 := by
  intro h0
  rw [map_pow, rootLatticeRep_F, F_pow] at h0
  have h1 := congrFun (congrFun h0 ⟨r, by omega⟩) 0
  rw [Matrix.zero_apply, Matrix.smul_apply, FDiv_apply, if_pos (by simp), smul_eq_mul] at h1
  simp only [qBinomial_self, mul_one] at h1
  exact h h1

/-- On the Weyl module of dimension `n + 1` the power `E ^ (n + 1)` acts by zero. -/
theorem rootLatticeRep_E_pow_self (i : I) :
    rootLatticeRep q n hv (Uq.E k q (RootDatum.rootLattice C) i ^ (n + 1)) = 0 := by
  rw [map_pow, rootLatticeRep_E, E_pow_succ]

/-- On the Weyl module of dimension `n + 1` the power `F ^ (n + 1)` acts by zero. -/
theorem rootLatticeRep_F_pow_self (i : I) :
    rootLatticeRep q n hv (Uq.F k q (RootDatum.rootLattice C) i ^ (n + 1)) = 0 := by
  rw [map_pow, rootLatticeRep_F, F_pow_succ]

end Sl2Weyl

end QuantumGroup
