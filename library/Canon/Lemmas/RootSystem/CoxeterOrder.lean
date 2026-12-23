/-
The Coxeter matrix of a Cartan datum holds the orders of the products of two simple reflections.
-/
import Canon.Lemmas.RootSystem.WeylFacts
import Canon.Lemmas.Soergel.RootRealization
import Mathlib.GroupTheory.OrderOfElement

/-!
# The orders of the products of two simple reflections

For a Cartan datum `C` the entry `m i j` of `C.coxeterMatrix` is the order of `s_i s_j` in the Weyl
group, and it is `0` exactly when that order is infinite.

* `QuantumGroup.CartanDatum.orderOf_simpleReflectionEquiv_mul`: the order of `s_i s_j`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The product `s_i s_j` on `x + u α_i + v α_j`. -/
theorem simpleReflectionEquiv_mul_apply (i j : I) (x : I → ℤ) (u v : ℤ) :
    (C.simpleReflectionEquiv i * C.simpleReflectionEquiv j)
        (x + u • C.simpleRoot i + v • C.simpleRoot j) =
      x + (-u - x i - (-v - x j - u * C.cartan j i) * C.cartan i j) • C.simpleRoot i +
        (-v - x j - u * C.cartan j i) • C.simpleRoot j := by
  ext k
  simp only [LinearEquiv.mul_apply, simpleReflectionEquiv_apply, simpleReflection, simpleRoot,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, C.cartan_diag]
  ring

/-- If `a i j * a j i ≥ 4` then no power of `s_i s_j` is the identity: on the weights that vanish
at `i` and not at `j` the coordinate at `j` grows. -/
theorem simpleReflectionEquiv_mul_pow_ne_one {i j : I} (hij : i ≠ j)
    (h : 4 ≤ C.cartan i j * C.cartan j i) {n : ℕ} (hn : n ≠ 0) :
    (C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n ≠ 1 := by
  classical
  have key : ∀ n : ℕ, n + 1 ≤
      ((C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n) (Pi.single j 1) j ∧
      0 < (C.cartan i j * C.cartan j i - 2) *
        ((C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n) (Pi.single j 1) j -
        C.cartan j i *
          ((C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n) (Pi.single j 1) i := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, LinearEquiv.coe_one, id, Pi.single_eq_same, Pi.single_eq_of_ne hij]
      exact ⟨by simp, by linarith⟩
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply]
      generalize ((C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n) (Pi.single j 1) = x
        at *
      simp only [LinearEquiv.mul_apply, simpleReflectionEquiv_apply, simpleReflection, simpleRoot,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, C.cartan_diag]
      obtain ⟨hx, hy⟩ := ih
      generalize C.cartan i j = a at *
      generalize C.cartan j i = b at *
      have h1 : 0 ≤ (a * b - 3) * ((a * b - 2) * x j - b * x i - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (a * b - 4) * x j := mul_nonneg (by linarith) (by linarith)
      push_cast
      constructor <;> linarith
  intro h1
  have h2 := (key n).1
  rw [h1, LinearEquiv.coe_one, id, Pi.single_eq_same] at h2
  omega

variable [DecidableEq I]

/-- The entry `m i j` of the Coxeter matrix of a Cartan datum is the order of the product `s_i s_j`
of simple reflections in the Weyl group; it is `0` when the order is infinite. -/
theorem orderOf_simpleReflectionEquiv_mul (i j : I) :
    orderOf (C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) = C.coxeterMatrix i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [C.coxeterMatrix.diagonal, orderOf_eq_one_iff, mul_eq_one_iff_eq_inv,
      simpleReflectionEquiv_inv]
  have h1 : ∀ n : ℕ, (C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n = 1 →
      ((C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n) (Pi.single j 1) i = 0 ∧
        ((C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n) (Pi.single j 1) j = 1 :=
    fun n h => by simp [h, hij]
  have h2 : ∀ n : ℕ, (∀ x : I → ℤ,
      ((C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n)
        (x + (0 : ℤ) • C.simpleRoot i + (0 : ℤ) • C.simpleRoot j) =
          x + (0 : ℤ) • C.simpleRoot i + (0 : ℤ) • C.simpleRoot j) →
      (C.simpleReflectionEquiv i * C.simpleReflectionEquiv j) ^ n = 1 :=
    fun n h => LinearEquiv.ext fun x => by simpa using h x
  rcases C.cartan_pair_cases hij with
    ⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩ | hm
  rotate_left 6
  · have h0 : 0 ≤ C.cartan i j * C.cartan j i :=
      mul_nonneg_of_nonpos_of_nonpos (C.cartan_nonpos i j hij) (C.cartan_nonpos j i hij.symm)
    have h4 : 4 ≤ C.cartan i j * C.cartan j i := by
      simp only [coxeterMatrix, Matrix.of_apply, if_neg hij] at hm
      split_ifs at hm
      omega
    rw [hm, orderOf_eq_zero_iff']
    exact fun n hn => C.simpleReflectionEquiv_mul_pow_ne_one hij h4 hn.ne'
  all_goals
    rw [hm, orderOf_eq_iff (by norm_num)]
    refine ⟨h2 _ fun x => ?_, fun n hn hn0 h => ?_⟩
    · simp only [pow_succ', pow_zero, mul_one, LinearEquiv.mul_apply (_ * _),
        simpleReflectionEquiv_mul_apply, ha, hb]
      ring_nf
    · have h3 := h1 n h
      interval_cases n <;>
        simp [pow_succ', simpleReflection, simpleRoot, hij, ha, hb, C.cartan_diag] at h3

end QuantumGroup.CartanDatum
