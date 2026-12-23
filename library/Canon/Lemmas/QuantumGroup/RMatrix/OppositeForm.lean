/-
The product form `D Θ⁻¹` of the universal R-matrix of the h-adic quantum group is a universal
R-matrix.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.Lemmas.Hadic.RMatrixTwist
import Canon.Lemmas.QuantumGroup.RMatrix.QExpInverse
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiHexagon
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.UhCartanFactor

/-!
# The universal R-matrix `D Θ⁻¹` of `U_h(𝔤)`

Let `w` be a word in the index set of a Cartan datum, `Θ = UhB.quasiRMatrixOp k C t w` the
quasi-R-matrix of `UhB k C t` along `w` and `D` the diagonal part.

* `UhB.quasiRMatrixOp_eq_prod`: `Θ` is the product, from the last position of `w` to the first,
  of the `q`-exponentials `exp_{v_r²} (-(v_r - v_r⁻¹) • F_r ⊗̂ E_r)`.
* `UhB.inverse_quasiRMatrixOp`: for every word, `Θ⁻¹` is the flip of the image of the root part
  `R̃` of the algebra at the parameter `-t` under the isomorphism that fixes the generators
  `E_i`, `F_i`, `H_i`: each factor of `Θ` is the inverse of a flipped factor of that root part
  (`Hadic.qExp_mul_qExp_inv_neg`).
* `UhB.isUniversalRMatrix_rMatrixOp`: along a reduced word of the longest element, over a field
  of characteristic zero and for `t` with nonzero constant coefficient, `D Θ⁻¹` is a universal
  R-matrix for the coproduct of `UhB k C t`.  The universal R-matrix `R̃ R̊` of the algebra at
  `-t` is carried to `UhB k C t` by the isomorphism (`Hadic.IsUniversalRMatrix.transport`),
  flipped (`Hadic.IsUniversalRMatrix.op`) and twisted by the diagonal part
  (`Hadic.IsUniversalRMatrix.cartanTwist`), which conjugates the opposite of the transported
  coproduct into the coproduct of `UhB k C t` (`UhB.cartan_mul_comul_eq`).
* `UhB.isUniversalRMatrix_rMatrixOp_of_neg`: the same three steps over a commutative
  `ℚ`-algebra, from the universality of `R̃ R̊` at the parameter `-t`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k]

section Lists

variable {ι : Type*} {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The product, from the last position to the first, of the elements `a r ⊗̂ b r` is the tensor
of the two products in that order. -/
theorem list_prod_reverse_ofFn_tmul : ∀ {N : ℕ} (a : Fin N → A) (b : Fin N → B),
    (List.ofFn fun r => tmul k (a r) (b r)).reverse.prod =
      tmul k (List.ofFn a).reverse.prod (List.ofFn b).reverse.prod
  | 0, a, b => by simp [tmul_one_one]
  | N + 1, a, b => by
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      list_prod_reverse_ofFn_tmul, tmul_mul_tmul, List.ofFn_succ (f := a), List.reverse_cons,
      List.prod_append, List.prod_singleton, List.ofFn_succ (f := b), List.reverse_cons,
      List.prod_append, List.prod_singleton]

/-- The product of the sums of finitely many families, taken from the last position to the
first, is the sum over all choices of one index per position of the products of the chosen
terms in that order. -/
theorem hasSum_list_prod_reverse_ofFn : ∀ {N : ℕ} {x : Fin N → ι → A} {s : Fin N → A},
    (∀ r, HasSum k (x r) (s r)) →
      HasSum k (fun m : Fin N → ι => (List.ofFn fun r => x r (m r)).reverse.prod)
        (List.ofFn s).reverse.prod
  | 0, x, s, _ => by
    have h := hasSum_sum k (fun m : Fin 0 → ι => (List.ofFn fun r => x r (m r)).reverse.prod)
    simpa using h
  | N + 1, x, s, h => by
    have h1 := (hasSum_list_prod_reverse_ofFn (x := fun r => x r.succ)
      (s := fun r => s r.succ) fun r => h r.succ).mul k (h 0)
    have h2 := h1.comp_equiv k
      ((Fin.consEquiv fun _ : Fin (N + 1) => ι).symm.trans (Equiv.prodComm _ _))
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    convert h2 using 1
    funext m
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap,
      Fin.consEquiv_symm_apply, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton]
    rfl

/-- If `a r * b r = 1` at every position, the product of the `a r` from first to last times the
product of the `b r` from last to first is `1`. -/
theorem list_prod_ofFn_mul_reverse_eq_one {M : Type*} [Monoid M] : ∀ {N : ℕ} (a b : Fin N → M),
    (∀ r, a r * b r = 1) → (List.ofFn a).prod * (List.ofFn b).reverse.prod = 1
  | 0, a, b, _ => by simp
  | N + 1, a, b, h => by
    rw [List.ofFn_succ (f := a), List.prod_cons, List.ofFn_succ (f := b), List.reverse_cons,
      List.prod_append, List.prod_singleton, mul_assoc, ← mul_assoc (List.ofFn _).prod,
      list_prod_ofFn_mul_reverse_eq_one (fun r => a r.succ) (fun r => b r.succ)
        (fun r => h r.succ), one_mul, h 0]

end Lists

end Hadic

namespace QuantumGroup

namespace UhB

section Expansion

variable (k : Type*) [CommRing k]

/-- The numbers `(n + 1)_{v⁻²} = 1 + v⁻² + ⋯ + v^(-2n)` are units of `k⟦X⟧` for a unit `v` whose
quantum factorials are units. -/
theorem isUnit_sum_range_zpow_neg_two {v : k⟦X⟧ˣ} (hv : ∀ m, IsUnit (qFactorial v m)) (n : ℕ) :
    IsUnit (∑ l ∈ Finset.range (n + 1), ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) := by
  have h := hv (n + 1)
  rw [qFactorial_eq_pow_choose_mul_prod, Finset.prod_range_succ] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right h)

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- **The rank-one factor of the quasi-R-matrix.**  For a unit `v` of `k⟦X⟧` with invertible
quantum factorials and `v - v⁻¹` a multiple of `h`, the elements
`((-1)^m v^{-m (m - 1)/2} • a^{(m)}) ⊗̂ ((v - v⁻¹)^m • b^m)` have the sum
`exp_{v²} (-(v - v⁻¹) • a ⊗̂ b)` in the `h`-adic topology. -/
theorem hasSum_tmul_dividedPower_smul_pow (v : k⟦X⟧ˣ) (hv : ∀ m, IsUnit (qFactorial v m))
    (hc : ∃ c : k⟦X⟧, (v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = X * c) (a : A) (b : B) :
    Hadic.HasSum k
      (fun m : ℕ => Hadic.tmul k
        (((-1) ^ m * ((v ^ (-(m.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) • dividedPowerB v a m)
        ((((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m) • b ^ m))
      (Hadic.qExp k (((v ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
        (-((((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • Hadic.tmul k a b)))) := by
  obtain ⟨c, hc⟩ := hc
  have h := Hadic.hasSum_tsum_smul_pow k
    (fun m : ℕ => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      (((v ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l))
    (x := -((((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • Hadic.tmul k a b)))
    ⟨-(c • Hadic.tmul k a b), by rw [hc, mul_smul, smul_neg]⟩
  have e : (fun m : ℕ => Hadic.tmul k
        (((-1) ^ m * ((v ^ (-(m.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) • dividedPowerB v a m)
        ((((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m) • b ^ m)) =
      fun m : ℕ => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
          (((v ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) •
        (-((((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • Hadic.tmul k a b))) ^ m := by
    funext m
    have hF := qFactorial_eq_pow_choose_mul_prod v⁻¹ m
    rw [qFactorial_inv, inv_zpow] at hF
    have hu : IsUnit (qFactorial v m) := hv m
    rw [← neg_smul, Hadic.smul_tmul_pow, dividedPowerB, Hadic.smul_tmul, Hadic.smul_tmul,
      Hadic.tmul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    generalize (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      (((v ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) = φ at hF ⊢
    have hinv : Ring.inverse (qFactorial v m) =
        ((v ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * Ring.inverse φ := by
      rw [hF, Ring.mul_inverse_rev, Ring.inverse_unit, mul_comm, inv_pow, inv_inv]
    have h1 : ((v ^ (-(m.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧) * ((v ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) =
        1 := by
      rw [← Units.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one]
    have h2 : (-((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) ^ m =
        (-1) ^ m * ((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m := neg_pow _ _
    rw [hinv, h2]
    linear_combination ((-1 : k⟦X⟧) ^ m * ((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m *
      Ring.inverse φ) * h1
  have hφ : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      (((v ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) := fun m => by
    have hF := qFactorial_eq_pow_choose_mul_prod v⁻¹ m
    rw [qFactorial_inv, inv_zpow] at hF
    have hu : IsUnit (qFactorial v m) := hv m
    rw [hF] at hu
    exact isUnit_of_mul_isUnit_right hu
  rw [e, Hadic.qExp_eq_tsum_smul k _ hφ]
  exact h

end Expansion

section Quasi

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- A multiple of an element by `u - u⁻¹`, for a power `u` of `q = e^{t h}`, is a multiple of
`h`. -/
theorem exists_q_pow_sub_inv_smul_eq {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] (n : ℕ)
    (z : M) :
    ∃ y : M, (((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • z =
      (X : k⟦X⟧) • y := by
  obtain ⟨c, hc⟩ := exists_q_pow_sub_inv_eq k t n
  exact ⟨c • z, by rw [hc, mul_smul]⟩

/-- **The product form of the quasi-R-matrix.**  Along every word `w`, the quasi-R-matrix `Θ` is
the product, from the last position of `w` to the first, of the `q`-exponentials
`exp_{v_r²} (-(v_r - v_r⁻¹) • F_r ⊗̂ E_r)`, where `v_r = e^{t h d_i}` for the letter `i` at
position `r` and `E_r`, `F_r` are the root vectors of `w` at that position. -/
theorem quasiRMatrixOp_eq_prod (w : List I) :
    quasiRMatrixOp k C t w =
      (List.ofFn fun r : Fin w.length =>
        Hadic.qExp k ((((q k t ^ C.d (w.get r)) ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
          (-((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (negRootVector k C t w r) (posRootVector k C t w r)))).reverse.prod := by
  have h := Hadic.hasSum_list_prod_reverse_ofFn k fun r : Fin w.length =>
    hasSum_tmul_dividedPower_smul_pow k (q k t ^ C.d (w.get r))
      (isUnit_qFactorial_q_pow k t (C.d (w.get r)))
      (exists_q_pow_sub_inv_eq k t (C.d (w.get r)))
      (negRootVector k C t w r) (posRootVector k C t w r)
  have e : quasiRMatrixOp.term k C t w = fun n : Fin w.length → ℕ =>
      (List.ofFn fun r : Fin w.length => Hadic.tmul k
        (((-1) ^ n r * (((q k t ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k t ^ C.d (w.get r)) (negRootVector k C t w r) (n r))
        (((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
          posRootVector k C t w r ^ n r)).reverse.prod :=
    funext fun n => (Hadic.list_prod_reverse_ofFn_tmul k _ _).symm
  rw [quasiRMatrixOp, e]
  exact Hadic.tsum_eq_of_hasSum k h

/-- The isomorphism from the algebra at the parameter `-t` that fixes the generators carries
the root vectors `E_β` for the inverse parameter to the root vectors `E_γ` of `UhB k C t`. -/
theorem negHomSymm_posRootVectorInv (w : List I) (r : Fin w.length) :
    negHomSymm k C t (posRootVectorInv k C (-t) w r) = posRootVector k C t w r := by
  rw [posRootVectorInv, map_rootVectorE]
  simp only [negHomSymm_E, negHomSymm_F, negHomSymm_K, negHomSymm_K_inv, neg_neg]
  rfl

/-- The isomorphism from the algebra at the parameter `-t` that fixes the generators carries
the root vectors `F_β` for the inverse parameter to the root vectors `F_γ` of `UhB k C t`. -/
theorem negHomSymm_negRootVectorInv (w : List I) (r : Fin w.length) :
    negHomSymm k C t (negRootVectorInv k C (-t) w r) = negRootVector k C t w r := by
  rw [negRootVectorInv, map_rootVectorF]
  simp only [negHomSymm_E, negHomSymm_F, negHomSymm_K, negHomSymm_K_inv, neg_neg]
  rfl

/-- The root part `R̃` of the algebra at the parameter `-t`, carried to `UhB k C t` by the
isomorphism that fixes the generators and flipped, is the product, from the first position of
`w` to the last, of the `q`-exponentials `exp_{v_r⁻²} ((v_r - v_r⁻¹) • F_r ⊗̂ E_r)` at the root
vectors of `UhB k C t`. -/
theorem completedTensorComm_map_quasi (w : List I) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
          (rMatrix.quasi k C (-t) w)) =
      (List.ofFn fun r : Fin w.length =>
        Hadic.qExp k (((q k t ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (negRootVector k C t w r) (posRootVector k C t w r))).prod := by
  have key : ∀ r : Fin w.length,
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
          (Hadic.qExp k (((q k (-(-t)) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
            ((((q k (-(-t)) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
                (((q k (-(-t)) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
              Hadic.tmul k (posRootVectorInv k C (-t) w r) (negRootVectorInv k C (-t) w r)))) =
        Hadic.qExp k (((q k t ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (negRootVector k C t w r) (posRootVector k C t w r)) := by
    intro r
    rw [Hadic.map_qExp k _ _ (isUnit_prod_sum_range_q_pow k (-(-t)) _)
        (exists_q_pow_sub_inv_smul_eq k (-(-t)) _ _), map_smul,
      Hadic.completedTensorMap_tmul,
      Hadic.map_qExp k _ _ (isUnit_prod_sum_range_q_pow k (-(-t)) _)
        (exists_q_pow_sub_inv_smul_eq k (-(-t)) _ _), map_smul,
      Hadic.completedTensorComm_tmul, negHomSymm_posRootVectorInv, negHomSymm_negRootVectorInv,
      neg_neg]
  rw [rMatrix.quasi, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext key))

/-- `τ(R̃) Θ = 1`: along every word, the flipped image of the root part of the algebra at `-t`
is a left inverse of the quasi-R-matrix of `UhB k C t`. -/
theorem completedTensorComm_map_quasi_mul_quasiRMatrixOp (w : List I) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
          (rMatrix.quasi k C (-t) w)) * quasiRMatrixOp k C t w = 1 := by
  rw [completedTensorComm_map_quasi, quasiRMatrixOp_eq_prod]
  refine Hadic.list_prod_ofFn_mul_reverse_eq_one _ _ fun r => ?_
  exact Hadic.qExp_mul_qExp_inv_neg k ((q k t ^ C.d (w.get r)) ^ (-2 : ℤ))
    (isUnit_sum_range_zpow_neg_two k (isUnit_qFactorial_q_pow k t (C.d (w.get r))))
    (exists_q_pow_sub_inv_smul_eq k t _ _)

/-- **The inverse of the quasi-R-matrix.**  Along every word, `Θ⁻¹` is the flip of the image,
under the isomorphism that fixes the generators, of the root part `R̃` of the algebra at the
parameter `-t`. -/
theorem inverse_quasiRMatrixOp (w : List I) :
    Ring.inverse (quasiRMatrixOp k C t w) =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
          (rMatrix.quasi k C (-t) w)) := by
  obtain ⟨u, hu⟩ := ((rMatrix.isUnit_quasi k C (-t) w).map
    (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t))).map
    (Hadic.completedTensorComm k (UhB k C t) (UhB k C t))
  have h := completedTensorComm_map_quasi_mul_quasiRMatrixOp k C t w
  rw [← hu] at h ⊢
  have h' : quasiRMatrixOp k C t w =
      ((u⁻¹ : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
        Hadic.completedTensor k (UhB k C t) (UhB k C t)) :=
    Units.eq_inv_of_mul_eq_one_left h
  rw [h', Ring.inverse_unit, inv_inv]

end Quasi

section Generators

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] {C : CartanDatum I} (t : k⟦X⟧)
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]

/-- An element `u` of a separated algebra with `u f(x) = g(x) u` for the generators
`x = E_i, F_i, H_i` of `UhB k C t`, for two algebra maps `f` and `g`, satisfies this identity
for all `x`. -/
theorem mul_map_eq_map_mul_of_generators {f g : UhB k C t →ₐ[k⟦X⟧] B} {u : B}
    (hE : ∀ i, u * f (E k C t i) = g (E k C t i) * u)
    (hF : ∀ i, u * f (F k C t i) = g (F k C t i) * u)
    (hH : ∀ i, u * f (H k C t i) = g (H k C t i) * u) (x : UhB k C t) :
    u * f x = g x * u := by
  have happ : ∀ y, (LinearMap.mulLeft k⟦X⟧ u ∘ₗ f.toLinearMap -
      LinearMap.mulRight k⟦X⟧ u ∘ₗ g.toLinearMap) y = u * f y - g y * u := fun _ => rfl
  have step : ∀ y a : UhB k C t, u * f a = g a * u →
      (LinearMap.mulLeft k⟦X⟧ u ∘ₗ f.toLinearMap -
        LinearMap.mulRight k⟦X⟧ u ∘ₗ g.toLinearMap) y = 0 →
      (LinearMap.mulLeft k⟦X⟧ u ∘ₗ f.toLinearMap -
        LinearMap.mulRight k⟦X⟧ u ∘ₗ g.toLinearMap) (y * a) = 0 := by
    intro y a ha hy
    rw [happ, sub_eq_zero] at hy ⊢
    rw [map_mul, map_mul, ← mul_assoc, hy, mul_assoc, ha, mul_assoc]
  have key := linearMap_eq_zero_of_mul_right _
    (by rw [happ, map_one, map_one, mul_one, one_mul, sub_self])
    (fun y i hy => step y _ (hE i) hy) (fun y i hy => step y _ (hF i) hy)
    fun y i hy => step y _ (hH i) hy
  have h := happ x
  rw [key, LinearMap.zero_apply] at h
  exact sub_eq_zero.1 h.symm

end Generators

section Transport

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The isomorphism from the algebra at the parameter `-t` to the algebra at `t` that sends the
generators `E_i`, `F_i`, `H_i` to the generators of the same name. -/
noncomputable def negEquiv : UhB k C (-t) ≃ₐ[k⟦X⟧] UhB k C t :=
  AlgEquiv.ofAlgHom (negHomSymm k C t) (negHom k C t) (negHomSymm_comp_negHom k C t)
    (negHom_comp_negHomSymm k C t)

/-- The isomorphism `negEquiv` is the homomorphism `negHomSymm`. -/
theorem negEquiv_toAlgHom : (negEquiv k C t).toAlgHom = negHomSymm k C t :=
  rfl

/-- The coproduct of the algebra at `-t`, transported to `UhB k C t`, has
`Δ E_l = E_l ⊗̂ 1 + K_l⁻¹ ⊗̂ E_l`. -/
theorem transportComul_negEquiv_E (l : I) :
    Hadic.transportComul k (negEquiv k C t) (comul k C (-t)) (E k C t l) =
      Hadic.tmul k (E k C t l) 1 +
        Hadic.tmul k (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t l) := by
  have h := Hadic.transportComul_apply k (negEquiv k C t) (comul k C (-t)) (E k C (-t) l)
  have hψ : negEquiv k C t (E k C (-t) l) = E k C t l := negHomSymm_E k C t l
  rw [hψ, negEquiv_toAlgHom, comul_E, map_add, Hadic.completedTensorMap_tmul,
    Hadic.completedTensorMap_tmul, negHomSymm_E, map_one, negHomSymm_K] at h
  exact h

/-- The coproduct of the algebra at `-t`, transported to `UhB k C t`, has
`Δ F_l = F_l ⊗̂ K_l + 1 ⊗̂ F_l`. -/
theorem transportComul_negEquiv_F (l : I) :
    Hadic.transportComul k (negEquiv k C t) (comul k C (-t)) (F k C t l) =
      Hadic.tmul k (F k C t l) (K k C t l : UhB k C t) + Hadic.tmul k 1 (F k C t l) := by
  have h := Hadic.transportComul_apply k (negEquiv k C t) (comul k C (-t)) (F k C (-t) l)
  have hψ : negEquiv k C t (F k C (-t) l) = F k C t l := negHomSymm_F k C t l
  rw [hψ, negEquiv_toAlgHom, comul_F, map_add, Hadic.completedTensorMap_tmul,
    Hadic.completedTensorMap_tmul, negHomSymm_F, map_one, negHomSymm_K_inv] at h
  exact h

/-- The coproduct of the algebra at `-t`, transported to `UhB k C t`, has
`Δ H_l = H_l ⊗̂ 1 + 1 ⊗̂ H_l`. -/
theorem transportComul_negEquiv_H (l : I) :
    Hadic.transportComul k (negEquiv k C t) (comul k C (-t)) (H k C t l) =
      Hadic.tmul k (H k C t l) 1 + Hadic.tmul k 1 (H k C t l) := by
  have h := Hadic.transportComul_apply k (negEquiv k C t) (comul k C (-t)) (H k C (-t) l)
  have hψ : negEquiv k C t (H k C (-t) l) = H k C t l := negHomSymm_H k C t l
  rw [hψ, negEquiv_toAlgHom, comul_H, map_add, Hadic.completedTensorMap_tmul,
    Hadic.completedTensorMap_tmul, negHomSymm_H, map_one] at h
  exact h

variable [Fintype I] [DecidableEq I]

/-- The isomorphism from the algebra at `-t` that fixes the generators carries the Cartan
factor `exp (s h ∑ d_i c_ij d_j H_i ⊗̂ H_j)` to the Cartan factor of `UhB k C t` at the same
`s`. -/
theorem map_negHomSymm_cartan (s : k⟦X⟧) :
    Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
        (rMatrix.cartan k C (-t) s) = rMatrix.cartan k C t s := by
  rw [rMatrix.cartan_eq, Hadic.map_exp_mul_smul, rMatrix.cartan_eq]
  congr 2
  unfold rMatrix.cartanExponent
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Hadic.completedTensorMap_tmul, negHomSymm_H, negHomSymm_H]

/-- **The product `D Θ⁻¹` in the letters of the root part.**  Along every word, the element
`D Θ⁻¹` is the diagonal part `D` times the flip of the image, under the isomorphism that fixes
the generators, of the root part `R̃` of the algebra at the parameter `-t`. -/
theorem rMatrixOp_eq_mul_completedTensorComm_map_quasi (hC : C.IsFiniteType) (w : List I) :
    rMatrixOp k C t hC w =
      rMatrix.cartan k C t t *
        Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
          (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
            (rMatrix.quasi k C (-t) w)) := by
  rw [← inverse_quasiRMatrixOp]
  rfl

end Transport

section Twist

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The inverse `exp (-t h ∑ d_i c_ij d_j H_i ⊗̂ H_j)` of the diagonal part conjugates the
coproduct of `UhB k C t` into the opposite of the coproduct transported from the algebra at the
parameter `-t`: `D⁻¹ Δ(x) = Δ'ᵒᵖ(x) D⁻¹`, where `Δ' E_i = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i` and
`Δ' F_i = F_i ⊗̂ K_i + 1 ⊗̂ F_i`. -/
theorem cartan_mul_comul_eq (hC : C.IsFiniteType) (x : UhB k C t) :
    Hadic.exp k ((X * -t : k⟦X⟧) • rMatrix.cartanExponent k C t) * comul k C t x =
      ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp
        (Hadic.transportComul k (negEquiv k C t) (comul k C (-t)))) x *
        Hadic.exp k ((X * -t : k⟦X⟧) • rMatrix.cartanExponent k C t) := by
  have hdet := hC.isUnit_det_pairing
  revert x
  refine mul_map_eq_map_mul_of_generators k t (fun l => ?_) (fun l => ?_) fun l => ?_
  · rw [AlgHom.comp_apply, transportComul_negEquiv_E, map_add, Hadic.completedTensorComm_tmul,
      Hadic.completedTensorComm_tmul, add_comm (Hadic.tmul k 1 (E k C t l))]
    exact cartan_mul_comul_E k t hdet l
  · rw [AlgHom.comp_apply, transportComul_negEquiv_F, map_add, Hadic.completedTensorComm_tmul,
      Hadic.completedTensorComm_tmul,
      add_comm (Hadic.tmul k (K k C t l : UhB k C t) (F k C t l))]
    exact cartan_mul_comul_F k t hdet l
  · rw [AlgHom.comp_apply, transportComul_negEquiv_H, map_add, Hadic.completedTensorComm_tmul,
      Hadic.completedTensorComm_tmul, add_comm (Hadic.tmul k 1 (H k C t l))]
    exact (cartan_mul_comul_H (C := C) k t l).trans
      (congrArg (· * rMatrix.cartan k C t (-t)) (comul_H k C t l))

/-- **The element `D Θ⁻¹` is a universal R-matrix when `R̃ R̊` at the parameter `-t` is one.**
For a Cartan datum of finite type over a commutative `ℚ`-algebra and every word `w`: if the
product `R̃ R̊` along `w` is a universal R-matrix for the coproduct of the algebra at the
parameter `-t`, then the product `D Θ⁻¹` of the diagonal part and the inverse of the
quasi-R-matrix along `w` is a universal R-matrix for the coproduct of `UhB k C t`.  The
R-matrix at `-t` is carried to `UhB k C t` by the isomorphism that fixes the generators,
flipped and twisted by the diagonal part. -/
theorem isUniversalRMatrix_rMatrixOp_of_neg (hC : C.IsFiniteType) (w : List I)
    (h₀ : Hadic.IsUniversalRMatrix k (comul k C (-t))
      (rMatrix.quasi k C (-t) w * rMatrix.cartan k C (-t) (-(-t)))) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrixOp k C t hC w) := by
  have h₂ := (h₀.transport k (negEquiv k C t)).op k
  have h₃ := h₂.cartanTwist k (P := Set.range (H k C t))
    (by
      rintro _ ⟨i, rfl⟩
      rw [AlgHom.comp_apply, transportComul_negEquiv_H, map_add, Hadic.completedTensorComm_tmul,
        Hadic.completedTensorComm_tmul, add_comm])
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact H_mul_H k C t i j)
    (rMatrix.cartanExponent_mem_span k C t) (rMatrix.completedTensorComm_cartanExponent k C t)
    (-t) (cartan_mul_comul_eq k C t hC)
  have h1 : rMatrix.cartan k C t t *
      Hadic.exp k ((X * -t : k⟦X⟧) • rMatrix.cartanExponent k C t) = 1 :=
    exp_mul_exp_of_add_eq_zero k C t _ (add_neg_cancel t)
  have e : rMatrixOp k C t hC w =
      Hadic.exp k ((X * -(-t) : k⟦X⟧) • rMatrix.cartanExponent k C t) *
          Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
            (Hadic.completedTensorMap k (negEquiv k C t).toAlgHom (negEquiv k C t).toAlgHom
              (rMatrix.quasi k C (-t) w * rMatrix.cartan k C (-t) (-(-t)))) *
        Hadic.exp k ((X * -t : k⟦X⟧) • rMatrix.cartanExponent k C t) := by
    rw [negEquiv_toAlgHom, map_mul, map_mul, map_negHomSymm_cartan, completedTensorComm_cartan,
      neg_neg, mul_assoc, mul_assoc, h1, mul_one]
    exact rMatrixOp_eq_mul_completedTensorComm_map_quasi k C t hC w
  rw [e]
  exact h₃

end Twist

section Universal

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The element `D Θ⁻¹` is a universal R-matrix.**  For a Cartan datum of finite type, a
reduced word `w` of the longest element of the Weyl group and `t` with nonzero constant
coefficient, over a field of characteristic zero, the product `D Θ⁻¹` of the diagonal part and
the inverse of the quasi-R-matrix along `w` is a universal R-matrix for the coproduct of
`UhB k C t`, with `Δ E_i = E_i ⊗̂ 1 + K_i ⊗̂ E_i` and `Δ F_i = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`: it is
invertible, `R Δ(x) = Δᵒᵖ(x) R` for all `x`, `(Δ ⊗̂ id) R = R₁₃ R₂₃` and
`(id ⊗̂ Δ) R = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_rMatrixOp (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrixOp k C t hC w) := by
  have ht' : constantCoeff (-t) ≠ 0 := by
    rw [map_neg]
    exact neg_ne_zero.mpr ht
  have hdet := hC.isUnit_det_pairing
  exact isUniversalRMatrix_rMatrixOp_of_neg k C t hC w
    (isUniversalRMatrix_mul_cartan k (-t) hdet (rMatrix.isUnit_quasi k C (-t) w)
      (rMatrix.quasi_mul_H k C (-t) w) (rMatrix.quasi_mul_E k C (-t) ht' hw)
      (rMatrix.quasi_mul_F k C (-t) ht' hw) (rMatrix.isTwistedBicharacter_quasi k C (-t) ht' hw))

end Universal

end UhB

end QuantumGroup
