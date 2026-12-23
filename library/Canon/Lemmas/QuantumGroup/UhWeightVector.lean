import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.ExpSeries
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Weight vectors of modules over `h`-adic algebras

Let `B` be an `X`-adically complete algebra over `k⟦X⟧` acting on a separated `k⟦X⟧`-module `W`
through an algebra map `act`.  An eigenvector equation `act b v = c • v` passes to `h`-adic
sums, to the exponential and the `q`-exponential of `b`, and to the series in `b` with polynomial
coefficients that define the elements `K_i` of the `h`-adic quantum group.

For a module of the `h`-adic quantum group over a field of characteristic zero this gives the
integrality of highest weights (`QuantumGroup.UhB.exists_natCast_eq_of_highestWeight`): a nonzero
vector killed by `E_i`, of weight `η` for `H_i`, whose string under `F_i` is finite, has `η` a
natural number.
-/

open PowerSeries

namespace Hadic

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W]
  (act : B →ₐ[k⟦X⟧] Module.End k⟦X⟧ W)

/-- An eigenvector equation passes to `h`-adic sums: if the family `x` of an algebra `B` acting
on a separated module `W` has the sum `s`, the family `y` of scalars has the sum `r`, and every
`x i` multiplies the vector `v` by `y i`, then `s` multiplies `v` by `r`. -/
theorem HasSum.apply_eq_smul {ι : Type*} {x : ι → B} {s : B} {y : ι → k⟦X⟧} {r : k⟦X⟧}
    (hx : HasSum k x s) (hy : HasSum k y r) {v : W} (h : ∀ i, act (x i) v = y i • v) :
    act s v = r • v := by
  have h1 := hx.map k ((LinearMap.applyₗ v).comp act.toLinearMap)
  have h2 := hy.map k (LinearMap.toSpanSingleton k⟦X⟧ W v)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.applyₗ_apply_apply, LinearMap.toSpanSingleton_apply] at h1 h2
  rw [funext h] at h1
  exact h1.unique k h2

omit [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W] in
/-- Powers of an element of `B` act on an eigenvector by the powers of the eigenvalue. -/
theorem pow_apply_eq_smul {a : B} {c : k⟦X⟧} {v : W} (h : act a v = c • v) (m : ℕ) :
    act (a ^ m) v = c ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, map_mul, Module.End.mul_apply, h, map_smul, ih, smul_smul,
      pow_succ, mul_comm]

/-- An eigenvector equation passes to the sums `∑ Xⁿ xₙ` of a complete algebra: if every `xₙ`
multiplies the vector `v` by `yₙ`, then `∑ Xⁿ xₙ` multiplies `v` by `∑ Xⁿ yₙ`. -/
theorem hsum_apply_eq_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] {x : ℕ → B}
    {y : ℕ → k⟦X⟧} {v : W} (h : ∀ n, act (x n) v = y n • v) :
    act (hsum (X : k⟦X⟧) x) v = hsum (X : k⟦X⟧) y • v := by
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨z, hz⟩ := hsum_spec (X : k⟦X⟧) x n
  obtain ⟨z', hz'⟩ := hsum_spec (X : k⟦X⟧) y n
  refine ⟨act z v - z' • v, ?_⟩
  have e1 : act (hsum (X : k⟦X⟧) x) v =
      act ((X : k⟦X⟧) ^ n • z) v + act (∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • x i) v := by
    rw [← LinearMap.add_apply, ← map_add, ← hz, sub_add_cancel]
  have e2 : hsum (X : k⟦X⟧) y • v =
      ((X : k⟦X⟧) ^ n • z') • v + (∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • y i) • v := by
    rw [← add_smul, ← hz', sub_add_cancel]
  have e3 : act (∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • x i) v =
      (∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • y i) • v := by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, LinearMap.smul_apply, h, smul_assoc]
  rw [e1, e2, e3, add_sub_add_right_eq_sub, map_smul, LinearMap.smul_apply, smul_assoc,
    smul_sub]

/-- An eigenvector equation passes to exponentials: if `a` is a multiple of `X` and multiplies
the vector `v` by a series `c` without constant term, then `exp a` multiplies `v` by the
series `exp c`. -/
theorem exp_apply_eq_smul [Algebra ℚ k] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] {a : B}
    (ha : ∃ y : B, a = (X : k⟦X⟧) • y) {c : k⟦X⟧} (hc : constantCoeff c = 0) {v : W}
    (h : act a v = c • v) : act (exp k a) v = (PowerSeries.exp k).subst c • v := by
  have hx := hasSum_tsum_smul_pow k
    (fun m : ℕ => (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧)) ha
  have hy := hasSum_subst k (PowerSeries.exp k) hc
  refine HasSum.apply_eq_smul act hx hy fun m => ?_
  rw [map_smul, LinearMap.smul_apply, pow_apply_eq_smul act h, coeff_exp, one_div, smul_eq_mul,
    mul_smul]

/-- A `q`-exponential of a multiple of `X` that kills the vector `v` fixes `v`. -/
theorem qExp_apply_eq_self [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (p : k⟦X⟧) {a : B}
    (ha : ∃ y : B, a = (X : k⟦X⟧) • y) {v : W} (h : act a v = 0) :
    act (qExp k p a) v = v := by
  have hx := hasSum_qExp k p ha
  have hy : HasSum k (fun m : ℕ => if m = 0 then (1 : k⟦X⟧) else 0) 1 := by
    have := hasSum_of_eq_zero k (x := fun m : ℕ => if m = 0 then (1 : k⟦X⟧) else 0) {0}
      fun i hi => if_neg (by simpa using hi)
    simpa using this
  have key := HasSum.apply_eq_smul act hx hy (v := v) fun m => ?_
  · rw [one_smul] at key
    exact key
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [qExpTerm]
    · have h0 : act a v = (0 : k⟦X⟧) • v := by rw [h, zero_smul]
      rw [if_neg hm.ne', zero_smul, qExpTerm, map_mul, Module.End.mul_apply,
        pow_apply_eq_smul act h0, zero_pow hm.ne', zero_smul, map_zero]

end Hadic

namespace QuantumGroup

namespace UhB

section Eval

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
  {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W]
  (act : B →ₐ[k⟦X⟧] Module.End k⟦X⟧ W)

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W] in
/-- A weight vector for `b` of weight `η` is a weight vector for every polynomial in `b`, of
weight the same polynomial in `η`. -/
theorem polyHom_apply_eq_smul {b : B} {η : k⟦X⟧} {v : W} (h : act b v = η • v)
    (p : Polynomial k) : act (polyHom k b p) v = polyHom k η p • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | monomial n c =>
    have hb : ∀ x : B, polyHom k x (Polynomial.monomial n c) =
        algebraMap k⟦X⟧ B (C c) * x ^ n := fun x => by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyHom_C, polyHom_X]
    have hη : polyHom k η (Polynomial.monomial n c) = C c * η ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyHom_C, polyHom_X,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [hb, hη, map_mul, AlgHom.commutes, Module.End.mul_apply, Hadic.pow_apply_eq_smul act h,
      Module.algebraMap_end_apply, mul_smul]

/-- A weight vector for `b` of weight `η` is a weight vector for every series in `b` with
polynomial coefficients, of weight the same series in `η`. -/
theorem cartanEval_apply_eq_smul {b : B} {η : k⟦X⟧} {v : W} (h : act b v = η • v)
    (P : (Polynomial k)⟦X⟧) : act (cartanEval k b P) v = cartanEval k η P • v := by
  rw [cartanEval_apply, cartanEval_apply]
  exact Hadic.hsum_apply_eq_smul act fun n => polyHom_apply_eq_smul act h _

end Eval

section Weight

variable {I : Type*} {K : Type*} [Field K] [CharZero K] (C : CartanDatum I) (t : K⟦X⟧)
  {B : Type*} [Ring B] [Algebra K⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) B]
  {W : Type*} [AddCommGroup W] [Module K⟦X⟧ W] [IsHausdorff (Ideal.span {(X : K⟦X⟧)}) W]
  (ρ : UhB K C t →ₐ[K⟦X⟧] B) (act : B →ₐ[K⟦X⟧] Module.End K⟦X⟧ W)

/-- On a vector of weight `η` for `H_i`, the elements `K_i` and `K_i⁻¹` act by the exponential
series in `η` and by its inverse. -/
theorem map_K_apply_of_map_H_apply (i : I) {η : K⟦X⟧} {v : W}
    (h : act (ρ (H K C t i)) v = η • v) :
    act (ρ (UhB.K K C t i : UhB K C t)) v =
        cartanEval K η ((exp (Polynomial K)).subst (cartanArg K (C.d i • t))) • v ∧
      act (ρ (((UhB.K K C t i)⁻¹ : (UhB K C t)ˣ) : UhB K C t)) v =
        cartanEval K η ((exp (Polynomial K)).subst (-cartanArg K (C.d i • t))) • v := by
  rw [K_val, K_inv_val, map_cartan, map_cartan]
  exact ⟨cartanEval_apply_eq_smul act h _, cartanEval_apply_eq_smul act h _⟩

/-- The value of `e^{X T s}` at a scalar series `η` is `1 + X s η` up to a multiple of
`(X s η)²`. -/
theorem exists_cartanEval_exp_eq (s η : K⟦X⟧) :
    ∃ w : K⟦X⟧, cartanEval K η ((exp (Polynomial K)).subst (cartanArg K s)) =
      1 + X * s * η + (X * s * η) ^ 2 * w := by
  obtain ⟨u, hu⟩ := exists_exp_eq_one_add_X_add (Polynomial K)
  have hsub : HasSubst (cartanArg K s) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_cartanArg K s)
  have h1 : cartanEval K η (cartanArg K s) = X * s * η := by
    rw [cartanArg, map_mul, map_mul, cartanEval_map_C, cartanEval, Hadic.seriesEval_X,
      Hadic.seriesEval_C, polyHom_X]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, mul_one]
    ring
  refine ⟨cartanEval K η (u.subst (cartanArg K s)), ?_⟩
  rw [hu, subst_add hsub, subst_add hsub, subst_mul hsub, subst_pow hsub, subst_X hsub,
    ← coe_substAlgHom hsub, map_one, coe_substAlgHom hsub, map_add, map_add, map_one, map_mul,
    map_pow, h1]

/-- The value of `e^{X T s}` at a scalar series has constant coefficient `1`. -/
theorem constantCoeff_cartanEval_exp (s η : K⟦X⟧) :
    constantCoeff (cartanEval K η ((exp (Polynomial K)).subst (cartanArg K s))) = 1 := by
  obtain ⟨w, hw⟩ := exists_cartanEval_exp_eq s η
  rw [hw]
  simp

/-- The exponential `e^{X s η}` of a scalar series `η`, where `s` has non-zero constant
coefficient, is `1` only for `η = 0`. -/
theorem cartanEval_exp_eq_one_iff {s : K⟦X⟧} (hs : constantCoeff s ≠ 0) (η : K⟦X⟧) :
    cartanEval K η ((exp (Polynomial K)).subst (cartanArg K s)) = 1 ↔ η = 0 := by
  obtain ⟨w, hw⟩ := exists_cartanEval_exp_eq s η
  rw [hw]
  constructor
  · intro h
    have h2 : X * s * η * (1 + X * s * η * w) = 0 := by linear_combination h
    have hs0 : s ≠ 0 := fun h0 => hs (by rw [h0, map_zero])
    have h3 : (1 + X * s * η * w : K⟦X⟧) ≠ 0 := by
      intro h0
      have h4 := congrArg constantCoeff h0
      simp at h4
    rcases mul_eq_zero.1 h2 with h4 | h4
    · rcases mul_eq_zero.1 h4 with h5 | h5
      · rcases mul_eq_zero.1 h5 with h6 | h6
        · exact absurd h6 X_ne_zero
        · exact absurd h6 hs0
      · exact h5
    · exact absurd h4 h3
  · rintro rfl
    simp

/-- The powers of `q` and their inverses have constant coefficient `1`. -/
theorem constantCoeff_q_pow (n : ℕ) :
    constantCoeff ((q K t ^ n : (K⟦X⟧)ˣ) : K⟦X⟧) = 1 ∧
      constantCoeff (((q K t ^ n)⁻¹ : (K⟦X⟧)ˣ) : K⟦X⟧) = 1 := by
  have h1 : constantCoeff ((q K t ^ n : (K⟦X⟧)ˣ) : K⟦X⟧) = 1 := by
    have h2 := q_coeff_zero K t
    rw [coeff_zero_eq_constantCoeff_apply] at h2
    rw [Units.val_pow_eq_pow_val, map_pow, h2, one_pow]
  refine ⟨h1, ?_⟩
  have h3 := congrArg constantCoeff (Units.mul_inv (q K t ^ n))
  rwa [map_mul, h1, one_mul, map_one] at h3

/-- The `sl₂` computation behind the integrality of highest weights.  Let `e`, `f`, `kk`, `kk'`
be endomorphisms of a torsion free module with `kk f = x⁻² f kk`, `kk' f = x² f kk'` and
`(x - x⁻¹) (e f - f e) = kk - kk'`, where `x` has constant coefficient `1`.  If a non-zero vector
`m` is killed by `e` and by a power of `f`, and is an eigenvector of `kk` and `kk'` with inverse
eigenvalues `κ` and `κ'`, where `κ` has constant coefficient `1`, then `κ` is a power of `x`. -/
theorem exists_eq_pow_of_highestWeight {V : Type*} [AddCommGroup V] [Module K⟦X⟧ V]
    [Module.IsTorsionFree K⟦X⟧ V] {e f kk kk' : Module.End K⟦X⟧ V} {x x' κ κ' : K⟦X⟧}
    (hxx' : x * x' = 1) (hcx : constantCoeff x = 1) (hκκ' : κ * κ' = 1)
    (hκ1 : constantCoeff κ = 1) (hKF : kk * f = x' ^ 2 • (f * kk))
    (hK'F : kk' * f = x ^ 2 • (f * kk')) (hEF : (x - x') • (e * f - f * e) = kk - kk')
    {m : V} (hm : m ≠ 0) (hE : e m = 0) (hκ : kk m = κ • m) (hκ' : kk' m = κ' • m)
    (hF : ∃ N : ℕ, (f ^ N) m = 0) : ∃ l : ℕ, κ = x ^ l := by
  classical
  have hcx' : constantCoeff x' = 1 := by
    have h := congrArg constantCoeff hxx'
    rwa [map_mul, hcx, one_mul, map_one] at h
  -- the eigenvalues of `kk` and `kk'` along the string of `m`
  have hk : ∀ l : ℕ, kk ((f ^ l) m) = (x' ^ (2 * l) * κ) • (f ^ l) m := by
    intro l
    induction l with
    | zero => simpa using hκ
    | succ l ih =>
      rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply kk f, hKF,
        LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul]
      congr 1
      ring
  have hk' : ∀ l : ℕ, kk' ((f ^ l) m) = (x ^ (2 * l) * κ') • (f ^ l) m := by
    intro l
    induction l with
    | zero => simpa using hκ'
    | succ l ih =>
      rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply kk' f, hK'F,
        LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul]
      congr 1
      ring
  -- one step up the string
  have hstep : ∀ v : V, (x - x') • e (f v) = f ((x - x') • e v) + (kk v - kk' v) := by
    intro v
    have h := congrArg (fun T : Module.End K⟦X⟧ V => T v) hEF
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply] at h
    rw [map_smul, ← h, smul_sub]
    abel
  have hmain : ∀ l : ℕ, (x - x') • e ((f ^ (l + 1)) m) =
      (∑ s ∈ Finset.range (l + 1), (x' ^ (2 * s) * κ - x ^ (2 * s) * κ')) • (f ^ l) m := by
    intro l
    induction l with
    | zero =>
      have h := hstep m
      rw [hE, smul_zero, map_zero, zero_add, hκ, hκ', ← sub_smul] at h
      simpa using h
    | succ l ih =>
      rw [pow_succ' f (l + 1), Module.End.mul_apply, hstep, ih, map_smul, hk, hk',
        Finset.sum_range_succ _ (l + 1), ← Module.End.mul_apply, ← pow_succ', add_smul, sub_smul]
  -- the string ends
  obtain ⟨l, hl0, hl1⟩ : ∃ l, (f ^ l) m ≠ 0 ∧ (f ^ (l + 1)) m = 0 := by
    have hj := Nat.find_spec hF
    cases hj' : Nat.find hF with
    | zero =>
      rw [hj'] at hj
      exact absurd (by simpa using hj) hm
    | succ l =>
      rw [hj'] at hj
      exact ⟨l, Nat.find_min hF (by omega), hj⟩
  have hc := hmain l
  rw [hl1, map_zero, smul_zero] at hc
  have hc0 : ∑ s ∈ Finset.range (l + 1), (x' ^ (2 * s) * κ - x ^ (2 * s) * κ') = 0 :=
    (smul_eq_zero_iff_left hl0).1 hc.symm
  -- the two geometric sums differ by the factor `x ^ (2 * l)`
  have hA : ∑ s ∈ Finset.range (l + 1), x ^ (2 * s) =
      x ^ (2 * l) * ∑ s ∈ Finset.range (l + 1), x' ^ (2 * s) := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ l := by
      have := Finset.mem_range.1 hs
      omega
    have h1 : x ^ (2 * l) = x ^ (2 * (l + 1 - 1 - s)) * x ^ (2 * s) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, mul_assoc, ← mul_pow, hxx', one_pow, mul_one]
  have hfac : (∑ s ∈ Finset.range (l + 1), x' ^ (2 * s)) * (κ - κ' * x ^ (2 * l)) = 0 := by
    rw [← hc0, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hA]
    ring
  have hA'0 : ∑ s ∈ Finset.range (l + 1), x' ^ (2 * s) ≠ 0 := by
    intro h0
    have h1 := congrArg constantCoeff h0
    rw [map_sum] at h1
    simp only [map_pow, hcx', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at h1
    exact absurd h1 (by exact_mod_cast Nat.succ_ne_zero l)
  have h1 : κ = κ' * x ^ (2 * l) := sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left hA'0)
  have hκ2 : κ ^ 2 = (x ^ l) ^ 2 := by
    have h2 : κ ^ 2 = κ * (κ' * x ^ (2 * l)) := by rw [← h1, sq]
    rw [h2, ← mul_assoc, hκκ', one_mul, ← pow_mul, mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hκ2 with h2 | h2
  · exact ⟨l, h2⟩
  · exfalso
    have h3 := congrArg constantCoeff h2
    rw [hκ1, map_neg, map_pow, hcx, one_pow] at h3
    have h4 : (2 : K) = 0 := by linear_combination h3
    exact two_ne_zero h4

/-- **Highest weights with a finite string are natural numbers.**  Let `U_h(𝔤)` act, through a
complete algebra, on a torsion free Hausdorff module over `K⟦X⟧`, with `t` of non-zero constant
coefficient.  If a non-zero vector `m` is killed by `E_i` and by a power of `F_i`, and
`H_i m = η m`, then `η` is a natural number: the length of the `F_i`-string of `m`. -/
theorem exists_natCast_eq_of_highestWeight [Module.IsTorsionFree K⟦X⟧ W]
    (ht : constantCoeff t ≠ 0) (i : I) {m : W} (hm : m ≠ 0)
    (hE : act (ρ (E K C t i)) m = 0) {η : K⟦X⟧} (hH : act (ρ (H K C t i)) m = η • m)
    (hF : ∃ N : ℕ, (act (ρ (F K C t i)) ^ N) m = 0) : ∃ n : ℕ, η = (n : K⟦X⟧) := by
  obtain ⟨hκ, hκ'⟩ := map_K_apply_of_map_H_apply C t ρ act i hH
  have hκκ' := cartanEval_exp_mul_neg (C.d i • t) η
  have hκ1 := constantCoeff_cartanEval_exp (C.d i • t) η
  have hcx := (constantCoeff_q_pow t (C.d i)).1
  have hxx' : ((q K t ^ C.d i : (K⟦X⟧)ˣ) : K⟦X⟧) * (((q K t ^ C.d i)⁻¹ : (K⟦X⟧)ˣ) : K⟦X⟧) = 1 :=
    Units.mul_inv _
  have hz1 : (((q K t ^ C.d i) ^ (-C.cartan i i) : (K⟦X⟧)ˣ) : K⟦X⟧) =
      (((q K t ^ C.d i)⁻¹ : (K⟦X⟧)ˣ) : K⟦X⟧) ^ 2 := by
    rw [C.cartan_diag, zpow_neg, ← inv_zpow, zpow_ofNat, Units.val_pow_eq_pow_val]
  have hz2 : (((q K t ^ C.d i) ^ C.cartan i i : (K⟦X⟧)ˣ) : K⟦X⟧) =
      ((q K t ^ C.d i : (K⟦X⟧)ˣ) : K⟦X⟧) ^ 2 := by
    rw [C.cartan_diag, zpow_ofNat, Units.val_pow_eq_pow_val]
  have hKF := congrArg (fun u => act (ρ u)) (K_mul_F K C t i i)
  have hK'F := congrArg (fun u => act (ρ u)) (K_inv_mul_F K C t i i)
  have hEF := congrArg (fun u => act (ρ u)) (smul_E_mul_F_sub K C t i)
  simp only [map_mul, map_smul, map_sub, hz1, hz2] at hKF hK'F hEF
  obtain ⟨l, hl⟩ := exists_eq_pow_of_highestWeight hxx' hcx hκκ' hκ1 hKF hK'F hEF hm hE hκ hκ' hF
  refine ⟨l, ?_⟩
  -- `q_i ^ l` is the value of the exponential series at `l`
  have hxl : ((q K t ^ C.d i : (K⟦X⟧)ˣ) : K⟦X⟧) ^ l =
      cartanEval K (PowerSeries.C (l : K))
        ((exp (Polynomial K)).subst (cartanArg K (C.d i • t))) := by
    have h1 := cartanEval_algebraMap_exp (B := K⟦X⟧) (C.d i • t) (l : K)
    have h2 := q_pow_zpow_val K t (C.d i) (l : ℤ)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast] at h2
    rw [h2]
    exact h1.symm
  have hadd := cartanEval_add_exp (C.d i • t)
    (Commute.all (η - PowerSeries.C (l : K)) (PowerSeries.C (l : K)))
  rw [sub_add_cancel, ← hxl, ← hl] at hadd
  have hne : cartanEval K η ((exp (Polynomial K)).subst (cartanArg K (C.d i • t))) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hκ1
    exact zero_ne_one hκ1
  have hone : cartanEval K (η - PowerSeries.C (l : K))
      ((exp (Polynomial K)).subst (cartanArg K (C.d i • t))) = 1 := by
    rcases mul_left_eq_self₀.1 hadd.symm with h | h
    · exact h
    · exact absurd h hne
  have hs : constantCoeff (C.d i • t) ≠ 0 := by
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne') ht
  have h0 := (cartanEval_exp_eq_one_iff hs _).1 hone
  rw [sub_eq_zero.1 h0, map_natCast]

end Weight

end UhB

end QuantumGroup
