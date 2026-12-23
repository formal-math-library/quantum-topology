import Canon.Other.Proofs.Lemmas.Algebra.Adic.SumMul
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RMatrixTerms

/-!
# Integral expansions of the quasi-R-matrix and of its inverse

In the square of `U_√ℏ` both `Θ` and `Θ⁻¹` are sums over the exponent vectors `n` of tensors of
elements of weights `∓ μ`, for `μ = ∑ n_r γ_r`: for `Θ⁻¹` of `u_n` in the mixed integral form and
`c_n` in the positive half of the dual lattice, and for `Θ` of `(q; q)_n F^(n)`, up to a unit, and
`E^(n)`. So in either case a factor is divisible in the lattice of the integral core by `(q; q)` of
an index tending to infinity.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.2.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.exists_quasiRMatrix_integral_expansion`,
  `exists_quasiRMatrix_inv_integral_expansion`: the expansions.
* `Canon.FormalQuantumGroup.IsStandardData.hasAdicSum_quasiRMatrix_inv`: `Θ⁻¹` by its terms at
  each root.
-/

open scoped TensorProduct LaurentPolynomial
open LaurentPolynomial (T)
open PowerSeries Finset

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {a : I → I → ℤ} {d : I → ℂˣ}

/-- Scalar series in `ℏ` are scalar series in `√ℏ`. -/
theorem squareParameter_scalarSeries {n : ℕ} (s : PowerSeries ℂ) :
    HAdic.squareParameter (k := ℂ) (scalarSeries (A := ⨂[ℂ] _ : Fin n, Free I ℂ) s) =
      scalarSeries (HAdic.squareParameter (k := ℂ) s) := by
  ext m
  simp only [HAdic.coeff_squareParameter, scalarSeries, PowerSeries.coeff_map]
  split_ifs <;> simp

/-- A series that is, coefficientwise, the sum of a family of series divisible by growing powers
of `ℏ` is the sum of the family in `U_√ℏ`. -/
theorem hasAdicSum_rootMk_squareParameter {ι : Type*} {n : ℕ}
    {g : ι → PowerSeries (⨂[ℂ] _ : Fin n, Free I ℂ)} {e : ι → ℕ} (hg : ∀ i, X ^ e i ∣ g i)
    (he : ∀ N, {i | e i < N}.Finite) {x : PowerSeries (⨂[ℂ] _ : Fin n, Free I ℂ)}
    (hx : ∀ m (s : Finset ι), (∀ i, e i ≤ m → i ∈ s) → coeff m x = ∑ i ∈ s, coeff m (g i)) :
    HasAdicSum (X : PowerSeries ℂ) (fun i ↦ rootMk a d n (HAdic.squareParameter (k := ℂ) (g i)))
        (rootMk a d n (HAdic.squareParameter (k := ℂ) x)) ∧
      IsAdicNull (X : PowerSeries ℂ)
        (fun i ↦ rootMk a d n (HAdic.squareParameter (k := ℂ) (g i))) := by
  classical
  have hdiv : ∀ (N : ℕ) (u : PowerSeries (⨂[ℂ] _ : Fin n, Free I ℂ)), X ^ N ∣ u →
      ∃ y, rootMk a d n (HAdic.squareParameter (k := ℂ) u) = (X : PowerSeries ℂ) ^ N • y := by
    rintro N _ ⟨v, rfl⟩
    refine ⟨(X : PowerSeries ℂ) ^ N • rootMk a d n (HAdic.squareParameter (k := ℂ) v), ?_⟩
    rw [map_mul, HAdic.squareParameter_X_pow, ← X_pow_smul_rootMk, smul_smul, ← pow_add, two_mul]
  refine ⟨fun N ↦ ⟨(he N).toFinset, fun s hs ↦ ?_⟩, fun N ↦ (he N).subset fun i hi ↦ ?_⟩
  · have h : X ^ N ∣ x - ∑ i ∈ s, g i := PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ by
      rw [map_sub, map_sum, hx m s fun i hi ↦ hs ((he N).mem_toFinset.2 (hi.trans_lt hm)), sub_self]
    obtain ⟨y, hy⟩ := hdiv N _ h
    exact ⟨y, by rw [← hy, map_sub, map_sum, map_sub, map_sum]⟩
  · by_contra hlt
    exact hi (hdiv N _ ((pow_dvd_pow X (not_lt.1 hlt)).trans (hg i)))

/-- A q-exponential is the sum of its terms in `U_√ℏ`. -/
theorem hasAdicSum_rootMk_qExp {n : ℕ} (p : PowerSeries ℂ)
    {y : PowerSeries (⨂[ℂ] _ : Fin n, Free I ℂ)} (hy : constantCoeff y = 0) :
    HasAdicSum (X : PowerSeries ℂ) (fun m : ℕ ↦ rootMk a d n
        (HAdic.squareParameter (k := ℂ) (scalarSeries (qExpCoeff p m) * y ^ m)))
        (rootMk a d n (HAdic.squareParameter (k := ℂ) (qExp p y))) ∧
      IsAdicNull (X : PowerSeries ℂ) (fun m : ℕ ↦ rootMk a d n
        (HAdic.squareParameter (k := ℂ) (scalarSeries (qExpCoeff p m) * y ^ m))) := by
  have h0 : ∀ m, X ^ m ∣ scalarSeries (qExpCoeff p m) * y ^ m := fun m ↦ by
    refine PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ ?_
    rw [coeff_mul]
    refine sum_eq_zero fun z hz ↦ ?_
    have := HasAntidiagonal.mem_antidiagonal.1 hz
    rw [coeff_pow_eq_zero_of_lt hy (by omega), mul_zero]
  refine hasAdicSum_rootMk_squareParameter (e := id) h0 (fun N ↦ Set.finite_Iio N)
    fun m s hs ↦ ?_
  rw [coeff_qExp hy p (Nat.lt_succ_self m), map_sum]
  refine sum_subset (fun i hi ↦ hs i (by simpa [Nat.lt_succ_iff] using hi)) fun i _ hi ↦ ?_
  exact PowerSeries.X_pow_dvd_iff.1 (h0 i) m (by simpa using hi)

/-- The ordered product of the sums of null families is the sum of the ordered products of their
members. -/
theorem hasAdicSum_prod_ofFn {A : Type*} [Ring A] [Algebra (PowerSeries ℂ) A] :
    ∀ {l : ℕ} {f : Fin l → ℕ → A} {x : Fin l → A},
      (∀ r, HasAdicSum (X : PowerSeries ℂ) (f r) (x r) ∧
        IsAdicNull (X : PowerSeries ℂ) (f r)) →
      HasAdicSum (X : PowerSeries ℂ) (fun n : Fin l → ℕ ↦ (List.ofFn fun r ↦ f r (n r)).prod)
          (List.ofFn x).prod ∧
        IsAdicNull (X : PowerSeries ℂ)
          (fun n : Fin l → ℕ ↦ (List.ofFn fun r ↦ f r (n r)).prod)
  | 0, f, x, _ => by
    classical
    refine ⟨?_, fun N ↦ Set.toFinite _⟩
    convert hasAdicSum_single (t := (X : PowerSeries ℂ)) (default : Fin 0 → ℕ)
      ((List.ofFn x).prod) using 1
    funext n
    simp [Subsingleton.elim n default]
  | l + 1, f, x, h => by
    obtain ⟨hs, hn⟩ := hasAdicSum_prod_ofFn (f := fun r ↦ f r.succ) (x := fun r ↦ x r.succ)
      fun r ↦ h r.succ
    have hm := ((h 0).1.mul_prod hs (h 0).2 hn).comp_equiv (Fin.consEquiv fun _ ↦ ℕ).symm
    simp only [Function.comp_def, Fin.consEquiv_symm_apply, Fin.tail] at hm
    simp only [List.ofFn_succ, List.prod_cons]
    refine ⟨hm, fun N ↦ ?_⟩
    refine (((h 0).2 N).prod (hn N)).preimage
      (Fin.consEquiv fun _ ↦ ℕ).symm.injective.injOn |>.subset
      fun n hn' ↦ ⟨fun ⟨y, hy⟩ ↦ hn' ?_, fun ⟨y, hy⟩ ↦ hn' ?_⟩
    · simp only [Fin.consEquiv_symm_apply] at hy
      exact ⟨y * (List.ofFn fun r ↦ f r.succ (n r.succ)).prod, by simp only [hy, smul_mul_assoc]⟩
    · simp only [Fin.consEquiv_symm_apply, Fin.tail] at hy
      exact ⟨f 0 (n 0) * y, by simp only [hy, mul_smul_comm]⟩

open NegativeHalf (halfScale)

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- A power of `q_i` is one of `v`. -/
theorem formalParameterHom_T_mul (hd : ∀ i, (d i : ℂ) = D.d i) (i : I) (z : ℤ) :
    formalParameterHom (LaurentPolynomial.T ((D.d i : ℤ) * z)) =
      ((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  rw [formalParameterHom_T, q, half, hd, ← QuantumGroup.formalExp_intCast_mul]
  congr 2
  push_cast
  ring

omit [Fintype I] [DecidableEq I] in
/-- The coefficient at one root of the q-exponential, in the two factors of the integral core. -/
theorem qExpCoeff_mul_sub_pow (hd : ∀ i, (d i : ℂ) = D.d i) (i : I) (m : ℕ) :
    qExpCoeff (((q d i)⁻¹ ^ 2 : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) m *
        ((q d i : PowerSeries ℂ) - (((q d i)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) ^ m =
      ((-1) ^ m * ((q d i ^ ((m.choose 2 : ℤ) - ((m + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) :
          PowerSeries ℂ)) * invFactorial d i m *
        (formalParameterHom (qPochhammer (LaurentPolynomial.T (2 * D.d i : ℤ)) m) *
          invFactorial d i m) := by
  rw [← q_zpow_mul_invFactorial_mul_sub_pow hd]
  congr 1
  set C : ℤ := (m.choose 2 : ℤ) with hC
  have hp : (((q d i)⁻¹ ^ 2 : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ m.choose 2 =
      ((q d i ^ (-2 * C) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, hC]
    congr 2
  have h := invFactorial_mul_zpow d i m
  rw [hp] at h
  refine ((q d i ^ (-2 * C) : (PowerSeries ℂ)ˣ).isUnit).mul_left_cancel ?_
  rw [← h, ← mul_assoc, ← Units.val_mul, ← zpow_add, show -2 * C + C = -C by ring]

omit [Fintype I] in
/-- The series of a pair of powers of root vectors with such a scalar is the pair of the two
factors. -/
theorem rootMk_scalar_pair (r : Fin w.length) (m : ℕ) (s : PowerSeries ℂ) :
    rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (scalarSeries (s * invFactorial d (w.get r) m *
        (formalParameterHom (qPochhammer (LaurentPolynomial.T (2 * D.d (w.get r) : ℤ)) m) *
          invFactorial d (w.get r) m)) *
      (legSeries 0 (braidWord D.a d (w.take r) (freeF (w.get r))) ^ m *
        legSeries 1 (braidWord D.a d (w.take r) (freeE (w.get r))) ^ m))) =
      rootLeg D.a d (0 : Fin 2) (s • dividedRootF D d w r m) *
        rootLeg D.a d 1 (scaledRootE D d w r m) := by
  rw [← termScalar_smul_pair, map_mul, map_mul, squareParameter_scalarSeries,
    ← algebraMap_rootPower, ← Algebra.smul_def]
  congr 1
  simp only [map_mul, map_pow]
  rfl

omit [Fintype I] in
/-- The series of `F_r` and `E_r` in the two legs commute. -/
theorem commute_legSeries_rootVectors (r s : Fin w.length) :
    Commute (legSeries (k := ℂ) (0 : Fin 2) (braidWord D.a d (w.take r) (freeF (w.get r))))
      (legSeries (k := ℂ) 1 (braidWord D.a d (w.take s) (freeE (w.get s)))) :=
  HAdic.commute_of_coeff fun i j ↦ by
    simp only [legSeries, mapAlgHom_apply, coeff_map]
    exact commute_singleAlgHom (k := ℂ) (A := Free I ℂ) (by decide : (0 : Fin 2) ≠ 1) _ _

omit [Fintype I] in
/-- A term of the quasi-R-matrix as a product, in decreasing order of the positions, of its parts
at the roots. -/
theorem quasiRTerm_eq_prod (n : Fin w.length → ℕ) : quasiRTerm D.a d w n =
    (List.ofFn fun r : Fin w.length ↦ scalarSeries ((-1) ^ n r *
        ((q d (w.get r) ^ (-((n r).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
        invFactorial d (w.get r) (n r) *
        ((q d (w.get r) : PowerSeries ℂ) -
          (((q d (w.get r))⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) ^ n r) *
      (legSeries 0 (braidWord D.a d (w.take r) (freeF (w.get r))) ^ n r *
        legSeries 1 (braidWord D.a d (w.take r) (freeE (w.get r))) ^ n r)).reverse.prod := by
  rw [prod_reverse_ofFn_mul _ _ fun r s ↦ scalarSeries_commute _ _,
    prod_reverse_ofFn_mul _ _ fun r s ↦ (commute_legSeries_rootVectors r s).pow_pow _ _,
    ← prod_reverse_ofFn_map, quasiRTerm]
  simp only [map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def, map_pow]

omit [Fintype I] in
/-- A part at one root of a term of the quasi-R-matrix, in the two factors. -/
theorem rootMk_quasiRTerm_part (hd : ∀ i, (d i : ℂ) = D.d i) (r : Fin w.length) (m : ℕ) :
    rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (scalarSeries ((-1) ^ m *
        ((q d (w.get r) ^ (-(m.choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
        invFactorial d (w.get r) m *
        ((q d (w.get r) : PowerSeries ℂ) -
          (((q d (w.get r))⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) ^ m) *
      (legSeries 0 (braidWord D.a d (w.take r) (freeF (w.get r))) ^ m *
        legSeries 1 (braidWord D.a d (w.take r) (freeE (w.get r))) ^ m))) =
      rootLeg D.a d (0 : Fin 2) (((-1) ^ (2 * m) * ((q d (w.get r) ^ (-(m.choose 2 : ℤ) -
          ((m + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) • dividedRootF D d w r m) *
        rootLeg D.a d 1 (scaledRootE D d w r m) := by
  rw [← rootMk_scalar_pair, mul_assoc ((-1 : PowerSeries ℂ) ^ m),
    mul_assoc ((-1 : PowerSeries ℂ) ^ m), q_zpow_mul_invFactorial_mul_sub_pow hd]
  refine congrArg (fun t : PowerSeries ℂ ↦ rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
    (scalarSeries t * (legSeries 0 (braidWord D.a d (w.take r) (freeF (w.get r))) ^ m *
      legSeries 1 (braidWord D.a d (w.take r) (freeE (w.get r))) ^ m)))) ?_
  rw [mul_comm 2 m, pow_mul]
  ring

omit [Fintype I] in
/-- A term of the q-exponential at one root, in the two factors. -/
theorem rootMk_qExp_term (hd : ∀ i, (d i : ℂ) = D.d i) (r : Fin w.length) (m : ℕ) :
    rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
      (scalarSeries (qExpCoeff (((q d (w.get r))⁻¹ ^ 2 : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) m) *
        (scalarSeries ((q d (w.get r) : PowerSeries ℂ) -
            (((q d (w.get r))⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) *
          (legSeries 0 (braidWord D.a d (w.take r) (freeF (w.get r))) *
            legSeries 1 (braidWord D.a d (w.take r) (freeE (w.get r))))) ^ m)) =
      rootLeg D.a d (0 : Fin 2) (((-1) ^ m * ((q d (w.get r) ^ ((m.choose 2 : ℤ) -
          ((m + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) • dividedRootF D d w r m) *
        rootLeg D.a d 1 (scaledRootE D d w r m) := by
  rw [← rootMk_scalar_pair, ← qExpCoeff_mul_sub_pow hd, (scalarSeries_commute _ _).mul_pow,
    (commute_legSeries_rootVectors r r).mul_pow,
    ← map_pow (scalarSeries (k := ℂ) (A := ⨂[ℂ] _ : Fin 2, Free I ℂ)),
    ← mul_assoc (scalarSeries (qExpCoeff _ _)), ← map_mul]

namespace IsStandardData

variable (h : IsStandardData D d w)

include h

/-- The quasi-R-matrix is the sum over `n` of the `u_n K (-μ) ⊗ c_n` with `u_n` the monomial
`F^(n) K_n` times `(q; q)_n` and a unit of `ℤ[v, v⁻¹]`, `c_n = E^(n)` and `μ` its weight. -/
theorem exists_quasiRMatrix_integral_expansion :
    ∃ z : (Fin w.length → ℕ) → ℤ[T;T⁻¹],
      IsAdicNull (X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (formalParameterHom (z n * halfScale D n) •
            pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)) *
          rootLeg D.a d 1 (pbwMonomial D d w 0 0 n)) ∧
      HasAdicSum (X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (formalParameterHom (z n * halfScale D n) •
            pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)) *
          rootLeg D.a d 1 (pbwMonomial D d w 0 0 n))
        (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))) := by
  classical
  set L := (List.finRange w.length).reverse with hL
  set σ : (Fin w.length → ℕ) → Fin w.length → ℤ[T;T⁻¹] := fun n r ↦
    T ((D.d (w.get r) : ℤ) * (-((n r).choose 2 : ℤ) - ((n r + 1).choose 2 : ℤ))) with hσ
  refine ⟨fun n ↦ ∏ r, σ n r, ?_⟩
  have hsmul : ∀ (c : Fin w.length → PowerSeries ℂ) (x : Fin w.length → FormalQuantumGroup D.a d)
      (M : List (Fin w.length)),
      (M.map fun r ↦ c r • x r).prod = (M.map c).prod • (M.map x).prod := fun c x M ↦ by
    induction M with
    | nil => simp
    | cons r M ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  have hprod : ∀ c : Fin w.length → PowerSeries ℂ, (L.map c).prod = ∏ r, c r := fun c ↦ by
    rw [hL, List.map_reverse, List.prod_reverse, ← List.ofFn_eq_map, List.prod_ofFn]
  have hterm : ∀ n, rootLeg D.a d (0 : Fin 2) (formalParameterHom ((∏ r, σ n r) * halfScale D n) •
        pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)) *
          rootLeg D.a d 1 (pbwMonomial D d w 0 0 n) =
      rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRTerm D.a d w n)) := fun n ↦ by
    have h0 : ∀ i, invFactorial d i 0 = 1 := fun i ↦ by simp [invFactorial, qFactorial]
    have hF : pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r) =
        (L.map fun r ↦ dividedRootF D d w r (n r)).prod := by
      simp [pbwMonomial, h0, mul_assoc, K_mul_K, K_zero_eq_one, dividedRootF, cartanMonomial,
        Finset.noncommProd_eq_pow_card _ _ _ (1 : FormalQuantumGroup D.a d), hL, List.map_reverse,
        List.ofFn_eq_map, Algebra.smul_def]
    have hE : pbwMonomial D d w 0 0 n =
        (L.map fun r ↦ invFactorial d (w.get r) (n r) • rootVectorE D.a d w r ^ n r).prod := by
      simp [pbwMonomial, h0, K_zero_eq_one, cartanMonomial,
        Finset.noncommProd_eq_pow_card _ _ _ (1 : FormalQuantumGroup D.a d), hL, List.map_reverse,
        List.ofFn_eq_map, Algebra.smul_def]
    have hR : rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRTerm D.a d w n)) =
        rootLeg D.a d (0 : Fin 2) (L.map fun r ↦ formalParameterHom (σ n r) •
            dividedRootF D d w r (n r)).prod *
          rootLeg D.a d 1 (L.map fun r ↦ scaledRootE D d w r (n r)).prod := by
      rw [← prod_map_rootLeg_mul, quasiRTerm_eq_prod]
      simp only [map_list_prod, List.map_reverse, List.map_ofFn, ← List.ofFn_eq_map, hL]
      refine congrArg (fun f : Fin w.length → RootPower D.a d 2 ↦ (List.ofFn f).reverse.prod)
        (funext fun r ↦ ?_)
      simp only [Function.comp_apply]
      rw [rootMk_quasiRTerm_part h.coe_scaling, pow_mul, neg_one_sq, one_pow, one_mul,
        ← formalParameterHom_T_mul h.coe_scaling]
    simp only [scaledRootE, mul_smul] at hR
    rw [hR, hsmul, hsmul (fun r ↦ formalParameterHom (qPochhammer _ (n r))), ← hE, ← hF, hprod,
      hprod, ← map_prod, ← map_prod, ← halfScale]
    simp only [rootLeg_smul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (HAdic.squareParameter (k := ℂ) (formalParameterHom (∏ r, σ n r)))]
  simp only [hterm]
  have hzero : ∀ (n : Fin w.length → ℕ) (m : ℕ), m < ∑ r, n r →
      coeff m (quasiRTerm D.a d w n) = 0 := fun n m hn ↦ by
    obtain ⟨z, hz⟩ := exists_quasiRTerm_eq (D := D) (d := d) (w := w) n
    rw [hz, coeff_scalarSeries_mul]
    refine sum_eq_zero fun p hp ↦ ?_
    have := HasAntidiagonal.mem_antidiagonal.1 hp
    rw [coeff_X_pow_mul', if_neg (by omega), zero_smul]
  refine (hasAdicSum_rootMk_squareParameter (e := fun n ↦ ∑ r, n r)
    (fun n ↦ PowerSeries.X_pow_dvd_iff.2 (hzero n)) (fun N ↦ ?_) fun m s hs ↦ ?_).symm
  · exact (Set.Finite.pi fun _ ↦ Set.finite_Iio N).subset fun n hn r _ ↦
      lt_of_le_of_lt (single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (mem_univ r)) hn
  · rw [quasiRMatrix, coeff_mk]
    refine sum_bij_ne_zero (fun (n : Fin w.length → Fin (m + 1)) _ _ ↦ fun r ↦ (n r : ℕ))
      (fun n _ hn ↦ hs _ (not_lt.1 fun hlt ↦ hn (hzero _ _ hlt)))
      (fun n _ _ n' _ _ e ↦ funext fun r ↦ Fin.ext (congrFun e r)) (fun n _ hn ↦ ?_)
      fun n _ _ ↦ rfl
    refine ⟨fun r ↦ ⟨n r, Nat.lt_succ_of_le ((single_le_sum (fun r _ ↦ Nat.zero_le (n r))
      (mem_univ r)).trans (not_lt.1 fun hlt ↦ hn (hzero n _ hlt)))⟩, mem_univ _, hn, rfl⟩

omit [Fintype I] in
/-- The inverse of the quasi-R-matrix is the sum over `n` of the products, in increasing order of
the roots, of its terms at each root. -/
theorem hasAdicSum_quasiRMatrix_inv :
    IsAdicNull (X : PowerSeries ℂ) (fun n : Fin w.length → ℕ ↦ (List.ofFn fun r ↦
        rootLeg D.a d (0 : Fin 2) (((-1 : PowerSeries ℂ) ^ n r * ((q d (w.get r) ^
            (((n r).choose 2 : ℤ) - ((n r + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) :
              PowerSeries ℂ)) • dividedRootF D d w r (n r)) *
          rootLeg D.a d 1 (scaledRootE D d w r (n r))).prod) ∧
      HasAdicSum (X : PowerSeries ℂ) (fun n : Fin w.length → ℕ ↦ (List.ofFn fun r ↦
        rootLeg D.a d (0 : Fin 2) (((-1 : PowerSeries ℂ) ^ n r * ((q d (w.get r) ^
            (((n r).choose 2 : ℤ) - ((n r + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) :
              PowerSeries ℂ)) • dividedRootF D d w r (n r)) *
          rootLeg D.a d 1 (scaledRootE D d w r (n r))).prod)
        (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
          (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1))) := by
  have hinv : PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1 =
      HAdic.flip (rootExpProd D.a d w) :=
    left_inv_eq_right_inv (PowerSeries.invOfUnit_mul _ _ (by
      simpa using constantCoeff_quasiRMatrix D.a d w)) (quasiRMatrix_mul_flip_rootExpProd D.a d w)
  rw [hinv, flip_rootExpProd, map_list_prod, map_list_prod, List.map_map, List.map_ofFn]
  refine And.symm ?_
  refine hasAdicSum_prod_ofFn (f := fun r m ↦
    rootLeg D.a d (0 : Fin 2) (((-1 : PowerSeries ℂ) ^ m * ((q d (w.get r) ^ ((m.choose 2 : ℤ) -
      ((m + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) • dividedRootF D d w r m) *
    rootLeg D.a d 1 (scaledRootE D d w r m)) fun r ↦ ?_
  simp only [Function.comp_apply, ← rootMk_qExp_term h.coe_scaling]
  refine hasAdicSum_rootMk_qExp _ ?_
  rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, scalarSeries, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_q_sub_inv, map_zero, zero_mul]

/-- The inverse of the quasi-R-matrix is a sum of tensors of elements of the mixed lattice with
elements of the positive half, of opposite weights. -/
theorem exists_quasiRMatrix_inv_integral_expansion :
    ∃ u c : (Fin w.length → ℕ) → FormalQuantumGroup D.a d,
      (∀ n, u n ∈ mixedLattice D d w ∧
        IsRootWeight D d (-∑ r, n r • D.wordRoot w r) (rootLeg D.a d (0 : Fin 1) (u n)) ∧
        c n ∈ positiveHalfPart D d w (∑ r, n r • D.wordRoot w r)) ∧
      IsAdicNull (X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (u n) * rootLeg D.a d 1 (c n)) ∧
      HasAdicSum (X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (u n) * rootLeg D.a d 1 (c n))
        (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
          (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1))) := by
  set L := List.finRange w.length with hL
  set u : (Fin w.length → ℕ) → FormalQuantumGroup D.a d := fun n ↦ (L.map fun r ↦
    ((-1 : PowerSeries ℂ) ^ n r * ((q d (w.get r) ^ (((n r).choose 2 : ℤ) -
      ((n r + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) •
        dividedRootF D d w r (n r)).prod with hu
  set c : (Fin w.length → ℕ) → FormalQuantumGroup D.a d := fun n ↦
    (L.map fun r ↦ scaledRootE D d w r (n r)).prod with hc
  refine ⟨u, c, fun n ↦ ?_, ?_⟩
  · have hμ : (L.map fun r ↦ n r • D.wordRoot w r).sum = ∑ r, n r • D.wordRoot w r := by
      rw [hL, ← List.ofFn_eq_map, List.sum_ofFn]
    have hF := prod_map_dividedRootF_mem h (fun _ m ↦ m)
      (fun _ m ↦ (m.choose 2 : ℤ) - ((m + 1).choose 2 : ℤ)) n L
    have hE := prod_map_scaledRootE_mem h n L
    rw [hμ] at hF hE
    exact ⟨hF.1, hF.2, hE⟩
  simp only [hu, hc, ← prod_map_rootLeg_mul]
  simp only [hL, ← List.ofFn_eq_map]
  exact h.hasAdicSum_quasiRMatrix_inv

end IsStandardData

end Canon.FormalQuantumGroup

end
