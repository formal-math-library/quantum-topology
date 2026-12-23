/-
Lusztig's braid operator on a quantized enveloping algebra and the substitution on the free
algebra: values on the generators as sums of divided powers, intertwining with the evaluation
map, root vectors of a word as iterated images, degrees.
-/
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.DividedPower
import Mathlib.Algebra.GradedMonoid

/-!
# The braid operator `T_i` and the substitution `braidSubst`

Let `U` be the quantized enveloping algebra of a Cartan datum `C` over a field `k`, at a unit `q`
that is not a root of unity, with torus part indexed by the root lattice.

* `Uq.braidE_eq_sum`, `Uq.braidF_eq_sum`: the values `Uq.braidE k q C i j`, `Uq.braidF k q C i j`
  of Lusztig's braid operator `T_i` on `E_j`, `F_j`, `j ≠ i`, are the sums of products of divided
  powers that the substitution `QuantumGroup.braidSubst` on the free algebra prescribes.
* `Uq.lift_braidSubst`: every algebra endomorphism `T` of `U` with the values of `T_i` on the
  generators is intertwined with the substitution by the evaluation map of the free algebra;
  `Uq.lift_foldr_braidSubst` is the same for iterated substitutions.
* `Uq.rootVectorE_eq_foldr`, `Uq.rootVectorF_eq_foldr`: the root vectors of a word `w` are
  `T_(w_0) ⋯ T_(w_(r-1))` applied to `E_(w_r)` and `F_(w_r)`.
* `Uq.map_mem_gradedPart_of_braid`: `T` carries the part of degree `μ` of `U` into the part of
  degree `s_i μ`; `Uq.braidE_mem_gradedPart`, `Uq.braidF_mem_gradedPart` are the cases of the
  generators.
-/

namespace QuantumGroup

section Sums

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The top element of a string, divided by a quantum factorial, as a sum of products of
divided powers: the value of the braid operator on `E_j`. -/
theorem inv_qFactorial_smul_twAd_eq_sum (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (r : ℕ)
    (x z : A) :
    (qFactorial v r)⁻¹ •
        twAd x (serreTwists ((v ^ (-(r : ℤ)) : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) r) z =
      ∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * ((v ^ (-(s : ℤ)) : kˣ) : k)) •
        (dividedPowerB v x (r - s) * z * dividedPowerB v x s) := by
  rw [twAd_serreTwists_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 := qBinomial_mul_qFactorial v hs'
  have h2 := KBinomial.qFactorial_ne_zero hv r
  have h3 := KBinomial.qFactorial_ne_zero hv s
  have h4 := KBinomial.qFactorial_ne_zero hv (r - s)
  have h5 : (s : ℤ) * ((r : ℤ) - 1 + -(r : ℤ)) = -(s : ℤ) := by ring
  rw [dividedPower_eq_inv_smul, dividedPower_eq_inv_smul, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, smul_smul, h5]
  congr 1
  have key : (qFactorial v r)⁻¹ * qBinomial v r s =
      (qFactorial v (r - s))⁻¹ * (qFactorial v s)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ h2, ← h1]
    field_simp
  linear_combination ((-1 : k) ^ s * ((v ^ (-(s : ℤ)) : kˣ) : k)) * key

/-- The top element of a string, multiplied by `(-v)^r` and divided by a quantum factorial, as a
sum of products of divided powers in the opposite order: the value of the braid operator on
`F_j`. -/
theorem neg_pow_mul_inv_qFactorial_smul_twAd_eq_sum (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (r : ℕ) (x z : A) :
    ((-(v : k)) ^ r * (qFactorial v r)⁻¹) •
        twAd x (serreTwists ((v ^ (-(r : ℤ)) : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) r) z =
      ∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * ((v ^ (s : ℤ) : kˣ) : k)) •
        (dividedPowerB v x s * z * dividedPowerB v x (r - s)) := by
  rw [twAd_serreTwists_eq_sum, Finset.smul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have e1 : r + 1 - 1 - s = r - s := by omega
  have e2 : r - (r - s) = s := by omega
  have h1 := qBinomial_mul_qFactorial v (show r - s ≤ r by omega)
  rw [e2] at h1
  have h2 := KBinomial.qFactorial_ne_zero hv r
  have h3 := KBinomial.qFactorial_ne_zero hv s
  have h4 := KBinomial.qFactorial_ne_zero hv (r - s)
  have h5 : ((r - s : ℕ) : ℤ) * ((r : ℤ) - 1 + -(r : ℤ)) = (s : ℤ) - r := by
    rw [Nat.cast_sub hs']; ring
  have h6 : ((v ^ ((s : ℤ) - r) : kˣ) : k) * (v : k) ^ r = ((v ^ (s : ℤ) : kˣ) : k) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    congr 2
    ring
  have h7 : (-1 : k) ^ r * (-1) ^ (r - s) = (-1) ^ s := by
    have : (-1 : k) ^ r = (-1) ^ (r - s) * (-1) ^ s := by rw [← pow_add]; congr 1; omega
    rw [this, mul_right_comm, ← mul_pow]
    simp
  rw [e1, e2, dividedPower_eq_inv_smul, dividedPower_eq_inv_smul, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, smul_smul, h5]
  congr 1
  have key : (qFactorial v r)⁻¹ * qBinomial v r (r - s) =
      (qFactorial v s)⁻¹ * (qFactorial v (r - s))⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ h2, ← h1]
    field_simp
  rw [neg_pow]
  linear_combination (((v ^ ((s : ℤ) - r) : kˣ) : k) * (v : k) ^ r *
      ((qFactorial v r)⁻¹ * qBinomial v r (r - s))) * h7 +
    ((-1 : k) ^ s * ((qFactorial v r)⁻¹ * qBinomial v r (r - s))) * h6 +
    ((-1 : k) ^ s * ((v ^ (s : ℤ) : kˣ) : k)) * key

end Sums

namespace Uq

open Finsupp

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The value of the braid operator `T_i` on `E_j`, `j ≠ i`, as the sum
`∑_s (-1)^s q_i^(-s) E_i^(r-s) E_j E_i^(s)` of products of divided powers, `r = -a_ij`: the
image of the value of `braidSubst`. -/
theorem braidE_eq_sum (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i j : I} (hji : j ≠ i) :
    braidE k q C i j = ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
      ((-1 : k) ^ s * (((q ^ C.d i) ^ (-(s : ℤ)) : kˣ) : k)) •
        (dividedPowerB (q ^ C.d i) (E k q (RootDatum.rootLattice C) i)
            ((-C.cartan i j).toNat - s) *
          E k q (RootDatum.rootLattice C) j *
          dividedPowerB (q ^ C.d i) (E k q (RootDatum.rootLattice C) i) s) := by
  have hnn := neg_nonneg.mpr (C.cartan_nonpos i j (Ne.symm hji))
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (-C.cartan i j).toNat = r := ⟨_, rfl⟩
  have har : C.cartan i j = -(r : ℤ) := by
    have := Int.toNat_of_nonneg hnn
    omega
  rw [braidE, if_neg hji, stringE, qString, hr, har]
  exact inv_qFactorial_smul_twAd_eq_sum _ (pow_d_ne_one hq i) r _ _

/-- The value of the braid operator `T_i` on `F_j`, `j ≠ i`, as the sum
`∑_s (-1)^s q_i^s F_i^(s) F_j F_i^(r-s)` of products of divided powers, `r = -a_ij`: the image
of the value of `braidSubst`. -/
theorem braidF_eq_sum (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i j : I} (hji : j ≠ i) :
    braidF k q C i j = ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
      ((-1 : k) ^ s * (((q ^ C.d i) ^ (s : ℤ) : kˣ) : k)) •
        (dividedPowerB (q ^ C.d i) (F k q (RootDatum.rootLattice C) i) s *
          F k q (RootDatum.rootLattice C) j *
          dividedPowerB (q ^ C.d i) (F k q (RootDatum.rootLattice C) i)
            ((-C.cartan i j).toNat - s)) := by
  have hnn := neg_nonneg.mpr (C.cartan_nonpos i j (Ne.symm hji))
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (-C.cartan i j).toNat = r := ⟨_, rfl⟩
  have har : C.cartan i j = -(r : ℤ) := by
    have := Int.toNat_of_nonneg hnn
    omega
  rw [braidF, if_neg hji, stringF, qString, hr, har]
  exact neg_pow_mul_inv_qFactorial_smul_twAd_eq_sum _ (pow_d_ne_one hq i) r _ _

/-- **The braid operator and the substitution.**  An algebra endomorphism `T` of the quantized
enveloping algebra with the values of Lusztig's braid operator `T_i` on the generators is
intertwined with the substitution `braidSubst` on the free algebra by the evaluation map that
sends the four families of symbols to `E_j`, `F_j`, `K_j`, `K_j⁻¹`. -/
theorem lift_braidSubst (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ j, T (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ j, T (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
    (hK : ∀ μ, T (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (braidSubst k q C i x) =
      T (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x) := by
  set gens : I ⊕ I ⊕ I ⊕ I → Uq k q (RootDatum.rootLattice C) :=
    Sum.elim (E k q (RootDatum.rootLattice C))
      (Sum.elim (F k q (RootDatum.rootLattice C))
        (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))) with hgens
  -- the exponents of `K_i` in the image of `K_j`
  have hexp : ∀ a : ℤ, ((-a).toNat : ℤ) - (a.toNat : ℤ) = -a := fun a => by omega
  have hKK : ∀ (j : I) (ε : ℤ),
      K k q (RootDatum.rootLattice C) (single j ε) *
          K k q (RootDatum.rootLattice C) (single i ε) ^ (-C.cartan i j).toNat *
          K k q (RootDatum.rootLattice C) (single i (-ε)) ^ (C.cartan i j).toNat =
        K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (single j ε)) := by
    intro j ε
    rw [← K_nsmul, ← K_nsmul, K_mul_K, K_mul_K, C.rootLatticeReflection_single, smul_single,
      smul_single, add_assoc, ← single_add, sub_eq_add_neg, ← single_neg]
    congr 3
    rw [nsmul_eq_mul, nsmul_eq_mul]
    linear_combination ε * hexp (C.cartan i j)
  have key : (FreeAlgebra.lift k gens).comp (braidSubst k q C i) =
      T.comp (FreeAlgebra.lift k gens) := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, braidSubst]
    rcases s with j | j | j | j
    · simp only [Sum.elim_inl, hgens]
      rw [hE]
      by_cases hji : j = i
      · subst hji
        simp [braidE]
      · rw [if_neg hji, braidE_eq_sum hq hji]
        simp [map_sum, map_dividedPower]
    · simp only [Sum.elim_inl, Sum.elim_inr, hgens]
      rw [hF]
      by_cases hji : j = i
      · subst hji
        simp [braidF]
      · rw [if_neg hji, braidF_eq_sum hq hji]
        simp [map_sum, map_dividedPower]
    · simp only [Sum.elim_inl, Sum.elim_inr, hgens, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
      rw [hK]
      exact hKK j 1
    · simp only [Sum.elim_inl, Sum.elim_inr, hgens, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
      rw [hK]
      have h := hKK j (-1)
      rwa [neg_neg] at h
  exact DFunLike.congr_fun key x

/-- Iterated substitutions and iterated braid operators: for a family `T i` of algebra
endomorphisms with the values of the braid operators on the generators, the evaluation map
carries `T_(l_1) ⋯ T_(l_n)` on the free algebra to `T l_1 ∘ ⋯ ∘ T l_n`. -/
theorem lift_foldr_braidSubst (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (T : I → Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ i j, T i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ i j, T i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
    (hK : ∀ i μ, T i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (l : List I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (l.foldr (fun i y => braidSubst k q C i y) x) =
      l.foldr (fun i y => T i y)
        (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
          (Sum.elim (F k q (RootDatum.rootLattice C))
            (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, lift_braidSubst hq i (T i) (hE i) (hF i) (hK i), ih]

/-- The root vector `E_γ` at position `r` of a word `w` is `T_(w_0) ⋯ T_(w_(r-1)) (E_(w_r))`,
for every family of algebra endomorphisms with the values of the braid operators on the
generators. -/
theorem rootVectorE_eq_foldr (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (T : I → Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ i j, T i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ i j, T i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
    (hK : ∀ i μ, T i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (w : List I) (r : Fin w.length) :
    rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r =
      (w.take r).foldr (fun i y => T i y) (E k q (RootDatum.rootLattice C) (w.get r)) := by
  rw [rootVectorE, lift_foldr_braidSubst hq T hE hF hK, FreeAlgebra.lift_ι_apply, Sum.elim_inl]

/-- The root vector `F_γ` at position `r` of a word `w` is `T_(w_0) ⋯ T_(w_(r-1)) (F_(w_r))`,
for every family of algebra endomorphisms with the values of the braid operators on the
generators. -/
theorem rootVectorF_eq_foldr (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (T : I → Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ i j, T i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ i j, T i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
    (hK : ∀ i μ, T i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (w : List I) (r : Fin w.length) :
    rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r =
      (w.take r).foldr (fun i y => T i y) (F k q (RootDatum.rootLattice C) (w.get r)) := by
  rw [rootVectorF, lift_foldr_braidSubst hq T hE hF hK, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
    Sum.elim_inl]

omit [DecidableEq I] in
/-- The string elements of the `E`s are homogeneous, of degree `α_j + m α_i`. -/
theorem stringE_mem_gradedPart (i j : I) (m : ℕ) :
    stringE k q C i j m ∈
      gradedPart k q (RootDatum.rootLattice C) (single j 1 + m • single i 1) := by
  have hE : E k q (RootDatum.rootLattice C) i ∈
      gradedPart k q (RootDatum.rootLattice C) (single i 1) :=
    E_mem_gradedPart k q (RootDatum.rootLattice C) i
  induction m with
  | zero =>
    rw [zero_smul, add_zero]
    exact E_mem_gradedPart k q (RootDatum.rootLattice C) j
  | succ m ih =>
    unfold stringE at ih ⊢
    rw [qString_succ]
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · have h := SetLike.mul_mem_graded hE ih
      have e : single i 1 + (single j 1 + m • single i 1) =
          single j 1 + (m + 1) • single i (1 : ℤ) := by rw [succ_nsmul]; abel
      rwa [e] at h
    · have h := SetLike.mul_mem_graded ih hE
      have e : single j 1 + m • single i 1 + single i 1 =
          single j 1 + (m + 1) • single i (1 : ℤ) := by rw [succ_nsmul]; abel
      rwa [e] at h

omit [DecidableEq I] in
/-- The string elements of the `F`s are homogeneous, of degree `-(α_j + m α_i)`. -/
theorem stringF_mem_gradedPart (i j : I) (m : ℕ) :
    stringF k q C i j m ∈
      gradedPart k q (RootDatum.rootLattice C) (-(single j 1 + m • single i 1)) := by
  have hF : F k q (RootDatum.rootLattice C) i ∈
      gradedPart k q (RootDatum.rootLattice C) (-single i 1) :=
    F_mem_gradedPart k q (RootDatum.rootLattice C) i
  induction m with
  | zero =>
    rw [zero_smul, add_zero]
    exact F_mem_gradedPart k q (RootDatum.rootLattice C) j
  | succ m ih =>
    unfold stringF at ih ⊢
    rw [qString_succ]
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · have h := SetLike.mul_mem_graded hF ih
      have e : -single i 1 + -(single j 1 + m • single i 1) =
          -(single j 1 + (m + 1) • single i (1 : ℤ)) := by rw [succ_nsmul]; abel
      rwa [e] at h
    · have h := SetLike.mul_mem_graded ih hF
      have e : -(single j 1 + m • single i 1) + -single i 1 =
          -(single j 1 + (m + 1) • single i (1 : ℤ)) := by rw [succ_nsmul]; abel
      rwa [e] at h

omit [DecidableEq I] in
/-- The reflection of a simple root `α_j`, `j ≠ i`, is `α_j + r α_i` with `r = -a_ij`. -/
theorem rootLatticeReflection_single_one {i j : I} (hji : j ≠ i) :
    C.rootLatticeReflection i (single j 1) =
      single j 1 + (-C.cartan i j).toNat • single i (1 : ℤ) := by
  have hnn := neg_nonneg.mpr (C.cartan_nonpos i j (Ne.symm hji))
  rw [C.rootLatticeReflection_single, smul_single, sub_eq_add_neg, ← single_neg, nsmul_eq_mul,
    Int.toNat_of_nonneg hnn]
  congr 2
  ring

/-- The value of the braid operator `T_i` on `E_j` is homogeneous of degree `s_i α_j`. -/
theorem braidE_mem_gradedPart (i j : I) :
    braidE k q C i j ∈
      gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (single j 1)) := by
  by_cases hji : j = i
  · subst hji
    rw [braidE, if_pos rfl, C.rootLatticeReflection_single_self, single_neg]
    have h := SetLike.mul_mem_graded (F_mem_gradedPart k q (RootDatum.rootLattice C) j)
      (K_mem_gradedPart k q (RootDatum.rootLattice C) (single j 1))
    rw [add_zero] at h
    exact Submodule.neg_mem _ h
  · rw [braidE, if_neg hji, rootLatticeReflection_single_one hji]
    exact Submodule.smul_mem _ _ (stringE_mem_gradedPart i j _)

/-- The value of the braid operator `T_i` on `F_j` is homogeneous of degree `-s_i α_j`. -/
theorem braidF_mem_gradedPart (i j : I) :
    braidF k q C i j ∈
      gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (-single j 1)) := by
  rw [map_neg]
  by_cases hji : j = i
  · subst hji
    have e : -C.rootLatticeReflection j (single j 1) = single j (1 : ℤ) := by
      rw [C.rootLatticeReflection_single_self, single_neg, neg_neg]
    rw [braidF, if_pos rfl, e]
    have h := SetLike.mul_mem_graded
      (K_mem_gradedPart k q (RootDatum.rootLattice C) (single j (-1)))
      (E_mem_gradedPart k q (RootDatum.rootLattice C) j)
    rw [zero_add] at h
    exact Submodule.neg_mem _ h
  · rw [braidF, if_neg hji, rootLatticeReflection_single_one hji]
    exact Submodule.smul_mem _ _ (stringF_mem_gradedPart i j _)

/-- **The braid operator and the grading.**  An algebra endomorphism `T` of the quantized
enveloping algebra with the values of the braid operator `T_i` on the generators carries the
part of degree `μ` into the part of degree `s_i μ`. -/
theorem map_mem_gradedPart_of_braid (i : I)
    (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ j, T (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ j, T (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
    (hK : ∀ μ, T (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    {μ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    T x ∈ gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) := by
  have hgen : ∀ s : I ⊕ I ⊕ (I →₀ ℤ), T (generator k q (RootDatum.rootLattice C) s) ∈
      gradedPart k q (RootDatum.rootLattice C)
        (C.rootLatticeReflection i (symbolDegree (RootDatum.rootLattice C) s)) := by
    rintro (j | j | ν)
    · simp only [generator, symbolDegree, Sum.elim_inl]
      rw [hE]
      exact braidE_mem_gradedPart i j
    · simp only [generator, symbolDegree, Sum.elim_inl, Sum.elim_inr]
      rw [hF]
      exact braidF_mem_gradedPart i j
    · simp only [generator, symbolDegree, Sum.elim_inr]
      rw [hK, map_zero]
      exact K_mem_gradedPart k q (RootDatum.rootLattice C) _
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    rw [map_list_prod, List.map_map, map_list_sum, List.map_map]
    exact SetLike.list_prod_map_mem_graded l _ _ fun s _ => hgen s
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Uq

end QuantumGroup
