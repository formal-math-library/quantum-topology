/-
The invariant pairing of the Weyl modules of a quantum group of rank one.
-/
import Canon.Lemmas.Tilting.RankOneWeights

/-!
# Weyl modules of rank one and their duals

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a
commutative ring `B`, and `W(n)` its Weyl module of highest weight `n`, with coordinate vectors
`b_0, …, b_n`, where `b_j = F^(j) b_0`.  Write `ζ_i = ζ ^ d`.

* The pairing `(b_j, b_(n - j)) ↦ (-1)^j ζ_i^(-j (n - j + 1)) [n choose j]` on `W(n)` is invariant,
  at every `ζ` (`Tilting.isRepHom_weylPairing`).  The proof checks the generators `E^(r)`,
  `F^(r)`, `K` on coordinate vectors, and rests on the trinomial revision of Gaussian binomial
  coefficients over an arbitrary commutative ring (`QuantumGroup.qBinomial_mul_qBinomial_add`).
* If the Gaussian binomial coefficients `[n choose j]` at `ζ_i` are units, the pairing is
  injective; over a field it then identifies `W(n)` with its dual, so `W(n)` has a dual Weyl
  filtration and is a tilting module (`Tilting.isTilting_weylModule_of_unique`).  This holds
  when the quantum factorial `[n]!` at `ζ_i` does not vanish
  (`Tilting.isTilting_weylModule_of_qFactorial_ne_zero`).
* The endomorphisms of `W(n)` are the scalars, at every `ζ`
  (`Tilting.exists_eq_smul_of_isRepHom_weylModule`).
* The trace of `K_i⁻¹` on `W(n)` is the quantum integer `[n + 1]` at `ζ_i`
  (`Tilting.trace_K_neg_root_weylModule`).
-/

namespace QuantumGroup

section Trinomial

/-- Trinomial revision for Gaussian binomial coefficients over a field in which no quantum
factorial vanishes. -/
theorem qBinomial_mul_qBinomial_of_qFactorial_ne_zero {K : Type*} [Field K] (v : Kˣ)
    (hv : ∀ n, qFactorial v n ≠ 0) (m r b : ℕ) :
    qBinomial v (m + r) r * qBinomial v (m + r + b) (m + r) =
      qBinomial v (r + b) r * qBinomial v (m + r + b) m := by
  have h1 := qBinomial_mul_qFactorial v (show r ≤ m + r by omega)
  have h2 := qBinomial_mul_qFactorial v (show m + r ≤ m + r + b by omega)
  have h3 := qBinomial_mul_qFactorial v (show r ≤ r + b by omega)
  have h4 := qBinomial_mul_qFactorial v (show m ≤ m + r + b by omega)
  rw [show m + r - r = m by omega] at h1
  rw [show m + r + b - (m + r) = b by omega] at h2
  rw [show r + b - r = b by omega] at h3
  rw [show m + r + b - m = r + b by omega] at h4
  have hne : qFactorial v m * qFactorial v r * qFactorial v b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hv m) (hv r)) (hv b)
  apply mul_right_cancel₀ hne
  linear_combination (qBinomial v (m + r + b) (m + r) * qFactorial v b) * h1 + h2
    - (qBinomial v (m + r + b) m * qFactorial v m) * h3 - h4

/-- Trinomial revision for Gaussian binomial coefficients at a unit of a commutative ring:
`[m + r choose r] [m + r + b choose m + r] = [r + b choose r] [m + r + b choose m]`.  It holds
at the variable of `ℤ[X, X⁻¹]`, inside the field `ℚ(X)`, and is carried to every unit by
specialisation. -/
theorem qBinomial_mul_qBinomial_add {B : Type*} [CommRing B] (v : Bˣ) (m r b : ℕ) :
    qBinomial v (m + r) r * qBinomial v (m + r + b) (m + r) =
      qBinomial v (r + b) r * qBinomial v (m + r + b) m := by
  let _ := specializationAlgebra B v
  have key : qBinomial (laurentUnit ℤ ℚ) (m + r) r *
        qBinomial (laurentUnit ℤ ℚ) (m + r + b) (m + r) =
      qBinomial (laurentUnit ℤ ℚ) (r + b) r * qBinomial (laurentUnit ℤ ℚ) (m + r + b) m := by
    apply algebraMap_laurentSubalgebra_injective ℤ ℚ
    rw [map_mul, map_mul, map_qBinomial, map_qBinomial, map_qBinomial, map_qBinomial,
      map_laurentUnit]
    refine qBinomial_mul_qBinomial_of_qFactorial_ne_zero _ (fun n => ?_) m r b
    have h := qFactorial_genericParameter_pow_ne_zero ℚ one_ne_zero n
    rwa [pow_one] at h
  have h := congrArg (algebraMap (laurentSubalgebra ℤ ℚ) B) key
  rw [map_mul, map_mul, map_qBinomial, map_qBinomial, map_qBinomial, map_qBinomial,
    map_specialization_laurentUnit] at h
  exact h

end Trinomial

section PairCoeff

variable {B : Type*} [CommRing B] (v : Bˣ)

/-- The coefficient `(-1)^j v^(-j (n - j + 1)) [n choose j]` of the invariant pairing of the Weyl
module of highest weight `n` in rank one. -/
def pairCoeff (n j : ℕ) : B :=
  (-1) ^ j * ((v ^ (-((j : ℤ) * ((n : ℤ) - j + 1))) : Bˣ) : B) * qBinomial v n j

/-- The coefficients of the invariant pairing at `m` and at `m + r`. -/
theorem pairCoeff_add (m r b : ℕ) :
    pairCoeff v (m + r + b) (m + r) * qBinomial v (m + r) r =
      ((-1) ^ r * ((v ^ ((r : ℤ) * ((m : ℤ) - b - 1)) : Bˣ) : B)) *
        (pairCoeff v (m + r + b) m * qBinomial v (r + b) r) := by
  have e : ((v ^ (-(((m + r : ℕ) : ℤ) * (((m + r + b : ℕ) : ℤ) - ((m + r : ℕ) : ℤ) + 1))) :
        Bˣ) : B) =
      ((v ^ ((r : ℤ) * ((m : ℤ) - b - 1)) : Bˣ) : B) *
        ((v ^ (-((m : ℤ) * (((m + r + b : ℕ) : ℤ) - (m : ℤ) + 1))) : Bˣ) : B) := by
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  have t := qBinomial_mul_qBinomial_add v m r b
  unfold pairCoeff
  rw [e, pow_add]
  linear_combination ((-1) ^ m * (-1) ^ r * ((v ^ ((r : ℤ) * ((m : ℤ) - b - 1)) : Bˣ) : B) *
    ((v ^ (-((m : ℤ) * (((m + r + b : ℕ) : ℤ) - (m : ℤ) + 1))) : Bˣ) : B)) * t

/-- The relation between the coefficients of the invariant pairing that makes it invariant
under the divided power `F^(r)`. -/
theorem pairCoeff_mul_qBinomial_F {n m r b c a : ℕ} (hn : n = m + r + b) (hc : c = r + b)
    (ha : a = m + r) :
    pairCoeff v n a * qBinomial v a r =
      ((-1 : B) ^ r * (v : B) ^ (r * (r - 1))) *
        (((v ^ ((n : ℤ) - 2 * (c : ℤ)) : Bˣ) : B) ^ r * (pairCoeff v n m * qBinomial v c r)) := by
  subst hn hc ha
  have e : (v : B) ^ (r * (r - 1)) *
      ((v ^ (((m + r + b : ℕ) : ℤ) - 2 * ((r + b : ℕ) : ℤ)) : Bˣ) : B) ^ r =
      ((v ^ ((r : ℤ) * ((m : ℤ) - b - 1)) : Bˣ) : B) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    rcases r with _ | r
    · simp
    · rw [Nat.add_sub_cancel]
      push_cast
      ring
  rw [pairCoeff_add, ← e]
  ring

/-- The relation between the coefficients of the invariant pairing that makes it invariant
under the divided power `E^(r)`. -/
theorem pairCoeff_mul_qBinomial_E {n m r b c a : ℕ} (hn : n = m + r + b) (hc : c = r + b)
    (ha : a = m + r) :
    pairCoeff v n m * qBinomial v c r =
      ((-1 : B) ^ r * ((v⁻¹ : Bˣ) : B) ^ (r * (r - 1))) *
        (((v ^ (-((n : ℤ) - 2 * (c : ℤ))) : Bˣ) : B) ^ r *
          (pairCoeff v n a * qBinomial v a r)) := by
  subst hn hc ha
  have e : ((v⁻¹ : Bˣ) : B) ^ (r * (r - 1)) *
      ((v ^ (-(((m + r + b : ℕ) : ℤ) - 2 * ((r + b : ℕ) : ℤ))) : Bˣ) : B) ^ r =
      ((v ^ (-((r : ℤ) * ((m : ℤ) - b - 1))) : Bˣ) : B) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_add]
    congr 2
    rcases r with _ | r
    · simp
    · rw [Nat.add_sub_cancel]
      push_cast
      ring
  have h1 : ((v ^ (-((r : ℤ) * ((m : ℤ) - b - 1))) : Bˣ) : B) *
      ((v ^ ((r : ℤ) * ((m : ℤ) - b - 1)) : Bˣ) : B) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have h2 : ((-1 : B) ^ r) * ((-1 : B) ^ r) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h3 := pairCoeff_add v m r b
  have e' : ((-1 : B) ^ r * ((v⁻¹ : Bˣ) : B) ^ (r * (r - 1))) *
        (((v ^ (-(((m + r + b : ℕ) : ℤ) - 2 * ((r + b : ℕ) : ℤ))) : Bˣ) : B) ^ r *
          (pairCoeff v (m + r + b) (m + r) * qBinomial v (m + r) r)) =
      (-1 : B) ^ r * ((v ^ (-((r : ℤ) * ((m : ℤ) - b - 1))) : Bˣ) : B) *
        (pairCoeff v (m + r + b) (m + r) * qBinomial v (m + r) r) := by
    rw [← e]
    ring
  rw [e', h3]
  linear_combination (-(pairCoeff v (m + r + b) m * qBinomial v (r + b) r)) *
    (((-1 : B) ^ r * (-1 : B) ^ r) * h1 + h2)

/-- The coefficient of the invariant pairing is a unit when the Gaussian binomial coefficient
is. -/
theorem isUnit_pairCoeff {n j : ℕ} (h : IsUnit (qBinomial v n j)) : IsUnit (pairCoeff v n j) :=
  (((isUnit_one.neg).pow j).mul (Units.isUnit _)).mul h

end PairCoeff

end QuantumGroup

namespace Tilting

open QuantumGroup

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- In rank one the divided power `E^(r)` sends the `j`-th coordinate vector of the Weyl module
of highest weight `n` to `[n - j + r choose r]` times the `(j - r)`-th one. -/
theorem rankOneCoord_E_smul_symm_single (i : I) (r : ℕ) (j j' : Fin (n + 1)) :
    WeylModule.rankOneCoord C B ζ x n hx (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) j' =
      if (j' : ℕ) + r = (j : ℕ) then qBinomial (ζ ^ C.d default) (n - (j' : ℕ)) r else 0 := by
  rw [WeylModule.rankOneCoord_E_smul, LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one]
  rfl

/-- In rank one `K_i⁻¹ ^ r` multiplies the `j`-th coordinate vector of the Weyl module of highest
weight `n` by the `r`-th power of `ζ_i ^ (2 j - n)`. -/
theorem K_neg_root_pow_smul_rankOneCoord_symm_single (i : I) (r : ℕ) (j : Fin (n + 1)) :
    RestrictedUq.K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i) ^ r •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) =
      (((ζ ^ C.d default) ^ (-((n : ℤ) - 2 * ((j : ℕ) : ℤ))) : Bˣ) : B) ^ r •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) := by
  induction r with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ r ih =>
    rw [pow_succ (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        (-(RootDatum.rootLattice C).root i)),
      ← smul_smul, K_neg_root_smul_rankOneCoord_symm_single, smul_comm, ih, smul_smul, pow_succ']

/-- In coordinates, `K_i ^ r` multiplies the `j`-th coordinate of the Weyl module of highest
weight `n` by the `r`-th power of `ζ_i ^ (n - 2 j)`. -/
theorem rankOneCoord_K_root_pow_smul (i : I) (r : ℕ) (w : WeylModule C B ζ x)
    (j : Fin (n + 1)) :
    WeylModule.rankOneCoord C B ζ x n hx
        (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) ^ r • w)
        j =
      (((ζ ^ C.d default) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Bˣ) : B) ^ r *
        WeylModule.rankOneCoord C B ζ x n hx w j := by
  induction r generalizing w with
  | zero => rw [pow_zero, pow_zero, one_smul, one_mul]
  | succ r ih =>
    rw [pow_succ (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i)),
      ← smul_smul, ih, WeylModule.rankOneCoord_K_root_smul, ← mul_assoc, ← pow_succ]

/-- The invariant pairing of the Weyl module of highest weight `n` in rank one, as a map to the
dual: in coordinates it sends `w` to the functional
`w' ↦ ∑ j, (-1) ^ j ζ_i ^ (-j (n - j + 1)) [n choose j] w_j w'_(n - j)`. -/
noncomputable def weylPairing : WeylModule C B ζ x →ₗ[B] Module.Dual B (WeylModule C B ζ x) :=
  LinearMap.mk₂ B
    (fun w w' => ∑ j : Fin (n + 1), pairCoeff (ζ ^ C.d default) n j *
      (WeylModule.rankOneCoord C B ζ x n hx w j *
        WeylModule.rankOneCoord C B ζ x n hx w' (Fin.rev j)))
    (fun w₁ w₂ w' => by
      simp only [map_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c w w' => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun w w₁ w₂ => by
      simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c w w' => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)

/-- The value of the invariant pairing of the Weyl module of highest weight `n`. -/
theorem weylPairing_apply (w w' : WeylModule C B ζ x) :
    weylPairing C B ζ x n hx w w' =
      ∑ j : Fin (n + 1), pairCoeff (ζ ^ C.d default) n j *
        (WeylModule.rankOneCoord C B ζ x n hx w j *
          WeylModule.rankOneCoord C B ζ x n hx w' (Fin.rev j)) :=
  rfl

/-- The invariant pairing of the `a`-th coordinate vector with a vector `w'`. -/
theorem weylPairing_symm_single_left (a : Fin (n + 1)) (w' : WeylModule C B ζ x) :
    weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)) w' =
      pairCoeff (ζ ^ C.d default) n a * WeylModule.rankOneCoord C B ζ x n hx w' (Fin.rev a) := by
  rw [weylPairing_apply, Finset.sum_eq_single a]
  · rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same, one_mul]
  · intro j _ hj
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hj, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The invariant pairing of a vector `w` with the `c`-th coordinate vector. -/
theorem weylPairing_symm_single_right (w : WeylModule C B ζ x) (c : Fin (n + 1)) :
    weylPairing C B ζ x n hx w ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
      pairCoeff (ζ ^ C.d default) n (Fin.rev c) *
        WeylModule.rankOneCoord C B ζ x n hx w (Fin.rev c) := by
  rw [weylPairing_apply, Finset.sum_eq_single (Fin.rev c)]
  · rw [LinearEquiv.apply_symm_apply, Fin.rev_rev, Pi.single_eq_same, mul_one]
  · intro j _ hj
    have hj' : Fin.rev j ≠ c := fun h => hj (by rw [← h, Fin.rev_rev])
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hj', mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable [Algebra ℚ B]

/-- The pairing of the Weyl module of highest weight `n` in rank one is invariant: it is a
homomorphism from the Weyl module to its dual, at every unit `ζ` of every commutative ring. -/
theorem isRepHom_weylPairing :
    Hopf.IsRepHom (WeylModule.action C B ζ x) (Hopf.dualRep (WeylModule.action C B ζ x))
      (weylPairing C B ζ x n hx) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators_of_unique C B ζ) ?_
  rintro u ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | h)
  · refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun a =>
      (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun c => ?_
    rw [Module.Basis.coe_ofEquivFun]
    change weylPairing C B ζ x n hx (WeylModule.action C B ζ x
        (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r)
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)))
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
      weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1))
        (WeylModule.action C B ζ x (HopfAlgebra.antipode B
          (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)))
    rw [RestrictedUq.antipode_E, ← WeylModule.smul_eq_action, ← WeylModule.smul_eq_action,
      smul_assoc, ← smul_smul (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r),
      K_neg_root_pow_smul_rankOneCoord_symm_single C B ζ x n hx,
      smul_comm (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r), LinearMap.map_smul,
      LinearMap.map_smul,
      weylPairing_symm_single_right, weylPairing_symm_single_left,
      rankOneCoord_E_smul_symm_single, rankOneCoord_E_smul_symm_single, smul_eq_mul, smul_eq_mul]
    have ha := a.isLt
    have hc := c.isLt
    have hra : ((Fin.rev a : Fin (n + 1)) : ℕ) = n - a := by rw [Fin.val_rev]; omega
    have hrc : ((Fin.rev c : Fin (n + 1)) : ℕ) = n - c := by rw [Fin.val_rev]; omega
    rw [hra, hrc, Unique.eq_default i]
    by_cases hac : n - (c : ℕ) + r = a
    · have hca : n - (a : ℕ) + r = c := by omega
      rw [if_pos hac, if_pos hca, show n - (n - (c : ℕ)) = c by omega,
        show n - (n - (a : ℕ)) = a by omega]
      exact pairCoeff_mul_qBinomial_E (ζ ^ C.d default) (m := n - c) (b := c - r)
        (by omega) (by omega) (by omega)
    · have hca : ¬ n - (a : ℕ) + r = c := by omega
      rw [if_neg hac, if_neg hca, mul_zero, mul_zero, mul_zero, mul_zero]
  · refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun a =>
      (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun c => ?_
    rw [Module.Basis.coe_ofEquivFun]
    change weylPairing C B ζ x n hx (WeylModule.action C B ζ x
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r)
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)))
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
      weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1))
        (WeylModule.action C B ζ x (HopfAlgebra.antipode B
          (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)))
    rw [RestrictedUq.antipode_F, ← WeylModule.smul_eq_action, ← WeylModule.smul_eq_action,
      smul_assoc, ← smul_smul (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        ((RootDatum.rootLattice C).root i) ^ r), LinearMap.map_smul,
      weylPairing_symm_single_right, weylPairing_symm_single_left,
      rankOneCoord_K_root_pow_smul, rankOneCoord_F_smul_symm_single,
      rankOneCoord_F_smul_symm_single, smul_eq_mul]
    have ha := a.isLt
    have hc := c.isLt
    have hra : ((Fin.rev a : Fin (n + 1)) : ℕ) = n - a := by rw [Fin.val_rev]; omega
    have hrc : ((Fin.rev c : Fin (n + 1)) : ℕ) = n - c := by rw [Fin.val_rev]; omega
    rw [hra, hrc, Unique.eq_default i]
    by_cases hac : n - (c : ℕ) = a + r
    · have hca : n - (a : ℕ) = c + r := by omega
      rw [if_pos hac, if_pos hca]
      linear_combination pairCoeff_mul_qBinomial_F (ζ ^ C.d default) (n := n) (m := a) (r := r)
        (b := c) (c := n - a) (a := n - c) (by omega) (by omega) (by omega)
    · have hca : ¬ n - (a : ℕ) = c + r := by omega
      rw [if_neg hac, if_neg hca, mul_zero, mul_zero, mul_zero, mul_zero]
  · refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun a =>
      (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun c => ?_
    rw [Module.Basis.coe_ofEquivFun]
    have ha := a.isLt
    have hra : ((Fin.rev a : Fin (n + 1)) : ℕ) = n - a := by rw [Fin.val_rev]; omega
    rcases h with rfl | rfl
    · change weylPairing C B ζ x n hx (WeylModule.action C B ζ x
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root default))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
        weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1))
          (WeylModule.action C B ζ x (HopfAlgebra.antipode B
            (RestrictedUq.K (RootDatum.rootLattice C) B ζ
              ((RootDatum.rootLattice C).root default)))
            ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)))
      rw [RestrictedUq.antipode_K, ← WeylModule.smul_eq_action, ← WeylModule.smul_eq_action,
        K_root_smul_rankOneCoord_symm_single, K_neg_root_smul_rankOneCoord_symm_single,
        LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply,
        weylPairing_symm_single_left, LinearEquiv.apply_symm_apply]
      by_cases hac : Fin.rev a = c
      · subst hac
        have e : -((n : ℤ) - 2 * (((Fin.rev a : Fin (n + 1)) : ℕ) : ℤ)) =
            (n : ℤ) - 2 * ((a : ℕ) : ℤ) := by rw [hra]; omega
        rw [e]
      · rw [Pi.single_eq_of_ne hac, mul_zero, smul_zero, smul_zero]
    · change weylPairing C B ζ x n hx (WeylModule.action C B ζ x
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ
            (-(RootDatum.rootLattice C).root default))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
        weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1))
          (WeylModule.action C B ζ x (HopfAlgebra.antipode B
            (RestrictedUq.K (RootDatum.rootLattice C) B ζ
              (-(RootDatum.rootLattice C).root default)))
            ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)))
      rw [RestrictedUq.antipode_K, neg_neg, ← WeylModule.smul_eq_action,
        ← WeylModule.smul_eq_action, K_root_smul_rankOneCoord_symm_single,
        K_neg_root_smul_rankOneCoord_symm_single, LinearMap.map_smul, LinearMap.map_smul,
        LinearMap.smul_apply, weylPairing_symm_single_left, LinearEquiv.apply_symm_apply]
      by_cases hac : Fin.rev a = c
      · subst hac
        have e : (n : ℤ) - 2 * (((Fin.rev a : Fin (n + 1)) : ℕ) : ℤ) =
            -((n : ℤ) - 2 * ((a : ℕ) : ℤ)) := by rw [hra]; omega
        rw [e]
      · rw [Pi.single_eq_of_ne hac, mul_zero, smul_zero, smul_zero]


end RankOne

section RankOneGeneral

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- The invariant pairing of the Weyl module of highest weight `n` in rank one is injective when
the Gaussian binomial coefficients `[n choose j]` at `ζ_i` are units. -/
theorem weylPairing_injective
    (h : ∀ j : Fin (n + 1), IsUnit (qBinomial (ζ ^ C.d default) n j)) :
    Function.Injective (weylPairing C B ζ x n hx) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  rw [map_zero]
  ext j
  have h1 := LinearMap.congr_fun hw
    ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single (Fin.rev j) 1))
  rw [weylPairing_symm_single_right, Fin.rev_rev, LinearMap.zero_apply] at h1
  exact (isUnit_pairCoeff _ (h j)).mul_right_eq_zero.1 h1

/-- In rank one the highest weight vector of the Weyl module of highest weight `n` is the
coordinate vector of index `0`. -/
theorem highestWeightVector_eq_symm_single :
    WeylModule.highestWeightVector C B ζ x =
      (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single 0 1) := by
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  rw [WeylModule.rankOneCoord_highestWeightVector, LinearEquiv.apply_symm_apply]

/-- In rank one the `j`-th coordinate vector of the Weyl module of highest weight `n` is
`F^(j)` applied to the highest weight vector. -/
theorem F_smul_highestWeightVector_eq_symm_single (i : I) (j : Fin (n + 1)) :
    RestrictedUq.F (RootDatum.rootLattice C) B ζ i j • WeylModule.highestWeightVector C B ζ x =
      (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) := by
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  ext j'
  rw [highestWeightVector_eq_symm_single C B ζ x n hx, rankOneCoord_F_smul_symm_single,
    LinearEquiv.apply_symm_apply, Fin.val_zero, zero_add]
  by_cases hj : j' = j
  · rw [hj, if_pos rfl, qBinomial_self, Pi.single_eq_same]
  · rw [if_neg fun h => hj (Fin.ext h), Pi.single_eq_of_ne hj]

include hx in
/-- In rank one the endomorphisms of a Weyl module are the scalars, at every unit `ζ` of every
commutative ring: an endomorphism multiplies the highest weight vector, which generates the
module, by a scalar, because the highest weight space is spanned by it. -/
theorem exists_eq_smul_of_isRepHom_weylModule
    {f : WeylModule C B ζ x →ₗ[B] WeylModule C B ζ x}
    (hf : Hopf.IsRepHom (WeylModule.action C B ζ x) (WeylModule.action C B ζ x) f) :
    ∃ c : B, f = c • LinearMap.id := by
  have hmem : f (WeylModule.highestWeightVector C B ζ x) ∈
      RestrictedUq.weightSpace (WeylModule.action C B ζ x) x :=
    RestrictedUq.map_weightSpace_le hf x
      ⟨_, WeylModule.highestWeightVector_mem_weightSpace C B ζ x, rfl⟩
  have hv : f (WeylModule.highestWeightVector C B ζ x) =
      WeylModule.rankOneCoord C B ζ x n hx (f (WeylModule.highestWeightVector C B ζ x)) 0 •
        WeylModule.highestWeightVector C B ζ x := by
    apply (WeylModule.rankOneCoord C B ζ x n hx).injective
    ext j
    rw [map_smul, WeylModule.rankOneCoord_highestWeightVector, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = 0
    · rw [hj, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne hj, mul_zero]
      refine rankOneCoord_eq_zero_of_mem_weightSpace C B ζ x n hx hmem j fun h => hj ?_
      rw [hx] at h
      exact Fin.ext (by rw [Fin.val_zero]; omega)
  refine ⟨WeylModule.rankOneCoord C B ζ x n hx (f (WeylModule.highestWeightVector C B ζ x)) 0,
    (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun j => ?_⟩
  simp only [Module.Basis.coe_ofEquivFun]
  rw [← F_smul_highestWeightVector_eq_symm_single C B ζ x n hx default,
    WeylModule.smul_eq_action, hf.apply, hv, map_smul, LinearMap.smul_apply, LinearMap.id_apply,
    ← hv]

include hx in
/-- In rank one the trace of `K_i⁻¹` on the Weyl module of highest weight `n` is the sum of the
`ζ_i ^ (2 j - n)` over `j = 0, …, n`. -/
theorem trace_K_neg_root_weylModule_eq_sum (i : I) :
    LinearMap.trace B (WeylModule C B ζ x)
        (WeylModule.action C B ζ x (RestrictedUq.K (RootDatum.rootLattice C) B ζ
          (-(RootDatum.rootLattice C).root i))) =
      ∑ j : Fin (n + 1), (((ζ ^ C.d default) ^ (-((n : ℤ) - 2 * ((j : ℕ) : ℤ))) : Bˣ) : B) := by
  rw [LinearMap.trace_eq_matrix_trace B
    (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun, ← WeylModule.smul_eq_action,
    K_neg_root_smul_rankOneCoord_symm_single, map_smul, LinearEquiv.apply_symm_apply,
    Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

include hx in
/-- In rank one the trace of `K_i⁻¹` on the Weyl module of highest weight `n` is the quantum
integer `[n + 1]` at `ζ_i`. -/
theorem trace_K_neg_root_weylModule (i : I) :
    LinearMap.trace B (WeylModule C B ζ x)
        (WeylModule.action C B ζ x (RestrictedUq.K (RootDatum.rootLattice C) B ζ
          (-(RootDatum.rootLattice C).root i))) =
      qInt (ζ ^ C.d default) ((n : ℤ) + 1) := by
  rw [trace_K_neg_root_weylModule_eq_sum C B ζ x n hx, ← qInt_inv,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, qInt_natCast,
    Fin.sum_univ_eq_sum_range
      (fun j => (((ζ ^ C.d default) ^ (-((n : ℤ) - 2 * (j : ℤ))) : Bˣ) : B)) (n + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inv_zpow, ← zpow_neg]
  congr 2
  push_cast
  ring

end RankOneGeneral

section RankOneField

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] (ζ : kˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- In rank one the Weyl module of highest weight `n` over a field is isomorphic to its dual, by
its invariant pairing, when no Gaussian binomial coefficient `[n choose j]` at `ζ_i` vanishes. -/
noncomputable def weylDualEquiv (h : ∀ j : Fin (n + 1), qBinomial (ζ ^ C.d default) n j ≠ 0) :
    WeylModule C k ζ x ≃ₗ[k] Module.Dual k (WeylModule C k ζ x) :=
  haveI : Module.Finite k (WeylModule C k ζ x) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ x n hx).symm
  LinearMap.linearEquivOfInjective (weylPairing C k ζ x n hx)
    (weylPairing_injective C k ζ x n hx fun j => (h j).isUnit) Subspace.dual_finrank_eq.symm

include hx in
/-- An idempotent endomorphism of a Weyl module of rank one is `0` or the identity. -/
theorem eq_zero_or_eq_id_of_isRepHom_weylModule
    {f : WeylModule C k ζ x →ₗ[k] WeylModule C k ζ x}
    (hf : Hopf.IsRepHom (WeylModule.action C k ζ x) (WeylModule.action C k ζ x) f)
    (h : f ∘ₗ f = f) : f = 0 ∨ f = LinearMap.id := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_isRepHom_weylModule C k ζ x n hx hf
  have h1 := congrArg (fun u => WeylModule.rankOneCoord C k ζ x n hx u 0)
    (LinearMap.congr_fun h (WeylModule.highestWeightVector C k ζ x))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    WeylModule.rankOneCoord_highestWeightVector, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h1
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h1 with h0 | h0
  · left
    rw [h0, zero_smul]
  · right
    rw [h0, one_smul]

variable [Algebra ℚ k]

include hx in
/-- In rank one the Weyl module of highest weight `n` has a dual Weyl filtration when no
Gaussian binomial coefficient `[n choose j]` at `ζ_i` vanishes: it is the dual of a Weyl
module, namely of itself. -/
theorem hasDualWeylFiltration_weylModule_of_unique
    (h : ∀ j : Fin (n + 1), qBinomial (ζ ^ C.d default) n j ≠ 0) :
    HasDualWeylFiltration C k ζ (WeylModule C k ζ x) := by
  have hr : Hopf.IsRepHom (WeylModule.action C k ζ x)
      (Hopf.dualRep (WeylModule.action C k ζ x)) (weylDualEquiv C k ζ x n hx h).toLinearMap :=
    isRepHom_weylPairing C k ζ x n hx
  exact hasFiltration_of_linearEquiv_apply _
    (i := ⟨x, fun i => by rw [Unique.eq_default i, hx]; exact Int.natCast_nonneg n⟩)
    (hr.toLinearEquiv (weylDualEquiv C k ζ x n hx h))

include hx in
/-- In rank one the Weyl module of highest weight `n` is a tilting module when no Gaussian
binomial coefficient `[n choose j]` at `ζ_i` vanishes. -/
theorem isTilting_weylModule_of_unique
    (h : ∀ j : Fin (n + 1), qBinomial (ζ ^ C.d default) n j ≠ 0) :
    IsTilting C k ζ (WeylModule C k ζ x) :=
  ⟨hasWeylFiltration_weylModule C k ζ
      (fun i => by rw [Unique.eq_default i, hx]; exact Int.natCast_nonneg n),
    hasDualWeylFiltration_weylModule_of_unique C k ζ x n hx h⟩

include hx in
/-- In rank one the Weyl module of highest weight `n` is a tilting module when the quantum
factorial `[n]!` at `ζ_i` does not vanish. -/
theorem isTilting_weylModule_of_qFactorial_ne_zero
    (h : qFactorial (ζ ^ C.d default) n ≠ 0) : IsTilting C k ζ (WeylModule C k ζ x) := by
  refine isTilting_weylModule_of_unique C k ζ x n hx fun j hj => h ?_
  rw [← qBinomial_mul_qFactorial (ζ ^ C.d default) (Nat.lt_succ_iff.1 j.isLt), hj, zero_mul]

end RankOneField

end Tilting
