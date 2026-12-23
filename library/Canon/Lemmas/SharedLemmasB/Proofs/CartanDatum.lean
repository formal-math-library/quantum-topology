import Canon.Bridge.Proofs.QuantumLie.SimpleDatum

/-!
# Simple Cartan data and the form on weights

The library has a second structure of Cartan data, `Canon.CartanDatum`, inside its proofs. The
map `QuantumGroup.CartanDatum.toOther` is a bijection between the two. Here the two notions of a
simple datum and the two invariant forms on the weight lattice are compared.

## Main results

* `SharedLemmasB.toOther_bijective`: the two structures of Cartan data are the same.
* `SharedLemmasB.isSimple_iff_toOther`: a datum is simple when it is simple in the other sense and
  some symmetriser is `1`.
* `SharedLemmasB.weightForm_toOther`: the forms on weights agree for simple data; in general they
  differ by the quotient of the least symmetriser and the greatest common divisor
  (`SharedLemmasB.iInf_mul_weightForm`).
-/

open QuantumGroup Matrix

namespace SharedLemmasB

variable {I : Type*}

/-- Every Cartan datum of the one structure comes from exactly one of the other. -/
theorem toOther_bijective :
    Function.Bijective (CartanDatum.toOther : CartanDatum I → Canon.CartanDatum I) := by
  refine ⟨fun C C' h => ?_, fun D => ⟨⟨D.a, D.d, D.a_self, fun i j h => D.a_nonpos h, D.d_pos,
    D.symmetrizable⟩, rfl⟩⟩
  have ha : C.cartan = C'.cartan := congrArg Canon.CartanDatum.a h
  have hd : C.d = C'.d := congrArg Canon.CartanDatum.d h
  cases C
  cases C'
  subst ha hd
  rfl

variable [Fintype I] (C : CartanDatum I)

/-- A datum that is of finite type in the other sense is of finite type. -/
theorem isFiniteType_of_toOther {C : CartanDatum I} (hC : C.toOther.IsFiniteType) :
    C.IsFiniteType := fun β hβ => by
  have h := hC.2 (Finsupp.equivFunOnFinite.symm β) fun h => hβ (by
    rw [← Finsupp.coe_equivFunOnFinite_symm β, h, Finsupp.coe_zero])
  rwa [C.form_toOther_self, Finsupp.coe_equivFunOnFinite_symm] at h

/-- **Simple Cartan data.** A Cartan datum is simple, with short roots of square length two,
exactly when it is simple in the sense of `Canon.CartanDatum.IsSimple`, which leaves the scale of
the symmetrisers free, and some symmetriser is `1`. -/
theorem isSimple_iff_toOther : C.IsSimple ↔ C.toOther.IsSimple ∧ ∃ i, C.d i = 1 := by
  classical
  refine ⟨fun h => ⟨C.isSimple_toOther h, h.2.2⟩, fun ⟨⟨hf, hne, hs⟩, hd⟩ =>
    ⟨isFiniteType_of_toOther hf, ⟨hne, fun S hS h => ?_⟩, hd⟩⟩
  by_contra hne'
  obtain ⟨i, hi, j, hj, hij⟩ := hs S (by simpa using hS) (by simpa using hne')
  exact hij (h i (by simpa using hi) j (by simpa using hj))

variable [hdec : DecidableEq I]

/-- The two invariant forms on the weight lattice of a datum of finite type agree up to scale: the
one is divided by the least symmetriser, the other by the greatest common divisor. -/
theorem iInf_mul_weightForm (hC : C.IsFiniteType) (x y : I → ℤ) :
    ((⨅ i, C.d i : ℕ) : ℚ) * C.weightForm x y =
      C.toOther.symmetriserGcd * C.toOther.weightForm x y := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [Canon.CartanDatum.symmetriserGcd]
  have hm : ((⨅ i, C.d i : ℕ) : ℚ) ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := C.d)
    rw [← hi]
    exact_mod_cast (C.d_pos i).ne'
  have hg : (C.toOther.symmetriserGcd : ℚ) ≠ 0 := by
    exact_mod_cast C.toOther.symmetriserGcd_pos.ne'
  have hD : (C.index : ℚ) ≠ 0 := by exact_mod_cast (C.index_pos hC).ne'
  obtain rfl : hdec = Classical.decEq I := Subsingleton.elim _ _
  let := Classical.decEq I
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (C.isFiniteType_toOther hC).isUnit_dotMatrix
  set B : Matrix I I ℚ := C.cartan.adjugate.map (Int.castRingHom ℚ)
  have hB : C.cartan.map (Int.castRingHom ℚ) * B = (C.index : ℚ) • 1 := by
    rw [← Matrix.map_mul, Matrix.mul_adjugate]
    ext i j
    rcases eq_or_ne i j with rfl | h <;>
      simp [CartanDatum.index, ← Matrix.diagonal_intCast, *]
  have hinv : C.toOther.dotMatrix⁻¹ *ᵥ (fun i => (C.d i : ℚ) * y i) =
      (C.index : ℚ)⁻¹ • B *ᵥ fun i => (y i : ℚ) := by
    have h1 : C.toOther.dotMatrix *ᵥ ((C.index : ℚ)⁻¹ • B *ᵥ fun i => (y i : ℚ)) =
        fun i => (C.d i : ℚ) * y i := by
      rw [C.dotMatrix_toOther, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hB,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hD,
        one_smul]
      funext i
      rw [Matrix.mulVec_diagonal]
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [CartanDatum.weightForm, Canon.CartanDatum.weightForm, mul_div_cancel₀ _ hg]
  simp only [CartanDatum.toOther_d]
  rw [hinv, dotProduct_smul, smul_eq_mul, mul_comm (C.index : ℚ), ← div_div,
    mul_div_assoc', mul_div_cancel₀ _ hm, div_eq_inv_mul, C.scaledWeightForm_eq_sum]
  congr 1
  simp [dotProduct, Matrix.mulVec, B, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- **The invariant form on weights.** For a datum that is simple up to the scale of the
symmetrisers, the two forms on the weight lattice are equal. -/
theorem weightForm_toOther (hC : C.toOther.IsSimple) (x y : I → ℤ) :
    C.weightForm x y = C.toOther.weightForm x y := by
  have hne : Nonempty I := hC.2.1
  have hg := C.toOther.symmetriserGcd_pos
  have hdvd : ∀ i, C.toOther.symmetriserGcd ∣ C.d i := C.toOther.symmetriserGcd_dvd
  obtain ⟨k, hk⟩ : ∃ k, C.d k = C.toOther.symmetriserGcd := by
    by_contra! hne'
    have h1 : ∀ k, C.d k = C.toOther.lacingNumber * C.toOther.symmetriserGcd := fun k =>
      (hC.d_eq_or_eq k).resolve_left (hne' k)
    obtain ⟨i⟩ := hne
    refine hne' i (Nat.dvd_antisymm (Finset.dvd_gcd fun j _ => ?_) (hdvd i))
    rw [CartanDatum.toOther_d, h1 i, h1 j]
  have hm : ⨅ i, C.d i = C.toOther.symmetriserGcd :=
    le_antisymm (hk ▸ ciInf_le (OrderBot.bddBelow _) k)
      (le_ciInf fun i => Nat.le_of_dvd (C.d_pos i) (hdvd i))
  have h := iInf_mul_weightForm C (isFiniteType_of_toOther hC.1) x y
  rw [hm] at h
  exact mul_left_cancel₀ (by exact_mod_cast hg.ne') h

end SharedLemmasB
