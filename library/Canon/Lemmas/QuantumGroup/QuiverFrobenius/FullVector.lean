/-
The vector representation of GL_n and its dual, with the binomials of the whole torus.
-/
import Canon.Lemmas.QuantumGroup.FullForm.MatrixRep
import Canon.Lemmas.QuantumGroup.LusztigRep.Dual
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionVector
import Canon.Lemmas.QuantumGroup.Sl3VectorRestricted

/-!
# The vector representation of Lusztig's quantum group of `GL_n`

The basis vectors of the vector representation and of its dual have integral weights, so the two
extend from the restricted quantum group to Lusztig's quantum group with the binomials of the whole
torus.

* `QuantumGroup.QuiverFrobenius.vectorRep_kBinomial`, `dualVectorRep_kBinomial`: the binomial
  elements of the simple coroots.
* `QuantumGroup.QuiverFrobenius.fullVectorRep`, `fullDualVectorRep`: the extensions.
* `QuantumGroup.QuiverFrobenius.isExchangePair_full`: they keep the invariant pairings and the
  R-matrix.
-/

noncomputable section

open Matrix

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

variable (n : ℕ) (q : ℂˣ)

/-- The value of the binomial elements on the generic vector representation. -/
theorem genericVectorRep_kBinom (p : Fin (n - 1)) (c : ℤ) (t : ℕ) :
    genericVectorRep n (kBinom (genericParameter ℚ ^ (gl n).cartan.d p)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum ((gl n).latticeDatum.root p))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum (-(gl n).latticeDatum.root p))
        c t) =
      (diagonal fun a => qBinomialInt (laurentUnit ℤ ℚ ^ (gl n).cartan.d p)
        ((gl n).coroot p (Pi.single a 1) + c) t).map
          (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  have h := Sl3Vector.kBinom_diagonal (v := genericParameter ℚ)
    (fun n hn => genericParameter_pow_ne_one ℚ hn)
    (fun a : Fin n => (gl n).coroot p (Pi.single a 1)) c t
  rw [map_kBinom, genericVectorRep_K, genericVectorRep_K, map_kMat, map_kMat, map_laurentUnit,
    latticeDatum_gl_root, cartan_d_gl, pow_one, pow_one, diagonal_map (map_zero _)]
  refine h.trans (congrArg diagonal (funext fun a => ?_))
  exact ((map_qBinomialInt _ _ _ _).trans (by rw [map_laurentUnit])).symm

/-- The binomial elements act on the basis vectors by the quantum binomials of the weights. -/
theorem vectorRep_kBinomial (p : Fin (n - 1)) (c : ℤ) (t : ℕ) :
    vectorRep n q (RestrictedUq.kBinomial (gl n).latticeDatum ℂ q p c t) =
      diagonal fun a =>
        qBinomialInt (q ^ (gl n).cartan.d p) ((gl n).coroot p (Pi.single a 1) + c) t := by
  let := specializationAlgebra ℂ q
  refine (RestrictedUq.matrixRep_one_tmul _ (genericVectorRep n) _ _ _ ℂ q
    ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) (gl n).latticeDatum ℤ p
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl ((gl n).cartan.d_pos p).ne') c t⟩ _
    (genericVectorRep_kBinom n p c t)).trans ?_
  rw [diagonal_map (map_zero _)]
  refine congrArg diagonal (funext fun a => ?_)
  rw [map_qBinomialInt, map_pow, map_specialization_laurentUnit ℂ q]

/-- The binomial elements act on a covector by the opposite of its weight. -/
theorem dualVectorRep_kBinomial (p : Fin (n - 1)) (c : ℤ) (t : ℕ) :
    dualVectorRep n q (RestrictedUq.kBinomial (gl n).latticeDatum ℂ q p c t) =
      diagonal fun a => qBinomialInt (q ^ (gl n).cartan.d p)
        (-(gl n).coroot p (Pi.single a 1) + c) t := by
  have hS : HopfAlgebra.antipode ℂ (RestrictedUq.kBinomial (gl n).latticeDatum ℂ q p c t) =
      ((-1 : ℤ) ^ t) • RestrictedUq.kBinomial (gl n).latticeDatum ℂ q p ((t : ℤ) - 1 - c) t :=
    MulOpposite.op_injective
      ((RestrictedUq.antipodeHom_eq_antipode (gl n).latticeDatum ℂ q _).symm.trans
        (RestrictedUq.antipodeHom_kBinomial (gl n).latticeDatum ℂ q p c t))
  ext i j
  rw [dualVectorRep_apply, hS, map_zsmul, vectorRep_kBinomial]
  rcases eq_or_ne i j with rfl | hij
  · have e : (gl n).coroot p (Pi.single i 1) + ((t : ℤ) - 1 - c) =
        (t : ℤ) - 1 - (-(gl n).coroot p (Pi.single i 1) + c) := by ring
    simp only [Matrix.smul_apply, diagonal_apply_eq]
    rw [e, qBinomialInt_sub_one_sub, zsmul_eq_mul]
    push_cast
    rw [← mul_assoc ((-1 : ℂ) ^ t), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_comm,
      ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm]

variable {n} in
theorem gl_root (p : Fin (n - 1)) :
    (gl n).root p = Pi.single (lowIdx p) 1 - Pi.single (highIdx p) 1 := by
  simp [gl, lowIdx, highIdx]

/-- The vector representation extends to the binomials of the whole torus. -/
theorem exists_fullVectorRep :
    ∃ Φ : LusztigUq (gl n).latticeDatum q →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      (∀ u, Φ (LusztigUq.ofRestricted _ q u) = vectorRep n q u) ∧ ∀ μ t,
        Φ (LusztigUq.binom _ q μ t) = diagonal fun a => qBinomialInt q (μ (Pi.single a 1)) t := by
  refine LusztigUq.exists_matrixRep (vectorRep n q) _ (vectorRep_K q) (vectorRep_kBinomial n q)
    (fun p r a b h => ?_) fun p r a b h => ?_
  · rw [vectorRep_E] at h
    match r with
    | 0 =>
      obtain rfl : a = b := by_contra fun h' => h (one_apply_ne h')
      rw [zero_smul, add_zero]
    | 1 =>
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h' => h (single_apply_of_ne _ _ _ _ _ h')
      rw [one_smul, gl_root, add_sub_cancel]
    | _ + 2 => exact absurd rfl h
  · rw [vectorRep_F] at h
    match r with
    | 0 =>
      obtain rfl : a = b := by_contra fun h' => h (one_apply_ne h')
      rw [zero_smul, sub_zero]
    | 1 =>
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h' => h (single_apply_of_ne _ _ _ _ _ h')
      rw [one_smul, gl_root, sub_sub_cancel]
    | _ + 2 => exact absurd rfl h

/-- The dual of the vector representation extends to the binomials of the whole torus. -/
theorem exists_fullDualVectorRep :
    ∃ Φ : LusztigUq (gl n).latticeDatum q →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      (∀ u, Φ (LusztigUq.ofRestricted _ q u) = dualVectorRep n q u) ∧ ∀ μ t,
        Φ (LusztigUq.binom _ q μ t) = diagonal fun a => qBinomialInt q (-μ (Pi.single a 1)) t := by
  simp only [← map_neg]
  refine LusztigUq.exists_matrixRep (dualVectorRep n q) (fun a => -Pi.single a 1) (fun μ => ?_)
    (fun p c t => ?_) (fun p r a b h => ?_) fun p r a b h => ?_
  · simp only [dualVectorRep_K, kMat, map_neg, AddMonoidHom.neg_apply]
  · simp only [dualVectorRep_kBinomial, map_neg]
  · rw [dualVectorRep_E] at h
    match r with
    | 0 =>
      obtain rfl : a = b := by_contra fun h' => h (one_apply_ne h')
      rw [zero_smul, add_zero]
    | 1 =>
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h' => h (single_apply_of_ne _ _ _ _ _ h')
      rw [one_smul, gl_root]
      abel
    | _ + 2 => exact absurd rfl h
  · rw [dualVectorRep_F] at h
    match r with
    | 0 =>
      obtain rfl : a = b := by_contra fun h' => h (one_apply_ne h')
      rw [zero_smul, sub_zero]
    | 1 =>
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h' => h (single_apply_of_ne _ _ _ _ _ h')
      rw [one_smul, gl_root]
      abel
    | _ + 2 => exact absurd rfl h

/-- The conditions of an exchange pair can be checked on generators. -/
theorem IsExchangePair.of_adjoin {H : Type*} [Ring H] [Bialgebra ℂ H] {n : ℕ} {q : ℂˣ}
    {ρ σ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ} {s : Set H} (hs : Algebra.adjoin ℂ s = ⊤)
    (h₁ : ∀ h ∈ s, pairVec n ᵥ* kronRep ρ σ h = Coalgebra.counit (R := ℂ) h • pairVec n)
    (h₂ : ∀ h ∈ s, kronRep σ ρ h *ᵥ pairVec n = Coalgebra.counit (R := ℂ) h • pairVec n)
    (h₃ : ∀ h ∈ s, glRMatrix q n * ((kronRep ρ ρ h).submatrix Prod.swap Prod.swap)ᵀ =
      (kronRep ρ ρ h)ᵀ * glRMatrix q n) : IsExchangePair q ρ σ where
  pairing h := by
    induction (hs ▸ Algebra.mem_top : h ∈ Algebra.adjoin ℂ s) using Algebra.adjoin_induction with
    | mem h hh => exact h₁ h hh
    | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, vecMul_smul]
    | add g h _ _ hg hh => rw [map_add, vecMul_add, hg, hh, map_add, add_smul]
    | mul g h _ _ hg hh =>
      rw [map_mul, ← vecMul_vecMul, hg, smul_vecMul, hh, smul_smul, Bialgebra.counit_mul]
  copairing h := by
    induction (hs ▸ Algebra.mem_top : h ∈ Algebra.adjoin ℂ s) using Algebra.adjoin_induction with
    | mem h hh => exact h₂ h hh
    | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
    | add g h _ _ hg hh => rw [map_add, add_mulVec, hg, hh, map_add, add_smul]
    | mul g h _ _ hg hh =>
      rw [map_mul, ← mulVec_mulVec, hh, mulVec_smul, hg, smul_smul, Bialgebra.counit_mul, mul_comm]
  intertwines h := by
    rw [← Equiv.coe_prodComm]
    induction (hs ▸ Algebra.mem_top : h ∈ Algebra.adjoin ℂ s) using Algebra.adjoin_induction with
    | mem h hh => exact h₃ h hh
    | algebraMap c =>
      simp [Algebra.algebraMap_eq_smul_one, -Equiv.coe_prodComm, Matrix.submatrix_smul]
    | add g h _ _ hg hh =>
      rw [map_add, submatrix_add, Pi.add_apply, Pi.add_apply, transpose_add, Matrix.mul_add, hg, hh,
        transpose_add, Matrix.add_mul]
    | mul g h _ _ hg hh =>
      rw [map_mul, ← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin n) (Fin n)) _, transpose_mul,
        ← mul_assoc, hh, mul_assoc, hg, ← mul_assoc, ← transpose_mul]

/-- The extension of the vector representation to the binomials of the whole torus. -/
def fullVectorRep : LusztigUq (gl n).latticeDatum q →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (exists_fullVectorRep n q).choose

/-- The extension of the dual of the vector representation to the binomials of the whole torus. -/
def fullDualVectorRep : LusztigUq (gl n).latticeDatum q →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (exists_fullDualVectorRep n q).choose

theorem fullVectorRep_ofRestricted (u) :
    fullVectorRep n q (LusztigUq.ofRestricted _ q u) = vectorRep n q u :=
  (exists_fullVectorRep n q).choose_spec.1 u

theorem fullDualVectorRep_ofRestricted (u) :
    fullDualVectorRep n q (LusztigUq.ofRestricted _ q u) = dualVectorRep n q u :=
  (exists_fullDualVectorRep n q).choose_spec.1 u

theorem fullVectorRep_binom (μ t) : fullVectorRep n q (LusztigUq.binom _ q μ t) =
    diagonal fun a => qBinomialInt q (μ (Pi.single a 1)) t :=
  (exists_fullVectorRep n q).choose_spec.2 μ t

theorem fullDualVectorRep_binom (μ t) : fullDualVectorRep n q (LusztigUq.binom _ q μ t) =
    diagonal fun a => qBinomialInt q (-μ (Pi.single a 1)) t :=
  (exists_fullDualVectorRep n q).choose_spec.2 μ t

/-- The extended representations keep the pairings and the R-matrix. -/
theorem isExchangePair_full : IsExchangePair q (fullVectorRep n q) (fullDualVectorRep n q) := by
  have hV := fullVectorRep_ofRestricted n q
  have hV' := fullDualVectorRep_ofRestricted n q
  have hK := fun μ => (congrArg (fullVectorRep n q) (LusztigUq.ofRestricted_K _ q μ)).symm.trans
    ((hV _).trans (vectorRep_K q μ))
  have hK' := fun μ => (congrArg (fullDualVectorRep n q)
    (LusztigUq.ofRestricted_K _ q μ)).symm.trans ((hV' _).trans (dualVectorRep_K q μ))
  have hε : ∀ μ t (x : Fin n × Fin n) (m : ℤ), (x.1 = x.2 → m = 0) →
      pairVec n x * qBinomialInt q m t = Coalgebra.counit (R := ℂ)
        (LusztigUq.binom (gl n).latticeDatum q μ t) * pairVec n x := fun μ t x m hm => by
    rw [LusztigUq.counit_binom, pairVec]
    by_cases h : x.1 = x.2
    · rw [hm h, qBinomialInt_zero, mul_comm]
    · rw [if_neg h, zero_mul, mul_zero]
  refine .of_adjoin (LusztigUq.adjoin_range_ofRestricted_union (gl n).latticeDatum q) ?_ ?_ ?_
  · rintro _ (⟨u, rfl⟩ | ⟨μ, t, rfl⟩)
    · rw [kronRep_apply_map _ hV hV', CoalgHomClass.counit_comp_apply]
      exact pairVec_vecMul q u
    · rw [LusztigUq.kronRep_binom (hK μ) (hK' (-μ)) (fullVectorRep_binom n q μ)
        (fullDualVectorRep_binom n q μ)]
      funext x
      rw [vecMul_diagonal]
      exact hε μ t x _ fun h => by rw [h]; exact add_neg_cancel _
  · rintro _ (⟨u, rfl⟩ | ⟨μ, t, rfl⟩)
    · rw [kronRep_apply_map _ hV' hV, CoalgHomClass.counit_comp_apply]
      exact kronRep_mulVec_pairVec q u
    · rw [LusztigUq.kronRep_binom (hK' μ) (hK (-μ)) (fullDualVectorRep_binom n q μ)
        (fullVectorRep_binom n q μ)]
      funext x
      rw [mulVec_diagonal, mul_comm]
      exact hε μ t x _ fun h => by rw [h]; exact neg_add_cancel _
  · rintro _ (⟨u, rfl⟩ | ⟨μ, t, rfl⟩)
    · rw [kronRep_apply_map _ hV hV]
      exact glRMatrix_intertwines q u
    · rw [LusztigUq.kronRep_binom (hK μ) (hK (-μ)) (fullVectorRep_binom n q μ)
        (fullVectorRep_binom n q μ)]
      refine glRMatrix_intertwines_of_entries q _ fun i j a b => ?_
      simp only [diagonal_apply, glRDiag, glROff]
      grind

end QuantumGroup.QuiverFrobenius

end
