/-
Non-degeneracy of the test polynomials by the symmetry of the eigenvalues of the relator.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.Witness
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.UnitaryDense
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The test polynomials are not identically zero

Along the family the coefficients of the characteristic polynomial of the relator are coordinates,
so the eigenvalues are symmetric variables of product one.  The permutations of the variables
permute the products of opposite entries of any further word in an eigenframe transitively, so
one of them can vanish only if all do, and not all do.

## Main results

* `LowDimensionalTopology.SUnKernel.pairDet_genTuple_ne_zero`: the test polynomial of an element outside the
  powers of the relator is non-zero.
-/

open Matrix Polynomial Port.SurfaceWord

noncomputable section

namespace LowDimensionalTopology.SUnKernel

section MidCoeff

variable {R S : Type*} [CommRing R] [CommRing S] {l : ℕ}

/-- The middle coefficients of the polynomial with given roots. -/
def midCoeff (r : Fin (l + 1) → R) : Fin l → R :=
  fun j => (∏ i, (Polynomial.X - Polynomial.C (r i))).coeff ((j : ℕ) + 1)

/-- The middle coefficients commute with maps of rings. -/
theorem map_midCoeff (f : R →+* S) (r : Fin (l + 1) → R) :
    f ∘ midCoeff r = midCoeff (f ∘ r) := by
  funext j
  simp [midCoeff, ← Polynomial.coeff_map, Polynomial.map_prod]

/-- The middle coefficients are symmetric. -/
theorem midCoeff_comp_perm (r : Fin (l + 1) → R) (σ : Equiv.Perm (Fin (l + 1))) :
    midCoeff (r ∘ σ) = midCoeff r := by
  funext j
  exact congrArg (fun P : R[X] => P.coeff ((j : ℕ) + 1))
    (Equiv.prod_comp σ fun i => Polynomial.X - Polynomial.C (r i))

/-- The constant coefficient of the polynomial with given roots. -/
theorem coeff_zero_prod_X_sub_C (r : Fin (l + 1) → R) :
    (∏ i, (Polynomial.X - Polynomial.C (r i))).coeff 0 = (-1) ^ (l + 1) * ∏ i, r i := by
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, Finset.prod_neg]

end MidCoeff

section

variable {l p : ℕ} {F : Type*} [Field F] {v : FamilyVar l p → F}

/-- The constant coefficient of the characteristic polynomial of the relator. -/
theorem coeff_zero_charpoly_famRelator (h : IsRegular v) (w : Fin l → F) :
    (famRelator h w).charpoly.coeff 0 = (-1) ^ (l + 1) := by
  have := Matrix.det_eq_sign_charpoly_coeff (famRelator h w)
  rw [det_famRelator, Fintype.card_fin] at this
  calc (famRelator h w).charpoly.coeff 0
      = ((-1 : F) ^ (l + 1) * (-1) ^ (l + 1)) * (famRelator h w).charpoly.coeff 0 := by
        rw [← mul_pow]; norm_num
    _ = (-1) ^ (l + 1) := by rw [mul_assoc, ← this, mul_one]

/-- The characteristic polynomial of the relator has given roots of product one exactly when the
last column solves a linear system. -/
theorem charpoly_famRelator_eq_iff (h : IsRegular v) (w : Fin l → F) (r : Fin (l + 1) → F) :
    (famRelator h w).charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i)) ↔
      famMatrix h *ᵥ w = famConst h - midCoeff r ∧ ∏ i, r i = 1 := by
  constructor
  · intro e
    refine ⟨funext fun j => ?_, ?_⟩
    · have := coeff_charpoly_famRelator h w j
      rw [e] at this
      rw [Pi.sub_apply, midCoeff, this, sub_sub_cancel]
    · have := coeff_zero_charpoly_famRelator h w
      rw [e, coeff_zero_prod_X_sub_C] at this
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (this.trans (mul_one _).symm)
  · rintro ⟨hw, hr⟩
    have hd : (famRelator h w).charpoly.natDegree = l + 1 := by
      rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hm : (∏ i, (Polynomial.X - Polynomial.C (r i))).Monic :=
      monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hd' : (∏ i, (Polynomial.X - Polynomial.C (r i))).natDegree = l + 1 := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp
    ext (_ | j)
    · rw [coeff_zero_charpoly_famRelator, coeff_zero_prod_X_sub_C, hr, mul_one]
    · rcases lt_trichotomy j l with hj | rfl | hj
      · rw [coeff_charpoly_famRelator h w ⟨j, hj⟩, hw, Pi.sub_apply, sub_sub_cancel]
        rfl
      · calc _ = (famRelator h w).charpoly.leadingCoeff := by rw [leadingCoeff, hd]
          _ = (∏ i, (Polynomial.X - Polynomial.C (r i))).leadingCoeff := by
            rw [(charpoly_monic _).leadingCoeff, hm.leadingCoeff]
          _ = _ := by rw [leadingCoeff, hd']
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- A monic polynomial over an algebraically closed field is the product over its roots. -/
theorem exists_eq_prod_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {P : K[X]}
    (hP : P.Monic) (hd : P.natDegree = n) :
    ∃ r : Fin n → K, P = ∏ i, (Polynomial.X - Polynomial.C (r i)) := by
  have hc : P.roots.toList.length = n := by
    rw [Multiset.length_toList, ← hd]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  refine ⟨fun i => P.roots.toList.get (i.cast hc.symm), ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP, ← Multiset.coe_toList P.roots]
  subst hc
  rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get P.roots.toList, List.map_ofFn]
  rfl

end

section Frame

variable {L : Type*} [Field L] {n : Type*} [Fintype n] [DecidableEq n] {C A : Matrix n n L}
  {μ : n → L}

/-- A matrix with distinct roots of its characteristic polynomial has an eigenframe. -/
theorem exists_frame (hμ : Function.Injective μ)
    (hC : C.charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i))) :
    ∃ S : Matrix n n L, IsUnit S.det ∧ C * S = S * diagonal μ := by
  have hev : ∀ i, ∃ s, s ≠ 0 ∧ C *ᵥ s = μ i • s := by
    intro i
    have h0 : (Matrix.scalar n (μ i) - C).det = 0 := by
      rw [← Matrix.eval_charpoly, hC, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨s, hs, he⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine ⟨s, hs, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at he
    rw [← he]
    ext a
    simp [Matrix.scalar_apply, mulVec_diagonal]
  choose s hs0 hs using hev
  refine ⟨Matrix.of fun a i => s i a, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    exact Module.End.eigenvectors_linearIndependent' (Matrix.toLin' C) μ hμ s fun i =>
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hs i), hs0 i⟩
  · ext a i
    rw [mul_diagonal]
    simpa [mulVec, dotProduct, mul_apply, mul_comm] using congrFun (hs i) a

/-- An automorphism of the scalars that fixes two matrices and permutes the eigenvalues of the
first permutes, up to the automorphism, the products of opposite entries of the second in an
eigenframe. -/
theorem prod_eq_zero_of_perm {S : Matrix n n L} (hS : IsUnit S.det)
    (hCS : C * S = S * diagonal μ) (hμ : Function.Injective μ) (t : L →+* L) {σ : Equiv.Perm n}
    (hC : C.map t = C) (hA : A.map t = A) (htμ : t ∘ μ = μ ∘ σ) {i j : n}
    (hz : (S⁻¹ * A * S) (σ i) (σ j) * (S⁻¹ * A * S) (σ j) (σ i) = 0) :
    (S⁻¹ * A * S) i j * (S⁻¹ * A * S) j i = 0 := by
  set a' := S⁻¹ * A * S with ha'
  set M := S⁻¹ * S.map t with hM
  have hSM : S.map t = S * M := by rw [hM, ← mul_assoc, mul_nonsing_inv _ hS, one_mul]
  have hMdiag : diagonal μ * M = M * diagonal (μ ∘ σ) := by
    have e := congrArg (fun N => N.map t) hCS
    simp only [Matrix.map_mul, hC, diagonal_map (map_zero t)] at e
    have e' : diagonal μ = S⁻¹ * C * S := by
      rw [mul_assoc, hCS, ← mul_assoc, nonsing_inv_mul _ hS, one_mul]
    rw [e', mul_assoc _ S, ← hSM, mul_assoc, e, hM, mul_assoc, ← htμ]
    rfl
  have hM0 : ∀ a b, a ≠ σ b → M a b = 0 := by
    intro a b hab
    have e := congrFun (congrFun hMdiag a) b
    rw [diagonal_mul, mul_diagonal, mul_comm (M a b)] at e
    by_contra hne'
    exact hab (hμ (mul_right_cancel₀ hne' e))
  have hMne : ∀ b, M (σ b) b ≠ 0 := by
    intro b hb
    have hd : M.det ≠ 0 := by
      rw [hM, det_mul]
      exact mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ hS).ne_zero
        ((RingHom.map_det t S) ▸ (map_ne_zero t).2 hS.ne_zero)
    refine hd (det_eq_zero_of_column_eq_zero b fun a => ?_)
    by_cases ha : a = σ b
    · rw [ha, hb]
    · exact hM0 a b ha
  have hconj : a' * M = M * a'.map t := by
    have e0 : A * S = S * a' := by
      rw [ha', ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ hS, one_mul]
    have e := congrArg (fun N => N.map t) e0
    simp only [Matrix.map_mul, hA] at e
    rw [hSM, ← mul_assoc, e0, mul_assoc, mul_assoc] at e
    have := congrArg (fun N => S⁻¹ * N) e
    simpa only [← mul_assoc, nonsing_inv_mul _ hS, one_mul] using this
  have hij : ∀ a b, a' (σ a) (σ b) * M (σ b) b = M (σ a) a * t (a' a b) := by
    intro a b
    have e := congrFun (congrFun hconj (σ a)) b
    rw [mul_apply, mul_apply, Finset.sum_eq_single (σ b), Finset.sum_eq_single a] at e
    · simpa using e
    · intro c _ hc
      rw [hM0 _ _ (fun e' => hc (σ.injective e'.symm)), zero_mul]
    · simp
    · intro c _ hc
      rw [hM0 _ _ hc, mul_zero]
    · simp
  have hz' : t (a' i j * a' j i) * (M (σ i) i * M (σ j) j) = 0 := by
    rw [map_mul, show t (a' i j) * t (a' j i) * (M (σ i) i * M (σ j) j) =
      (M (σ i) i * t (a' i j)) * (M (σ j) j * t (a' j i)) by ring, ← hij, ← hij,
      show a' (σ i) (σ j) * M (σ j) j * (a' (σ j) (σ i) * M (σ i) i) =
        a' (σ i) (σ j) * a' (σ j) (σ i) * (M (σ j) j * M (σ i) i) by ring, hz, zero_mul]
  rcases mul_eq_zero.1 hz' with e | e
  · exact (map_eq_zero t).1 e
  · exact absurd e (mul_ne_zero (hMne i) (hMne j))

end Frame

/-- A difference of two equal powers of variables determines the variables. -/
theorem eq_of_X_pow_sub_X_pow_eq {σ R : Type*} [CommRing R] [CharZero R] {N : ℕ} (hN : 0 < N)
    {i j a b : σ} (hij : i ≠ j)
    (e : (MvPolynomial.X i ^ N - MvPolynomial.X j ^ N : MvPolynomial σ R) =
      MvPolynomial.X a ^ N - MvPolynomial.X b ^ N) : i = a ∧ j = b := by
  classical
  have hs : ∀ i j : σ, Finsupp.single i N = Finsupp.single j N ↔ i = j := fun i j =>
    Finsupp.single_left_inj hN.ne'
  have e1 := congrArg (MvPolynomial.coeff (Finsupp.single i N)) e
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, hs, if_neg hij.symm, if_true,
    sub_zero] at e1
  have hia : a = i := by
    by_contra hne
    rw [if_neg hne] at e1
    split_ifs at e1 <;> norm_num at e1
  subst hia
  refine ⟨rfl, ?_⟩
  have e2 := congrArg (MvPolynomial.coeff (Finsupp.single j N)) e
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, hs, if_neg hij, if_true,
    zero_sub] at e2
  by_contra hne
  rw [if_neg (Ne.symm hne)] at e2
  norm_num at e2

section Torus

variable (l : ℕ) (F : Type*) [Field F]

/-- The product of the variables. -/
def prodVar : MvPolynomial (Fin (l + 1)) F :=
  ∏ i, MvPolynomial.X i

/-- Laurent polynomials in the variables: their product inverted. -/
abbrev TorusRing : Type _ :=
  Localization.Away (prodVar l F)

/-- The constants. -/
def torusConst : F →+* TorusRing l F :=
  (algebraMap (MvPolynomial (Fin (l + 1)) F) (TorusRing l F)).comp MvPolynomial.C

/-- The symmetric eigenvalues of product one. -/
def torusEigen (i : Fin (l + 1)) : TorusRing l F :=
  algebraMap (MvPolynomial (Fin (l + 1)) F) (TorusRing l F) (MvPolynomial.X i ^ (l + 1)) *
    IsLocalization.Away.invSelf (prodVar l F)

/-- The product of the eigenvalues is one. -/
theorem prod_torusEigen : ∏ i, torusEigen l F i = 1 := by
  rw [show (1 : TorusRing l F) = (algebraMap (MvPolynomial (Fin (l + 1)) F) (TorusRing l F)
    (prodVar l F) * IsLocalization.Away.invSelf (prodVar l F)) ^ (l + 1) by
      rw [IsLocalization.Away.mul_invSelf, one_pow]]
  simp [torusEigen, Finset.prod_mul_distrib, mul_pow, prodVar, Finset.prod_pow]

/-- An eigenvalue times the product of the variables. -/
theorem torusEigen_mul (i : Fin (l + 1)) :
    torusEigen l F i * algebraMap (MvPolynomial (Fin (l + 1)) F) (TorusRing l F) (prodVar l F) =
      algebraMap (MvPolynomial (Fin (l + 1)) F) (TorusRing l F) (MvPolynomial.X i ^ (l + 1)) := by
  rw [torusEigen, mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
    IsLocalization.Away.mul_invSelf, mul_one]

end Torus

section Generic

variable {l p : ℕ} {F : Type*} [Field F] {v : FamilyVar l p → F}

/-- The last column at which the relator has the symmetric eigenvalues. -/
def torusCol (h : IsRegular v) : Fin l → TorusRing l F :=
  (famMatrix h)⁻¹.map (torusConst l F) *ᵥ
    (torusConst l F ∘ famConst h - midCoeff (torusEigen l F))

/-- At every point of the torus the member at the column has the values of the eigenvalues. -/
theorem charpoly_at_torusCol (h : IsRegular v) (hT : IsUnit (famMatrix h).det) {K : Type*}
    [Field K] {φ : TorusRing l F →+* K} {j : F →+* K} (hj : φ.comp (torusConst l F) = j) :
    (famRelator (h.map j) (φ ∘ torusCol h)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (φ (torusEigen l F i))) := by
  obtain ⟨hm, hc⟩ := map_famMatrix h j
  refine (charpoly_famRelator_eq_iff _ _ (φ ∘ torusEigen l F)).2 ⟨?_, ?_⟩
  · have hφw : φ ∘ torusCol h =
        (famMatrix h)⁻¹.map j *ᵥ (j ∘ famConst h - midCoeff (φ ∘ torusEigen l F)) := by
      funext a
      rw [Function.comp_apply, torusCol, RingHom.map_mulVec, Matrix.map_map, ← RingHom.coe_comp,
        hj, ← map_midCoeff, ← hj]
      congr 2
      funext b
      simp
    rw [hφw, hc, ← hm, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv _ hT,
      Matrix.map_one _ (map_zero j) (map_one j), one_mulVec]
  · simp [← map_prod, prod_torusEigen]

/-- Every value of the last column is taken at a point of the torus. -/
theorem exists_point_torusCol (h : IsRegular v) (hT : IsUnit (famMatrix h).det) (w₀ : Fin l → F) :
    ∃ φ : TorusRing l F →+* AlgebraicClosure F,
      φ.comp (torusConst l F) = algebraMap F (AlgebraicClosure F) ∧
        φ ∘ torusCol h = algebraMap F (AlgebraicClosure F) ∘ w₀ := by
  set j := algebraMap F (AlgebraicClosure F)
  obtain ⟨r, hr⟩ := exists_eq_prod_X_sub_C (charpoly_monic (famRelator (h.map j) (j ∘ w₀)))
    (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin])
  obtain ⟨hr1, hr2⟩ := (charpoly_famRelator_eq_iff (h.map j) (j ∘ w₀) r).1 hr
  rw [Fin.prod_univ_castSucc] at hr2
  choose z hz using fun i : Fin l => IsAlgClosed.exists_pow_nat_eq (r i.castSucc) l.succ_pos
  set Z : Fin (l + 1) → AlgebraicClosure F :=
    Fin.snoc (α := fun _ => AlgebraicClosure F) z (∏ i, z i)⁻¹
  have hz0 : ∏ i, z i ≠ 0 := by
    intro e
    have : ∏ i : Fin l, r i.castSucc = 0 := by
      simp only [← hz, Finset.prod_pow, e, zero_pow l.succ_ne_zero]
    rw [this, zero_mul] at hr2
    exact zero_ne_one hr2
  have hZprod : ∏ i, Z i = 1 := by
    simp [Z, Fin.prod_univ_castSucc, mul_inv_cancel₀ hz0]
  have hZpow : ∀ i, Z i ^ (l + 1) = r i := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Z, Fin.snoc_last, inv_pow, ← Finset.prod_pow, hz]
      exact inv_eq_of_mul_eq_one_right hr2
    | cast i => simp [Z, hz]
  have heval : MvPolynomial.eval₂Hom j Z (prodVar l F) = 1 := by
    rw [prodVar, map_prod]
    simpa using hZprod
  let φ : TorusRing l F →+* AlgebraicClosure F :=
    IsLocalization.Away.lift (prodVar l F) (g := MvPolynomial.eval₂Hom j Z)
      (heval ▸ isUnit_one)
  have hφA : ∀ a, φ (algebraMap (MvPolynomial (Fin (l + 1)) F) (TorusRing l F) a) =
      MvPolynomial.eval₂Hom j Z a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hφ : φ.comp (torusConst l F) = j := RingHom.ext fun a => (hφA _).trans (by simp)
  refine ⟨φ, hφ, ?_⟩
  have hφΛ : φ ∘ torusEigen l F = r := by
    funext i
    have e := congrArg φ (torusEigen_mul l F i)
    rw [map_mul, hφA, hφA, heval, mul_one] at e
    simpa [hZpow] using e
  have hdet : (famMatrix (h.map j)).det ≠ 0 := by
    rw [← (map_famMatrix h j).1]
    exact (RingHom.map_det j (famMatrix h)) ▸ (map_ne_zero j).2 hT.ne_zero
  refine Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit) ?_
  have := ((charpoly_famRelator_eq_iff (h.map j) (φ ∘ torusCol h) (φ ∘ torusEigen l F)).1
    (charpoly_at_torusCol h hT hφ)).1
  rw [this, hφΛ, hr1]

variable [CharZero F]

/-- A polynomial in the last column vanishes at the symmetric column only if it is zero. -/
theorem eq_zero_of_eval_torusCol (h : IsRegular v) (hT : IsUnit (famMatrix h).det)
    {q : MvPolynomial (Fin l) F}
    (hq : MvPolynomial.eval₂Hom (torusConst l F) (torusCol h) q = 0) : q = 0 := by
  refine MvPolynomial.funext fun w₀ => ?_
  rw [map_zero]
  obtain ⟨φ, hφ, hw⟩ := exists_point_torusCol h hT w₀
  have e := congrArg φ hq
  rw [map_zero, MvPolynomial.map_eval₂Hom, hφ,
    show (fun i => φ (torusCol h i)) = algebraMap F (AlgebraicClosure F) ∘ w₀ from hw] at e
  refine (algebraMap F (AlgebraicClosure F)).injective ?_
  rw [map_zero, ← e, MvPolynomial.eval, MvPolynomial.map_eval₂Hom, RingHom.comp_id]
  rfl

/-- At a parameter where the coefficients are coordinates, some member over an extension has a
non-zero Gram determinant at a word whose squared bracket does not vanish on the family. -/
theorem exists_pairDet_ne_zero (h : IsRegular v) (hT : IsUnit (famMatrix h).det)
    {x : FreeGroup (Fin (p + 1) × Fin 2)}
    (hq : commTrace
        (adjWord (familyTuple (MvPolynomial.C ∘ v) MvPolynomial.X) (orientableWord (p + 1)))
        (adjWord (familyTuple (MvPolynomial.C ∘ v) MvPolynomial.X) x) ≠
      (0 : MvPolynomial (Fin l) F))
    {k : ℕ} (hk : 0 < k) :
    ∃ (f : F →+* FractionRing (MvPolynomial (Fin (l + 1)) F))
      (w : Fin l → FractionRing (MvPolynomial (Fin (l + 1)) F)),
      pairDet k (adjWord (familyTuple (f ∘ v) w) (orientableWord (p + 1)))
        (adjWord (familyTuple (f ∘ v) w) x) ≠ 0 := by
  set A₁ := algebraMap (MvPolynomial (Fin (l + 1)) F) (TorusRing l F) with hA₁
  set A₂ := algebraMap (MvPolynomial (Fin (l + 1)) F)
    (FractionRing (MvPolynomial (Fin (l + 1)) F)) with hA₂
  have hinjA₂ : Function.Injective A₂ := IsFractionRing.injective _ _
  have hu2 : A₂ (prodVar l F) ≠ 0 :=
    (map_ne_zero_iff A₂ hinjA₂).2 (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)
  let g : TorusRing l F →+* FractionRing (MvPolynomial (Fin (l + 1)) F) :=
    IsLocalization.Away.lift (prodVar l F) (g := A₂) hu2.isUnit
  have hgA : ∀ a, g (A₁ a) = A₂ a := fun a => IsLocalization.Away.lift_eq _ hu2.isUnit a
  have hg : Function.Injective g := by
    refine (IsLocalization.lift_injective_iff _).2 fun a b => ⟨fun e => ?_, fun e => ?_⟩
    · simpa only [← hA₂, ← hgA, hA₁] using congrArg g e
    · rw [hinjA₂ e]
  set f := A₂.comp MvPolynomial.C
  set μ := g ∘ torusEigen l F
  set w := g ∘ torusCol h
  have hgfl : g.comp (torusConst l F) = f := RingHom.ext fun c => hgA _
  set hL := h.map f
  set C := famRelator hL w
  have hchar : C.charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i)) :=
    charpoly_at_torusCol h hT hgfl
  set Z := familyTuple (f ∘ v) w
  obtain ⟨c, hc, hCsmul⟩ := exists_adjWord_eq_smul_units (famUnits hL w) (orientableWord (p + 1))
  change adjWord Z _ = c • C at hCsmul
  refine ⟨f, w, ?_⟩
  change pairDet k (adjWord Z _) (adjWord Z x) ≠ 0
  rw [hCsmul, ← one_smul (FractionRing (MvPolynomial (Fin (l + 1)) F)) (adjWord Z x),
    pairDet_smul_ne_zero_iff hc one_ne_zero]
  set A := adjWord Z x
  have hμ : ∀ i, μ i * A₂ (prodVar l F) = A₂ (MvPolynomial.X i ^ (l + 1)) := fun i => by
    rw [← hgA, ← hgA, show μ i = g (torusEigen l F i) from rfl, ← map_mul]
    exact congrArg g (torusEigen_mul l F i)
  have hdiff : ∀ i j a b, i ≠ j → μ i ^ k - μ j ^ k = μ a ^ k - μ b ^ k → i = a ∧ j = b := by
    intro i j a b hij e
    refine eq_of_X_pow_sub_X_pow_eq (R := F) (Nat.mul_pos l.succ_pos hk) hij (hinjA₂ ?_)
    have := congrArg (· * A₂ (prodVar l F) ^ k) e
    simp only [sub_mul, ← mul_pow, hμ] at this
    simpa [pow_mul] using this
  have hne : ∀ i j, i ≠ j → μ i ^ k ≠ μ j ^ k := fun i j hij e =>
    hij (hdiff i j j i hij (by rw [e])).1
  have hinj : Function.Injective μ := fun i j e => not_not.1 fun hij => hne i j hij (by rw [e])
  obtain ⟨S, hS, hCS⟩ := exists_frame hinj hchar
  rw [pairDet_ne_zero_iff hS hCS]
  refine ⟨fun e e' he => ?_, fun e => hne _ _ e.2, fun e hzero => hq ?_⟩
  · obtain ⟨h1, h2⟩ := hdiff _ _ _ _ e.2 he
    exact Subtype.ext (Prod.ext h1 h2)
  have hC0 : commTrace C A = 0 := by
    rw [commTrace_of_diag hS hCS, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    obtain ⟨σ, hσi, hσj⟩ : ∃ σ : Equiv.Perm (Fin (l + 1)), σ i = e.1.1 ∧ σ j = e.1.2 := by
      refine ⟨(Equiv.swap i e.1.1).trans (Equiv.swap ((Equiv.swap i e.1.1) j) e.1.2), ?_, by simp⟩
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ?_ e.2]
      intro he
      exact hij ((Equiv.swap i e.1.1).injective (by rw [Equiv.swap_apply_left, ← he]))
    set τ := IsFractionRing.ringEquivOfRingEquiv
      (K := FractionRing (MvPolynomial (Fin (l + 1)) F))
      (L := FractionRing (MvPolynomial (Fin (l + 1)) F))
      (MvPolynomial.renameEquiv F σ).toRingEquiv
    have hτ : ∀ a, τ.toRingHom (A₂ a) = A₂ (MvPolynomial.rename σ a) := fun a =>
      IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a
    have htf : τ.toRingHom.comp f = f := RingHom.ext fun c => (hτ _).trans (by simp [f])
    have htμ : τ.toRingHom ∘ μ = μ ∘ σ := by
      funext a
      refine mul_right_cancel₀ hu2 ?_
      have hu' : MvPolynomial.rename σ (prodVar l F) = prodVar l F := by
        rw [prodVar, map_prod]
        simpa using Equiv.prod_comp σ fun i => (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) F)
      calc τ.toRingHom (μ a) * A₂ (prodVar l F)
          = τ.toRingHom (μ a * A₂ (prodVar l F)) := by rw [map_mul, hτ, hu']
        _ = A₂ (MvPolynomial.X (σ a) ^ (l + 1)) := by rw [hμ, hτ]; simp
        _ = μ (σ a) * A₂ (prodVar l F) := (hμ _).symm
    have hdet : (famMatrix hL).det ≠ 0 := by
      rw [← (map_famMatrix h f).1]
      exact (RingHom.map_det f (famMatrix h)) ▸ (map_ne_zero f).2 hT.ne_zero
    have e1 := ((charpoly_famRelator_eq_iff hL w μ).1 hchar).1
    have e2 := ((charpoly_famRelator_eq_iff (h.map f) (τ.toRingHom.comp g ∘ torusCol h)
      (τ.toRingHom.comp g ∘ torusEigen l F)).1
      (charpoly_at_torusCol h hT (show (τ.toRingHom.comp g).comp (torusConst l F) = f by
        rw [RingHom.comp_assoc, hgfl, htf]))).1
    have e3 : famMatrix hL *ᵥ (τ.toRingHom ∘ w) = famMatrix hL *ᵥ w := by
      rw [e1, ← midCoeff_comp_perm μ σ, ← htμ]
      exact e2
    have htw : τ.toRingHom ∘ w = w := Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit) e3
    have htv : τ.toRingHom ∘ f ∘ v = f ∘ v :=
      funext fun a => RingHom.congr_fun htf (v a)
    have htZ : (fun r => (Z r).map τ.toRingHom) = Z := by
      funext r
      rw [map_familyTuple, htw, htv]
    have htA : A.map τ.toRingHom = A := by rw [map_adjWord, htZ]
    have htC : C.map τ.toRingHom = C := by
      rw [map_famRelator]
      congr 1
    rw [prod_eq_zero_of_perm hS hCS hinj τ.toRingHom htC htA htμ
      (by rw [hσi, hσj]; exact hzero), mul_zero]
  refine eq_zero_of_eval_torusCol h hT (hg ?_)
  rw [map_zero, MvPolynomial.map_eval₂Hom, hgfl, map_commTrace, map_adjWord, map_adjWord]
  have hZ : (fun r => (familyTuple (MvPolynomial.C ∘ v) MvPolynomial.X r).map
      (MvPolynomial.eval₂Hom f (fun i => g (torusCol h i)))) = Z := by
    funext r
    rw [map_familyTuple]
    congr 1 <;> · funext a; simp [w]
  rw [hZ, hCsmul, ← one_smul (FractionRing (MvPolynomial (Fin (l + 1)) F)) (adjWord Z x),
    commTrace_smul, hC0, mul_zero]

end Generic

/-- The tuple of generic matrices. -/
def genTuple (ι κ R : Type*) [CommRing R] (i : ι) :
    Matrix κ κ (MvPolynomial (ι × κ × κ) R) :=
  Matrix.of fun a b => MvPolynomial.X (i, a, b)

/-- A map of coefficients and values of the variables carry the generic tuple to the values. -/
theorem map_genTuple {ι κ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Z : ι → Matrix κ κ S) (i : ι) :
    (genTuple ι κ R i).map (MvPolynomial.eval₂Hom f (entries Z)) = Z i := by
  ext a b
  simp [genTuple, entries]

/-- The Gram determinant of an element outside the powers of the relator is not identically zero
on tuples of matrices of size at least two. -/
theorem pairDet_genTuple_ne_zero (q : ℕ) {p : ℕ} {x : FreeGroup (Fin (p + 1) × Fin 2)}
    (hx : x ∉ Subgroup.zpowers (orientableWord (p + 1))) {k : ℕ} (hk : 0 < k) :
    pairDet k
        (adjWord (genTuple (Fin (p + 1) × Fin 2) (Fin (q + 1 + 1)) ℂ) (orientableWord (p + 1)))
        (adjWord (genTuple (Fin (p + 1) × Fin 2) (Fin (q + 1 + 1)) ℂ) x) ≠ 0 := by
  let P₀ := MvPolynomial (FamilyVar (q + 1) p) ℚ
  let a : P₀ →+* FractionRing P₀ := algebraMap _ _
  have ha : Function.Injective a := IsFractionRing.injective _ _
  set v : FamilyVar (q + 1) p → FractionRing P₀ := a ∘ MvPolynomial.X
  have hreg : IsRegular v := by
    refine ⟨fun i => ?_, fun i => ?_, fun r => ?_⟩
    · exact (map_ne_zero_iff a ha).2 (MvPolynomial.X_ne_zero _)
    · exact (map_ne_zero_iff a ha).2 (MvPolynomial.X_ne_zero _)
    · have e : otherPart v r = a.mapMatrix (otherPart MvPolynomial.X r) := by
        ext i j; simp [otherPart, v]
      rw [e, ← RingHom.map_det, map_ne_zero_iff a ha]
      intro h0
      have h1 := congrArg (MvPolynomial.eval fun z : FamilyVar (q + 1) p =>
        match z with
        | .other _ i j => (1 : Matrix _ _ ℚ) i j
        | _ => 0) h0
      rw [RingHom.map_det, map_zero] at h1
      have : (MvPolynomial.eval fun z : FamilyVar (q + 1) p =>
          match z with
          | .other _ i j => (1 : Matrix _ _ ℚ) i j
          | _ => 0).mapMatrix (otherPart MvPolynomial.X r) = 1 := by
        ext i j; simp [otherPart]
      rw [this, det_one] at h1
      exact one_ne_zero h1
  have hcyc : cycDet v ≠ 0 := by
    rw [← map_cycDet MvPolynomial.X a, map_ne_zero_iff a ha]
    obtain ⟨v₀, hv₀⟩ := exists_cycDet_ne_zero (q + 1) p
    intro h0
    have h1 := congrArg (MvPolynomial.eval v₀) h0
    rw [map_cycDet, map_zero, show ⇑(MvPolynomial.eval v₀) ∘ MvPolynomial.X = v₀ from
      funext fun z => by simp] at h1
    exact hv₀ h1
  have hT := isUnit_famMatrix hreg hcyc fun i hi e =>
    hi (by simpa using MvPolynomial.X_injective (ha e))
  have hq : commTrace (R := MvPolynomial (Fin (q + 1)) (FractionRing P₀))
      (adjWord (familyTuple (MvPolynomial.C ∘ v) MvPolynomial.X) (orientableWord (p + 1)))
      (adjWord (familyTuple (MvPolynomial.C ∘ v) MvPolynomial.X) x) ≠ 0 := by
    obtain ⟨v₁, w₁, h₁⟩ := exists_commTrace_ne_zero q hx
    set q₀ := commTrace (R := MvPolynomial (Fin (q + 1)) P₀)
      (adjWord (familyTuple (MvPolynomial.C ∘ MvPolynomial.X) MvPolynomial.X)
        (orientableWord (p + 1)))
      (adjWord (familyTuple (MvPolynomial.C ∘ MvPolynomial.X) MvPolynomial.X) x)
    have h0 : q₀ ≠ 0 := fun h0 => h₁ <| by
      have := congrArg (MvPolynomial.eval₂Hom
        (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) v₁) w₁) h0
      rw [map_zero, map_commTrace, map_adjWord, map_adjWord] at this
      rw [show familyTuple v₁ w₁ = fun r =>
        (familyTuple (R := MvPolynomial (Fin (q + 1)) P₀) (MvPolynomial.C ∘ MvPolynomial.X)
          MvPolynomial.X r).map (MvPolynomial.eval₂Hom
            (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) v₁) w₁) from ?_]
      · exact this
      funext r
      rw [map_familyTuple]
      congr 1 <;> · funext z; simp
    have h1 := (map_ne_zero_iff (MvPolynomial.map a) (MvPolynomial.map_injective a ha)).2 h0
    rw [map_commTrace, map_adjWord, map_adjWord] at h1
    rw [show familyTuple (MvPolynomial.C ∘ v) MvPolynomial.X = fun r =>
        (familyTuple (R := MvPolynomial (Fin (q + 1)) P₀) (MvPolynomial.C ∘ MvPolynomial.X)
          MvPolynomial.X r).map (MvPolynomial.map a) from ?_]
    · exact h1
    funext r
    rw [map_familyTuple]
    congr 1 <;> · funext z; simp [v]
  obtain ⟨f, w, hfw⟩ := exists_pairDet_ne_zero hreg hT hq hk
  have hQ : pairDet k
      (adjWord (genTuple (Fin (p + 1) × Fin 2) (Fin (q + 1 + 1)) ℚ) (orientableWord (p + 1)))
      (adjWord (genTuple (Fin (p + 1) × Fin 2) (Fin (q + 1 + 1)) ℚ) x) ≠ 0 := fun h0 => hfw <| by
    have := congrArg (MvPolynomial.eval₂Hom (f.comp (a.comp MvPolynomial.C))
      (entries (familyTuple (f ∘ v) w))) h0
    rw [map_zero, map_pairDet, map_adjWord, map_adjWord] at this
    simpa only [map_genTuple] using this
  intro h0
  refine hQ (MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_)
  rw [map_zero, map_pairDet, map_adjWord, map_adjWord]
  convert h0 using 4 <;> · funext i; ext a b; simp [genTuple]

end LowDimensionalTopology.SUnKernel
