import Canon.Other.Proofs.Lemmas.Category.BasedRing.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.Tactic.Algebra.Basic

/-!
# Multiples of the regular element of a commutative fusion ring

In a commutative fusion ring with basis `b` the regular element `z = ∑ b i * b i*` acts by an
invertible matrix. If `D / χ z` is an algebraic integer for every character `χ`, then so is
`D ^ 5 / n ^ 2` for every natural `n` dividing, in the lattice, both `z ^ 2 * b m` and
`z ^ 2 * b m*`.
-/

open Module Matrix Polynomial
open scoped IsMulCommutative

namespace Canon.BasedRing

variable {ι A : Type*} [CommRing A] [Fintype ι] [DecidableEq ι] {b : Basis ι ℤ A}
  {σ : ι → ι}

/-- The regular element `∑ b i * b i*` of a based ring acts by a matrix of nonzero determinant,
as that matrix is a sum of matrices `Nᵀ N`, one of which is the identity. -/
theorem det_leftMulMatrix_regElem_ne_zero (h : IsBasedInvolution b σ) {e : ι} (he : b e = 1) :
    (Algebra.leftMulMatrix b (∑ i, b i * b (σ i))).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hZv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hT : ∀ i, Algebra.leftMulMatrix b (b (σ i)) =
      (Algebra.leftMulMatrix b (b i))ᵀ := fun i => by
    ext j l
    rw [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.leftMulMatrix_eq_repr_mul, h.repr_dual_mul]
  set w : ι → ι → ℤ := fun i => (Algebra.leftMulMatrix b (b i))ᵀ *ᵥ v
  have hsum : ∑ i, w i ⬝ᵥ w i = 0 := by
    have : v ⬝ᵥ (Algebra.leftMulMatrix b
          (∑ i, b i * b (σ i)) *ᵥ v) = 0 := by rw [hZv, dotProduct_zero]
    rw [← this, map_sum, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hT, ← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose]
  have hne : ∀ i ∈ Finset.univ, 0 ≤ w i ⬝ᵥ w i := fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg hne).1 hsum e (Finset.mem_univ e)
  rw [dotProduct_self_eq_zero] at this
  simp only [w, he, map_one, Matrix.transpose_one, Matrix.one_mulVec] at this
  exact hv this

variable {k : Type*} [Field k]

variable (b k) in
/-- The regular representation with scalars extended to `k`. -/
noncomputable abbrev scalarLeftMul : A →+* Matrix ι ι k :=
  (Int.castRingHom k).mapMatrix.comp
    (Algebra.leftMulMatrix b : A →ₐ[ℤ] Matrix ι ι ℤ).toRingHom

/-- The entries of the regular representation are the images of the coordinates in the field. -/
theorem scalarLeftMul_apply (x : A) (i j : ι) :
    scalarLeftMul b k x i j = (b.repr (x * b j) i : k) := by
  simp [Algebra.leftMulMatrix_eq_repr_mul]

/-- A matrix commuting with the regular representation is a combination of it, with coefficients
its column at the unit. -/
theorem eq_sum_smul_scalarLeftMul {e : ι} (he : b e = 1) {M : Matrix ι ι k}
    (hM : ∀ s, Commute M (scalarLeftMul b k (b s))) :
    M = ∑ s, M s e • scalarLeftMul b k (b s) := by
  ext i j
  have h := congrFun (congrFun (hM j).eq i) e
  simp only [Matrix.mul_apply, scalarLeftMul_apply, he, mul_one, b.repr_self,
    Finsupp.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_apply, scalarLeftMul_apply, smul_eq_mul, mul_comm (b j), mul_comm]

/-- The trace of a quotient by the regular element is the coefficient at the unit. -/
theorem trace_eq_repr_of_regElem_mul (h : IsBasedInvolution b σ) {e : ι} (he : b e = 1)
    {M : Matrix ι ι k} (hM : ∀ s, Commute M (scalarLeftMul b k (b s))) {x : A}
    (hx : scalarLeftMul b k (∑ i, b i * b (σ i)) * M = scalarLeftMul b k x) :
    M.trace = (b.repr x e : k) := by
  have hfix : σ e = e := by
    have := h.constr_one
    rw [← he, Basis.constr_basis] at this
    exact b.injective this
  have key : ∀ s, (scalarLeftMul b k (b s)).trace =
        scalarLeftMul b k (∑ i, b i * b (σ i)) e s := fun s => by
    simp only [Matrix.trace, Matrix.diag, scalarLeftMul_apply, Finset.sum_mul, map_sum,
      Finsupp.finsetSum_apply, Int.cast_sum]
    rw [← Equiv.sum_comp h.involutive.toPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.Involutive.coe_toPerm, mul_assoc, mul_comm (b (σ i))]
    conv_rhs => rw [← b.sum_repr (b s * b (σ i)), Finset.mul_sum, map_sum,
      Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (σ i)]
    · rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply, h.repr_mul_dual_one he, smul_eq_mul,
        mul_one]
    · intro l _ hl
      have h0 : b.repr (b i * b l) e = 0 := by
        rw [h.repr_mul_eq_unitTrace, hfix, he, mul_one, h.unitTrace_mul, if_neg]
        exact fun hil => hl (by rw [hil, h.involutive])
      rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply, h0, smul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  conv_lhs => rw [eq_sum_smul_scalarLeftMul he hM]
  rw [Matrix.trace_sum]
  have := congrFun (congrFun hx e) e
  rw [Matrix.mul_apply, scalarLeftMul_apply x e e, he, mul_one] at this
  rw [← this]
  exact Finset.sum_congr rfl fun s _ => by rw [Matrix.trace_smul, key, smul_eq_mul, mul_comm]

section IsAlgClosed

variable [IsAlgClosed k]

omit [DecidableEq ι] in
/-- A square matrix is integral over `ℤ` when its eigenvalues are. -/
theorem isIntegral_of_roots_charpoly [DecidableEq ι] {M : Matrix ι ι k}
    (h : ∀ μ ∈ M.charpoly.roots, IsIntegral ℤ μ) : IsIntegral ℤ M := by
  classical
  let g : ℤ[X] := (M.charpoly.roots.attach.map fun μ => minpoly ℤ μ.1).prod
  refine ⟨g, monic_multiset_prod_of_monic _ _ fun μ _ => minpoly.monic (h μ.1 μ.2), ?_⟩
  have hdvd : M.charpoly ∣ g.map (Int.castRingHom k) := by
    nth_rw 1 [(IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic,
      ← M.charpoly.roots.attach_map_val]
    rw [Multiset.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_dvd_prod_of_dvd _ _ fun μ _ => ?_
    rw [Function.comp_apply, Function.comp_apply, dvd_iff_isRoot, IsRoot, eval_map]
    exact minpoly.aeval ℤ μ.1
  obtain ⟨q, hq⟩ := hdvd
  calc eval₂ (algebraMap ℤ (Matrix ι ι k)) M g
      = aeval M (g.map (Int.castRingHom k)) := by
        rw [← aeval_def, ← algebraMap_int_eq, aeval_map_algebraMap]
    _ = 0 := by rw [hq, map_mul, Matrix.aeval_self_charpoly, zero_mul]

/-- The trace of a square matrix integral over `ℤ` is an algebraic integer. -/
theorem isIntegral_trace_matrix {M : Matrix ι ι k} (h : IsIntegral ℤ M) :
    IsIntegral ℤ M.trace := by
  obtain ⟨g, hg, hgM⟩ := h
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ hμ => ⟨g, hg, ?_⟩
  have hμ' : μ ∈ spectrum k M :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.2 ((mem_roots M.charpoly_monic.ne_zero).1 hμ)
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp [Matrix.charpoly, Matrix.det_isEmpty] at hμ
  have hspec := spectrum.subset_polynomial_aeval M (g.map (algebraMap ℤ k)) ⟨μ, hμ', rfl⟩
  rw [aeval_map_algebraMap, aeval_def, hgM, spectrum.zero_eq, Set.mem_singleton_iff] at hspec
  rwa [← eval_map]

/-- Every eigenvalue of the regular representation of a commutative ring at an element is the
value of a character there. -/
theorem exists_ringHom_of_isRoot_charpoly (z : A) {μ : k}
    (hμ : μ ∈ spectrum k (scalarLeftMul b k z)) : ∃ χ : A →+* k, χ z = μ := by
  let S := Algebra.adjoin k (Set.range (scalarLeftMul b k))
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin k (fun x hx y hy => by
    obtain ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩ := And.intro hx hy
    rw [← map_mul, mul_comm, map_mul])
  let Z : S := ⟨scalarLeftMul b k z, Algebra.subset_adjoin ⟨z, rfl⟩⟩
  have hnu : algebraMap k S μ - Z ∈ nonunits S := fun hu => hμ (hu.map S.val)
  obtain ⟨J, hJ, hmem⟩ := exists_max_ideal_of_mem_nonunits hnu
  let φ : A →+* S :=
    (scalarLeftMul b k).codRestrict S fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  have : Field (S ⧸ J) := Ideal.Quotient.field J
  have : Algebra.IsIntegral k S := inferInstance
  have : Algebra.IsIntegral k (S ⧸ J) :=
    ⟨fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
      exact (Algebra.IsIntegral.isIntegral y).map (Ideal.Quotient.mkₐ k J)⟩
  let e := RingEquiv.ofBijective (algebraMap k (S ⧸ J))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
  refine ⟨e.symm.toRingHom.comp ((Ideal.Quotient.mk J).comp φ), ?_⟩
  change e.symm (Ideal.Quotient.mk J Z) = μ
  rw [RingEquiv.symm_apply_eq]
  change Ideal.Quotient.mk J Z = Ideal.Quotient.mk J (algebraMap k S μ)
  rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact hmem

/-- If the lattice elements `z ^ 2 * b m` and `z ^ 2 * b m*` are divisible by `n` and `D / χ z`
is an algebraic integer for every character, then `n ^ 2` divides `D ^ 5`. -/
theorem isIntegral_pow_five_div_sq [CharZero k] (h : IsBasedInvolution b σ) {e : ι}
    (he : b e = 1)
      {D : k} (hD : ∀ χ : A →+* k, IsIntegral ℤ (D / χ (∑ i, b i * b (σ i))))
      {m : ι} {n : ℕ}
    (hn : n ≠ 0) {u u' : A} (hu : (∑ i, b i * b (σ i)) ^ 2 * b m = n • u)
    (hu' : (∑ i, b i * b (σ i)) ^ 2 * b (σ m) = n • u') :
    IsIntegral ℤ (D ^ 5 / (n : k) ^ 2) := by
  classical
  have : Nonempty ι := ⟨e⟩
  set z : A := (∑ i, b i * b (σ i)) with hz
  set Z := scalarLeftMul b k z with hZ
  have hdet : IsUnit Z.det := by
    rw [isUnit_iff_ne_zero, hZ, RingHom.comp_apply, RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa [hz] using det_leftMulMatrix_regElem_ne_zero h he
  have hcomm : ∀ x, Commute Z⁻¹ (scalarLeftMul b k x) := fun x => by
    have hx : Commute Z (scalarLeftMul b k x) := (Commute.all z x).map _
    calc Z⁻¹ * scalarLeftMul b k x = Z⁻¹ * (scalarLeftMul b k x * (Z * Z⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hdet, mul_one]
      _ = Z⁻¹ * (Z * scalarLeftMul b k x) * Z⁻¹ := by rw [hx.eq]; simp only [mul_assoc]
      _ = _ := by rw [← mul_assoc Z⁻¹, Matrix.nonsing_inv_mul _ hdet, one_mul]
  set P := D • Z⁻¹ with hP
  have hPint : IsIntegral ℤ P := by
    refine isIntegral_of_roots_charpoly fun μ hμ => ?_
    have hμ' : μ ∈ spectrum k P :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 ((mem_roots P.charpoly_monic.ne_zero).1 hμ)
    by_cases hμ0 : μ = 0
    · exact hμ0 ▸ isIntegral_zero
    -- an eigenvalue `μ` of `D • Z⁻¹` gives the eigenvalue `D / μ` of `Z`
    have : D / μ ∈ spectrum k Z := fun hu0 => hμ' <| by
      have e1 : algebraMap k (Matrix ι ι k) μ - P =
          (-μ) • (Z⁻¹ * (algebraMap k _ (D / μ) - Z)) := by
        rw [hP, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_sub,
          mul_smul_comm, mul_one, Matrix.nonsing_inv_mul _ hdet, smul_sub, smul_smul,
          neg_mul, mul_div_cancel₀ _ hμ0]
        module
      rw [spectrum.mem_resolventSet_iff, e1]
      rw [Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.2 (neg_ne_zero.2 hμ0)).map (algebraMap k _)).mul
        ((Matrix.isUnit_nonsing_inv_iff.2 ((Matrix.isUnit_iff_isUnit_det Z).2 hdet)).mul hu0)
    obtain ⟨χ, hχ⟩ := exists_ringHom_of_isRoot_charpoly z this
    have := hD χ
    rw [hχ] at this
    rcases eq_or_ne D 0 with rfl | h0
    · obtain rfl : μ = 0 := by
        rw [hP, zero_smul, spectrum.zero_eq] at hμ'
        exact hμ'
      exact isIntegral_zero
    · rwa [div_div_cancel₀ h0] at this
  have hMint : IsIntegral ℤ (P ^ 5 * scalarLeftMul b k (u * u')) := by
    let T := Algebra.adjoin ℤ ({P, scalarLeftMul b k (u * u')} : Set (Matrix ι ι k))
    have : IsMulCommutative T := Algebra.isMulCommutative_adjoin ℤ (fun x hx y hy => by
      have hc : Commute P (scalarLeftMul b k (u * u')) := (hcomm _).smul_left D
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | rfl | exact hc.eq | exact hc.eq.symm)
    let P' : T := ⟨P, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    let U' : T := ⟨scalarLeftMul b k (u * u'),
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
    have hU : IsIntegral ℤ U' := by
      refine (isIntegral_algHom_iff T.val Subtype.val_injective).1 ?_
      exact (Algebra.IsIntegral.isIntegral (R := ℤ) (Algebra.leftMulMatrix b (u * u'))).map
        (Int.castRingHom k).mapMatrix.toIntAlgHom
    exact (((isIntegral_algHom_iff T.val Subtype.val_injective).1 hPint : IsIntegral ℤ P').pow
      5 |>.mul hU).map T.val
  have htr := isIntegral_trace_matrix hMint
  suffices hM : (P ^ 5 * scalarLeftMul b k (u * u')).trace = D ^ 5 / (n : k) ^ 2 by rwa [← hM]
  have hn' : (n : k) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hn)
  have huu : scalarLeftMul b k (u * u') =
      ((n : k) ^ 2)⁻¹ • (Z ^ 4 * scalarLeftMul b k (b m * b (σ m))) := by
    rw [hZ, ← map_pow, ← map_mul, show z ^ 4 * (b m * b (σ m)) = (n ^ 2) • (u * u') by
      rw [show z ^ 4 * (b m * b (σ m)) = (z ^ 2 * b m) * (z ^ 2 * b (σ m)) by ring, hu, hu',
        smul_mul_smul_comm, sq]]
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul k, Nat.cast_pow, smul_smul, inv_mul_cancel₀ hn',
      one_smul]
  have hx : scalarLeftMul b k (∑ i, b i * b (σ i)) *
      (Z⁻¹ * scalarLeftMul b k (b m * b (σ m))) = scalarLeftMul b k (b m * b (σ m)) := by
    rw [← mul_assoc, ← hZ, Matrix.mul_nonsing_inv _ hdet, one_mul]
  have hPow : P ^ 5 * Z ^ 4 = D ^ 5 • Z⁻¹ := by
    have hc : Commute Z⁻¹ Z := hcomm z
    rw [hP, smul_pow, smul_mul_assoc, pow_succ' Z⁻¹ 4, mul_assoc, ← hc.mul_pow,
      Matrix.nonsing_inv_mul _ hdet, one_pow, mul_one]
  rw [huu, mul_smul_comm, ← mul_assoc, hPow, smul_mul_assoc, smul_smul, Matrix.trace_smul,
    trace_eq_repr_of_regElem_mul h he (fun s => (hcomm _).mul_left ((Commute.all _ _).map _)) hx,
    h.repr_mul_dual_one he, Int.cast_one, smul_eq_mul, mul_one, inv_mul_eq_div]

end IsAlgClosed

end Canon.BasedRing
