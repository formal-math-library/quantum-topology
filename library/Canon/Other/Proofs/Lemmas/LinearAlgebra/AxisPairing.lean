import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Symmetric tensors fixed by a two by two matrix

Let `g` have determinant one and no root of unity as an eigenvalue. The symmetric tensors of
degree `2 m` killed by a power of `g ^ N - 1` are then the multiples of the `m`-th power of the
axis of `g`, and pairing with the `m`-th power of the invariant form `J g` detects them.
-/

noncomputable section

open Matrix Finset

namespace Canon

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- The action of a matrix on tensors with one factor for each element of `ι`. -/
def tensorPowerMatrix (ι : Type*) [Fintype ι] (g : Matrix n n R) :
    Matrix (ι → n) (ι → n) R :=
  fun a b => ∏ k, g (a k) (b k)

omit [DecidableEq n] in
lemma tensorPowerMatrix_mul (g h : Matrix n n R) :
    tensorPowerMatrix ι (g * h) = tensorPowerMatrix ι g * tensorPowerMatrix ι h := by
  ext a b
  simp only [tensorPowerMatrix, mul_apply, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]

omit [DecidableEq ι] [Fintype n] in
lemma tensorPowerMatrix_diagonal (d : n → R) :
    tensorPowerMatrix ι (diagonal d) = diagonal fun a => ∏ k, d (a k) := by
  ext a b
  rcases eq_or_ne a b with rfl | h
  · simp [tensorPowerMatrix]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h, tensorPowerMatrix]
    exact prod_eq_zero (mem_univ k) (diagonal_apply_ne _ hk)

omit [DecidableEq ι] [Fintype n] in
lemma tensorPowerMatrix_one : tensorPowerMatrix ι (1 : Matrix n n R) = 1 := by
  rw [← diagonal_one, tensorPowerMatrix_diagonal]
  simp

/-- The action on tensors as a homomorphism of monoids. -/
def tensorPowerHom : Matrix n n R →* Matrix (ι → n) (ι → n) R where
  toFun := tensorPowerMatrix ι
  map_one' := tensorPowerMatrix_one
  map_mul' := tensorPowerMatrix_mul

omit [DecidableEq n] in
/-- A permutation of the factors carries a symmetric tensor to one. -/
lemma tensorPowerMatrix_mulVec_comp (g : Matrix n n R) {F : (ι → n) → R}
    (hF : ∀ (σ : Equiv.Perm ι) t, F (t ∘ σ) = F t) (σ : Equiv.Perm ι) (t : ι → n) :
    (tensorPowerMatrix ι g *ᵥ F) (t ∘ σ) = (tensorPowerMatrix ι g *ᵥ F) t := by
  classical
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl n)) _ _ fun u => ?_
  show tensorPowerMatrix ι g (t ∘ σ) u * F u =
    tensorPowerMatrix ι g t (u ∘ σ.symm) * F (u ∘ σ.symm)
  rw [hF, tensorPowerMatrix, tensorPowerMatrix]
  exact congrArg (· * F u) (Fintype.prod_equiv σ _ _ fun k => by simp)

/-- The invariant alternating form of two by two matrices of determinant one. -/
def skewForm {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

/-- The form whose symmetrisation is the axis of a matrix of determinant one. -/
def axisForm {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  skewForm * g

/-- The pairing of a tensor of degree `2 m` with the `m`-th power of the form `J g`, where
`J` is `skewForm`. For a symmetric tensor this is the pairing with the axis of `g`. -/
def axisPairing (m : ℕ) (g : Matrix (Fin 2) (Fin 2) R) :
    ((Fin m ⊕ Fin m → Fin 2) → R) →ₗ[R] R :=
  ∑ t, (∏ p, axisForm g (t (Sum.inl p)) (t (Sum.inr p))) • LinearMap.proj t

lemma axisPairing_apply (m : ℕ) (g : Matrix (Fin 2) (Fin 2) R)
    (F : (Fin m ⊕ Fin m → Fin 2) → R) :
    axisPairing m g F =
      ∑ t, (∏ p, axisForm g (t (Sum.inl p)) (t (Sum.inr p))) * F t := by
  simp [axisPairing]

/-- The pairing after a change of coordinates. -/
private lemma axisPairing_tensorPowerMatrix_mulVec {m : ℕ} (g P : Matrix (Fin 2) (Fin 2) R)
    (F : (Fin m ⊕ Fin m → Fin 2) → R) :
    axisPairing m g (tensorPowerMatrix _ P *ᵥ F) =
      ∑ u, (∏ p, (Pᵀ * axisForm g * P) (u (Sum.inl p)) (u (Sum.inr p))) * F u := by
  simp only [axisPairing_apply, mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp]
  simp only [Matrix.mul_apply (M := Pᵀ * axisForm g), Matrix.mul_apply (M := Pᵀ),
    sum_mul, transpose_apply, ← Fintype.sum_prod_type', prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm)
    _ _ fun t => ?_
  simp [tensorPowerMatrix, Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow,
    Equiv.arrowProdEquivProdArrow, prod_mul_distrib]
  ring

/-- Two words in two letters with the same numbers of letters differ by a permutation. -/
private lemma exists_perm_comp_eq {α : Type*} [Fintype α] [DecidableEq α] {a b : α → Fin 2}
    (h : #{k | a k = 1} = #{k | b k = 1}) : ∃ σ : Equiv.Perm α, b ∘ σ = a := by
  have hc : Fintype.card {k // a k = 1} = Fintype.card {k // b k = 1} := by
    simpa [Fintype.card_subtype] using h
  refine ⟨(Fintype.equivOfCardEq hc).extendSubtype, funext fun k => ?_⟩
  by_cases hk : a k = 1
  · rw [hk]
    exact (Fintype.equivOfCardEq hc).extendSubtype_mem k hk
  · have := (Fintype.equivOfCardEq hc).extendSubtype_not_mem k hk
    simp only [Function.comp_apply]
    omega

/-- A matrix of determinant one with distinct eigenvalues `z` and `z⁻¹` is diagonalisable. -/
private lemma exists_conj_diagonal {L : Type*} [Field L] {g : Matrix (Fin 2) (Fin 2) L}
    (hdet : g.det = 1) {z : L} (hz0 : z ≠ 0) (hzz : z ≠ z⁻¹) (htr : Matrix.trace g = z + z⁻¹) :
    ∃ P : (Matrix (Fin 2) (Fin 2) L)ˣ, g * P.1 = P.1 * diagonal ![z, z⁻¹] := by
  have hev : ∀ μ : L, μ = z ∨ μ = z⁻¹ → Module.End.HasEigenvalue (Matrix.toLin' g) μ :=
    fun μ hμ => by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', charpoly_fin_two,
      hdet, htr]
    rcases hμ with rfl | rfl <;> simp [Polynomial.IsRoot] <;> field_simp <;> ring
  obtain ⟨u, hu⟩ := (hev z (Or.inl rfl)).exists_hasEigenvector
  obtain ⟨v, hv⟩ := (hev z⁻¹ (Or.inr rfl)).exists_hasEigenvector
  have hli : LinearIndependent L ![u, v] :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' g) ![z, z⁻¹]
      (by intro a b; fin_cases a <;> fin_cases b <;> simp [hzz, hzz.symm]) _
      (by intro a; fin_cases a; exacts [hu, hv])
  obtain ⟨P, hP⟩ : IsUnit (Matrix.of ![u, v])ᵀ := linearIndependent_cols_iff_isUnit.1 hli
  refine ⟨P, ?_⟩
  ext a b
  have e₁ := congrFun hu.apply_eq_smul a
  have e₂ := congrFun hv.apply_eq_smul a
  rw [Matrix.toLin'_apply] at e₁ e₂
  fin_cases b
  · simpa [hP, mul_apply, mulVec, dotProduct, diagonal, mul_comm] using e₁
  · simpa [hP, mul_apply, mulVec, dotProduct, diagonal, mul_comm] using e₂

/-- A tensor killed by a power of `h ^ N - 1` has, in a basis of eigenvectors, only coordinates
with as many letters of each eigenvalue. -/
private lemma coord_eq_zero {L : Type*} [Field L] {m : ℕ} (P : (Matrix (Fin 2) (Fin 2) L)ˣ)
    {z : L} (hz0 : z ≠ 0) (hroot : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) {N : ℕ} (hN : 0 < N) (s : ℕ)
    (F : (Fin m ⊕ Fin m → Fin 2) → L)
    (hker : ((tensorPowerMatrix (Fin m ⊕ Fin m) (P.1 * diagonal ![z, z⁻¹] * P⁻¹.1)) ^ N - 1) ^ s
      *ᵥ F = 0) {t : Fin m ⊕ Fin m → Fin 2} (ht : #{k | t k = 1} ≠ m) :
    (tensorPowerMatrix _ P⁻¹.1 *ᵥ F) t = 0 := by
  let d : (Fin m ⊕ Fin m → Fin 2) → L := fun t => ∏ k, ![z, z⁻¹] (t k)
  let U := Units.map (tensorPowerHom (ι := Fin m ⊕ Fin m)) P
  have hU : tensorPowerMatrix (Fin m ⊕ Fin m) (P.1 * diagonal ![z, z⁻¹] * P⁻¹.1) =
      U.1 * diagonal d * U⁻¹.1 := by
    rw [tensorPowerMatrix_mul, tensorPowerMatrix_mul, tensorPowerMatrix_diagonal]
    rfl
  have hsub : U.1 * diagonal (d ^ N) * U⁻¹.1 - 1 = U.1 * (diagonal (d ^ N) - 1) * U⁻¹.1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
  have hdiag : diagonal (d ^ N) - 1 = diagonal fun t => d t ^ N - 1 := by
    rw [← diagonal_one, diagonal_sub]
    rfl
  rw [hU, Units.conj_pow, diagonal_pow, hsub, hdiag, Units.conj_pow, diagonal_pow,
    ← mulVec_mulVec, ← mulVec_mulVec] at hker
  have h3 := congrArg (U⁻¹.1 *ᵥ ·) hker
  rw [mulVec_mulVec _ U⁻¹.1 U.1, Units.inv_mul, one_mulVec, mulVec_zero] at h3
  have h4 := (mulVec_diagonal _ _ t).symm.trans (congrFun h3 t)
  refine (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ (sub_ne_zero.2 fun hd => ?_))
  set l := #{k | t k = 1}
  have hl : l ≤ m + m := (card_filter_le _ _).trans (by simp)
  have hd' : d t = z⁻¹ ^ l * z ^ (m + m - l) := by
    simp only [d]
    rw [← prod_filter_mul_prod_filter_not univ fun k => t k = 1,
      prod_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], prod_const,
      prod_congr rfl fun k hk => by
        rw [show t k = 0 by have := (mem_filter.1 hk).2; omega], prod_const, filter_not,
      card_sdiff_of_subset (filter_subset _ _)]
    simp [l]
  have hzpow : ∀ i, z⁻¹ ^ i * z ^ i = 1 := fun i => by
    rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow]
  rcases Nat.lt_or_gt_of_ne ht with hlt | hlt
  · refine hroot ((m + m - (l + l)) * N) (Nat.mul_pos (by omega) hN) ?_
    rw [pow_mul, ← hd, hd', show m + m - l = l + (m + m - (l + l)) by omega, pow_add, ← mul_assoc,
      hzpow, one_mul]
  · refine hroot ((l + l - (m + m)) * N) (Nat.mul_pos (by omega) hN) ?_
    have h1 : z ^ (l + l - (m + m)) * d t = 1 := by
      rw [hd', mul_left_comm, ← pow_add, show l + l - (m + m) + (m + m - l) = l by omega, hzpow]
    rw [pow_mul, ← one_pow N, ← h1, mul_pow, hd, mul_one]

/-- The pairing in a basis of eigenvectors reads the balanced coordinate. -/
private lemma axisPairing_eq {L : Type*} [Field L] {m : ℕ} (h : Matrix (Fin 2) (Fin 2) L)
    (P : (Matrix (Fin 2) (Fin 2) L)ˣ) {z : L} (hP : h * P.1 = P.1 * diagonal ![z, z⁻¹])
    (G : (Fin m ⊕ Fin m → Fin 2) → L) (c : L) (hbal : ∀ u, #{k | u k = 1} = m → G u = c) :
    axisPairing m h (tensorPowerMatrix _ P.1 *ᵥ G) = (P.1.det * (z⁻¹ - z)) ^ m * c := by
  have hA : P.1ᵀ * axisForm h * P.1 = P.1.det • (skewForm * diagonal ![z, z⁻¹]) := by
    rw [axisForm, Matrix.mul_assoc, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← smul_mul_assoc]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [skewForm, det_fin_two, mul_apply, Fin.sum_univ_two] <;> ring
  set A : Matrix (Fin 2) (Fin 2) L := P.1.det • (skewForm * diagonal ![z, z⁻¹]) with hAdef
  rw [axisPairing_tensorPowerMatrix_mulVec, hA]
  trans (∑ u : Fin m ⊕ Fin m → Fin 2, ∏ p, A (u (Sum.inl p)) (u (Sum.inr p))) * c
  · rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : #{k | u k = 1} = m
    · rw [hbal u hu]
    · obtain ⟨p, hp⟩ : ∃ p, u (Sum.inl p) = u (Sum.inr p) := by
        by_contra! hne
        refine hu ?_
        rw [card_filter, Fintype.sum_sum_type, ← sum_add_distrib, sum_congr rfl fun p _ =>
          show _ = 1 from ?_]
        · simp
        · have := hne p
          split_ifs <;> omega
      rw [prod_eq_zero (mem_univ p), zero_mul, zero_mul]
      rw [hp]
      generalize u (Sum.inr p) = a
      fin_cases a <;> simp [hAdef, skewForm, vecMul_diagonal]
  congr 1
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp,
    ← (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 2) fun _ => Fin 2).sum_comp]
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  refine ((Fintype.sum_pow (fun x : Fin 2 × Fin 2 => A x.1 x.2) m).symm).trans ?_
  congr 1
  simp [hAdef, skewForm, vecMul_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, mul_sub]
  ring

/-- A symmetric tensor of degree `2 m` killed by `(g ^ N - 1) ^ s`, for `g` of determinant one
with transcendental trace and `N ≥ 1`, is zero once its pairing with the axis vanishes. -/
theorem eq_zero_of_axisPairing_eq_zero {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K] {m : ℕ}
    (g : Matrix (Fin 2) (Fin 2) K) (hdet : g.det = 1)
    (htr : Transcendental F₀ (Matrix.trace g)) {N : ℕ} (hN : 0 < N) (s : ℕ)
    (F : (Fin m ⊕ Fin m → Fin 2) → K) (hF : ∀ (σ : Equiv.Perm (Fin m ⊕ Fin m)) t, F (t ∘ σ) = F t)
    (hker : ((tensorPowerMatrix (Fin m ⊕ Fin m) g) ^ N - 1) ^ s *ᵥ F = 0)
    (hpair : axisPairing m g F = 0) :
    F = 0 := by
  classical
  let L := AlgebraicClosure K
  set φ := algebraMap K L
  set h : Matrix (Fin 2) (Fin 2) L := φ.mapMatrix g with hh
  have hhdet : h.det = 1 := by rw [hh, ← RingHom.map_det, hdet, map_one]
  have htrh : Matrix.trace h = φ (Matrix.trace g) :=
    (AddMonoidHom.map_trace φ.toAddMonoidHom g).symm
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root h.charpoly (by simp [charpoly_degree_eq_dim])
  have hz2 : z * z - Matrix.trace h * z + 1 = 0 := by
    have hz' : h.charpoly.eval z = 0 := hz
    rw [charpoly_fin_two, hhdet] at hz'
    simp at hz'
    linear_combination hz'
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz2
  have hzt : Matrix.trace h = z + z⁻¹ := by
    refine mul_right_cancel₀ hz0 ?_
    rw [add_mul, inv_mul_cancel₀ hz0]
    linear_combination -hz2
  have hroot : ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := fun n hn hzn => by
    refine htr ((isAlgebraic_algebraMap_iff (algebraMap K L).injective).1 ?_)
    rw [← htrh, hzt]
    have hzalg : IsIntegral F₀ z := IsIntegral.of_pow hn (hzn ▸ isIntegral_one)
    exact hzalg.isAlgebraic.add hzalg.isAlgebraic.inv
  have hzz : z ≠ z⁻¹ := fun he =>
    hroot 2 two_pos (by rw [sq]; nth_rw 2 [he]; exact mul_inv_cancel₀ hz0)
  obtain ⟨P, hP⟩ := exists_conj_diagonal hhdet hz0 hzz hzt
  -- the coordinates in the eigenbasis
  let G : (Fin m ⊕ Fin m → Fin 2) → L := tensorPowerMatrix _ P⁻¹.1 *ᵥ (φ ∘ F)
  have hG : ∀ (σ : Equiv.Perm (Fin m ⊕ Fin m)) t, G (t ∘ σ) = G t :=
    tensorPowerMatrix_mulVec_comp _ fun σ t => congrArg φ (hF σ t)
  have hFG : φ ∘ F = tensorPowerMatrix _ P.1 *ᵥ G := by
    rw [mulVec_mulVec, ← tensorPowerMatrix_mul, Units.mul_inv, tensorPowerMatrix_one, one_mulVec]
  have hzero : ∀ t, #{k | t k = 1} ≠ m → G t = 0 := fun t ht => by
    refine coord_eq_zero P hz0 hroot hN s (φ ∘ F) ?_ ht
    rw [← hP, Units.mul_inv_cancel_right]
    have hmap : tensorPowerMatrix (Fin m ⊕ Fin m) h =
        φ.mapMatrix (tensorPowerMatrix (Fin m ⊕ Fin m) g) := by
      ext a b
      simp [tensorPowerMatrix, hh, map_prod]
    rw [hmap, ← map_pow, ← map_one φ.mapMatrix, ← map_sub, ← map_pow, RingHom.mapMatrix_apply]
    funext a
    rw [← RingHom.map_mulVec, hker, Pi.zero_apply, map_zero, Pi.zero_apply]
  let t₀ : Fin m ⊕ Fin m → Fin 2 := Sum.elim 0 1
  have hbal : ∀ t, #{k | t k = 1} = m → G t = G t₀ := fun t ht => by
    have h0 : #{k | t₀ k = 1} = m := by
      rw [show ({k | t₀ k = 1} : Finset _) = univ.map Function.Embedding.inr by
        ext (k | k) <;> simp [t₀], card_map, card_univ, Fintype.card_fin]
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq (ht.trans h0.symm)
    rw [← hσ, hG]
  have hc : G t₀ = 0 := by
    have hval : axisPairing m h (φ ∘ F) = φ (axisPairing m g F) := by
      rw [axisPairing_apply, axisPairing_apply, map_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [map_mul, map_prod, Function.comp_apply]
      refine congrArg (· * _) (prod_congr rfl fun p _ => ?_)
      rw [axisForm, axisForm, hh, RingHom.mapMatrix_apply,
        show (skewForm : Matrix (Fin 2) (Fin 2) L) = skewForm.map φ by
          ext a b; fin_cases a <;> fin_cases b <;> simp [skewForm], ← Matrix.map_mul, map_apply]
    rw [hpair, map_zero, hFG, axisPairing_eq h P hP G (G t₀) hbal] at hval
    refine (mul_eq_zero.1 hval).resolve_left (pow_ne_zero _ (mul_ne_zero ?_ ?_))
    · exact ((isUnit_iff_isUnit_det _).1 P.isUnit).ne_zero
    · exact sub_ne_zero.2 hzz.symm
  have hG0 : G = 0 := funext fun t => by
    by_cases ht : #{k | t k = 1} = m
    · rw [hbal t ht, hc, Pi.zero_apply]
    · exact hzero t ht
  funext t
  refine φ.injective ?_
  rw [Pi.zero_apply, map_zero]
  exact (congrFun hFG t).trans (by rw [hG0, mulVec_zero, Pi.zero_apply])

end Canon

end
