import Canon.Lemmas.QuantumGroup.Corep.Coefficient

/-!
# Corepresentation matrices on finite-dimensional Hilbert spaces

In an orthonormal basis `b` of a finite-dimensional Hilbert space a matrix `w` over `A` is the
element `∑ |b i⟩⟨b j| ⊗ w i j` of `K(H) ⊗ A`, hence a multiplier.  It is a unitary corepresentation
when `w` is a unitary corepresentation matrix, its coefficients on the basis are the entries, and
its self-intertwiners are scalar when `w` is irreducible.  For a subspace `K` of a larger space
this gives the compression to `K` of a corepresentation whose coefficient matrix on `K` is `w`.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup QuantumCorep
open scoped InnerProductSpace

universe u

namespace StandardForms.CompactQuantumGroup

variable {A B H : Type u} [CStarAlgebra A] [CStarAlgebra B] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ H)

/-- The element of `K(H) ⊗ A` with a given matrix in an orthonormal basis. -/
def matrixElement (w : Matrix (Fin m) (Fin m) A) : compactTensor H A :=
  ∑ i, ∑ j, rankOneTmul (b i) (b j) (w i j)

/-- The element of a matrix, read in `B(H) ⊗ A`. -/
theorem coe_matrixElement (w : Matrix (Fin m) (Fin m) A) :
    (matrixElement b w : CStarMinTensor (H →L[ℂ] H) A) =
      ∑ i, ∑ j, tmul (rankOne ℂ (b i) (b j)) (w i j) := by
  simp only [matrixElement, AddSubmonoidClass.coe_finsetSum, coe_rankOneTmul]

omit [CompleteSpace H] in
/-- The diagonal rank-one operators of a basis add up to the identity. -/
theorem sum_rankOne_self : ∑ i, rankOne ℂ (b i) (b i) = (1 : H →L[ℂ] H) := by
  ext x
  simpa [sum_apply] using b.sum_repr' x

/-- The element of the unit matrix is the unit of `B(H) ⊗ A`. -/
theorem coe_matrixElement_one :
    (matrixElement b (1 : Matrix (Fin m) (Fin m) A) : CStarMinTensor (H →L[ℂ] H) A) = 1 := by
  rw [coe_matrixElement, ← tmul_one_one, ← sum_rankOne_self b]
  simp only [tmul, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply_ne (Ne.symm hj)]
  · simp

/-- The element of a product of matrices is the product of the elements. -/
theorem matrixElement_mul (w w' : Matrix (Fin m) (Fin m) A) :
    matrixElement b w * matrixElement b w' = matrixElement b (w * w') := by
  apply Subtype.ext
  rw [NonUnitalStarSubalgebra.coe_mul, coe_matrixElement, coe_matrixElement, coe_matrixElement,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : ∀ j : Fin m, tmul (rankOne ℂ (b i) (b j)) (w i j) *
      ∑ k, ∑ l, tmul (rankOne ℂ (b k) (b l)) (w' k l) =
        ∑ l, tmul (rankOne ℂ (b i) (b l)) (w i j * w' j l) := fun j => by
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [tmul_mul_rankOne]
      simp
    · intro k _ hk
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [tmul_mul_rankOne]
      simp [orthonormal_iff_ite.mp b.orthonormal, Ne.symm hk, tmul]
    · simp
  rw [Finset.sum_mul]
  simp only [hj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Matrix.mul_apply, tmul, TensorProduct.tmul_sum]

/-- The element of the adjoint matrix is the adjoint element. -/
theorem star_matrixElement (w : Matrix (Fin m) (Fin m) A) :
    star (matrixElement b w) = matrixElement b (star w) := by
  apply Subtype.ext
  simp only [StarMemClass.coe_star, coe_matrixElement, star_sum, star_tmul, star_rankOne,
    Matrix.star_apply]
  exact Finset.sum_comm

/-- A homomorphism of the coefficients acts on each entry. -/
theorem mapCompact_matrixElement (φ : A →⋆ₐ[ℂ] B) (w : Matrix (Fin m) (Fin m) A) :
    mapCompact φ (matrixElement b w) = matrixElement b (w.map φ) := by
  apply Subtype.ext
  simp only [mapCompact, coe_matrixElement, map_sum, mapRight_tmul, Matrix.map_apply]

/-- The multiplier of the unit matrix is the identity. -/
theorem coe_matrixElement_one_eq_one :
    ((matrixElement b (1 : Matrix (Fin m) (Fin m) A) : compactTensor H A) :
      𝓜(ℂ, compactTensor H A)) = 1 :=
  DoubleCentralizer.ext_fst fun x => Subtype.ext <| by
    rw [DoubleCentralizer.coe_fst, ContinuousLinearMap.mul_apply',
      NonUnitalStarSubalgebra.coe_mul, coe_matrixElement_one, one_mul]
    simp

/-- The product of the multipliers of two elements is that of their product. -/
theorem coe_mul_coe (Y Z : compactTensor H A) :
    (Y : 𝓜(ℂ, compactTensor H A)) * (Z : 𝓜(ℂ, compactTensor H A)) =
      ((Y * Z : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) :=
  DoubleCentralizer.ext_fst fun x => by
    rw [DoubleCentralizer.mul_fst, DoubleCentralizer.coe_fst, DoubleCentralizer.coe_fst,
      DoubleCentralizer.coe_fst]
    exact (mul_assoc Y Z x).symm

/-- The adjoint of the multiplier of an element is that of the adjoint element. -/
theorem star_coe_eq (Z : compactTensor H A) :
    star (Z : 𝓜(ℂ, compactTensor H A)) = ((star Z : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) :=
  DoubleCentralizer.ext_fst fun x => by
    rw [DoubleCentralizer.star_fst, DoubleCentralizer.coe_fst, DoubleCentralizer.coe_snd,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.mul_apply', star_mul, star_star]

/-- The multiplier of a unitary matrix is unitary. -/
theorem matrixElement_mem_unitary {w : Matrix (Fin m) (Fin m) A}
    (hw : w ∈ unitary (Matrix (Fin m) (Fin m) A)) :
    ((matrixElement b w : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) ∈
      unitary (𝓜(ℂ, compactTensor H A)) := by
  rw [Unitary.mem_iff, star_coe_eq, star_matrixElement, coe_mul_coe, coe_mul_coe,
    matrixElement_mul,
    matrixElement_mul, (Unitary.mem_iff.1 hw).1, (Unitary.mem_iff.1 hw).2]
  exact ⟨coe_matrixElement_one_eq_one b, coe_matrixElement_one_eq_one b⟩

/-- The multiplier of an element extends along `id ⊗ φ` to the multiplier of its image. -/
theorem isMultiplierExtension_coe (φ : A →⋆ₐ[ℂ] B) (Z : compactTensor H A) :
    IsMultiplierExtension φ (Z : 𝓜(ℂ, compactTensor H A))
      (mapCompact φ Z : 𝓜(ℂ, compactTensor H B)) := fun x => by
  simp only [DoubleCentralizer.coe_fst, DoubleCentralizer.coe_snd,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply]
  constructor <;> apply Subtype.ext <;>
    simp only [mapCompact, NonUnitalStarSubalgebra.coe_mul, map_mul]

/-- The multiplier of a unitary corepresentation matrix is a unitary corepresentation. -/
theorem isUnitaryCorepresentation_matrixElement {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    {w : Matrix (Fin m) (Fin m) A} (hw : IsUnitaryCorepMatrix Δ w) :
    IsUnitaryCorepresentation Δ
      ((matrixElement b w : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) := by
  refine ⟨matrixElement_mem_unitary b hw.mem_unitary,
    (mapCompact (inl A A) (matrixElement b w) : compactTensor H (CStarMinTensor A A)),
    (mapCompact (inr A A) (matrixElement b w) : compactTensor H (CStarMinTensor A A)),
    isMultiplierExtension_coe _ _, isMultiplierExtension_coe _ _, ?_⟩
  have hΔ : w.map (inl A A) * w.map (inr A A) = w.map Δ := Matrix.ext fun i j => by
    simp [Matrix.mul_apply, inl_mul_inr, hw.comul_apply i j]
  rw [coe_mul_coe, mapCompact_matrixElement, mapCompact_matrixElement, matrixElement_mul, hΔ,
    ← mapCompact_matrixElement]
  exact isMultiplierExtension_coe _ _

/-- The coefficients of the multiplier of a matrix on the basis are its entries. -/
theorem coeff_matrixElement {e : H} (he : ‖e‖ = 1) (w : Matrix (Fin m) (Fin m) A) (k l : Fin m) :
    coeff e ((matrixElement b w : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) (b k) (b l) =
      w k l := by
  rw [coeff_apply, DoubleCentralizer.coe_fst, ContinuousLinearMap.mul_apply',
    NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, entry_mul_rankOne _ _ he,
    coe_matrixElement]
  simp only [map_sum, entry_tmul _ _ he, inner_self_eq_norm_sq_to_K, he, mul_one,
    one_smul, map_one, one_pow]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [orthonormal_iff_ite.mp b.orthonormal, hj]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases eq_or_ne j l with rfl | hjl <;>
      simp [orthonormal_iff_ite.mp b.orthonormal, *, Ne.symm hi]
  · simp

omit [CompleteSpace H] in
/-- Two bounded sesquilinear maps that agree on an orthonormal basis are equal. -/
theorem sesquilinear_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : H →L⋆[ℂ] H →L[ℂ] E} (h : ∀ k l, f (b k) (b l) = g (b k) (b l)) (x y : H) :
    f x y = g x y := by
  rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp only [map_sum, map_smul, map_smulₛₗ, sum_apply, smul_apply, h]

/-- A self-intertwiner of the multiplier of an irreducible matrix is a scalar. -/
theorem exists_eq_smul_one_of_isIntertwiner {w : Matrix (Fin m) (Fin m) A}
    (hw : IsIrreducibleMatrix w) {S : H →L[ℂ] H}
    (hS : IsIntertwiner ((matrixElement b w : compactTensor H A) : 𝓜(ℂ, compactTensor H A))
      ((matrixElement b w : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) S) :
    ∃ a : ℂ, S = a • 1 := by
  set v : 𝓜(ℂ, compactTensor H A) :=
    ((matrixElement b w : compactTensor H A) : 𝓜(ℂ, compactTensor H A))
  have he : ‖b ⟨0, hw.1⟩‖ = 1 := b.norm_eq_one _
  set e := b ⟨0, hw.1⟩
  let T : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => ⟪b i, S (b j)⟫_ℂ
  have hcomm : T.map (algebraMap ℂ A) * w = w * T.map (algebraMap ℂ A) := Matrix.ext fun i j => by
    have h := eq_coeff_of_isMatrixCoefficient he
      ((hS (b i) (b j) _).1 (isMatrixCoefficient_coeff he _ _))
    rw [← b.sum_repr' (ContinuousLinearMap.adjoint S (b i)), ← b.sum_repr' (S (b j))] at h
    simp only [map_sum, map_smul, map_smulₛₗ, sum_apply, smul_apply, v,
      coeff_matrixElement b he, ContinuousLinearMap.adjoint_inner_right] at h
    simp only [Matrix.mul_apply, Matrix.map_apply, T, Matrix.of_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    simpa [inner_conj_symm] using h
  obtain ⟨a, ha⟩ := hw.2 T hcomm
  refine ⟨a, ?_⟩
  have hb : ∀ l, S (b l) = (a • 1 : H →L[ℂ] H) (b l) := fun l => by
    rw [← b.sum_repr' (S (b l))]
    have hT : ∀ i, ⟪b i, S (b l)⟫_ℂ = if i = l then a else 0 := fun i => by
      simpa [T, Matrix.one_apply] using congrFun (congrFun ha i) l
    simp [hT, ite_smul]
  ext x
  rw [← b.sum_repr' x]
  simp [map_sum, map_smul, hb]

/-- A unitary corepresentation matrix of `v` in an orthonormal basis of a nonzero subspace `K` is
the matrix of a unitary corepresentation on `K` with the coefficients of `v`, the compression of
`v` to `K`; it has only scalar self-intertwiners when the matrix is irreducible. -/
theorem exists_compression {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (v : 𝓜(ℂ, compactTensor H A))
    {K : Submodule ℂ H} [CompleteSpace K] {n : ℕ} (c : OrthonormalBasis (Fin n) ℂ K)
    {w : Matrix (Fin n) (Fin n) A} (hvw : ∀ k l, IsMatrixCoefficient v (c k : H) (c l : H) (w k l))
    (hw : IsUnitaryCorepMatrix Δ w) (hirr : IsIrreducibleMatrix w) :
    ∃ V : 𝓜(ℂ, compactTensor K A), IsUnitaryCorepresentation Δ V ∧
      (∀ (x y : K) (a : A), IsMatrixCoefficient V x y a ↔ IsMatrixCoefficient v (x : H) y a) ∧
      ∀ S : K →L[ℂ] K, IsIntertwiner V V S → ∃ a : ℂ, S = a • 1 := by
  refine ⟨((matrixElement c w : compactTensor K A) : 𝓜(ℂ, compactTensor K A)),
    isUnitaryCorepresentation_matrixElement c hw, fun x y a => ?_,
    fun S hS => exists_eq_smul_one_of_isIntertwiner c hirr hS⟩
  have he : ‖c ⟨0, hirr.1⟩‖ = 1 := c.norm_eq_one _
  set e := c ⟨0, hirr.1⟩
  have he' : ‖(e : H)‖ = 1 := he
  let F : K →L⋆[ℂ] K →L[ℂ] A :=
    ((ContinuousLinearMap.compL ℂ K H A).flip K.subtypeL).comp ((coeff (e : H) v).comp K.subtypeL)
  have hxy : coeff (e : H) v (x : H) y =
      coeff e ((matrixElement c w : compactTensor K A) : 𝓜(ℂ, compactTensor K A)) x y := by
    refine sesquilinear_ext c (f := F) (fun k l => ?_) x y
    rw [coeff_matrixElement c he]
    exact (eq_coeff_of_isMatrixCoefficient he' (hvw k l)).symm
  constructor <;> intro h
  · rw [eq_coeff_of_isMatrixCoefficient he h, ← hxy]
    exact isMatrixCoefficient_coeff he' _ _
  · rw [eq_coeff_of_isMatrixCoefficient he' h, hxy]
    exact isMatrixCoefficient_coeff he _ _

end StandardForms.CompactQuantumGroup

end
