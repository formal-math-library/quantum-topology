import Canon.Lemmas.OblomkovRozansky.FreeHilbertWords
import Mathlib.RingTheory.Derivation.Basic

/-!
# Infinitesimal slices of word minor opens

Let an algebra `A` have a triple `(Z, v)` with unit word minor product, and a derivation `D` that
acts on it by an upper-triangular matrix `η`: `D Z = η Z - Z η` and `D v = η v`.  Then `D` acts on
the upper-triangular matrix `β` normalising the word matrix by `D β = -β η` and kills the entries
of the normalised triple (`derivation_upperNormaliser`, `derivation_normalised_family`,
`derivation_normalised_vec`).  If the entries of the triple and the inverse of the minor product
generate `A`, then so do the entries of `β`, the inverses of its diagonal entries and the entries
of the normalised triple (`adjoin_normalised_eq_top`).  These are the facts about the functions on
a word minor open that its Chevalley–Eilenberg complex for the unipotent radical needs.
-/

open Matrix

namespace OblomkovRozansky

variable {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A] {ι : Type*} {n : ℕ}

/-- The determinant of the normaliser is a unit. -/
theorem isUnit_det_upperNormaliser {M : Matrix (Fin n) (Fin n) A} (h : IsUnit (cornerMinors M)) :
    IsUnit (upperNormaliser M).det := by
  have hN := isLowerUnitriangular_upperNormaliser_mul h
  have : IsUnit ((upperNormaliser M * M).det) :=
    isUnit_det_of_cornerMinors (isUnit_cornerMinors_iff.mpr fun i => by simp [hN.cornerMinor])
  rw [det_mul] at this
  exact isUnit_of_mul_isUnit_left this

/-- An upper-triangular matrix times a lower unitriangular matrix vanishes on and above the
diagonal only if it is zero. -/
theorem eq_zero_of_mul_isLowerUnitriangular {X N : Matrix (Fin n) (Fin n) A}
    (hX : X.BlockTriangular id) (hN : IsLowerUnitriangular N)
    (h : ∀ ⦃i j⦄, i ≤ j → (X * N) i j = 0) : X = 0 := by
  have h1 : (1 + X) = 1 := by
    refine eq_one_of_isLowerUnitriangular (blockTriangular_one.add hX) hN fun i j hij => ?_
    rw [add_mul, one_mul, Matrix.add_apply, h hij, add_zero, hN hij]
  simpa using h1

variable (D : Derivation K A A)

/-- The Leibniz rule for a derivation applied entrywise to a product of matrices. -/
theorem derivation_map_mul (M N : Matrix (Fin n) (Fin n) A) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp [mul_apply, Matrix.map_apply, map_sum, D.leibniz, Finset.sum_add_distrib, smul_eq_mul,
    mul_comm, add_comm]

/-- The Leibniz rule for a derivation applied entrywise to a matrix times a vector. -/
theorem derivation_map_mulVec (M : Matrix (Fin n) (Fin n) A) (x : Fin n → A) :
    D ∘ (M *ᵥ x) = M.map D *ᵥ x + M *ᵥ (D ∘ x) := by
  funext i
  simp [mulVec, dotProduct, map_sum, D.leibniz, Finset.sum_add_distrib, smul_eq_mul, mul_comm,
    add_comm]

variable {D} {Z : ι → Matrix (Fin n) (Fin n) A} {v : Fin n → A}
  {η : Matrix (Fin n) (Fin n) A} {w : Fin n → List ι}

/-- The derivation acts on word vectors by the same matrix. -/
theorem derivation_wordVec (hZ : ∀ a, (Z a).map D = η * Z a - Z a * η)
    (hv : D ∘ v = η *ᵥ v) (l : List ι) : D ∘ wordVec Z v l = η *ᵥ wordVec Z v l := by
  induction l with
  | nil => exact hv
  | cons a l ih =>
    rw [wordVec, derivation_map_mulVec, hZ, ih, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
    abel

/-- The derivation acts on the word matrix from the left. -/
theorem derivation_wordMatrix (hZ : ∀ a, (Z a).map D = η * Z a - Z a * η)
    (hv : D ∘ v = η *ᵥ v) (w : Fin n → List ι) :
    (wordMatrix Z v w).map D = η * wordMatrix Z v w := by
  ext r i
  exact congrFun (derivation_wordVec hZ hv (w i)) r

/-- The derivation acts on the normaliser from the right by `-η`. -/
theorem derivation_upperNormaliser (hZ : ∀ a, (Z a).map D = η * Z a - Z a * η)
    (hv : D ∘ v = η *ᵥ v) (hη : η.BlockTriangular id)
    (hw : IsUnit (cornerMinors (wordMatrix Z v w))) :
    (upperNormaliser (wordMatrix Z v w)).map D = -(upperNormaliser (wordMatrix Z v w) * η) := by
  set M := wordMatrix Z v w
  set β := upperNormaliser M
  have hβ : β.BlockTriangular id := blockTriangular_upperNormaliser M
  have hdet : IsUnit β.det := isUnit_det_upperNormaliser hw
  have hN : IsLowerUnitriangular (β * M) := isLowerUnitriangular_upperNormaliser_mul hw
  have hinv : β⁻¹.BlockTriangular id := by
    have := Matrix.invertibleOfIsUnitDet _ hdet
    exact Matrix.blockTriangular_inv_of_blockTriangular hβ
  have hDβ : (β.map D).BlockTriangular id := fun i j hij => by simp [hβ hij]
  have hX : (β.map D + β * η) * β⁻¹ = 0 := by
    refine eq_zero_of_mul_isLowerUnitriangular ((hDβ.add (hβ.mul hη)).mul hinv) hN fun i j hij => ?_
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ hdet, add_mul, mul_assoc,
      ← derivation_wordMatrix hZ hv w, ← derivation_map_mul, Matrix.map_apply, hN hij, one_apply]
    split <;> simp
  have := congrArg (· * β) hX
  simp only [zero_mul, mul_assoc, nonsing_inv_mul _ hdet, mul_one] at this
  exact eq_neg_of_add_eq_zero_left this

/-- A derivation acting by a strictly upper-triangular matrix kills the diagonal of the
normaliser. -/
theorem derivation_upperNormaliser_diag (hZ : ∀ a, (Z a).map D = η * Z a - Z a * η)
    (hv : D ∘ v = η *ᵥ v) (hη : η.BlockTriangular id) (hη0 : ∀ i, η i i = 0)
    (hw : IsUnit (cornerMinors (wordMatrix Z v w))) (i : Fin n) :
    D (upperNormaliser (wordMatrix Z v w) i i) = 0 := by
  have h := congrFun₂ (derivation_upperNormaliser hZ hv hη hw) i i
  rwa [Matrix.map_apply, Matrix.neg_apply, mul_apply_self_of_blockTriangular
    (blockTriangular_upperNormaliser _) hη, hη0, mul_zero, neg_zero] at h

/-- The derivation kills the entries of the normalised matrices. -/
theorem derivation_normalised_family (hZ : ∀ a, (Z a).map D = η * Z a - Z a * η)
    (hv : D ∘ v = η *ᵥ v) (hη : η.BlockTriangular id)
    (hw : IsUnit (cornerMinors (wordMatrix Z v w))) (a : ι) :
    (upperNormaliser (wordMatrix Z v w) * Z a * (upperNormaliser (wordMatrix Z v w))⁻¹).map D
      = 0 := by
  set β := upperNormaliser (wordMatrix Z v w)
  have hdet : IsUnit β.det := isUnit_det_upperNormaliser hw
  have hDβ : β.map D = -(β * η) := derivation_upperNormaliser hZ hv hη hw
  have h := derivation_map_mul D (β * Z a * β⁻¹) β
  have e : β * Z a * β⁻¹ * β = β * Z a := nonsing_inv_mul_cancel_right _ _ hdet
  rw [e, derivation_map_mul D β, hDβ, hZ a, mul_neg, ← mul_assoc (β * Z a * β⁻¹) β η, e] at h
  have h0 : (β * Z a * β⁻¹).map D * β = 0 := by
    rw [mul_sub, neg_mul, ← mul_assoc, ← mul_assoc] at h
    have := h.symm
    rw [add_neg_eq_iff_eq_add] at this
    rw [this]
    abel
  have := congrArg (· * β⁻¹) h0
  simpa [mul_assoc, mul_nonsing_inv _ hdet] using this

/-- The derivation kills the entries of the normalised vector. -/
theorem derivation_normalised_vec (hZ : ∀ a, (Z a).map D = η * Z a - Z a * η)
    (hv : D ∘ v = η *ᵥ v) (hη : η.BlockTriangular id)
    (hw : IsUnit (cornerMinors (wordMatrix Z v w))) :
    D ∘ (upperNormaliser (wordMatrix Z v w) *ᵥ v) = 0 := by
  rw [derivation_map_mulVec, derivation_upperNormaliser hZ hv hη hw, hv, neg_mulVec,
    mulVec_mulVec, neg_add_cancel]

section Generators

variable (K) (Z) (v) (w)

/-- The entries of the normalised triple. -/
noncomputable def normalisedEntries : Set A :=
  Set.range (fun p : ι × Fin n × Fin n =>
      (upperNormaliser (wordMatrix Z v w) * Z p.1 * (upperNormaliser (wordMatrix Z v w))⁻¹)
        p.2.1 p.2.2) ∪
    Set.range (upperNormaliser (wordMatrix Z v w) *ᵥ v)

variable {K} {Z} {v} {w}

variable (K) in
/-- The normaliser, the inverses of its diagonal and the normalised triple generate the entries
of the triple and the inverse of the minor product. -/
theorem subset_adjoin_normalised (hw : IsUnit (cornerMinors (wordMatrix Z v w))) :
    Set.range (fun p : ι × Fin n × Fin n => Z p.1 p.2.1 p.2.2) ∪ Set.range v ∪
        {Ring.inverse (cornerMinors (wordMatrix Z v w))} ⊆
      (Algebra.adjoin K ((normalisedEntries Z v w ∪
          Set.range (fun i => Ring.inverse (upperNormaliser (wordMatrix Z v w) i i))) ∪
        Set.range (fun p : Fin n × Fin n => upperNormaliser (wordMatrix Z v w) p.1 p.2)) :
        Set A) := by
  set β := upperNormaliser (wordMatrix Z v w) with hβdef
  set S := Algebra.adjoin K ((normalisedEntries Z v w ∪
      Set.range (fun i => Ring.inverse (β i i))) ∪ Set.range (fun p : Fin n × Fin n => β p.1 p.2))
  have hS : ∀ {x : A}, x ∈ (normalisedEntries Z v w ∪
      Set.range (fun i => Ring.inverse (β i i))) ∪
        Set.range (fun p : Fin n × Fin n => β p.1 p.2) → x ∈ S :=
    fun hx => Algebra.subset_adjoin hx
  have hβ : ∀ i j, β i j ∈ S := fun i j => hS (Or.inr ⟨(i, j), rfl⟩)
  have htri : β.BlockTriangular id := blockTriangular_upperNormaliser _
  have hdet : IsUnit β.det := isUnit_det_upperNormaliser hw
  have hdiag : ∀ i, IsUnit (β i i) := by
    rw [det_of_isUpperTriangular htri] at hdet
    exact IsUnit.prod_univ_iff.mp hdet
  have hdiag' : ∀ i, Ring.inverse (β i i) ∈ S := fun i => hS (Or.inl (Or.inr ⟨i, rfl⟩))
  have hdetinv : Ring.inverse β.det ∈ S := by
    have : β.det * ∏ i, Ring.inverse (β i i) = 1 := by
      rw [det_of_isUpperTriangular htri, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => Ring.mul_inverse_cancel _ (hdiag i)
    rw [show Ring.inverse β.det = ∏ i, Ring.inverse (β i i) by
      rw [← mul_one (Ring.inverse β.det), ← this, ← mul_assoc, Ring.inverse_mul_cancel _ hdet,
        one_mul]]
    exact prod_mem fun i _ => hdiag' i
  have hinv : ∀ i j, β⁻¹ i j ∈ S := fun i j => by
    rw [inv_def, Matrix.smul_apply, smul_eq_mul]
    refine mul_mem hdetinv ?_
    rw [adjugate_apply, det_apply]
    refine sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    refine zsmul_mem (prod_mem fun r _ => ?_) _
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split
      · exact one_mem S
      · exact zero_mem S
    · exact hβ _ _
  have hZ : ∀ a r s, Z a r s ∈ S := fun a r s => by
    have e : Z a = β⁻¹ * (β * Z a * β⁻¹) * β := by
      rw [mul_assoc β, nonsing_inv_mul_cancel_left _ _ hdet,
        nonsing_inv_mul_cancel_right _ _ hdet]
    rw [e, mul_apply]
    refine sum_mem fun k _ => mul_mem ?_ (hβ _ _)
    rw [mul_apply]
    exact sum_mem fun l _ => mul_mem (hinv _ _) (hS (Or.inl (Or.inl (Or.inl ⟨(a, l, k), rfl⟩))))
  have hv : ∀ r, v r ∈ S := fun r => by
    have e : v = β⁻¹ *ᵥ (β *ᵥ v) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    rw [e]
    exact (show ∑ l, β⁻¹ r l * (β *ᵥ v) l ∈ S from
      sum_mem fun l _ => mul_mem (hinv _ _) (hS (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩)))))
  have hΦ : Ring.inverse (cornerMinors (wordMatrix Z v w)) ∈ S := by
    have h1 : (∏ i, ∏ r ∈ Finset.Ici i, β r r) * cornerMinors (wordMatrix Z v w) = 1 := by
      rw [← cornerMinors_mul htri, cornerMinors]
      exact Finset.prod_eq_one fun i _ =>
        (isLowerUnitriangular_upperNormaliser_mul hw).cornerMinor i
    rw [show Ring.inverse (cornerMinors (wordMatrix Z v w)) = ∏ i, ∏ r ∈ Finset.Ici i, β r r by
      rw [← one_mul (Ring.inverse (cornerMinors (wordMatrix Z v w))), ← h1, mul_assoc,
        Ring.mul_inverse_cancel _ hw, mul_one]]
    exact prod_mem fun i _ => prod_mem fun r _ => hβ r r
  rintro x ((⟨p, rfl⟩ | ⟨r, rfl⟩) | rfl)
  exacts [hZ _ _ _, hv r, hΦ]

/-- If the entries of the triple and the inverse of the minor product generate the algebra, so
do the normaliser, the inverses of its diagonal and the normalised triple. -/
theorem adjoin_normalised_eq_top (hw : IsUnit (cornerMinors (wordMatrix Z v w)))
    (hgen : Algebra.adjoin K (Set.range (fun p : ι × Fin n × Fin n => Z p.1 p.2.1 p.2.2) ∪
      Set.range v ∪ {Ring.inverse (cornerMinors (wordMatrix Z v w))}) = ⊤) :
    Algebra.adjoin K ((normalisedEntries Z v w ∪
        Set.range (fun i => Ring.inverse (upperNormaliser (wordMatrix Z v w) i i))) ∪
      Set.range (fun p : Fin n × Fin n => upperNormaliser (wordMatrix Z v w) p.1 p.2)) = ⊤ := by
  rw [eq_top_iff, ← hgen]
  exact Algebra.adjoin_le (subset_adjoin_normalised K hw)

end Generators

end OblomkovRozansky
