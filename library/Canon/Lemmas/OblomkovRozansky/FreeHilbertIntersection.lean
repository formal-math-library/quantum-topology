import Canon.Lemmas.OblomkovRozansky.FreeHilbertDerivation

/-!
# Slices of intersections of word minor opens

On the intersection of the open of a tuple `w` with the opens of further tuples `T` the slice of
`w` still works.  The normalised minor products of `T` are units killed by the derivations acting
by upper-triangular matrices (`derivation_inverse_normalised_cornerMinors`), and with the normaliser
and the normalised triple their inverses generate the functions on the intersection
(`adjoin_normalised_intersection_eq_top`).  So every term of the Čech complex of the cover by word
minors has the generators that the Euler contraction of a slice needs.
-/

open Matrix

namespace OblomkovRozansky

variable {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A] {ι : Type*} {n : ℕ}
  {Z : ι → Matrix (Fin n) (Fin n) A} {v : Fin n → A} {w w' : Fin n → List ι}

/-- The word matrix of the normalised triple is the normalised word matrix. -/
theorem wordMatrix_normalised (hw : IsUnit (cornerMinors (wordMatrix Z v w)))
    (w' : Fin n → List ι) :
    wordMatrix (fun a => upperNormaliser (wordMatrix Z v w) * Z a *
        (upperNormaliser (wordMatrix Z v w))⁻¹)
      (upperNormaliser (wordMatrix Z v w) *ᵥ v) w' =
    upperNormaliser (wordMatrix Z v w) * wordMatrix Z v w' := by
  let g := Matrix.GeneralLinearGroup.mk'' _ (isUnit_det_upperNormaliser hw)
  have hg : (g : Matrix (Fin n) (Fin n) A) = upperNormaliser (wordMatrix Z v w) := rfl
  have hgi : ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) =
      (upperNormaliser (wordMatrix Z v w))⁻¹ := by
    rw [Matrix.coe_units_inv, hg]
  have h := wordMatrix_conj (Z := Z) (v := v) g w'
  rwa [show conj g Z = fun a => upperNormaliser (wordMatrix Z v w) * Z a *
    (upperNormaliser (wordMatrix Z v w))⁻¹ by funext a; rw [conj, hgi, hg], hg] at h

/-- The minor product of a second tuple on the normalised triple. -/
theorem cornerMinors_normalised (hw : IsUnit (cornerMinors (wordMatrix Z v w)))
    (w' : Fin n → List ι) :
    cornerMinors (wordMatrix (fun a => upperNormaliser (wordMatrix Z v w) * Z a *
        (upperNormaliser (wordMatrix Z v w))⁻¹)
      (upperNormaliser (wordMatrix Z v w) *ᵥ v) w') =
    (∏ i, ∏ r ∈ Finset.Ici i, upperNormaliser (wordMatrix Z v w) r r) *
      cornerMinors (wordMatrix Z v w') := by
  rw [wordMatrix_normalised hw, cornerMinors_mul (blockTriangular_upperNormaliser _)]

/-- Where both minor products are units, so is the second one on the normalised triple. -/
theorem isUnit_cornerMinors_normalised (hw : IsUnit (cornerMinors (wordMatrix Z v w)))
    (hw' : IsUnit (cornerMinors (wordMatrix Z v w'))) :
    IsUnit (cornerMinors (wordMatrix (fun a => upperNormaliser (wordMatrix Z v w) * Z a *
        (upperNormaliser (wordMatrix Z v w))⁻¹)
      (upperNormaliser (wordMatrix Z v w) *ᵥ v) w')) := by
  rw [cornerMinors_normalised hw]
  refine (IsUnit.prod_univ_iff.mpr fun i => IsUnit.prod_iff.mpr fun r _ => ?_).mul hw'
  have hdet := isUnit_det_upperNormaliser hw
  rw [det_of_isUpperTriangular (blockTriangular_upperNormaliser _)] at hdet
  exact IsUnit.prod_univ_iff.mp hdet r

/-- A derivation kills the inverse of a unit that it kills. -/
theorem derivation_ringInverse (D : Derivation K A A) {x : A} (hu : IsUnit x) (hx : D x = 0) :
    D (Ring.inverse x) = 0 := by
  have h := congrArg D (Ring.mul_inverse_cancel x hu)
  rw [D.leibniz, hx, smul_zero, add_zero, D.map_one_eq_zero, smul_eq_mul] at h
  exact hu.mul_right_eq_zero.mp h

variable {D : Derivation K A A} {η : Matrix (Fin n) (Fin n) A}

/-- A derivation acting by an upper-triangular matrix kills the word vectors of the normalised
triple. -/
theorem derivation_normalised_wordVec (hZ : ∀ a, (Z a).map D = η * Z a - Z a * η)
    (hv : D ∘ v = η *ᵥ v) (hη : η.BlockTriangular id)
    (hw : IsUnit (cornerMinors (wordMatrix Z v w))) (l : List ι) :
    D ∘ wordVec (fun a => upperNormaliser (wordMatrix Z v w) * Z a *
        (upperNormaliser (wordMatrix Z v w))⁻¹)
      (upperNormaliser (wordMatrix Z v w) *ᵥ v) l = 0 := by
  rw [derivation_wordVec (η := 0) (fun a => by
      rw [derivation_normalised_family hZ hv hη hw a, Matrix.zero_mul, Matrix.mul_zero, sub_zero])
    (by rw [derivation_normalised_vec hZ hv hη hw, zero_mulVec]), zero_mulVec]

/-- A derivation acting by an upper-triangular matrix kills the inverses of the normalised minor
products. -/
theorem derivation_inverse_normalised_cornerMinors (hZ : ∀ a, (Z a).map D = η * Z a - Z a * η)
    (hv : D ∘ v = η *ᵥ v) (hη : η.BlockTriangular id)
    (hw : IsUnit (cornerMinors (wordMatrix Z v w)))
    (hw' : IsUnit (cornerMinors (wordMatrix Z v w'))) :
    D (Ring.inverse (cornerMinors (wordMatrix (fun a => upperNormaliser (wordMatrix Z v w) * Z a *
        (upperNormaliser (wordMatrix Z v w))⁻¹)
      (upperNormaliser (wordMatrix Z v w) *ᵥ v) w'))) = 0 := by
  refine derivation_ringInverse D (isUnit_cornerMinors_normalised hw hw') ?_
  set M := wordMatrix (fun a => upperNormaliser (wordMatrix Z v w) * Z a *
        (upperNormaliser (wordMatrix Z v w))⁻¹)
      (upperNormaliser (wordMatrix Z v w) *ᵥ v) w'
  have hM : ∀ r c, D (M r c) = 0 := fun r c =>
    congrFun (derivation_normalised_wordVec hZ hv hη hw (w' c)) r
  have hprod : ∀ {σ : Type} (s : Finset σ) (f : σ → A), (∀ i ∈ s, D (f i) = 0) →
      D (∏ i ∈ s, f i) = 0 := by
    classical
    intro σ s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hf
      rw [Finset.prod_insert ha, D.leibniz, hf a (Finset.mem_insert_self a s),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi), smul_zero, smul_zero, add_zero]
  refine hprod _ _ fun i _ => ?_
  rw [cornerMinor, det_apply, map_sum]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h0 : D (∏ r, cornerBlock M i (τ r) r) = 0 := hprod _ _ fun r _ => hM _ _
  rw [Units.smul_def, map_zsmul, h0, smul_zero]

variable (K) in
/-- On an intersection of word minor opens the normaliser of one tuple, the normalised triple and
the inverses of the other normalised minor products generate the functions. -/
theorem adjoin_normalised_intersection_eq_top (hw : IsUnit (cornerMinors (wordMatrix Z v w)))
    {T : Set (Fin n → List ι)} (hT : ∀ w' ∈ T, IsUnit (cornerMinors (wordMatrix Z v w')))
    (hgen : Algebra.adjoin K (Set.range (fun p : ι × Fin n × Fin n => Z p.1 p.2.1 p.2.2) ∪
      Set.range v ∪ {Ring.inverse (cornerMinors (wordMatrix Z v w))} ∪
      (fun w' => Ring.inverse (cornerMinors (wordMatrix Z v w'))) '' T) = ⊤) :
    Algebra.adjoin K ((normalisedEntries Z v w ∪
        Set.range (fun i => Ring.inverse (upperNormaliser (wordMatrix Z v w) i i)) ∪
        (fun w' => Ring.inverse (cornerMinors (wordMatrix
          (fun a => upperNormaliser (wordMatrix Z v w) * Z a *
            (upperNormaliser (wordMatrix Z v w))⁻¹)
          (upperNormaliser (wordMatrix Z v w) *ᵥ v) w'))) '' T) ∪
      Set.range (fun p : Fin n × Fin n => upperNormaliser (wordMatrix Z v w) p.1 p.2)) = ⊤ := by
  set β := upperNormaliser (wordMatrix Z v w)
  set S := Algebra.adjoin K ((normalisedEntries Z v w ∪
        Set.range (fun i => Ring.inverse (β i i)) ∪
        (fun w' => Ring.inverse (cornerMinors (wordMatrix
          (fun a => β * Z a * β⁻¹) (β *ᵥ v) w'))) '' T) ∪
      Set.range (fun p : Fin n × Fin n => β p.1 p.2))
  have h0 : Algebra.adjoin K ((normalisedEntries Z v w ∪
        Set.range (fun i => Ring.inverse (β i i))) ∪
      Set.range (fun p : Fin n × Fin n => β p.1 p.2)) ≤ S :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left)
  rw [eq_top_iff, ← hgen]
  refine Algebra.adjoin_le (Set.union_subset ((subset_adjoin_normalised K hw).trans h0) ?_)
  rintro _ ⟨w', hw'T, rfl⟩
  have hχ : (∏ i, ∏ r ∈ Finset.Ici i, β r r) ∈ S := prod_mem fun i _ => prod_mem fun r _ =>
    Algebra.subset_adjoin (Or.inr ⟨(r, r), rfl⟩)
  have hu := isUnit_cornerMinors_normalised hw (hT w' hw'T)
  have he := cornerMinors_normalised hw w'
  have key : Ring.inverse (cornerMinors (wordMatrix Z v w')) =
      (∏ i, ∏ r ∈ Finset.Ici i, β r r) * Ring.inverse (cornerMinors (wordMatrix
        (fun a => β * Z a * β⁻¹) (β *ᵥ v) w')) := by
    have h1 := Ring.mul_inverse_cancel _ hu
    rw [he] at h1 ⊢
    have h2 := congrArg (Ring.inverse (cornerMinors (wordMatrix Z v w')) * ·) h1
    simp only [mul_one] at h2
    rw [mul_assoc, ← mul_assoc (Ring.inverse (cornerMinors (wordMatrix Z v w'))),
      mul_comm (Ring.inverse (cornerMinors (wordMatrix Z v w'))), mul_assoc,
      ← mul_assoc (Ring.inverse (cornerMinors (wordMatrix Z v w'))),
      Ring.inverse_mul_cancel _ (hT w' hw'T), one_mul] at h2
    exact h2.symm
  show Ring.inverse (cornerMinors (wordMatrix Z v w')) ∈ S
  rw [key]
  exact mul_mem hχ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨w', hw'T, rfl⟩)))

end OblomkovRozansky
