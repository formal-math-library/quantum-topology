import Canon.KhovanovRozansky.Crossing
import Canon.MatrixFactorization.Complex
import Canon.MatrixFactorization.Functors
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Single

/-!
# Tests for the tensor product of complexes of graded factorizations

The differential of the tensor product on a summand `Xⁱ ⊗ Yʲ`: it is `d ⊗ 1` when the
differential of `Y` out of degree `j` vanishes and `(-1)ⁱ (1 ⊗ d)` when the differential of `X`
out of degree `i` vanishes. A term vanishes when all its summands do, and when `X` is concentrated
in one degree `i₀` the term of degree `i₀ + j` is `Xⁱ⁰ ⊗ Yʲ`; the first example is a factorization
placed in degree `0`.

For two complexes of two terms, in the degrees `a`, `a + 1` and `b`, `b + 1`, the tensor product
has the three terms `Xᵃ ⊗ Yᵇ`, the sum of `Xᵃ⁺¹ ⊗ Yᵇ` and `Xᵃ ⊗ Yᵇ⁺¹`, and `Xᵃ⁺¹ ⊗ Yᵇ⁺¹`, and the
differential out of the middle term is `(-1)ᵃ⁺¹ (1 ⊗ d)` on the first summand and `d ⊗ 1` on the
second. The second example is the tensor product of two homomorphisms `f : M₀ ⟶ M₁` and
`g : N₀ ⟶ N₁` placed in the degrees `0` and `1`: the square with differentials `f ⊗ 1 + 1 ⊗ g`
out of `M₀ ⊗ N₀`, then `-(1 ⊗ g)` on `M₁ ⊗ N₀` and `f ⊗ 1` on `M₀ ⊗ N₁`.

The basis of a term of the tensor product consists of the pairs of basis elements of the terms
of the two complexes, with parities and degrees added, so the numbers of basis elements multiply
and finite rank is kept. The third example is the tensor product `Cᵖ ⊗ Cᵠ` of the complexes of two
crossings, the first step of the complex of a diagram. For two positive crossings its terms are
free of ranks `16`, `32`, `16` in the degrees `0`, `1`, `2`, its differential is
`χ₀ ⊗ 1 + 1 ⊗ χ₀`, then `-(1 ⊗ χ₀)` and `χ₀ ⊗ 1`, and the differential is computed on a tensor
product of basis elements; for a positive and a negative crossing the same ranks sit in the
degrees `-1`, `0`, `1`. The fourth example is the product `(Cᵖ ⊗ Cᵠ) ⊗ Cʳ` of the complexes of
three crossings, as for the diagram of figure 44: its terms are free of ranks `64`, `192`, `192`,
`64` in four consecutive degrees, the first being minus the number of negative crossings.

The direct sum of a family of graded factorizations is a coproduct, and the tensor product is a
functor of two variables that preserves zero homomorphisms, so Mathlib's total complex
`HomologicalComplex.mapBifunctor` of two complexes is defined for it; the last test is an
isomorphism of complexes between `tensorComplex X Y` and that total complex.
-/

namespace MatrixFactorization

section

open CategoryTheory GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- Value. The differential of the tensor product of two complexes on the summand `Xⁱ ⊗ Yʲ` is
`d ⊗ 1`, into `Xⁱ⁺¹ ⊗ Yʲ`, plus `(-1)ⁱ (1 ⊗ d)`, into `Xⁱ ⊗ Yʲ⁺¹`. -/
theorem directSumι_tensorComplex_d (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (k i j : ℤ) (h : i + j = k) :
    directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩ ≫ (tensorComplex X Y).d k (k + 1)
      = tensorMap (X.d i (i + 1)) (𝟙 (Y.X j)) ≫
          directSumι (tensorComplexSummand X Y (k + 1)) ⟨(i + 1, j), by omega⟩
        + (i.negOnePow : ℤ) • (tensorMap (𝟙 (X.X i)) (Y.d j (j + 1)) ≫
          directSumι (tensorComplexSummand X Y (k + 1)) ⟨(i, j + 1), by omega⟩) := by
  rw [tensorComplex_d]
  exact directSumι_tensorComplexD X Y k i j h

/-- Value. Where the differential of `Y` out of degree `j` vanishes, the differential of the
tensor product on the summand `Xⁱ ⊗ Yʲ` is `d ⊗ 1`, without a sign. -/
theorem directSumι_tensorComplex_d_of_right (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (k i j : ℤ) (h : i + j = k)
    (hY : Y.d j (j + 1) = 0) :
    directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩ ≫ (tensorComplex X Y).d k (k + 1)
      = tensorMap (X.d i (i + 1)) (𝟙 (Y.X j)) ≫
          directSumι (tensorComplexSummand X Y (k + 1)) ⟨(i + 1, j), by omega⟩ := by
  rw [directSumι_tensorComplex_d, hY, tensorMap_zero_right, Limits.zero_comp, smul_zero,
    add_zero]

/-- Value. Where the differential of `X` out of degree `i` vanishes, the differential of the
tensor product on the summand `Xⁱ ⊗ Yʲ` is `1 ⊗ d` with the sign `(-1)ⁱ`. -/
theorem directSumι_tensorComplex_d_of_left (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (k i j : ℤ) (h : i + j = k)
    (hX : X.d i (i + 1) = 0) :
    directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩ ≫ (tensorComplex X Y).d k (k + 1)
      = (i.negOnePow : ℤ) • (tensorMap (𝟙 (X.X i)) (Y.d j (j + 1)) ≫
          directSumι (tensorComplexSummand X Y (k + 1)) ⟨(i, j + 1), by omega⟩) := by
  rw [directSumι_tensorComplex_d, hX, tensorMap_zero_left, Limits.zero_comp, zero_add]

/-- The tensor product of a zero object with a factorization is a zero object. -/
theorem GradedFactorization.isZero_tensor_of_left {M : GradedFactorization ι n w₁}
    (N : GradedFactorization ι n w₂) (h : Limits.IsZero M) : Limits.IsZero (M.tensor N) := by
  rw [Limits.IsZero.iff_id_eq_zero] at h ⊢
  rw [← tensorMap_id, h, tensorMap_zero_left]

/-- The tensor product of a factorization with a zero object is a zero object. -/
theorem GradedFactorization.isZero_tensor_of_right (M : GradedFactorization ι n w₁)
    {N : GradedFactorization ι n w₂} (h : Limits.IsZero N) : Limits.IsZero (M.tensor N) := by
  rw [Limits.IsZero.iff_id_eq_zero] at h ⊢
  rw [← tensorMap_id, h, tensorMap_zero_right]

/-- A direct sum of zero objects is a zero object. -/
theorem GradedFactorization.isZero_directSum {J : Type} [DecidableEq J]
    (F : J → GradedFactorization ι n w) (h : ∀ j, Limits.IsZero (F j)) :
    Limits.IsZero (directSum F) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine directSum_hom_ext F fun j => ?_
  exact (h j).eq_of_src _ _

/-- A direct sum all of whose summands but one are zero objects is isomorphic to that one. -/
theorem GradedFactorization.directSum_iso_of_isZero {J : Type} [DecidableEq J]
    (F : J → GradedFactorization ι n w) (j₀ : J) (h : ∀ j, j ≠ j₀ → Limits.IsZero (F j)) :
    Nonempty (directSum F ≅ F j₀) := by
  have key : ∀ j, ∃ φ : F j ⟶ F j₀, φ ≫ directSumι F j₀ = directSumι F j
      ∧ (j = j₀ → HEq φ (𝟙 (F j₀))) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      exact ⟨𝟙 _, Category.id_comp _, fun _ => HEq.rfl⟩
    · exact ⟨0, (h j hj).eq_of_src _ _, fun e => absurd e hj⟩
  choose φ hφ hφ' using key
  refine ⟨⟨directSumDesc F φ, directSumι F j₀, ?_, ?_⟩⟩
  · refine directSum_hom_ext F fun j => ?_
    rw [← Category.assoc, directSumι_desc, Category.comp_id, hφ]
  · rw [directSumι_desc]
    exact eq_of_heq (hφ' j₀ rfl)

/-- Property. A term of the tensor product of two complexes is a zero object when each of its
summands `Xⁱ ⊗ Yʲ` has a zero object for a factor. -/
theorem tensorComplex_X_isZero (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (k : ℤ)
    (h : ∀ i j, i + j = k → Limits.IsZero (X.X i) ∨ Limits.IsZero (Y.X j)) :
    Limits.IsZero ((tensorComplex X Y).X k) := by
  refine GradedFactorization.isZero_directSum _ fun p => ?_
  rcases h p.1.1 p.1.2 p.2 with h | h
  · exact GradedFactorization.isZero_tensor_of_left _ h
  · exact GradedFactorization.isZero_tensor_of_right _ h

/-- Property. When `X` is concentrated in the degree `i₀`, the term of degree `i₀ + j` of the
tensor product is `Xⁱ⁰ ⊗ Yʲ`. -/
theorem tensorComplex_X_iso_of_left (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (i₀ j : ℤ)
    (hX : ∀ i, i ≠ i₀ → Limits.IsZero (X.X i)) :
    Nonempty ((tensorComplex X Y).X (i₀ + j) ≅ (X.X i₀).tensor (Y.X j)) := by
  refine GradedFactorization.directSum_iso_of_isZero (tensorComplexSummand X Y (i₀ + j))
    ⟨(i₀, j), rfl⟩ fun p hp => ?_
  have h1 : p.1.1 ≠ i₀ := by
    intro e
    apply hp
    have h2 := p.2
    refine Subtype.ext (Prod.ext e ?_)
    simp only at h2 ⊢
    omega
  exact GradedFactorization.isZero_tensor_of_left _ (hX _ h1)

/-- The tensor product of two isomorphisms of graded factorizations is an isomorphism. -/
theorem GradedFactorization.nonempty_tensor_iso {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (e : M ≅ M') (e' : N ≅ N') :
    Nonempty (M.tensor N ≅ M'.tensor N') :=
  ⟨⟨tensorMap e.hom e'.hom, tensorMap e.inv e'.inv,
    by rw [← tensorMap_comp, e.hom_inv_id, e'.hom_inv_id, tensorMap_id],
    by rw [← tensorMap_comp, e.inv_hom_id, e'.inv_hom_id, tensorMap_id]⟩⟩

/-- Example. For a factorization `M` placed in degree `0` and a complex `Y`, the term of degree
`0 + j` of the tensor product is `M ⊗ Yʲ`. -/
theorem tensorComplex_single_X_iso (M : GradedFactorization ι n w₁)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (j : ℤ) :
    Nonempty ((tensorComplex ((HomologicalComplex.single (GradedFactorization ι n w₁)
      (ComplexShape.up ℤ) 0).obj M) Y).X (0 + j) ≅ M.tensor (Y.X j)) := by
  obtain ⟨e⟩ := tensorComplex_X_iso_of_left ((HomologicalComplex.single
    (GradedFactorization ι n w₁) (ComplexShape.up ℤ) 0).obj M) Y 0 j
    (fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
  obtain ⟨e'⟩ := GradedFactorization.nonempty_tensor_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M) (Iso.refl (Y.X j))
  exact ⟨e ≪≫ e'⟩

/-- Example. For a factorization `M` placed in degree `0` and a complex `Y`, the differential of
the tensor product on the summand of `M` and `Yʲ` is `1 ⊗ d`, without a sign. -/
theorem directSumι_tensorComplex_single_d (M : GradedFactorization ι n w₁)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (j : ℤ) :
    directSumι (tensorComplexSummand ((HomologicalComplex.single (GradedFactorization ι n w₁)
        (ComplexShape.up ℤ) 0).obj M) Y (0 + j)) ⟨(0, j), rfl⟩
        ≫ (tensorComplex ((HomologicalComplex.single (GradedFactorization ι n w₁)
          (ComplexShape.up ℤ) 0).obj M) Y).d (0 + j) (0 + j + 1)
      = tensorMap (𝟙 _) (Y.d j (j + 1)) ≫
          directSumι (tensorComplexSummand ((HomologicalComplex.single
            (GradedFactorization ι n w₁) (ComplexShape.up ℤ) 0).obj M) Y (0 + j + 1))
            ⟨(0, j + 1), by omega⟩ := by
  rw [directSumι_tensorComplex_d_of_left _ _ _ _ _ _ (HomologicalComplex.single_obj_d _ _ _ _ _),
    Int.negOnePow_zero, Units.val_one, one_smul]

/-- The inclusion of a summand of a direct sum all of whose other summands are zero objects is an
isomorphism. -/
theorem GradedFactorization.isIso_directSumι_of_isZero {J : Type} [DecidableEq J]
    (F : J → GradedFactorization ι n w) (j₀ : J) (h : ∀ j, j ≠ j₀ → Limits.IsZero (F j)) :
    IsIso (directSumι F j₀) := by
  have key : ∀ j, ∃ φ : F j ⟶ F j₀, φ ≫ directSumι F j₀ = directSumι F j
      ∧ (j = j₀ → HEq φ (𝟙 (F j₀))) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      exact ⟨𝟙 _, Category.id_comp _, fun _ => HEq.rfl⟩
    · exact ⟨0, (h j hj).eq_of_src _ _, fun e => absurd e hj⟩
  choose φ hφ hφ' using key
  refine ⟨directSumDesc F φ, ?_, ?_⟩
  · rw [directSumι_desc]
    exact eq_of_heq (hφ' j₀ rfl)
  · refine directSum_hom_ext F fun j => ?_
    rw [← Category.assoc, directSumι_desc, Category.comp_id, hφ]

/-- The tensor product of two isomorphisms of graded factorizations is an isomorphism. -/
theorem GradedFactorization.isIso_tensorMap {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (f : M ⟶ M') (g : N ⟶ N') [IsIso f] [IsIso g] :
    IsIso (tensorMap f g) :=
  ⟨tensorMap (inv f) (inv g),
    by rw [← tensorMap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, tensorMap_id],
    by rw [← tensorMap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, tensorMap_id]⟩

/-- Two tensor products of homomorphisms followed by a third homomorphism compose factor by
factor. -/
theorem GradedFactorization.tensorMap_comp_assoc {M M' M'' : GradedFactorization ι n w₁}
    {N N' N'' : GradedFactorization ι n w₂} {P : GradedFactorization ι n (w₁ + w₂)} (f : M ⟶ M')
    (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') (h : M''.tensor N'' ⟶ P) :
    tensorMap f g ≫ tensorMap f' g' ≫ h = tensorMap (f ≫ f') (g ≫ g') ≫ h := by
  rw [← Category.assoc, ← tensorMap_comp]

/-- The inclusion of the summand `Xⁱ ⊗ Yʲ` into the term of degree `k = i + j` of the tensor
product of two complexes. -/
noncomputable def tensorComplexι (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (i j k : ℤ) (h : i + j = k) :
    (X.X i).tensor (Y.X j) ⟶ (tensorComplex X Y).X k :=
  directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩

/-- Value. The differential of the tensor product from degree `k` to degree `k' = k + 1` on the
summand `Xⁱ ⊗ Yʲ`, with `i' = i + 1` and `j' = j + 1`: it is `d ⊗ 1`, into `Xⁱ' ⊗ Yʲ`, plus
`(-1)ⁱ (1 ⊗ d)`, into `Xⁱ ⊗ Yʲ'`. -/
theorem tensorComplexι_d (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (i i' j j' k k' : ℤ) (h : i + j = k)
    (hi : i + 1 = i') (hj : j + 1 = j') (hk : k + 1 = k') :
    tensorComplexι X Y i j k h ≫ (tensorComplex X Y).d k k'
      = tensorMap (X.d i i') (𝟙 (Y.X j)) ≫ tensorComplexι X Y i' j k' (by omega)
        + (i.negOnePow : ℤ) • (tensorMap (𝟙 (X.X i)) (Y.d j j') ≫
          tensorComplexι X Y i j' k' (by omega)) := by
  subst hk hi hj
  exact directSumι_tensorComplex_d X Y k i j h

/-- A summand `Xⁱ ⊗ Yʲ` of the tensor product of a complex `X` in the degrees `a`, `a + 1` and a
complex `Y` in the degrees `b`, `b + 1` is a zero object unless `i` is `a` or `a + 1` and `j` is
`b` or `b + 1`. -/
theorem tensorComplexSummand_isZero_of_two_terms
    (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (a b : ℤ)
    (hX : ∀ i, i ≠ a → i ≠ a + 1 → Limits.IsZero (X.X i))
    (hY : ∀ j, j ≠ b → j ≠ b + 1 → Limits.IsZero (Y.X j)) (k : ℤ)
    (p : {p : ℤ × ℤ // p.1 + p.2 = k})
    (hp : ¬ ((p.1.1 = a ∨ p.1.1 = a + 1) ∧ (p.1.2 = b ∨ p.1.2 = b + 1))) :
    Limits.IsZero (tensorComplexSummand X Y k p) := by
  by_cases hi : p.1.1 = a ∨ p.1.1 = a + 1
  · exact GradedFactorization.isZero_tensor_of_right _
      (hY _ (fun e => hp ⟨hi, Or.inl e⟩) (fun e => hp ⟨hi, Or.inr e⟩))
  · exact GradedFactorization.isZero_tensor_of_left _
      (hX _ (fun e => hi (Or.inl e)) (fun e => hi (Or.inr e)))

/-- Property. For complexes `X` in the degrees `a`, `a + 1` and `Y` in the degrees `b`, `b + 1`,
the tensor product vanishes outside the degrees `a + b`, `a + b + 1` and `a + b + 2`. -/
theorem tensorComplex_X_isZero_of_two_terms (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (a b : ℤ)
    (hX : ∀ i, i ≠ a → i ≠ a + 1 → Limits.IsZero (X.X i))
    (hY : ∀ j, j ≠ b → j ≠ b + 1 → Limits.IsZero (Y.X j)) (k : ℤ)
    (h0 : k ≠ a + b) (h1 : k ≠ a + b + 1) (h2 : k ≠ a + b + 2) :
    Limits.IsZero ((tensorComplex X Y).X k) := by
  refine GradedFactorization.isZero_directSum _ fun p => ?_
  refine tensorComplexSummand_isZero_of_two_terms X Y a b hX hY k p fun e => ?_
  have h3 := p.2
  omega

/-- Property. For complexes `X` in the degrees `a`, `a + 1` and `Y` in the degrees `b`, `b + 1`,
the term of degree `a + b` of the tensor product is `Xᵃ ⊗ Yᵇ`: the inclusion of this summand is
an isomorphism. -/
theorem isIso_tensorComplexι_of_two_terms_bot
    (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (a b k : ℤ)
    (hX : ∀ i, i ≠ a → i ≠ a + 1 → Limits.IsZero (X.X i))
    (hY : ∀ j, j ≠ b → j ≠ b + 1 → Limits.IsZero (Y.X j)) (h : a + b = k) :
    IsIso (tensorComplexι X Y a b k h) := by
  refine GradedFactorization.isIso_directSumι_of_isZero (tensorComplexSummand X Y k)
    ⟨(a, b), h⟩ fun p hp => ?_
  refine tensorComplexSummand_isZero_of_two_terms X Y a b hX hY k p fun e => ?_
  have h3 := p.2
  have h4 : ¬ (p.1.1 = a ∧ p.1.2 = b) := fun e => hp (Subtype.ext (Prod.ext e.1 e.2))
  omega

/-- Property. For complexes `X` in the degrees `a`, `a' = a + 1` and `Y` in the degrees `b`,
`b' = b + 1`, the term of degree `a' + b'` of the tensor product is `Xᵃ' ⊗ Yᵇ'`: the inclusion of
this summand is an isomorphism. -/
theorem isIso_tensorComplexι_of_two_terms_top
    (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (a a' b b' k : ℤ)
    (hX : ∀ i, i ≠ a → i ≠ a + 1 → Limits.IsZero (X.X i))
    (hY : ∀ j, j ≠ b → j ≠ b + 1 → Limits.IsZero (Y.X j)) (ha : a + 1 = a') (hb : b + 1 = b')
    (h : a' + b' = k) : IsIso (tensorComplexι X Y a' b' k h) := by
  refine GradedFactorization.isIso_directSumι_of_isZero (tensorComplexSummand X Y k)
    ⟨(a', b'), h⟩ fun p hp => ?_
  refine tensorComplexSummand_isZero_of_two_terms X Y a b hX hY k p fun e => ?_
  have h3 := p.2
  have h4 : ¬ (p.1.1 = a' ∧ p.1.2 = b') := fun e => hp (Subtype.ext (Prod.ext e.1 e.2))
  omega

/-- Property. For complexes `X` in the degrees `a`, `a' = a + 1` and `Y` in the degrees `b`,
`b' = b + 1`, the term of degree `a + b + 1` of the tensor product is the sum of `Xᵃ' ⊗ Yᵇ` and
`Xᵃ ⊗ Yᵇ'`: a homomorphism out of it is a pair of homomorphisms out of the two. -/
theorem tensorComplexι_desc_of_two_terms_mid (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (a a' b b' k : ℤ)
    (hX : ∀ i, i ≠ a → i ≠ a + 1 → Limits.IsZero (X.X i))
    (hY : ∀ j, j ≠ b → j ≠ b + 1 → Limits.IsZero (Y.X j)) (ha : a + 1 = a') (hb : b + 1 = b')
    (h : a' + b = k) (h' : a + b' = k) (N : GradedFactorization ι n (w₁ + w₂))
    (f : (X.X a').tensor (Y.X b) ⟶ N) (g : (X.X a).tensor (Y.X b') ⟶ N) :
    ∃! ψ : (tensorComplex X Y).X k ⟶ N,
      tensorComplexι X Y a' b k h ≫ ψ = f ∧ tensorComplexι X Y a b' k h' ≫ ψ = g := by
  have key : ∀ p : {p : ℤ × ℤ // p.1 + p.2 = k}, ∃ φ : tensorComplexSummand X Y _ p ⟶ N,
      (p = ⟨(a', b), h⟩ → HEq φ f) ∧ (p = ⟨(a, b'), h'⟩ → HEq φ g) := by
    intro p
    by_cases h1 : p = ⟨(a', b), h⟩
    · subst h1
      refine ⟨f, fun _ => HEq.rfl, fun e => absurd (congrArg (fun q => q.1.1) e) ?_⟩
      simp only
      omega
    · by_cases h2 : p = ⟨(a, b'), h'⟩
      · subst h2
        exact ⟨g, fun e => absurd e h1, fun _ => HEq.rfl⟩
      · exact ⟨0, fun e => absurd e h1, fun e => absurd e h2⟩
  choose φ hφ hφ' using key
  refine ⟨directSumDesc _ φ, ⟨?_, ?_⟩, fun ψ hψ => ?_⟩
  · exact (directSumι_desc _ φ _).trans (eq_of_heq (hφ _ rfl))
  · exact (directSumι_desc _ φ _).trans (eq_of_heq (hφ' _ rfl))
  · refine directSum_hom_ext _ fun p => ?_
    rw [directSumι_desc]
    by_cases h1 : p = ⟨(a', b), h⟩
    · subst h1
      exact hψ.1.trans (eq_of_heq (hφ _ rfl)).symm
    · by_cases h2 : p = ⟨(a, b'), h'⟩
      · subst h2
        exact hψ.2.trans (eq_of_heq (hφ' _ rfl)).symm
      · refine (tensorComplexSummand_isZero_of_two_terms X Y a b hX hY k p fun e => ?_).eq_of_src
          _ _
        have h3 := p.2
        have h4 : ¬ (p.1.1 = a' ∧ p.1.2 = b) := fun e => h1 (Subtype.ext (Prod.ext e.1 e.2))
        have h5 : ¬ (p.1.1 = a ∧ p.1.2 = b') := fun e => h2 (Subtype.ext (Prod.ext e.1 e.2))
        omega

/-- Value. For complexes `X` in the degrees `a`, `a' = a + 1` and `Y` in the degrees `b`,
`b' = b + 1`, the differential of the tensor product on the summand `Xᵃ' ⊗ Yᵇ` of the middle term
is `(-1)ᵃ' (1 ⊗ d)`, into `Xᵃ' ⊗ Yᵇ'`. -/
theorem tensorComplexι_d_of_two_terms_left (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (a a' b b' k k' : ℤ)
    (hX : ∀ i, i ≠ a → i ≠ a + 1 → Limits.IsZero (X.X i)) (ha : a + 1 = a') (hb : b + 1 = b')
    (h : a' + b = k) (hk : k + 1 = k') :
    tensorComplexι X Y a' b k h ≫ (tensorComplex X Y).d k k'
      = (a'.negOnePow : ℤ) • (tensorMap (𝟙 (X.X a')) (Y.d b b') ≫
          tensorComplexι X Y a' b' k' (by omega)) := by
  rw [tensorComplexι_d X Y a' (a' + 1) b b' k k' h rfl hb hk,
    (hX (a' + 1) (by omega) (by omega)).eq_of_tgt (X.d a' (a' + 1)) 0, tensorMap_zero_left,
    Limits.zero_comp, zero_add]

/-- Value. For complexes `X` in the degrees `a`, `a' = a + 1` and `Y` in the degrees `b`,
`b' = b + 1`, the differential of the tensor product on the summand `Xᵃ ⊗ Yᵇ'` of the middle term
is `d ⊗ 1`, into `Xᵃ' ⊗ Yᵇ'`. -/
theorem tensorComplexι_d_of_two_terms_right (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (a a' b b' k k' : ℤ)
    (hY : ∀ j, j ≠ b → j ≠ b + 1 → Limits.IsZero (Y.X j)) (ha : a + 1 = a') (hb : b + 1 = b')
    (h : a + b' = k) (hk : k + 1 = k') :
    tensorComplexι X Y a b' k h ≫ (tensorComplex X Y).d k k'
      = tensorMap (X.d a a') (𝟙 (Y.X b')) ≫ tensorComplexι X Y a' b' k' (by omega) := by
  rw [tensorComplexι_d X Y a a' b' (b' + 1) k k' h ha rfl hk,
    (hY (b' + 1) (by omega) (by omega)).eq_of_tgt (Y.d b' (b' + 1)) 0, tensorMap_zero_right,
    Limits.zero_comp, smul_zero, add_zero]

variable {M₀ M₁ : GradedFactorization ι n w₁} {N₀ N₁ : GradedFactorization ι n w₂}

/-- The complex of two terms with a homomorphism `f : M₀ ⟶ M₁` from degree `0` to degree `1`. -/
noncomputable abbrev twoTermComplex (f : M₀ ⟶ M₁) :
    CochainComplex (GradedFactorization ι n w₁) ℤ :=
  HomologicalComplex.double f (show (ComplexShape.up ℤ).Rel 0 1 by simp)

/-- The inclusion of `M₀ ⊗ N₀` into the term of degree `0` of the tensor product of the complexes
`f : M₀ ⟶ M₁` and `g : N₀ ⟶ N₁`. -/
noncomputable def squareι₀₀ (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) :
    M₀.tensor N₀ ⟶ (tensorComplex (twoTermComplex f) (twoTermComplex g)).X 0 :=
  tensorMap (HomologicalComplex.doubleXIso₀ f _).inv (HomologicalComplex.doubleXIso₀ g _).inv ≫
    tensorComplexι (twoTermComplex f) (twoTermComplex g) 0 0 0 rfl

/-- The inclusion of `M₁ ⊗ N₀` into the term of degree `1` of the tensor product of the complexes
`f : M₀ ⟶ M₁` and `g : N₀ ⟶ N₁`. -/
noncomputable def squareι₁₀ (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) :
    M₁.tensor N₀ ⟶ (tensorComplex (twoTermComplex f) (twoTermComplex g)).X 1 :=
  tensorMap (HomologicalComplex.doubleXIso₁ f _ (by decide)).inv
      (HomologicalComplex.doubleXIso₀ g _).inv ≫
    tensorComplexι (twoTermComplex f) (twoTermComplex g) 1 0 1 rfl

/-- The inclusion of `M₀ ⊗ N₁` into the term of degree `1` of the tensor product of the complexes
`f : M₀ ⟶ M₁` and `g : N₀ ⟶ N₁`. -/
noncomputable def squareι₀₁ (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) :
    M₀.tensor N₁ ⟶ (tensorComplex (twoTermComplex f) (twoTermComplex g)).X 1 :=
  tensorMap (HomologicalComplex.doubleXIso₀ f _).inv
      (HomologicalComplex.doubleXIso₁ g _ (by decide)).inv ≫
    tensorComplexι (twoTermComplex f) (twoTermComplex g) 0 1 1 rfl

/-- The inclusion of `M₁ ⊗ N₁` into the term of degree `2` of the tensor product of the complexes
`f : M₀ ⟶ M₁` and `g : N₀ ⟶ N₁`. -/
noncomputable def squareι₁₁ (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) :
    M₁.tensor N₁ ⟶ (tensorComplex (twoTermComplex f) (twoTermComplex g)).X 2 :=
  tensorMap (HomologicalComplex.doubleXIso₁ f _ (by decide)).inv
      (HomologicalComplex.doubleXIso₁ g _ (by decide)).inv ≫
    tensorComplexι (twoTermComplex f) (twoTermComplex g) 1 1 2 rfl

/-- Example. The tensor product of the complexes `f : M₀ ⟶ M₁` and `g : N₀ ⟶ N₁`, both in the
degrees `0` and `1`, vanishes outside the degrees `0`, `1` and `2`. -/
theorem tensorComplex_twoTermComplex_X_isZero (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) (k : ℤ) (h0 : k ≠ 0)
    (h1 : k ≠ 1) (h2 : k ≠ 2) :
    Limits.IsZero ((tensorComplex (twoTermComplex f) (twoTermComplex g)).X k) :=
  tensorComplex_X_isZero_of_two_terms _ _ 0 0
    (fun i hi hi' => HomologicalComplex.isZero_double_X f _ i hi (by omega))
    (fun j hj hj' => HomologicalComplex.isZero_double_X g _ j hj (by omega)) k
    (by omega) (by omega) (by omega)

/-- Example. The term of degree `0` of the tensor product of the complexes `f : M₀ ⟶ M₁` and
`g : N₀ ⟶ N₁` is `M₀ ⊗ N₀`. -/
theorem isIso_squareι₀₀ (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) : IsIso (squareι₀₀ f g) := by
  have h1 := GradedFactorization.isIso_tensorMap (HomologicalComplex.doubleXIso₀ f
    (show (ComplexShape.up ℤ).Rel 0 1 by simp)).inv (HomologicalComplex.doubleXIso₀ g
    (show (ComplexShape.up ℤ).Rel 0 1 by simp)).inv
  have h2 := isIso_tensorComplexι_of_two_terms_bot (twoTermComplex f) (twoTermComplex g) 0 0 0
    (fun i hi hi' => HomologicalComplex.isZero_double_X f _ i hi (by omega))
    (fun j hj hj' => HomologicalComplex.isZero_double_X g _ j hj (by omega)) rfl
  exact IsIso.comp_isIso

/-- Example. The term of degree `2` of the tensor product of the complexes `f : M₀ ⟶ M₁` and
`g : N₀ ⟶ N₁` is `M₁ ⊗ N₁`. -/
theorem isIso_squareι₁₁ (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) : IsIso (squareι₁₁ f g) := by
  have h1 := GradedFactorization.isIso_tensorMap (HomologicalComplex.doubleXIso₁ f
    (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide)).inv (HomologicalComplex.doubleXIso₁ g
    (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide)).inv
  have h2 := isIso_tensorComplexι_of_two_terms_top (twoTermComplex f) (twoTermComplex g) 0 1 0 1 2
    (fun i hi hi' => HomologicalComplex.isZero_double_X f _ i hi (by omega))
    (fun j hj hj' => HomologicalComplex.isZero_double_X g _ j hj (by omega)) rfl rfl rfl
  exact IsIso.comp_isIso

/-- Example. The term of degree `1` of the tensor product of the complexes `f : M₀ ⟶ M₁` and
`g : N₀ ⟶ N₁` is the sum of `M₁ ⊗ N₀` and `M₀ ⊗ N₁`: a homomorphism out of it is a pair of
homomorphisms out of the two. -/
theorem squareι_desc (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) (P : GradedFactorization ι n (w₁ + w₂))
    (φ : M₁.tensor N₀ ⟶ P) (φ' : M₀.tensor N₁ ⟶ P) :
    ∃! ψ : (tensorComplex (twoTermComplex f) (twoTermComplex g)).X 1 ⟶ P,
      squareι₁₀ f g ≫ ψ = φ ∧ squareι₀₁ f g ≫ ψ = φ' := by
  obtain ⟨ψ, hψ, huniq⟩ := tensorComplexι_desc_of_two_terms_mid (twoTermComplex f)
    (twoTermComplex g) 0 1 0 1 1
    (fun i hi hi' => HomologicalComplex.isZero_double_X f _ i hi (by omega))
    (fun j hj hj' => HomologicalComplex.isZero_double_X g _ j hj (by omega)) rfl rfl rfl rfl P
    (tensorMap (HomologicalComplex.doubleXIso₁ f _ (by decide)).hom
      (HomologicalComplex.doubleXIso₀ g _).hom ≫ φ)
    (tensorMap (HomologicalComplex.doubleXIso₀ f _).hom
      (HomologicalComplex.doubleXIso₁ g _ (by decide)).hom ≫ φ')
  refine ⟨ψ, ⟨?_, ?_⟩, fun ψ' hψ' => huniq ψ' ⟨?_, ?_⟩⟩
  · rw [squareι₁₀, Category.assoc, hψ.1, ← Category.assoc, ← tensorMap_comp, Iso.inv_hom_id,
      Iso.inv_hom_id, tensorMap_id, Category.id_comp]
  · rw [squareι₀₁, Category.assoc, hψ.2, ← Category.assoc, ← tensorMap_comp, Iso.inv_hom_id,
      Iso.inv_hom_id, tensorMap_id, Category.id_comp]
  · rw [← hψ'.1, squareι₁₀, Category.assoc, ← Category.assoc, ← tensorMap_comp, Iso.hom_inv_id,
      Iso.hom_inv_id, tensorMap_id, Category.id_comp]
  · rw [← hψ'.2, squareι₀₁, Category.assoc, ← Category.assoc, ← tensorMap_comp, Iso.hom_inv_id,
      Iso.hom_inv_id, tensorMap_id, Category.id_comp]

/-- Example. The tensor product of the complexes `f : M₀ ⟶ M₁` and `g : N₀ ⟶ N₁`, both in the
degrees `0` and `1`: out of `M₀ ⊗ N₀` the differential is `f ⊗ 1`, into `M₁ ⊗ N₀`, plus `1 ⊗ g`,
into `M₀ ⊗ N₁`. -/
theorem squareι₀₀_d (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) :
    squareι₀₀ f g ≫ (tensorComplex (twoTermComplex f) (twoTermComplex g)).d 0 1
      = tensorMap f (𝟙 N₀) ≫ squareι₁₀ f g + tensorMap (𝟙 M₀) g ≫ squareι₀₁ f g := by
  have h := tensorComplexι_d (twoTermComplex f) (twoTermComplex g) 0 1 0 1 0 1 rfl rfl rfl rfl
  rw [HomologicalComplex.double_d f _ (by decide), HomologicalComplex.double_d g _ (by decide),
    Int.negOnePow_zero, Units.val_one, one_smul] at h
  rw [squareι₀₀, Category.assoc, h, Preadditive.comp_add]
  simp only [squareι₁₀, squareι₀₁, GradedFactorization.tensorMap_comp_assoc,
    Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]

/-- Example. In the tensor product of the complexes `f : M₀ ⟶ M₁` and `g : N₀ ⟶ N₁`, the
differential out of `M₁ ⊗ N₀` is `-(1 ⊗ g)`, into `M₁ ⊗ N₁`: the sign is `(-1)¹`. -/
theorem squareι₁₀_d (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) :
    squareι₁₀ f g ≫ (tensorComplex (twoTermComplex f) (twoTermComplex g)).d 1 2
      = -(tensorMap (𝟙 M₁) g ≫ squareι₁₁ f g) := by
  have h := tensorComplexι_d (twoTermComplex f) (twoTermComplex g) 1 2 0 1 1 2 rfl rfl rfl rfl
  rw [HomologicalComplex.double_d_eq_zero₀ f _ 1 2 (by decide),
    HomologicalComplex.double_d g _ (by decide), tensorMap_zero_left, Limits.zero_comp, zero_add,
    Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul] at h
  rw [squareι₁₀, Category.assoc, h, Preadditive.comp_neg]
  simp only [squareι₁₁, GradedFactorization.tensorMap_comp_assoc, Iso.inv_hom_id_assoc,
    Category.comp_id, Category.id_comp]

/-- Example. In the tensor product of the complexes `f : M₀ ⟶ M₁` and `g : N₀ ⟶ N₁`, the
differential out of `M₀ ⊗ N₁` is `f ⊗ 1`, into `M₁ ⊗ N₁`, without a sign. -/
theorem squareι₀₁_d (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁) :
    squareι₀₁ f g ≫ (tensorComplex (twoTermComplex f) (twoTermComplex g)).d 1 2
      = tensorMap f (𝟙 N₁) ≫ squareι₁₁ f g := by
  have h := tensorComplexι_d (twoTermComplex f) (twoTermComplex g) 0 1 1 2 1 2 rfl rfl rfl rfl
  rw [HomologicalComplex.double_d_eq_zero₀ g _ 1 2 (by decide),
    HomologicalComplex.double_d f _ (by decide), tensorMap_zero_right, Limits.zero_comp,
    smul_zero, add_zero] at h
  rw [squareι₀₁, Category.assoc, h]
  simp only [squareι₁₁, GradedFactorization.tensorMap_comp_assoc, Iso.inv_hom_id_assoc,
    Category.comp_id, Category.id_comp]

end

section crossings

open CategoryTheory GradedFactorization KhovanovRozansky

variable {ι : Type} {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- A zero object among the graded factorizations has no basis element. -/
theorem GradedFactorization.isEmpty_gen_of_isZero (M : GradedFactorization ι n w)
    (hM : Limits.IsZero M) : IsEmpty M.Gen := by
  refine ⟨fun g => M.basis.ne_zero g ?_⟩
  have h : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  exact LinearMap.congr_fun (congrArg Subtype.val h) (M.basis g)

/-- Property. The basis elements of the term of degree `k` of the tensor product of two complexes
are the pairs of a basis element of `Xⁱ` and a basis element of `Yᵏ⁻ⁱ`, and the parities and the
degrees of the two basis elements add. -/
theorem exists_gen_tensorComplex_X_equiv (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (k : ℤ) :
    ∃ e : (Σ i : ℤ, (X.X i).Gen × (Y.X (k - i)).Gen) ≃ ((tensorComplex X Y).X k).Gen,
      ∀ x, ((tensorComplex X Y).X k).parity (e x)
            = (X.X x.1).parity x.2.1 + (Y.X (k - x.1)).parity x.2.2 ∧
          ((tensorComplex X Y).X k).deg (e x)
            = (X.X x.1).deg x.2.1 + (Y.X (k - x.1)).deg x.2.2 :=
  ⟨Equiv.sigmaCongrLeft (β := fun p : {p : ℤ × ℤ // p.1 + p.2 = k} =>
      (X.X p.1.1).Gen × (Y.X p.1.2).Gen)
    ⟨fun i => ⟨(i, k - i), by simp⟩, fun p => p.1.1,
      fun i => rfl, fun p => Subtype.ext (Prod.ext rfl (by have := p.2; simp only; omega))⟩,
    fun _ => ⟨rfl, rfl⟩⟩

/-- Property. When `X` has basis elements only in the degrees of a finite set `s` and all terms
have finite bases, the number of basis elements of the term of degree `k` of the tensor product
is the sum over `i` in `s` of the products of the numbers of basis elements of `Xⁱ` and of
`Yᵏ⁻ⁱ`. -/
theorem card_gen_tensorComplex_X (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (s : Finset ℤ)
    (hs : ∀ i, i ∉ s → IsEmpty (X.X i).Gen) [∀ i, Finite (X.X i).Gen]
    [∀ j, Finite (Y.X j).Gen] (k : ℤ) :
    Nat.card ((tensorComplex X Y).X k).Gen
      = ∑ i ∈ s, Nat.card (X.X i).Gen * Nat.card (Y.X (k - i)).Gen := by
  obtain ⟨e, -⟩ := exists_gen_tensorComplex_X_equiv X Y k
  have e' : (Σ i : ℤ, (X.X i).Gen × (Y.X (k - i)).Gen)
      ≃ Σ i : s, (X.X i.1).Gen × (Y.X (k - i.1)).Gen :=
    ⟨fun x => ⟨⟨x.1, by
        by_contra h
        exact (hs x.1 h).false x.2.1⟩, x.2⟩,
      fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (e.symm.trans e'), Nat.card_sigma, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun i _ => Nat.card_prod _ _

/-- Property. The tensor product of two complexes that have finitely many basis elements in all
degrees together has finitely many basis elements in all degrees together: it is free of finite
rank. -/
theorem finite_gen_tensorComplex (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) [Finite (Σ k : ℤ, (X.X k).Gen)]
    [Finite (Σ k : ℤ, (Y.X k).Gen)] : Finite (Σ k : ℤ, ((tensorComplex X Y).X k).Gen) := by
  refine Finite.of_injective
    (fun x : Σ k : ℤ, ((tensorComplex X Y).X k).Gen =>
      ((⟨x.2.1.1.1, x.2.2.1⟩ : Σ k : ℤ, (X.X k).Gen),
        (⟨x.2.1.1.2, x.2.2.2⟩ : Σ k : ℤ, (Y.X k).Gen))) ?_
  rintro ⟨k, ⟨⟨i, j⟩, h⟩, g₁, g₂⟩ ⟨k', ⟨⟨i', j'⟩, h'⟩, g₁', g₂'⟩ e
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at e
  obtain ⟨⟨rfl, e₁⟩, rfl, e₂⟩ := e
  simp only at h h'
  subst h
  subst h'
  simp only [heq_eq_eq] at e₁ e₂
  subst e₁
  subst e₂
  rfl

/-- The complex of a positive crossing has four basis elements in each of the cohomological
degrees `0` and `1` and none elsewhere. -/
theorem card_gen_crossingComplex_true_X (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    Nat.card ((crossingComplexB n true i₁ i₂ i₃ i₄).X k).Gen = if k = 0 ∨ k = 1 then 4 else 0 := by
  by_cases h0 : k = 0
  · subst h0
    have e : (crossingComplexB n true i₁ i₂ i₃ i₄).X 0
        = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n) := if_pos rfl
    rw [e, if_pos (Or.inl rfl)]
    exact (Nat.card_eq_fintype_card (α := Fin 2 ⊕ Fin 2)).trans rfl
  by_cases h1 : k = 1
  · subst h1
    have e : (crossingComplexB n true i₁ i₂ i₃ i₄).X 1
        = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) :=
      (if_neg (by decide)).trans (if_pos rfl)
    rw [e, if_pos (Or.inr rfl)]
    exact (Nat.card_eq_fintype_card (α := Fin 2 ⊕ Fin 2)).trans rfl
  · have hz : Limits.IsZero ((crossingComplexB n true i₁ i₂ i₃ i₄).X k) :=
      HomologicalComplex.isZero_double_X (chiZeroB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) k h0 h1
    have := GradedFactorization.isEmpty_gen_of_isZero _ hz
    rw [if_neg (by tauto), Nat.card_of_isEmpty]

/-- The complex of a negative crossing has four basis elements in each of the cohomological
degrees `-1` and `0` and none elsewhere. -/
theorem card_gen_crossingComplex_false_X (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    Nat.card ((crossingComplexB n false i₁ i₂ i₃ i₄).X k).Gen
      = if k = -1 ∨ k = 0 then 4 else 0 := by
  by_cases h0 : k = -1
  · subst h0
    have e : (crossingComplexB n false i₁ i₂ i₃ i₄).X (-1)
        = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift n := if_pos rfl
    rw [e, if_pos (Or.inl rfl)]
    exact (Nat.card_eq_fintype_card (α := Fin 2 ⊕ Fin 2)).trans rfl
  by_cases h1 : k = 0
  · subst h1
    have e : (crossingComplexB n false i₁ i₂ i₃ i₄).X 0
        = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) :=
      (if_neg (by decide)).trans (if_pos rfl)
    rw [e, if_pos (Or.inr rfl)]
    exact (Nat.card_eq_fintype_card (α := Fin 2 ⊕ Fin 2)).trans rfl
  · have hz : Limits.IsZero ((crossingComplexB n false i₁ i₂ i₃ i₄).X k) :=
      HomologicalComplex.isZero_double_X (chiOneB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) k h0 h1
    have := GradedFactorization.isEmpty_gen_of_isZero _ hz
    rw [if_neg (by tauto), Nat.card_of_isEmpty]

/-- Every term of the complex of a crossing has a finite basis. -/
theorem finite_gen_crossingComplex_X (n : ℕ) (p : Bool) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    Finite ((crossingComplexB n p i₁ i₂ i₃ i₄).X k).Gen := by
  have key : ∀ M : GradedFactorization ι n (crossingPotential n i₁ i₂ i₃ i₄),
      (Nat.card M.Gen ≠ 0 ∨ Limits.IsZero M) → Finite M.Gen := by
    rintro M (h | h)
    · exact Nat.finite_of_card_ne_zero h
    · have hE := GradedFactorization.isEmpty_gen_of_isZero _ h
      exact Finite.of_injective (fun g => (hE.false g).elim : _ → Empty)
        fun g => (hE.false g).elim
  refine key _ ?_
  cases p
  · by_cases hk : k = -1 ∨ k = 0
    · refine Or.inl ?_
      rw [card_gen_crossingComplex_false_X, if_pos hk]
      decide
    · exact Or.inr (HomologicalComplex.isZero_double_X (chiOneB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) k (fun h => hk (Or.inl h))
          fun h => hk (Or.inr h))
  · by_cases hk : k = 0 ∨ k = 1
    · refine Or.inl ?_
      rw [card_gen_crossingComplex_true_X, if_pos hk]
      decide
    · exact Or.inr (HomologicalComplex.isZero_double_X (chiZeroB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) k (fun h => hk (Or.inl h))
          fun h => hk (Or.inr h))

/-- Example. The tensor product `Cᵖ ⊗ Cᵠ` of the complexes of two positive crossings, with marks
`i₁, …, i₄` and `j₁, …, j₄`: its terms are free of ranks `16`, `32` and `16` in the cohomological
degrees `0`, `1` and `2`, and zero in the other degrees. -/
theorem card_gen_tensorComplex_crossingComplex_X (n : ℕ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ι) (k : ℤ) :
    Nat.card ((tensorComplex (crossingComplexB n true i₁ i₂ i₃ i₄)
        (crossingComplexB n true j₁ j₂ j₃ j₄)).X k).Gen
      = if k = 0 ∨ k = 2 then 16 else if k = 1 then 32 else 0 := by
  have := finite_gen_crossingComplex_X n true i₁ i₂ i₃ i₄
  have := finite_gen_crossingComplex_X n true j₁ j₂ j₃ j₄
  rw [card_gen_tensorComplex_X _ _ {0, 1} fun i hi => ?_]
  · rw [Finset.sum_pair (by decide), card_gen_crossingComplex_true_X,
      card_gen_crossingComplex_true_X, card_gen_crossingComplex_true_X,
      card_gen_crossingComplex_true_X]
    by_cases h0 : k = 0
    · subst h0
      simp
    by_cases h1 : k = 1
    · subst h1
      simp
    by_cases h2 : k = 2
    · subst h2
      simp
    · have e1 : ¬(k - 0 = 0 ∨ k - 0 = 1) := by omega
      have e2 : ¬(k - 1 = 0 ∨ k - 1 = 1) := by omega
      have e3 : ¬(k = 0 ∨ k = 2) := by omega
      rw [if_neg e1, if_neg e2, if_neg e3, if_neg h1, mul_zero, mul_zero, add_zero]
  · have hi' : i ≠ 0 ∧ i ≠ 1 := by simpa using hi
    exact GradedFactorization.isEmpty_gen_of_isZero _
      (HomologicalComplex.isZero_double_X (chiZeroB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) i hi'.1 hi'.2)

/-- Example. The tensor product `Cᵖ ⊗ Cᵠ` of the complexes of a positive crossing `p` and a
negative crossing `q`: its terms are free of ranks `16`, `32` and `16` in the cohomological
degrees `-1`, `0` and `1`, and zero in the other degrees. -/
theorem card_gen_tensorComplex_crossingComplex_false_X (n : ℕ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ι)
    (k : ℤ) :
    Nat.card ((tensorComplex (crossingComplexB n true i₁ i₂ i₃ i₄)
        (crossingComplexB n false j₁ j₂ j₃ j₄)).X k).Gen
      = if k = -1 ∨ k = 1 then 16 else if k = 0 then 32 else 0 := by
  have := finite_gen_crossingComplex_X n true i₁ i₂ i₃ i₄
  have := finite_gen_crossingComplex_X n false j₁ j₂ j₃ j₄
  rw [card_gen_tensorComplex_X _ _ {0, 1} fun i hi => ?_]
  · rw [Finset.sum_pair (by decide), card_gen_crossingComplex_true_X,
      card_gen_crossingComplex_true_X, card_gen_crossingComplex_false_X,
      card_gen_crossingComplex_false_X]
    by_cases h0 : k = -1
    · subst h0
      simp
    by_cases h1 : k = 0
    · subst h1
      simp
    by_cases h2 : k = 1
    · subst h2
      simp
    · have e1 : ¬(k - 0 = -1 ∨ k - 0 = 0) := by omega
      have e2 : ¬(k - 1 = -1 ∨ k - 1 = 0) := by omega
      have e3 : ¬(k = -1 ∨ k = 1) := by omega
      rw [if_neg e1, if_neg e2, if_neg e3, if_neg h1, mul_zero, mul_zero, add_zero]
  · have hi' : i ≠ 0 ∧ i ≠ 1 := by simpa using hi
    exact GradedFactorization.isEmpty_gen_of_isZero _
      (HomologicalComplex.isZero_double_X (chiZeroB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) i hi'.1 hi'.2)

/-- Property. When `X` has basis elements only in the degrees of a finite set `s` and all terms
of `X` and of `Y` have finite bases, every term of the tensor product has a finite basis. -/
theorem finite_gen_tensorComplex_X (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (s : Finset ℤ)
    (hs : ∀ i, i ∉ s → IsEmpty (X.X i).Gen) [∀ i, Finite (X.X i).Gen]
    [∀ j, Finite (Y.X j).Gen] (k : ℤ) : Finite ((tensorComplex X Y).X k).Gen := by
  obtain ⟨e, -⟩ := exists_gen_tensorComplex_X_equiv X Y k
  have e' : (Σ i : ℤ, (X.X i).Gen × (Y.X (k - i)).Gen)
      ≃ Σ i : s, (X.X i.1).Gen × (Y.X (k - i.1)).Gen :=
    ⟨fun x => ⟨⟨x.1, by
        by_contra h
        exact (hs x.1 h).false x.2.1⟩, x.2⟩,
      fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact Finite.of_equiv _ (e.symm.trans e').symm

/-- The complex of a crossing has four basis elements in each of two consecutive cohomological
degrees, `0` and `1` for a positive crossing and `-1` and `0` for a negative one, and none
elsewhere. -/
theorem card_gen_crossingComplex_X (n : ℕ) (p : Bool) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    Nat.card ((crossingComplexB n p i₁ i₂ i₃ i₄).X k).Gen
      = if k + (if p then 0 else 1) = 0 ∨ k + (if p then 0 else 1) = 1 then 4 else 0 := by
  cases p
  · rw [card_gen_crossingComplex_false_X]
    simp only [Bool.false_eq_true, if_false]
    split_ifs <;> omega
  · rw [card_gen_crossingComplex_true_X]
    simp only [if_true, add_zero]

/-- The tensor product `Cᵖ ⊗ Cᵠ` of the complexes of two crossings, `a` of them negative: its
terms are free of ranks `16`, `32` and `16` in the cohomological degrees `-a`, `1 - a` and
`2 - a`, and zero in the other degrees. -/
theorem card_gen_tensorComplex_crossingComplex_X_of_signs (n : ℕ) (p q : Bool)
    (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ι) (k : ℤ) :
    Nat.card ((tensorComplex (crossingComplexB n p i₁ i₂ i₃ i₄)
        (crossingComplexB n q j₁ j₂ j₃ j₄)).X k).Gen
      = if k + ((if p then 0 else 1) + (if q then 0 else 1)) = 0
          ∨ k + ((if p then 0 else 1) + (if q then 0 else 1)) = 2 then 16
        else if k + ((if p then 0 else 1) + (if q then 0 else 1)) = 1 then 32 else 0 := by
  have := finite_gen_crossingComplex_X n p i₁ i₂ i₃ i₄
  have := finite_gen_crossingComplex_X n q j₁ j₂ j₃ j₄
  generalize ha : (if p then (0 : ℤ) else 1) = a
  generalize hb : (if q then (0 : ℤ) else 1) = b
  rw [card_gen_tensorComplex_X _ _ {-a, 1 - a} fun i hi => ?_]
  · rw [Finset.sum_pair (by omega), card_gen_crossingComplex_X, card_gen_crossingComplex_X,
      card_gen_crossingComplex_X, card_gen_crossingComplex_X, ha, hb]
    split_ifs <;> omega
  · have hi' : i ≠ -a ∧ i ≠ 1 - a := by simpa using hi
    have h0 := card_gen_crossingComplex_X n p i₁ i₂ i₃ i₄ i
    rw [ha, if_neg (by omega)] at h0
    exact (Nat.card_eq_zero.mp h0).resolve_right (not_infinite_iff_finite.mpr inferInstance)

/-- When `X` has `16`, `32` and `16` basis elements in the degrees `-b`, `1 - b` and `2 - b`, and
`Y` has four in each of the degrees `-c` and `1 - c`, and they have no others, the tensor product
has `64`, `192`, `192` and `64` basis elements in the four degrees from `-(b + c)` on and no
others. -/
theorem card_gen_tensorComplex_X_of_card (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) [∀ i, Finite (X.X i).Gen]
    [∀ j, Finite (Y.X j).Gen] (b c : ℤ)
    (hX : ∀ i, Nat.card (X.X i).Gen
      = if i + b = 0 ∨ i + b = 2 then 16 else if i + b = 1 then 32 else 0)
    (hY : ∀ j, Nat.card (Y.X j).Gen = if j + c = 0 ∨ j + c = 1 then 4 else 0) (k : ℤ) :
    Nat.card ((tensorComplex X Y).X k).Gen
      = if k + (b + c) = 0 ∨ k + (b + c) = 3 then 64
        else if k + (b + c) = 1 ∨ k + (b + c) = 2 then 192 else 0 := by
  rw [card_gen_tensorComplex_X _ _ {-b, 1 - b, 2 - b} fun i hi => ?_]
  · have h0 : Nat.card (X.X (-b)).Gen = 16 := by rw [hX, if_pos (by omega)]
    have h1 : Nat.card (X.X (1 - b)).Gen = 32 := by rw [hX, if_neg (by omega), if_pos (by omega)]
    have h2 : Nat.card (X.X (2 - b)).Gen = 16 := by rw [hX, if_pos (by omega)]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega), h0, h1, h2, hY (k - -b), hY (k - (1 - b)), hY (k - (2 - b))]
    split_ifs <;> omega
  · have hi' : i ≠ -b ∧ i ≠ 1 - b ∧ i ≠ 2 - b := by simpa using hi
    have h0 := hX i
    rw [if_neg (by omega), if_neg (by omega)] at h0
    exact (Nat.card_eq_zero.mp h0).resolve_right (not_infinite_iff_finite.mpr inferInstance)

/-- Example. The tensor product `(Cᵖ ⊗ Cᵠ) ⊗ Cʳ` of the complexes of three crossings, `a` of them
negative, with any marks `i₁, …, i₄`, `j₁, …, j₄` and `l₁, …, l₄`, shared or not: the complex of
a diagram with three crossings, as in figure 44, before the factorizations of its arcs are
tensored in. Its terms are free of ranks `64`, `192`, `192` and `64` in the cohomological degrees
`-a`, `1 - a`, `2 - a` and `3 - a`, and zero in the other degrees. -/
theorem card_gen_tensorComplex_tensorComplex_crossingComplex_X (n : ℕ) (p q r : Bool)
    (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ l₁ l₂ l₃ l₄ : ι) (k : ℤ) :
    let a : ℤ := (if p then 0 else 1) + (if q then 0 else 1) + (if r then 0 else 1)
    Nat.card ((tensorComplex (tensorComplex (crossingComplexB n p i₁ i₂ i₃ i₄)
        (crossingComplexB n q j₁ j₂ j₃ j₄)) (crossingComplexB n r l₁ l₂ l₃ l₄)).X k).Gen
      = if k + a = 0 ∨ k + a = 3 then 64 else if k + a = 1 ∨ k + a = 2 then 192 else 0 := by
  have := finite_gen_crossingComplex_X n p i₁ i₂ i₃ i₄
  have := finite_gen_crossingComplex_X n q j₁ j₂ j₃ j₄
  have := finite_gen_crossingComplex_X n r l₁ l₂ l₃ l₄
  have hc : ∀ i, i ∉ ({-(if p then (0 : ℤ) else 1), 1 - (if p then (0 : ℤ) else 1)} : Finset ℤ) →
      IsEmpty ((crossingComplexB n p i₁ i₂ i₃ i₄).X i).Gen := by
    intro i hi
    have hi' : i ≠ -(if p then (0 : ℤ) else 1) ∧ i ≠ 1 - (if p then (0 : ℤ) else 1) := by
      simpa using hi
    have h0 := card_gen_crossingComplex_X n p i₁ i₂ i₃ i₄ i
    rw [if_neg (by omega)] at h0
    exact (Nat.card_eq_zero.mp h0).resolve_right (not_infinite_iff_finite.mpr inferInstance)
  have := finite_gen_tensorComplex_X (crossingComplexB n p i₁ i₂ i₃ i₄)
    (crossingComplexB n q j₁ j₂ j₃ j₄) _ hc
  exact card_gen_tensorComplex_X_of_card _ _ _ _
    (card_gen_tensorComplex_crossingComplex_X_of_signs n p q i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄)
    (card_gen_crossingComplex_X n r l₁ l₂ l₃ l₄) k

/-- Example. In the tensor product `Cᵖ ⊗ Cᵠ` of the complexes of two positive crossings, the
differential out of `Γ⁰ ⊗ Γ⁰` is `χ₀ ⊗ 1 + 1 ⊗ χ₀`, with the grading shifts of the two
complexes. -/
theorem tensorComplex_crossingComplex_d (n : ℕ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ι) :
    let f := chiZeroB n 0 i₁ i₂ i₃ i₄
    let g := chiZeroB n 0 j₁ j₂ j₃ j₄
    let T := tensorComplex (crossingComplexB n true i₁ i₂ i₃ i₄)
      (crossingComplexB n true j₁ j₂ j₃ j₄)
    squareι₀₀ f g ≫ T.d 0 1
      = tensorMap f (𝟙 _) ≫ squareι₁₀ f g + tensorMap (𝟙 _) g ≫ squareι₀₁ f g :=
  squareι₀₀_d _ _

/-- Example. In the tensor product `Cᵖ ⊗ Cᵠ` of the complexes of two positive crossings, the
differential is `-(1 ⊗ χ₀)` on `Γ¹ ⊗ Γ⁰`. -/
theorem tensorComplex_crossingComplex_d_left (n : ℕ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ι) :
    let f := chiZeroB n 0 i₁ i₂ i₃ i₄
    let g := chiZeroB n 0 j₁ j₂ j₃ j₄
    let T := tensorComplex (crossingComplexB n true i₁ i₂ i₃ i₄)
      (crossingComplexB n true j₁ j₂ j₃ j₄)
    squareι₁₀ f g ≫ T.d 1 2 = -(tensorMap (𝟙 _) g ≫ squareι₁₁ f g) :=
  squareι₁₀_d _ _

/-- Example. In the tensor product `Cᵖ ⊗ Cᵠ` of the complexes of two positive crossings, the
differential is `χ₀ ⊗ 1` on `Γ⁰ ⊗ Γ¹`. -/
theorem tensorComplex_crossingComplex_d_right (n : ℕ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ι) :
    let f := chiZeroB n 0 i₁ i₂ i₃ i₄
    let g := chiZeroB n 0 j₁ j₂ j₃ j₄
    let T := tensorComplex (crossingComplexB n true i₁ i₂ i₃ i₄)
      (crossingComplexB n true j₁ j₂ j₃ j₄)
    squareι₀₁ f g ≫ T.d 1 2 = tensorMap f (𝟙 _) ≫ squareι₁₁ f g :=
  squareι₀₁_d _ _

/-- The map `χ₀` takes the second even basis element of the factorization of `Γ⁰` to the second
even basis element of the factorization of `Γ¹`: the entry `1` of the matrix `U₀`. -/
theorem chiZero_basis_inl_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (chiZeroB n 0 i₁ i₂ i₃ i₄).1
        (((resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n)).basis (Sum.inl 1))
      = ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n)).basis (Sum.inl 1) := by
  show Matrix.toLin' (Matrix.fromBlocks
      (chiZeroMatrices n 0 (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)).1 0 0
      (chiZeroMatrices n 0 (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)).2) (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1))
    = Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1)
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  funext g
  rcases g with g | g <;> fin_cases g <;> simp [chiZeroMatrices]

open TensorProduct in
/-- Value. In the tensor product `Cᵖ ⊗ Cᵠ` of the complexes of two positive crossings, the
differential takes the tensor product `b ⊗ b'` of the second even basis elements of the two
factorizations of `Γ⁰` to `χ₀ b ⊗ b'` plus `b ⊗ χ₀ b'`, in the two summands of the term of
degree `1`; here `χ₀ b` and `χ₀ b'` are the second even basis elements of the factorizations of
`Γ¹`. -/
theorem tensorComplex_crossingComplex_d_basis (n : ℕ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ι) :
    let f := chiZeroB n 0 i₁ i₂ i₃ i₄
    let g := chiZeroB n 0 j₁ j₂ j₃ j₄
    let b₀ := ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n)).basis (Sum.inl 1)
    let b₁ := ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n)).basis (Sum.inl 1)
    let c₀ := ((resolutionZero n j₁ j₂ j₃ j₄).gradingShift (1 - n)).basis (Sum.inl 1)
    let c₁ := ((resolutionOne n j₁ j₂ j₃ j₄).gradingShift (-n)).basis (Sum.inl 1)
    ((tensorComplex (crossingComplexB n true i₁ i₂ i₃ i₄)
        (crossingComplexB n true j₁ j₂ j₃ j₄)).d 0 1).1
      ((squareι₀₀ f g).1 (b₀ ⊗ₜ[MvPolynomial ι ℚ] c₀))
      = (squareι₁₀ f g).1 (b₁ ⊗ₜ[MvPolynomial ι ℚ] c₀)
        + (squareι₀₁ f g).1 (b₀ ⊗ₜ[MvPolynomial ι ℚ] c₁) := by
  intro f g b₀ b₁ c₀ c₁
  have h := LinearMap.congr_fun
    (congrArg Subtype.val (tensorComplex_crossingComplex_d n i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄))
    (b₀ ⊗ₜ[MvPolynomial ι ℚ] c₀)
  have e₁ : b₁ = f.1 b₀ := (chiZero_basis_inl_one n i₁ i₂ i₃ i₄).symm
  have e₂ : c₁ = g.1 c₀ := (chiZero_basis_inl_one n j₁ j₂ j₃ j₄).symm
  rw [e₁, e₂]
  exact h

end crossings

section mapBifunctor

open CategoryTheory GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- The direct sum of a family of graded factorizations is a coproduct of the family. -/
theorem GradedFactorization.hasCoproduct_of_directSum {J : Type}
    (F : J → GradedFactorization ι n w) : Limits.HasCoproduct F := by
  classical
  exact ⟨⟨⟨Limits.Cofan.mk (directSum F) (directSumι F),
    Limits.Cofan.IsColimit.mk _ (fun s => directSumDesc F s.inj)
      (fun s j => directSumι_desc F _ j)
      (fun s m hm => directSum_hom_ext F fun j => by
        rw [directSumι_desc]
        exact hm j)⟩⟩⟩

/-- Graded factorizations of a potential have coproducts of every family indexed by a type. -/
instance : Limits.HasCoproducts.{0} (GradedFactorization ι n w) := fun J =>
  ⟨fun K => by
    have := GradedFactorization.hasCoproduct_of_directSum (K.obj ∘ Discrete.mk)
    exact Limits.hasColimit_of_iso Discrete.natIsoFunctor⟩

/-- The tensor product of graded factorizations as a functor of two variables: `M ⊗ N` on
objects, `f ⊗ 1` and `1 ⊗ g` on homomorphisms. -/
noncomputable abbrev tensorFunctor (ι : Type) (n : ℕ) (w₁ w₂ : MvPolynomial ι ℚ) :
    GradedFactorization ι n w₁ ⥤ GradedFactorization ι n w₂ ⥤
      GradedFactorization ι n (w₁ + w₂) where
  obj M :=
    { obj := fun N => M.tensor N
      map := fun g => tensorMap (𝟙 M) g
      map_id := fun N => tensorMap_id M N
      map_comp := fun g g' => by rw [← tensorMap_comp, Category.comp_id] }
  map f :=
    { app := fun N => tensorMap f (𝟙 N)
      naturality := fun N N' g => by
        show tensorMap (𝟙 _) g ≫ tensorMap f (𝟙 _) = tensorMap f (𝟙 _) ≫ tensorMap (𝟙 _) g
        rw [← tensorMap_comp, ← tensorMap_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id M := by
    ext N
    exact tensorMap_id M N
  map_comp f f' := by
    ext N
    show tensorMap (f ≫ f') (𝟙 N) = tensorMap f (𝟙 N) ≫ tensorMap f' (𝟙 N)
    rw [← tensorMap_comp, Category.comp_id]

/-- The tensor product functor takes a zero homomorphism in the first variable to zero. -/
instance : (tensorFunctor ι n w₁ w₂).PreservesZeroMorphisms where
  map_zero M M' := by
    ext N
    exact tensorMap_zero_left (𝟙 N)

/-- The tensor product functor takes a zero homomorphism in the second variable to zero. -/
instance (M : GradedFactorization ι n w₁) :
    ((tensorFunctor ι n w₁ w₂).obj M).PreservesZeroMorphisms where
  map_zero _ _ := tensorMap_zero_right (𝟙 M)

variable (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
  (Y : CochainComplex (GradedFactorization ι n w₂) ℤ)

/-- The map from the term of degree `k` of the tensor product of two complexes to the term of
degree `k` of Mathlib's total complex that is the inclusion on each summand `Xⁱ ⊗ Yʲ`. -/
noncomputable def tensorComplexToMapBifunctor (k : ℤ) :
    tensorComplexX X Y k ⟶
      (HomologicalComplex.mapBifunctor X Y (tensorFunctor ι n w₁ w₂) (ComplexShape.up ℤ)).X k :=
  directSumDesc (tensorComplexSummand X Y k) fun p =>
    HomologicalComplex.ιMapBifunctor X Y (tensorFunctor ι n w₁ w₂) (ComplexShape.up ℤ)
      p.1.1 p.1.2 k p.2

/-- The map from the term of degree `k` of Mathlib's total complex to the term of degree `k` of
the tensor product of two complexes that is the inclusion on each summand `Xⁱ ⊗ Yʲ`. -/
noncomputable def tensorComplexOfMapBifunctor (k : ℤ) :
    (HomologicalComplex.mapBifunctor X Y (tensorFunctor ι n w₁ w₂) (ComplexShape.up ℤ)).X k ⟶
      tensorComplexX X Y k :=
  HomologicalComplex.mapBifunctorDesc fun i₁ i₂ h =>
    directSumι (tensorComplexSummand X Y k) ⟨(i₁, i₂), h⟩

/-- The two comparison maps compose to the identity of the term of the tensor product. -/
theorem tensorComplexToMapBifunctor_comp_of (k : ℤ) :
    tensorComplexToMapBifunctor X Y k ≫ tensorComplexOfMapBifunctor X Y k = 𝟙 _ := by
  refine directSum_hom_ext (tensorComplexSummand X Y k) fun p => ?_
  rw [← Category.assoc]
  erw [directSumι_desc]
  rw [tensorComplexOfMapBifunctor, HomologicalComplex.ι_mapBifunctorDesc]
  exact (Category.comp_id _).symm

/-- The two comparison maps compose to the identity of the term of Mathlib's total complex. -/
theorem tensorComplexOfMapBifunctor_comp_to (k : ℤ) :
    tensorComplexOfMapBifunctor X Y k ≫ tensorComplexToMapBifunctor X Y k = 𝟙 _ := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun i₁ i₂ h => ?_
  rw [tensorComplexOfMapBifunctor, HomologicalComplex.ι_mapBifunctorDesc_assoc]
  erw [directSumι_desc]
  exact (Category.comp_id _).symm

/-- The comparison map commutes with the differentials: the signs of the tensor product,
`d ⊗ 1 + (-1)ⁱ (1 ⊗ d)` on `Xⁱ ⊗ Yʲ`, are those of Mathlib's total complex. -/
theorem tensorComplexToMapBifunctor_comm (k : ℤ) :
    tensorComplexToMapBifunctor X Y k ≫
        (HomologicalComplex.mapBifunctor X Y (tensorFunctor ι n w₁ w₂) (ComplexShape.up ℤ)).d k
          (k + 1)
      = tensorComplexD X Y k ≫ tensorComplexToMapBifunctor X Y (k + 1) := by
  refine directSum_hom_ext (tensorComplexSummand X Y k) fun p => ?_
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only at h
  rw [← Category.assoc]
  erw [directSumι_desc]
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq X Y _ _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)
      j (k + 1) (show i + 1 + j = k + 1 by omega),
    HomologicalComplex.mapBifunctor.d₂_eq X Y _ _ i
      (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) (k + 1) (show i + (j + 1) = k + 1 by omega),
    ← Category.assoc, directSumι_tensorComplexD, Preadditive.add_comp,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc]
  erw [directSumι_desc, directSumι_desc]
  rw [Units.smul_def, Units.smul_def]
  have e1 : ((ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i, j) : ℤ) = 1 := rfl
  have e2 : (ComplexShape.up ℤ).ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i, j) = i.negOnePow :=
    rfl
  rw [e1, e2, one_smul]

/-- Link. The tensor product of two complexes of graded factorizations is Mathlib's total complex
`HomologicalComplex.mapBifunctor` of the two complexes for the tensor product functor: there is an
isomorphism of complexes between them that takes the inclusion of each summand `Xⁱ ⊗ Yʲ` to the
inclusion of that summand. -/
theorem exists_tensorComplex_iso_mapBifunctor :
    ∃ e : tensorComplex X Y ≅
        HomologicalComplex.mapBifunctor X Y (tensorFunctor ι n w₁ w₂) (ComplexShape.up ℤ),
      ∀ (i j k : ℤ) (h : i + j = k),
        tensorComplexι X Y i j k h ≫ e.hom.f k
          = HomologicalComplex.ιMapBifunctor X Y (tensorFunctor ι n w₁ w₂) (ComplexShape.up ℤ)
            i j k h :=
  ⟨HomologicalComplex.Hom.isoOfComponents
    (fun k => ⟨tensorComplexToMapBifunctor X Y k, tensorComplexOfMapBifunctor X Y k,
      tensorComplexToMapBifunctor_comp_of X Y k, tensorComplexOfMapBifunctor_comp_to X Y k⟩)
    (by
      rintro k _ rfl
      exact (tensorComplexToMapBifunctor_comm X Y k).trans
        (congrArg (· ≫ tensorComplexToMapBifunctor X Y (k + 1)) (tensorComplex_d X Y k).symm)),
    fun i j k h => directSumι_desc (tensorComplexSummand X Y k) _ ⟨(i, j), h⟩⟩

end mapBifunctor

end MatrixFactorization
