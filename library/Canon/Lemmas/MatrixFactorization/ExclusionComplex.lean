/-
Exclusion of a variable from a complex of graded factorizations.
-/
import Canon.Lemmas.MatrixFactorization.ComplexEquiv
import Canon.Lemmas.MatrixFactorization.Exclusion
import Mathlib.Algebra.Homology.Single

/-!
# Exclusion of a variable from a complex of graded factorizations

The tensor product of a complex `Y` of graded factorizations with a graded factorization `K`,
placed in cohomological degree `0`, is the complex of the tensor products `Yᵏ ⊗ K`
(`MatrixFactorization.tensorComplexSingleIso`).  For a Koszul factorization
`K = {a, x_{i₀} - c}` the exclusion of the variable `x_{i₀}` (Khovanov and Rozansky,
Proposition 9) therefore applies to every term: the complex `Y ⊗ K`, over the polynomial ring
in the other variables, is equivalent to the base change of `Y` along the substitution
`x_{i₀} ↦ c` (`MatrixFactorization.complexEquiv_exclusion`).
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ}

section Single

variable {w₁ w₂ : MvPolynomial ι ℚ}

/-- The tensor product with a fixed graded factorization on the right is additive. -/
instance (K : GradedFactorization ι n w₂) : (tensorRightFunctor w₁ K).Additive where
  map_add {_ _ f g} := GradedFactorization.tensorMap_add_left f g (𝟙 K)

/-- The tensor product of a graded factorization with a zero object is a zero object. -/
theorem GradedFactorization.isZero_tensor_of_isZero_right (M : GradedFactorization ι n w₁)
    {N : GradedFactorization ι n w₂} (hN : Limits.IsZero N) : Limits.IsZero (M.tensor N) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← GradedFactorization.tensorMap_id, hN.eq_of_src (𝟙 N) 0,
    GradedFactorization.tensorMap_zero_right]

open GradedFactorization

/-- A graded factorization as a complex concentrated in cohomological degree `0`. -/
noncomputable abbrev singleComplex (K : GradedFactorization ι n w₂) :
    CochainComplex (GradedFactorization ι n w₂) ℤ :=
  (HomologicalComplex.single (GradedFactorization ι n w₂) (ComplexShape.up ℤ) 0).obj K

variable (Y : CochainComplex (GradedFactorization ι n w₁) ℤ) (K : GradedFactorization ι n w₂)

/-- The inclusion of `Yᵏ ⊗ K` in the term of degree `k` of the tensor product of the complex
`Y` with `K` placed in degree `0`. -/
noncomputable def tensorComplexSingleι (k : ℤ) :
    (Y.X k).tensor K ⟶ tensorComplexX Y (singleComplex K) k :=
  tensorMap (𝟙 (Y.X k)) (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 K).inv ≫
    directSumι (tensorComplexSummand Y (singleComplex K) k) ⟨(k, 0), add_zero k⟩

/-- The projection of the term of degree `k` of the tensor product of the complex `Y` with `K`
placed in degree `0` to `Yᵏ ⊗ K`: the other summands are zero. -/
noncomputable def tensorComplexSingleπ (k : ℤ) :
    tensorComplexX Y (singleComplex K) k ⟶ (Y.X k).tensor K :=
  directSumDesc (tensorComplexSummand Y (singleComplex K) k) fun p =>
      if h : p.1.2 = 0 then
        tensorMap (eqToHom (congrArg Y.X (show p.1.1 = k by have := p.2; omega)))
          (eqToHom (congrArg (singleComplex K).X h) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 K).hom)
      else 0

/-- The inclusion of `Yᵏ ⊗ K` followed by the projection is the identity. -/
theorem tensorComplexSingleι_π (k : ℤ) :
    tensorComplexSingleι Y K k ≫ tensorComplexSingleπ Y K k = 𝟙 _ := by
  rw [tensorComplexSingleι, tensorComplexSingleπ, Category.assoc, directSumι_desc, dif_pos rfl,
    ← tensorMap_comp]
  simp [tensorMap_id]

/-- The projection to `Yᵏ ⊗ K` followed by the inclusion is the identity: the other summands
are zero. -/
theorem tensorComplexSingleπ_ι (k : ℤ) :
    tensorComplexSingleπ Y K k ≫ tensorComplexSingleι Y K k = 𝟙 _ := by
  refine directSum_hom_ext _ fun p => ?_
  obtain ⟨⟨i, j⟩, h⟩ := p
  rw [← Category.assoc, tensorComplexSingleπ, directSumι_desc, Category.comp_id]
  by_cases hj : j = 0
  · subst hj
    obtain rfl : i = k := by simpa using h
    rw [dif_pos rfl, tensorComplexSingleι, ← Category.assoc, ← tensorMap_comp]
    simp [tensorMap_id]
  · exact (isZero_tensor_of_isZero_right _
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 K j hj)).eq_of_src _ _

/-- The inclusions of the `Yᵏ ⊗ K` commute with the differentials: on `Yᵏ ⊗ K` the differential
of the tensor product is `d ⊗ 1`. -/
theorem tensorComplexSingleι_d (k : ℤ) :
    tensorComplexSingleι Y K k ≫ tensorComplexD Y (singleComplex K) k =
      tensorMap (Y.d k (k + 1)) (𝟙 K) ≫ tensorComplexSingleι Y K (k + 1) := by
  rw [tensorComplexSingleι, Category.assoc, directSumι_tensorComplexD,
    HomologicalComplex.single_obj_d, tensorMap_zero_right, Limits.zero_comp, smul_zero, add_zero,
    tensorComplexSingleι, ← Category.assoc, ← Category.assoc, ← tensorMap_comp, ← tensorMap_comp,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

/-- **The tensor product with a factorization placed in degree `0`.**  The tensor product of a
complex `Y` of graded factorizations with a graded factorization `K`, seen as a complex
concentrated in cohomological degree `0`, is isomorphic to the complex of the tensor products
`Yᵏ ⊗ K` with the differentials `d ⊗ 1`. -/
noncomputable def tensorComplexSingleIso :
    ((tensorRightFunctor w₁ K).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y ≅
      tensorComplex Y (singleComplex K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k => ⟨tensorComplexSingleι Y K k, tensorComplexSingleπ Y K k,
      tensorComplexSingleι_π Y K k, tensorComplexSingleπ_ι Y K k⟩)
    (by
      rintro i j (rfl : i + 1 = j)
      exact (congrArg (tensorComplexSingleι Y K i ≫ ·) (tensorComplex_d Y _ i)).trans
        (tensorComplexSingleι_d Y K i))

end Single

section Exclusion

variable {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}
  {f : κ → ι} (hf : Function.Injective f) {i₀ : ι} (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)
  {c : MvPolynomial κ ℚ} (hc : HasDegree c 2) {a : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
  (hb : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ)
    (2 * (n + 1) - k))
  (h : w₁ + a * (MvPolynomial.X i₀ - MvPolynomial.rename f c) = MvPolynomial.rename f w)

/-- **Exclusion of a variable from a complex** (Khovanov–Rozansky, Proposition 9, term by
term).  Let `x_{i₀}` be the only variable outside the image of `f : κ → ι`, let `c` be a
polynomial of degree `2` in the variables `κ`, and let `Y` be a complex of graded factorizations
over the polynomial ring in the variables `ι` such that the potential of `Y ⊗ {a, x_{i₀} - c}`
is a polynomial `w` in the variables `κ`.  Then `Y ⊗ {a, x_{i₀} - c}`, regarded as a complex of
graded factorizations of `w` over the polynomial ring in the variables `κ`, is equivalent to the
base change of `Y` along the substitution `x_{i₀} ↦ c`. -/
theorem complexEquiv_exclusion (Y : CochainComplex (GradedFactorization ι n w₁) ℤ) :
    ComplexEquiv
      (((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (tensorComplex Y
          (singleComplex (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb))))
      (((baseChangeFunctor (substOutside f c) (hasDegree_substOutside_X hf hc) n w₁ ⋙
          ofEqFunctor (substOutside_eq_of_add_mul_eq hf hi₀ h)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y) := by
  refine (ComplexEquiv.of_iso
    (((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso (tensorComplexSingleIso Y
        (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).symm)).trans ?_
  exact ComplexEquiv.of_hmfIso
    ((NatIso.mapHomologicalComplex (exclusionNatIso hf hi₀ hc ha hb h) (ComplexShape.up ℤ)).app Y)

end Exclusion

end MatrixFactorization
