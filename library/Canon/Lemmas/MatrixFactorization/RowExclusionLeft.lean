import Canon.Lemmas.MatrixFactorization.ShiftedRowExclusion
import Canon.Lemmas.MatrixFactorization.TensorIso

/-!
# Exclusion of a variable through a row that is the left factor of a tensor product

The exclusion of a variable through the first entry of a Koszul row with a free quotient
(`Canon/Lemmas/MatrixFactorization/ShiftedRowExclusion.lean`) is stated for a tensor product
`M ⊗ {a, c}` with the row on the right.  This file moves the row to the left along the braiding
of the tensor product: `{a, c}{j} ⊗ M`, regarded over the polynomial ring in the remaining
variables, is isomorphic in the homotopy category to the shift of `M / a M`, naturally in `M`,
and a diagonal homomorphism of rows becomes the multiplication by its second entry.

## Main definitions and results

* `MatrixFactorization.GradedFactorization.Homotopic.shift`: the shift preserves homotopies.
* `MatrixFactorization.MatRep.Division.exclusionHomLeft`, `exclusionIsoLeft`.
* `MatrixFactorization.MatRep.Division.exclusionHomLeft_naturality`.
* `MatrixFactorization.MatRep.Division.exclusionHomLeft_koszulHom`.
-/

open CategoryTheory

namespace MatrixFactorization

/-- The shift `⟨1⟩` carries homotopic homomorphisms to homotopic homomorphisms. -/
theorem GradedFactorization.Homotopic.shift {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    {M N : GradedFactorization ι n w} {f g : M ⟶ N} (h : GradedFactorization.Homotopic f g) :
    GradedFactorization.Homotopic ((shiftFunctor ι n w).map f) ((shiftFunctor ι n w).map g) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨-h, hh.neg.parity_add_one, ?_⟩
  show f.1 - g.1 = (-h) ∘ₗ (-M.d) + (-N.d) ∘ₗ (-h)
  rw [LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg,
    neg_neg]
  exact e

namespace MatRep

namespace Division

variable {ι κ : Type} {w₁ w₀ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {f : κ → ι}
  {ρ ρ' : MatRep ι κ w₁ w} {n : ℕ} {a c : MvPolynomial ι ℚ} (Da : ρ.Division f a)
  (M : GradedFactorization ι n w₁) (hf : Function.Injective f) {k : ℤ} (ha : HasDegree a k)
  (hc : HasDegree c (2 * (n + 1) - k)) (h₀ : a * c = w₀)
  (h : w₀ + w₁ = MvPolynomial.rename f w) (j : ℤ)

/-- The exclusion of a variable through the first entry of a row `{a, c}` with its grading
shifted by `j` that is the left factor of a tensor product: the braiding of the tensor product
followed by the exclusion through the row on the right. -/
noncomputable def exclusionHomLeft :
    (((((koszul n a c k ha hc).ofEq h₀).gradingShift j).tensor M).ofEq h).restrict f hf ⟶
      (M.matBaseChange (ρ.degShift (n + 1 - k + j))).shift :=
  (restrictFunctor f hf n w).map
      (GradedFactorization.tensorBraiding (((koszul n a c k ha hc).ofEq h₀).gradingShift j) M
        h ((add_comm _ _).trans h)).hom
    ≫ Da.exclusionHomFirstShift M hf ha hc h₀ ((add_comm _ _).trans h) j

/-- **Exclusion of a variable through the first entry of a row on the left.**  For a row
`{a, c}` with a free quotient by `a` and its grading shifted by `j`, the factorization
`{a, c}{j} ⊗ M`, regarded over the polynomial ring in the variables `κ`, is isomorphic in the
homotopy category to `(M / a M)⟨1⟩` with the degrees raised by the degree `n + 1 - deg a + j` of
the odd generator of the row. -/
noncomputable def exclusionIsoLeft :
    (toHmfAll κ n w).obj
        ((((((koszul n a c k ha hc).ofEq h₀).gradingShift j).tensor M).ofEq h).restrict f hf) ≅
      (toHmfAll κ n w).obj ((M.matBaseChange (ρ.degShift (n + 1 - k + j))).shift) :=
  (restrictFunctor f hf n w ⋙ toHmfAll κ n w).mapIso
      (GradedFactorization.tensorBraiding (((koszul n a c k ha hc).ofEq h₀).gradingShift j) M
        h ((add_comm _ _).trans h))
    ≪≫ Da.exclusionIsoFirstShift M hf ha hc h₀ ((add_comm _ _).trans h) j

/-- The isomorphism of the exclusion through a row on the left is the class of
`exclusionHomLeft`. -/
theorem exclusionIsoLeft_hom :
    (Da.exclusionIsoLeft M hf ha hc h₀ h j).hom
      = (toHmfAll κ n w).map (Da.exclusionHomLeft M hf ha hc h₀ h j) :=
  ((toHmfAll κ n w).map_comp _ _).symm

variable {M} in
/-- The exclusion through a row on the left is natural in the factorization `M`. -/
theorem exclusionHomLeft_naturality {M' : GradedFactorization ι n w₁} (φ : M ⟶ M') :
    (restrictFunctor f hf n w).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap
          (𝟙 (((koszul n a c k ha hc).ofEq h₀).gradingShift j)) φ))
        ≫ Da.exclusionHomLeft M' hf ha hc h₀ h j
      = Da.exclusionHomLeft M hf ha hc h₀ h j
        ≫ (shiftFunctor κ n w).map
          (GradedFactorization.matBaseChangeMap (ρ.degShift (n + 1 - k + j)) φ) := by
  have h1 := congrArg (restrictFunctor f hf n w).map
    (GradedFactorization.tensorBraiding_hom_naturality
      (𝟙 (((koszul n a c k ha hc).ofEq h₀).gradingShift j)) φ h ((add_comm _ _).trans h))
  rw [Functor.map_comp, Functor.map_comp] at h1
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ Da.exclusionHomFirstShift M' hf ha hc h₀ ((add_comm _ _).trans h) j)
    h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((restrictFunctor f hf n w).map
    (GradedFactorization.tensorBraiding (((koszul n a c k ha hc).ofEq h₀).gradingShift j) M
      h ((add_comm _ _).trans h)).hom ≫ ·)
    (Da.exclusionHomFirstShift_naturality hf ha hc h₀ ((add_comm _ _).trans h) j φ)).trans ?_
  exact (Category.assoc _ _ _).symm

/-- **A homomorphism of rows on the left induces a multiplication.**  The diagonal homomorphism
`(u, v) : {a, c}{j} → {a', c'}{j'}` of rows, tensored with the identity of `M`, becomes after
the exclusion through `a` and `a'` the multiplication by `v` from `(M / a M)⟨1⟩` to
`(M / a' M)⟨1⟩`. -/
theorem exclusionHomLeft_koszulHom {a' c' : MvPolynomial ι ℚ} (Da' : ρ'.Division f a')
    {k' : ℤ} (ha' : HasDegree a' k') (hc' : HasDegree c' (2 * (n + 1) - k'))
    (h₀' : a' * c' = w₀) (j' : ℤ) (u v : MvPolynomial ι ℚ) (hu : HasDegree u (j - j'))
    (hv : HasDegree v (j - j' + (k' - k))) (h₁ : a * v = u * a') (h₂ : c * u = v * c') :
    (restrictFunctor f hf n w).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap
          (koszulHom n ha hc ha' hc' h₀ h₀' j j' u v hu hv h₁ h₂) (𝟙 M)))
        ≫ Da'.exclusionHomLeft M hf ha' hc' h₀' h j'
      = Da.exclusionHomLeft M hf ha hc h₀ h j
        ≫ (shiftFunctor κ n w).map (matBaseChangeHom
          (Da.mulHom Da' ⟨u, by rw [mul_comm v a, h₁, mul_comm]⟩ (hv.congr (by ring))) M) := by
  have h1 := congrArg (restrictFunctor f hf n w).map
    (GradedFactorization.tensorBraiding_hom_naturality
      (koszulHom n ha hc ha' hc' h₀ h₀' j j' u v hu hv h₁ h₂) (𝟙 M) h
      ((add_comm _ _).trans h))
  rw [Functor.map_comp, Functor.map_comp] at h1
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ Da'.exclusionHomFirstShift M hf ha' hc' h₀' ((add_comm _ _).trans h) j')
    h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((restrictFunctor f hf n w).map
    (GradedFactorization.tensorBraiding (((koszul n a c k ha hc).ofEq h₀).gradingShift j) M
      h ((add_comm _ _).trans h)).hom ≫ ·)
    (Da.exclusionHomFirstShift_koszulHom M hf ha hc h₀ ((add_comm _ _).trans h) j Da' ha' hc'
      h₀' j' u v hu hv h₁ h₂)).trans ?_
  exact (Category.assoc _ _ _).symm

end Division

end MatRep

end MatrixFactorization
