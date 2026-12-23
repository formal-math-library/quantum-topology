import Canon.Lemmas.MatrixFactorization.QuotientExclusionRow
import Canon.Lemmas.MatrixFactorization.RowExclusion

/-!
# Exclusion of a variable through the first entry of a row with its grading shifted

The exclusion of a variable through the first entry of a Koszul row `{a, c}` with a free
quotient by `a` (`Canon/Lemmas/MatrixFactorization/RowExclusion.lean`), for a row whose
potential is rewritten along an equality and whose grading is shifted by `j`, as it occurs in
the normal form of a crossing: the maps of the underlying modules are the same, the degrees of
the basis of the quotient are raised by `j`.  A diagonal homomorphism of rows
(`MatrixFactorization.koszulHom`) then induces the multiplication by its entry on the odd
generator, as a strict equality of homomorphisms of graded factorizations.  The exclusion
through the second entry of a shifted row is in
`Canon/Lemmas/MatrixFactorization/QuotientExclusionRow.lean`.

## Main definitions and results

* `MatrixFactorization.MatRep.Division.exclusionHomFirstShift`, `exclusionInvFirstShift`,
  `exclusionIsoFirstShift`: the exclusion through the first entry of a shifted row, an
  isomorphism in the homotopy category, natural in the factorization
  (`exclusionHomFirstShift_naturality`).
* `MatrixFactorization.MatRep.Division.exclusionHomFirstShift_koszulHom`: a diagonal
  homomorphism of shifted rows induces a multiplication.
-/

open CategoryTheory Matrix

open scoped TensorProduct

namespace MatrixFactorization

variable {ι κ : Type}

namespace MatRep

namespace Division

variable {w₁ w₀ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {f : κ → ι}
  {ρ ρ' : MatRep ι κ w₁ w} {n : ℕ}

section First

variable {a c : MvPolynomial ι ℚ} (Da : ρ.Division f a) (M : GradedFactorization ι n w₁)
  (hf : Function.Injective f) {k : ℤ} (ha : HasDegree a k) (hc : HasDegree c (2 * (n + 1) - k))
  (h₀ : a * c = w₀) (h : w₁ + w₀ = MvPolynomial.rename f w) (j : ℤ)

/-- The exclusion of a variable through the first entry of a row `{a, c}` with its grading
shifted by `j`, as a homomorphism of graded factorizations: the map
`m₀ ⊗ e₀ + m₁ ⊗ e₁ ↦ ε m₁ mod a` from `M ⊗ {a, c}{j}`, regarded over the polynomial ring in the
variables `κ`, to the shift of the base change of `M` along the representation on the quotient
by `a`, the degrees of its basis being raised by the degree `n + 1 - deg a + j` of the odd
generator of the row. -/
noncomputable def exclusionHomFirstShift :
    ((M.tensor (((koszul n a c k ha hc).ofEq h₀).gradingShift j)).ofEq h).restrict f hf ⟶
      (M.matBaseChange (ρ.degShift (n + 1 - k + j))).shift :=
  ⟨Da.exclusionLinearMapFirst M,
    (Da.isGradedMap_exclusionLinearMapFirst M hf (k := k)).of_deg_eq j
      (fun x => by
        show M.deg x.1.1 + ((if x.1.2 = 0 then 0 else n + 1 - k) + j)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
          = M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) + j
        ring)
      (fun y => by
        show M.deg y.1 + (ρ.deg y.2 + (n + 1 - k + j))
          = M.deg y.1 + (ρ.deg y.2 + (n + 1 - k)) + j
        ring),
    LinearMap.ext fun t => Da.exclusionFunFirst_d M c t⟩

/-- The homotopy inverse of the exclusion of a variable through the first entry of a row with
its grading shifted. -/
noncomputable def exclusionInvFirstShift :
    (M.matBaseChange (ρ.degShift (n + 1 - k + j))).shift ⟶
      ((M.tensor (((koszul n a c k ha hc).ofEq h₀).gradingShift j)).ofEq h).restrict f hf :=
  ⟨Da.exclusionSectionLinearMapFirst M,
    (Da.isGradedMap_exclusionSectionLinearMapFirst M hf ha hc
        (by rw [h₀]; exact h)).of_deg_eq j
      (fun y => by
        show M.deg y.1 + (ρ.deg y.2 + (n + 1 - k + j))
          = M.deg y.1 + (ρ.deg y.2 + (n + 1 - k)) + j
        ring)
      (fun x => by
        show M.deg x.1.1 + ((if x.1.2 = 0 then 0 else n + 1 - k) + j)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
          = M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) + j
        ring),
    LinearMap.ext fun y => Da.exclusionSectionFirst_neg_d M c (by rw [h₀]; exact h) y⟩

/-- The homotopy inverse of the exclusion through the first entry of a shifted row is a section
of it. -/
theorem exclusionInvFirstShift_comp_exclusionHomFirstShift :
    Da.exclusionInvFirstShift M hf ha hc h₀ h j ≫ Da.exclusionHomFirstShift M hf ha hc h₀ h j
      = 𝟙 _ :=
  Subtype.ext (LinearMap.ext fun y => Da.exclusionFunFirst_exclusionSectionFirst M y)

/-- The exclusion through the first entry of a shifted row followed by its homotopy inverse is
homotopic to the identity. -/
theorem homotopic_id_exclusionHomFirstShift_comp_exclusionInvFirstShift :
    GradedFactorization.Homotopic (𝟙 _)
      (Da.exclusionHomFirstShift M hf ha hc h₀ h j
        ≫ Da.exclusionInvFirstShift M hf ha hc h₀ h j) :=
  ⟨Da.exclusionHomotopyLinearMapFirst M,
    (Da.isGradedMap_exclusionHomotopyLinearMapFirst M hf ha hc
        (by rw [h₀]; exact h)).of_deg_eq j
      (fun x => by
        show M.deg x.1.1 + ((if x.1.2 = 0 then 0 else n + 1 - k) + j)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
          = M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) + j
        ring)
      (fun x => by
        show M.deg x.1.1 + ((if x.1.2 = 0 then 0 else n + 1 - k) + j)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
          = M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) + j
        ring),
    LinearMap.ext fun t => Da.exclusionHomotopyFirst_d_add M c t⟩

variable {M} in
/-- The exclusion through the first entry of a shifted row is natural in the factorization
`M`. -/
theorem exclusionHomFirstShift_naturality {M' : GradedFactorization ι n w₁} (φ : M ⟶ M') :
    (restrictFunctor f hf n w).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap φ
          (𝟙 (((koszul n a c k ha hc).ofEq h₀).gradingShift j))))
        ≫ Da.exclusionHomFirstShift M' hf ha hc h₀ h j
      = Da.exclusionHomFirstShift M hf ha hc h₀ h j
        ≫ (shiftFunctor κ n w).map
          (GradedFactorization.matBaseChangeMap (ρ.degShift (n + 1 - k + j)) φ) := by
  have key : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
      Da.exclusionFunFirst M' (TensorProduct.map φ.1 LinearMap.id t)
        = ρ.mapLinear M.basis M'.basis φ.1 (Da.exclusionFunFirst M t) :=
    fun t => by
      rw [exclusionFunFirst, koszulComponent_map, GradedFactorization.sign_comp_of_even φ.2.1,
        exclusionFunFirst, MatRep.mapLinear_tmul]
  exact Subtype.ext (LinearMap.ext fun t => key t)

/-- **Exclusion of a variable through the first entry of a shifted row.**  For a row `{a, c}`
with a free quotient by `a` and its grading shifted by `j`, the factorization `M ⊗ {a, c}{j}`,
regarded over the polynomial ring in the variables `κ`, is isomorphic in the homotopy category
to `(M / a M)⟨1⟩` with the degrees raised by the degree `n + 1 - deg a + j` of the odd generator
of the row. -/
noncomputable def exclusionIsoFirstShift :
    (toHmfAll κ n w).obj
        (((M.tensor (((koszul n a c k ha hc).ofEq h₀).gradingShift j)).ofEq h).restrict f hf) ≅
      (toHmfAll κ n w).obj ((M.matBaseChange (ρ.degShift (n + 1 - k + j))).shift) where
  hom := (toHmfAll κ n w).map (Da.exclusionHomFirstShift M hf ha hc h₀ h j)
  inv := (toHmfAll κ n w).map (Da.exclusionInvFirstShift M hf ha hc h₀ h j)
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id, toHmfAll_map_eq_iff]
    exact (Da.homotopic_id_exclusionHomFirstShift_comp_exclusionInvFirstShift
      M hf ha hc h₀ h j).symm
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, exclusionInvFirstShift_comp_exclusionHomFirstShift,
      CategoryTheory.Functor.map_id]

/-- **A homomorphism of shifted rows induces a multiplication, first entry.**  The diagonal
homomorphism `(u, v) : {a, c}{j} → {a', c'}{j'}` of rows becomes, after the exclusion through
`a` and `a'`, the multiplication by `v` from `(M / a M)⟨1⟩` to `(M / a' M)⟨1⟩`: a strict equality
of homomorphisms of graded factorizations. -/
theorem exclusionHomFirstShift_koszulHom {a' c' : MvPolynomial ι ℚ} (Da' : ρ'.Division f a')
    {k' : ℤ} (ha' : HasDegree a' k') (hc' : HasDegree c' (2 * (n + 1) - k'))
    (h₀' : a' * c' = w₀) (j' : ℤ) (u v : MvPolynomial ι ℚ) (hu : HasDegree u (j - j'))
    (hv : HasDegree v (j - j' + (k' - k))) (h₁ : a * v = u * a') (h₂ : c * u = v * c') :
    (restrictFunctor f hf n w).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap (𝟙 M)
          (koszulHom n ha hc ha' hc' h₀ h₀' j j' u v hu hv h₁ h₂)))
        ≫ Da'.exclusionHomFirstShift M hf ha' hc' h₀' h j'
      = Da.exclusionHomFirstShift M hf ha hc h₀ h j
        ≫ (shiftFunctor κ n w).map (matBaseChangeHom
          (Da.mulHom Da' ⟨u, by rw [mul_comm v a, h₁, mul_comm]⟩ (hv.congr (by ring))) M) := by
  have key : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
      Da'.exclusionFunFirst M
          (TensorProduct.map LinearMap.id (Matrix.toLin' !![u, 0; 0, v]) t)
        = Finsupp.mapRange.linearMap (Matrix.mulVecLin (Da.mulMatrix Da' v))
          (Da.exclusionFunFirst M t) :=
    fun t => Da.exclusionFunFirst_map_toLin' M Da' u ⟨u, by rw [mul_comm v a, h₁, mul_comm]⟩ t
  exact Subtype.ext (LinearMap.ext fun t => key t)

end First

end Division

end MatRep

end MatrixFactorization
