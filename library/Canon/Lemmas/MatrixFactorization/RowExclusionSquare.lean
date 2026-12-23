import Canon.Lemmas.MatrixFactorization.RowExclusionLeft
import Canon.Lemmas.MatrixFactorization.SplittingSquare

/-!
# Exclusion of a variable from the tensor product of two complexes with two terms

Let `ψ = (u, v) : {a, c}{j} → {a', c'}{j'}` be a diagonal homomorphism of Koszul rows whose first
entries `a` and `a'` have free quotients, and let `ν : N₀ → N₁` be a homomorphism of graded
factorizations.  The tensor product of the two complexes `ψ` and `ν` of two terms, regarded over
the polynomial ring in the remaining variables, is split in the homotopy category over the four
vertices `(Nᵢ / a Nᵢ)⟨1⟩`, `(Nᵢ / a' Nᵢ)⟨1⟩` of a square.  The edges of the square are entries
of the matrix of its differential: the multiplication by `v` in the first direction, and the
maps induced by `ν`, with the sign of the cohomological degree, in the second.

## Main definitions and results

* `MatrixFactorization.restrictHmfComplex`: a complex of factorizations, regarded over the
  polynomial ring in fewer variables, in the homotopy category.
* `MatrixFactorization.MatRep.Division.exclusionSquare`: the splitting.
* `MatrixFactorization.MatRep.Division.exclusionSquare_mat_fst`,
  `exclusionSquare_mat_snd_false`, `exclusionSquare_mat_snd_true`: the edges of the square in
  the matrix of the differential.
-/

open CategoryTheory

namespace MatrixFactorization

/-- A complex of graded factorizations over the polynomial ring in the variables `ι`, regarded
as a complex in the homotopy category of graded factorizations over the polynomial ring in the
variables `κ`, when the potential `u` is the image of `w` under the inclusion `f` of the
variables. -/
noncomputable def restrictHmfComplex {ι κ : Type} {f : κ → ι} (hf : Function.Injective f) {n : ℕ}
    {u : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} (h : u = MvPolynomial.rename f w)
    (C : CochainComplex (GradedFactorization ι n u) ℤ) : CochainComplex (hmfAll κ n w) ℤ :=
  ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj C

namespace MatRep

namespace Division

variable {ι κ : Type} {w₁ w₀ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {f : κ → ι}
  {ρ ρ' : MatRep ι κ w₁ w} {n : ℕ} {a c a' c' : MvPolynomial ι ℚ} (Da : ρ.Division f a)
  (Da' : ρ'.Division f a') (hf : Function.Injective f) {k k' : ℤ} (ha : HasDegree a k)
  (hc : HasDegree c (2 * (n + 1) - k)) (ha' : HasDegree a' k')
  (hc' : HasDegree c' (2 * (n + 1) - k')) (h₀ : a * c = w₀) (h₀' : a' * c' = w₀)
  (h : w₀ + w₁ = MvPolynomial.rename f w) (j j' : ℤ) (u v : MvPolynomial ι ℚ)
  (hu : HasDegree u (j - j')) (hv : HasDegree v (j - j' + (k' - k))) (h₁ : a * v = u * a')
  (h₂ : c * u = v * c') {N₀ N₁ : GradedFactorization ι n w₁} (ν : N₀ ⟶ N₁) {i₀ i₁ j₀ j₁ : ℤ}
  (hi : (ComplexShape.up ℤ).Rel i₀ i₁) (hj : (ComplexShape.up ℤ).Rel j₀ j₁)

/-- The splitting, in the homotopy category of graded factorizations over the polynomial ring
in the variables `κ`, of the tensor product of the complex of a diagonal homomorphism
`(u, v) : {a, c}{j} → {a', c'}{j'}` of rows with the complex of a homomorphism `ν : N₀ → N₁`:
its summands are the shifts of the base changes of `N₀` and `N₁` along the representations on
the quotients by `a` and by `a'`. -/
noncomputable def exclusionSquare :
    Splitting (restrictHmfComplex hf h
      (tensorComplex
        (HomologicalComplex.double (koszulHom n ha hc ha' hc' h₀ h₀' j j' u v hu hv h₁ h₂) hi)
        (HomologicalComplex.double ν hj))) (Bool × Bool) :=
  Splitting.squareMap (ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w)
    (koszulHom n ha hc ha' hc' h₀ h₀' j j' u v hu hv h₁ h₂) ν hi hj
    (matBaseChangeFunctor (ρ.degShift (n + 1 - k + j)) n ⋙ shiftFunctor κ n w ⋙ toHmfAll κ n w)
    (matBaseChangeFunctor (ρ'.degShift (n + 1 - k' + j')) n ⋙ shiftFunctor κ n w
      ⋙ toHmfAll κ n w)
    (fun N => Da.exclusionIsoLeft N hf ha hc h₀ h j)
    (fun N => Da'.exclusionIsoLeft N hf ha' hc' h₀' h j')

/-- The edges of the square in the first direction are the multiplications by `v` from the
quotient by `a` to the quotient by `a'`. -/
theorem exclusionSquare_mat_fst (b' : Bool) :
    (exclusionSquare Da Da' hf ha hc ha' hc' h₀ h₀' h j j' u v hu hv h₁ h₂ ν hi hj).mat
        (false, b') (true, b')
      = (toHmfAll κ n w).map ((shiftFunctor κ n w).map (matBaseChangeHom
          (Da.mulHom Da' ⟨u, by rw [mul_comm v a, h₁, mul_comm]⟩ (hv.congr (by ring)))
          (if b' then N₁ else N₀))) := by
  have hθ : ∀ N : GradedFactorization ι n w₁,
      (ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w).map
          (GradedFactorization.tensorMap
            (koszulHom n ha hc ha' hc' h₀ h₀' j j' u v hu hv h₁ h₂) (𝟙 N))
          ≫ (Da'.exclusionIsoLeft N hf ha' hc' h₀' h j').hom
        = (Da.exclusionIsoLeft N hf ha hc h₀ h j).hom
          ≫ (toHmfAll κ n w).map ((shiftFunctor κ n w).map (matBaseChangeHom
            (Da.mulHom Da' ⟨u, by rw [mul_comm v a, h₁, mul_comm]⟩ (hv.congr (by ring)))
            N)) := by
    intro N
    rw [exclusionIsoLeft_hom, exclusionIsoLeft_hom]
    refine ((toHmfAll κ n w).map_comp _ _).symm.trans ?_
    refine (congrArg (toHmfAll κ n w).map (Da.exclusionHomLeft_koszulHom N hf ha hc h₀ h j Da'
      ha' hc' h₀' j' u v hu hv h₁ h₂)).trans ?_
    exact (toHmfAll κ n w).map_comp _ _
  exact Splitting.squareMap_mat_fst
    (T₀ := matBaseChangeFunctor (ρ.degShift (n + 1 - k + j)) n ⋙ shiftFunctor κ n w
      ⋙ toHmfAll κ n w)
    (T₁ := matBaseChangeFunctor (ρ'.degShift (n + 1 - k' + j')) n ⋙ shiftFunctor κ n w
      ⋙ toHmfAll κ n w)
    ν hi hj _ hθ b'

/-- The edge of the square in the second direction at the quotient by `a`: the map induced by
`ν`, with the sign of the cohomological degree of the first row. -/
theorem exclusionSquare_mat_snd_false :
    (exclusionSquare Da Da' hf ha hc ha' hc' h₀ h₀' h j j' u v hu hv h₁ h₂ ν hi hj).mat
        (false, false) (false, true)
      = ((i₀.negOnePow : ℤˣ) : ℤ) • (toHmfAll κ n w).map ((shiftFunctor κ n w).map
          (GradedFactorization.matBaseChangeMap (ρ.degShift (n + 1 - k + j)) ν)) := by
  refine Splitting.squareMap_mat_snd ν hi hj ?_ ?_ false
  · rw [exclusionIsoLeft_hom, exclusionIsoLeft_hom]
    refine ((toHmfAll κ n w).map_comp _ _).symm.trans ?_
    refine (congrArg (toHmfAll κ n w).map
      (Da.exclusionHomLeft_naturality hf ha hc h₀ h j ν)).trans ?_
    exact (toHmfAll κ n w).map_comp _ _
  · rw [exclusionIsoLeft_hom, exclusionIsoLeft_hom]
    refine ((toHmfAll κ n w).map_comp _ _).symm.trans ?_
    refine (congrArg (toHmfAll κ n w).map
      (Da'.exclusionHomLeft_naturality hf ha' hc' h₀' h j' ν)).trans ?_
    exact (toHmfAll κ n w).map_comp _ _

/-- The edge of the square in the second direction at the quotient by `a'`: the map induced by
`ν`, with the sign of the cohomological degree of the second row. -/
theorem exclusionSquare_mat_snd_true :
    (exclusionSquare Da Da' hf ha hc ha' hc' h₀ h₀' h j j' u v hu hv h₁ h₂ ν hi hj).mat
        (true, false) (true, true)
      = ((i₁.negOnePow : ℤˣ) : ℤ) • (toHmfAll κ n w).map ((shiftFunctor κ n w).map
          (GradedFactorization.matBaseChangeMap (ρ'.degShift (n + 1 - k' + j')) ν)) := by
  refine Splitting.squareMap_mat_snd ν hi hj ?_ ?_ true
  · rw [exclusionIsoLeft_hom, exclusionIsoLeft_hom]
    refine ((toHmfAll κ n w).map_comp _ _).symm.trans ?_
    refine (congrArg (toHmfAll κ n w).map
      (Da.exclusionHomLeft_naturality hf ha hc h₀ h j ν)).trans ?_
    exact (toHmfAll κ n w).map_comp _ _
  · rw [exclusionIsoLeft_hom, exclusionIsoLeft_hom]
    refine ((toHmfAll κ n w).map_comp _ _).symm.trans ?_
    refine (congrArg (toHmfAll κ n w).map
      (Da'.exclusionHomLeft_naturality hf ha' hc' h₀' h j' ν)).trans ?_
    exact (toHmfAll κ n w).map_comp _ _

end Division

end MatRep

end MatrixFactorization
