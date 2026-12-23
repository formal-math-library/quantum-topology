import Canon.Lemmas.MatrixFactorization.BaseChange
import Canon.Lemmas.MatrixFactorization.BasisIso
import Canon.MatrixFactorization.Functors
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Recognising the base change of a graded factorization

The base change of a graded factorization `M` along a homomorphism `ψ` of polynomial algebras is
the free module on the basis of `M` whose differential has the matrix of the differential of `M`
with `ψ` applied to every entry.  So a graded factorization `N` over the new variables is
isomorphic to the base change of `M` as soon as the elements of its basis correspond to those of
the basis of `M`, with the same parities and degrees, and the matrix of its differential is the
image under `ψ` of the matrix of the differential of `M`.  The isomorphism is natural for
homomorphisms whose matrices correspond in the same way.

* `MatrixFactorization.basisFun_repr_toLin'_basisFun`: the matrix of the linear map of a matrix.
* `MatrixFactorization.GradedFactorization.isoBaseChange`: the isomorphism.
* `MatrixFactorization.GradedFactorization.isoBaseChange_hom_naturality`: its naturality.
-/

open CategoryTheory

namespace MatrixFactorization

/-- The matrix of the linear map of a matrix, in the standard bases, is the matrix. -/
theorem basisFun_repr_toLin'_basisFun {R G H : Type*} [CommSemiring R] [Fintype G] [DecidableEq G]
    [Finite H] (A : Matrix H G R) (g : G) (h : H) :
    (Pi.basisFun R H).repr (Matrix.toLin' A (Pi.basisFun R G g)) h = A h g := by
  simp [Matrix.toLin'_apply]

namespace GradedFactorization

variable {ι κ : Type} {n : ℕ} (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) {w : MvPolynomial ι ℚ}
  {w' : MvPolynomial κ ℚ}

/-- The coordinates of a basis element in the basis indexed along a bijection. -/
theorem reindex_repr_basis (N : GradedFactorization κ n w') {G : Type} (σ : N.Gen ≃ G)
    (g : N.Gen) : (N.basis.reindex σ).repr (N.basis g) = Finsupp.single (σ g) 1 := by
  rw [Module.Basis.repr_reindex, Module.Basis.repr_self, Finsupp.mapDomain_single]

/-- The coordinates, in the basis indexed along a bijection, commute with two linear maps as
soon as the matrix of the second is the image under `ψ` of the matrix of the first. -/
theorem reindex_repr_comp {M₁ M₂ : GradedFactorization ι n w}
    {N₁ N₂ : GradedFactorization κ n w'} (σ₁ : N₁.Gen ≃ M₁.Gen) (σ₂ : N₂.Gen ≃ M₂.Gen)
    (φ : M₁.carrier →ₗ[MvPolynomial ι ℚ] M₂.carrier)
    (χ : N₁.carrier →ₗ[MvPolynomial κ ℚ] N₂.carrier)
    (hφ : ∀ g g', N₂.basis.repr (χ (N₁.basis g)) g' =
      ψ (M₂.basis.repr (φ (M₁.basis (σ₁ g))) (σ₂ g'))) :
    ((N₂.basis.reindex σ₂).repr : N₂.carrier →ₗ[MvPolynomial κ ℚ] _) ∘ₗ χ =
      baseChangeLinearMap ψ M₁.basis M₂.basis φ ∘ₗ
        ((N₁.basis.reindex σ₁).repr : N₁.carrier →ₗ[MvPolynomial κ ℚ] _) := by
  refine N₁.basis.ext fun g => Finsupp.ext fun m => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [reindex_repr_basis, baseChangeLinearMap_single, Module.Basis.repr_reindex_apply,
    baseChangeCoordinates_apply, hφ, Equiv.apply_symm_apply]

/-- A graded factorization `N` whose basis corresponds to the basis of `M`, with the same
parities and degrees, and whose differential has the matrix of the differential of `M` with `ψ`
applied to every entry, is isomorphic to the base change of `M` along `ψ`. -/
noncomputable def isoBaseChange (h : w' = ψ w) (M : GradedFactorization ι n w)
    (N : GradedFactorization κ n w') (σ : N.Gen ≃ M.Gen)
    (hp : ∀ g, M.parity (σ g) = N.parity g) (hdeg : ∀ g, M.deg (σ g) = N.deg g)
    (hd : ∀ g g', N.basis.repr (N.d (N.basis g)) g' =
      ψ (M.basis.repr (M.d (M.basis (σ g))) (σ g'))) :
    (ofEqFunctor h).obj N ≅ M.baseChange ψ hψ :=
  isoOfBasisEquiv (M := (ofEqFunctor h).obj N) (N := M.baseChange ψ hψ)
    ((N.basis.reindex σ).repr : N.carrier →ₗ[MvPolynomial κ ℚ] (M.Gen →₀ MvPolynomial κ ℚ)) σ
    (fun g => (reindex_repr_basis N σ g).trans
      (congrFun Finsupp.coe_basisSingleOne (σ g)).symm)
    hp hdeg (fun x => LinearMap.congr_fun (reindex_repr_comp ψ σ σ M.d N.d hd) x)

/-- The isomorphism with a base change is natural: if the matrix of a homomorphism `χ` is the
image under `ψ` of the matrix of a homomorphism `φ`, the two isomorphisms carry `χ` to the base
change of `φ`. -/
theorem isoBaseChange_hom_naturality (h : w' = ψ w) {M₁ M₂ : GradedFactorization ι n w}
    {N₁ N₂ : GradedFactorization κ n w'} (σ₁ : N₁.Gen ≃ M₁.Gen) (σ₂ : N₂.Gen ≃ M₂.Gen)
    (hp₁ : ∀ g, M₁.parity (σ₁ g) = N₁.parity g) (hdeg₁ : ∀ g, M₁.deg (σ₁ g) = N₁.deg g)
    (hd₁ : ∀ g g', N₁.basis.repr (N₁.d (N₁.basis g)) g' =
      ψ (M₁.basis.repr (M₁.d (M₁.basis (σ₁ g))) (σ₁ g')))
    (hp₂ : ∀ g, M₂.parity (σ₂ g) = N₂.parity g) (hdeg₂ : ∀ g, M₂.deg (σ₂ g) = N₂.deg g)
    (hd₂ : ∀ g g', N₂.basis.repr (N₂.d (N₂.basis g)) g' =
      ψ (M₂.basis.repr (M₂.d (M₂.basis (σ₂ g))) (σ₂ g')))
    (φ : M₁ ⟶ M₂) (χ : N₁ ⟶ N₂)
    (hφ : ∀ g g', N₂.basis.repr (χ.1 (N₁.basis g)) g' =
      ψ (M₂.basis.repr (φ.1 (M₁.basis (σ₁ g))) (σ₂ g'))) :
    (ofEqFunctor h).map χ ≫ (isoBaseChange ψ hψ h M₂ N₂ σ₂ hp₂ hdeg₂ hd₂).hom =
      (isoBaseChange ψ hψ h M₁ N₁ σ₁ hp₁ hdeg₁ hd₁).hom ≫ baseChangeMap ψ hψ φ :=
  Subtype.ext (reindex_repr_comp ψ σ₁ σ₂ φ.1 χ.1 hφ)

end GradedFactorization

end MatrixFactorization
