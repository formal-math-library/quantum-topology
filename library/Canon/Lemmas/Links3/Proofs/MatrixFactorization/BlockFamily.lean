import Canon.Lemmas.Dowlin.Family.Operations
import Canon.Lemmas.Links3.Proofs.MatrixFactorization.KoszulTensor
import Canon.Published3.MatrixFactorization.Cone
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cones and tensor products of families of matrix factorizations

A square matrix whose square is the scalar `w` acts on row vectors as a factorization of `w`.
`Dowlin.Family` gives such a matrix for each choice at finitely many blocks.

## Main results

* `Published3.Links.BlockFamily.pairIso`: the matrices of `Dowlin.Family.pair` are the official
  tensor products `Published3.Factorization.koszulTensor` of those of the family.
* `Published3.Links.BlockFamily.coneIso`: the matrices of `Dowlin.Family.cone` are the official
  mapping cones `Published3.Factorization.cone` of the maps between the two choices at a block.
-/

universe u

open CategoryTheory Dowlin MvPolynomial Matrix
open Published3.Links.KoszulPair (ungraded)

noncomputable section

namespace Published3.Links.BlockFamily

section Ungraded

variable {S : Type u} [CommRing S] {w : S} {M N : Type u} [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] {D : M →ₗ[S] M} {E : N →ₗ[S] N}

/-- A linear map that commutes with two endomorphisms is a homomorphism of factorizations. -/
def ungradedHom (φ : M →ₗ[S] N) (hD : D ∘ₗ D = w • LinearMap.id) (hE : E ∘ₗ E = w • LinearMap.id)
    (h : φ ∘ₗ D = E ∘ₗ φ) : ungraded D hD ⟶ ungraded E hE where
  f₀ := φ
  f₁ := φ
  comm₀ := h
  comm₁ := h

/-- A linear equivalence that commutes with two endomorphisms is an isomorphism of
factorizations. -/
def ungradedIso (e : M ≃ₗ[S] N) (hD : D ∘ₗ D = w • LinearMap.id) (hE : E ∘ₗ E = w • LinearMap.id)
    (h : e.toLinearMap ∘ₗ D = E ∘ₗ e.toLinearMap) : ungraded D hD ≅ ungraded E hE where
  hom := ungradedHom e.toLinearMap hD hE h
  inv := ungradedHom e.symm.toLinearMap hE hD <| LinearMap.ext fun v => e.injective <| by
    have := LinearMap.congr_fun h (e.symm v)
    simpa using this.symm
  hom_inv_id := Duplex.Hom.ext (LinearMap.ext e.symm_apply_apply) (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Duplex.Hom.ext (LinearMap.ext e.apply_symm_apply) (LinearMap.ext e.apply_symm_apply)

end Ungraded

section Matrix

variable {S : Type u} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι] {w : S}

/-- The square of the action of a matrix on row vectors. -/
theorem vecMulLinear_comp_self {A : Matrix ι ι S} (h : A * A = w • 1) :
    A.vecMulLinear ∘ₗ A.vecMulLinear = w • LinearMap.id :=
  LinearMap.ext fun v => by simp [h, Matrix.vecMul_smul]

/-- A matrix with the square `w`, as a factorization of `w` on row vectors. -/
def ofMatrix (A : Matrix ι ι S) (h : A * A = w • 1) : Duplex.{u} S w :=
  ungraded A.vecMulLinear (vecMulLinear_comp_self h)

end Matrix

variable {R : Type u} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Family R m ι) (c : Fin m → Bool)

/-- **The extension of a family by a pair of scalars** is, at each choice, the tensor product with
the Koszul factorization of the pair. -/
def pairIso (f g : R) :
    ofMatrix ((F.pair f g).mat c) ((F.pair f g).sq c) ≅
      Factorization.koszulTensor (C f) (C g)
        (by simp only [Family.pair, map_add, map_mul]; ring)
        (ofMatrix (F.mat c) (F.sq c)) :=
  ungradedIso (LinearEquiv.sumArrowLequivProdArrow ι ι _ _) _ _ <| LinearMap.ext fun v => by
    have h := vecMul_fromBlocks (F.mat c) ((C f : MvPolynomial (Fin m) R) • 1)
      ((C g : MvPolynomial (Fin m) R) • 1) (-F.mat c) v
    refine Prod.ext ((congrArg (· ∘ Sum.inl) h).trans ?_) ((congrArg (· ∘ Sum.inr) h).trans ?_)
    · show (v ∘ Sum.inl) ᵥ* F.mat c + (v ∘ Sum.inr) ᵥ* ((C g : MvPolynomial (Fin m) R) • 1) =
        (v ∘ Sum.inl) ᵥ* F.mat c + (C g : MvPolynomial (Fin m) R) • (v ∘ Sum.inr)
      rw [vecMul_smul, vecMul_one]
    · show (v ∘ Sum.inl) ᵥ* ((C f : MvPolynomial (Fin m) R) • 1) + (v ∘ Sum.inr) ᵥ* -F.mat c =
        (C f : MvPolynomial (Fin m) R) • (v ∘ Sum.inl) + -((v ∘ Sum.inr) ᵥ* F.mat c)
      rw [vecMul_smul, vecMul_one, vecMul_neg]

variable (κ : R) (j : Fin m)

/-- The map between the two choices at the block `j`. -/
def edgeHom : ofMatrix (F.evalMat κ j c false) (F.evalMat_mul_self κ j c false) ⟶
    ofMatrix (F.evalMat κ j c true) (F.evalMat_mul_self κ j c true) :=
  ungradedHom (F.edgeMap κ j c).vecMulLinear _ _ <| LinearMap.ext fun v => by
    simp [vecMul_vecMul, F.evalMat_mul_edgeMap]

/-- **The cone of a family at a block** is, at each choice, the mapping cone of the map between the
two choices at the block. -/
def coneIso :
    ofMatrix ((F.cone κ j).mat c) (((F.cone κ j).sq c).trans
      (congrArg (· • 1) (F.potentialExcept_add κ j c).symm)) ≅
      Factorization.cone (edgeHom F c κ j) :=
  ungradedIso (LinearEquiv.sumArrowLequivProdArrow ι ι _ _) _ _ <| LinearMap.ext fun v => by
    have h := vecMul_fromBlocks (-F.evalMat κ j c false) (F.edgeMap κ j c) 0
      (F.evalMat κ j c true) v
    refine Prod.ext ((congrArg (· ∘ Sum.inl) h).trans ?_) ((congrArg (· ∘ Sum.inr) h).trans ?_)
    · show (v ∘ Sum.inl) ᵥ* -F.evalMat κ j c false + (v ∘ Sum.inr) ᵥ* 0 =
        -((v ∘ Sum.inl) ᵥ* F.evalMat κ j c false)
      rw [vecMul_neg, vecMul_zero, add_zero]
    · rfl

end Published3.Links.BlockFamily
