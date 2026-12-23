import Canon.Lemmas.SharedLemmasB.TwistedGroupAlgebra
import Canon.Other.Proofs.Skein.QuantumTrace.GluingEmbedding
import Canon.Skein.QuantumTorus.Based
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The gluing map of quantum tori is a monomial map

The based quantum torus of an integer matrix is the official quantum torus of the bilinear form of
the matrix. Under this isomorphism the linear map that pulls exponents back along a map of index
sets is the official monomial map of the pull-back.

## Main results

* `Published3.Links.matrixTorusEquiv`
* `Published3.Links.matrixTorusEquiv_monomialMap`
-/

open LinearMap.BilinForm.QuantumTorus

namespace Published3.Links

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- The official quantum torus of the bilinear form of an integer matrix is the based quantum torus
of the matrix. -/
noncomputable def matrixTorusEquiv (u : Rˣ) (L : Matrix ι ι ℤ) :
    LinearMap.BilinForm.QuantumTorus R u L.toBilin' ≃ₐ[R] Canon.BasedQuantumTorus u L :=
  AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Canon.BasedQuantumTorus.monomial u L), by
      rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [Canon.BasedQuantumTorus.monomial_mul_monomial, Matrix.toBilin'_apply',
          Algebra.smul_def]
      · simp⟩)
    (Canon.BasedQuantumTorus.lift (monomial R u L.toBilin') (SharedLemmasB.monomial_zero u)
      fun a b => by rw [SharedLemmasB.monomial_mul_monomial, Matrix.toBilin'_apply'])
    (Canon.BasedQuantumTorus.algHom_ext fun a => by simp [monomial])
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => by simp [monomial])))

/-- The isomorphism carries monomials to monomials. -/
theorem matrixTorusEquiv_monomial (u : Rˣ) (L : Matrix ι ι ℤ) (a : ι → ℤ) :
    matrixTorusEquiv u L (monomial R u L.toBilin' a) = Canon.BasedQuantumTorus.monomial u L a := by
  simp [matrixTorusEquiv, monomial]

/-- The gluing map along a map `π` of index sets is the official monomial map of the additive map
`a ↦ a ∘ π`. -/
theorem matrixTorusEquiv_monomialMap (u u' : Rˣ) (L : Matrix ι ι ℤ) (L' : Matrix κ κ ℤ) (π : κ → ι)
    (x : LinearMap.BilinForm.QuantumTorus R u L.toBilin') :
    matrixTorusEquiv u' L'
        (monomialMap u u' L.toBilin' L'.toBilin' (LinearMap.funLeft ℤ ℤ π).toAddMonoidHom x) =
      Canon.BasedQuantumTorus.gluingMap u L u' L' π (matrixTorusEquiv u L x) := by
  have h : (matrixTorusEquiv u' L').toLinearMap ∘ₗ monomialMap u u' L.toBilin' L'.toBilin'
      (LinearMap.funLeft ℤ ℤ π).toAddMonoidHom =
      Canon.BasedQuantumTorus.gluingMap u L u' L' π ∘ₗ (matrixTorusEquiv u L).toLinearMap :=
    (basis u L.toBilin').ext fun a => by
      have h (u : Rˣ) (B : LinearMap.BilinForm ℤ (ι → ℤ)) (a : ι → ℤ) :
          basis u B a = monomial R u B a := by rw [basis, Module.Basis.mk_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, monomialMap, Module.Basis.constr_basis, h]
      simp only [AlgEquiv.toLinearMap_apply, matrixTorusEquiv_monomial,
        Canon.BasedQuantumTorus.gluingMap_monomial]
      rfl
  exact LinearMap.congr_fun h x

end Published3.Links
