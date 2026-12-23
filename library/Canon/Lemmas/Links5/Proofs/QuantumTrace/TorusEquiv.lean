/-
The two Chekhov–Fock algebras of a triangulation with their bases of Weyl ordered monomials.
-/
import Canon.Lemmas.QuantumTrace.GluingHom
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Canon.Other.Proofs.Skein.QuantumTrace.GluingEmbedding

/-!
# Coordinates in the bases of Weyl ordered monomials

The Chekhov–Fock algebra of the gluing data of a triangulation and that of the labels of its sides
have bases indexed by the same exponents.  Identifying these bases, the maps that gluing induces on
the two kinds of algebras agree.

## Main definitions and results

* `Links5.torusEquiv`: the identification.
* `Links5.torusEquiv_gluingMap`: one surface with two edges glued.
* `Links5.torusEquiv_gluingMapTensor`: two surfaces.
-/

open Canon BasedQuantumTorus
open scoped TensorProduct

noncomputable section

universe u v w

namespace Links5

variable {R : Type*} [CommRing R] (ω : Rˣ) {E : Type w} {F : Type v} [Fintype E] [Fintype F]
  (L : Matrix E E ℤ) (side : F → Fin 3 → E)

/-- The identification of the bases of Weyl ordered monomials. -/
def torusEquiv : BasedQuantumTorus ω L ≃ₗ[R] Skein.ChekhovFock R ω side :=
  (basis ω L).equiv (Skein.QuantumTorus.basis ω (Surface.edgeForm side)) (Equiv.refl _)

theorem torusEquiv_monomial (a : E → ℤ) :
    torusEquiv ω L side (monomial ω L a) = Skein.ChekhovFock.monomial ω side a := by
  rw [← basis_apply, torusEquiv, Module.Basis.equiv_apply, Skein.ChekhovFock.monomial_eq_e,
    Skein.QuantumTorus.basis_apply]
  rfl

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ : Type v} {E₁ E₂ : Type w} [Fintype F₁] [Fintype F₂] [Fintype E₁] [Fintype E₂]

/-- **One surface.**  The maps of the two kinds of algebras induced by a self-gluing agree. -/
theorem torusEquiv_gluingMap {μ : Surface.IdealTriangulation S₁ F₁ E₁}
    {lam : Surface.IdealTriangulation S F E}
    (H : Surface.IdealTriangulation.SelfGluing μ lam) (L₁ : Matrix E₁ E₁ ℤ)
    (x : BasedQuantumTorus ω L) :
    torusEquiv ω L₁ μ.side (gluingMap ω L ω L₁ H.edgeMap x) =
      H.chekhovFockHom ω (torusEquiv ω L lam.side x) := by
  refine LinearMap.congr_fun (f := (torusEquiv ω L₁ μ.side).toLinearMap ∘ₗ
    gluingMap ω L ω L₁ H.edgeMap) (g := (H.chekhovFockHom ω).toLinearMap ∘ₗ
      (torusEquiv ω L lam.side).toLinearMap) ((basis ω L).ext fun a => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, basis_apply,
    gluingMap_monomial, torusEquiv_monomial, H.chekhovFockHom_monomial]

/-- **Two surfaces.**  The maps of the two kinds of algebras induced by a gluing agree. -/
theorem torusEquiv_gluingMapTensor {μ₁ : Surface.IdealTriangulation S₁ F₁ E₁}
    {μ₂ : Surface.IdealTriangulation S₂ F₂ E₂} {lam : Surface.IdealTriangulation S F E}
    (H : Surface.IdealTriangulation.Gluing μ₁ μ₂ lam) (L₁ : Matrix E₁ E₁ ℤ) (L₂ : Matrix E₂ E₂ ℤ)
    (x : BasedQuantumTorus ω L) :
    TensorProduct.congr (torusEquiv ω L₁ μ₁.side) (torusEquiv ω L₂ μ₂.side)
        (gluingMapTensor ω L ω L₁ ω L₂ H.edgeMap₁ H.edgeMap₂ x) =
      H.chekhovFockHom ω (torusEquiv ω L lam.side x) := by
  refine LinearMap.congr_fun (f := (TensorProduct.congr (torusEquiv ω L₁ μ₁.side)
    (torusEquiv ω L₂ μ₂.side)).toLinearMap ∘ₗ gluingMapTensor ω L ω L₁ ω L₂ H.edgeMap₁ H.edgeMap₂)
      (g := (H.chekhovFockHom ω).toLinearMap ∘ₗ (torusEquiv ω L lam.side).toLinearMap)
      ((basis ω L).ext fun a => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, basis_apply,
    gluingMapTensor_monomial, torusEquiv_monomial, H.chekhovFockHom_monomial,
    TensorProduct.congr_tmul]

end Links5
