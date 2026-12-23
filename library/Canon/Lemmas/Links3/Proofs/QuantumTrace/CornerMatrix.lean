/-
The corner matrices of an ideal triangle as values on stated corner arcs.
-/
import Canon.Export.Skein.TriangleArcValue
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.CornerMatrix

/-!
# The corner matrices of an ideal triangle

`Canon.QuantumTrace.cornerMatrix` lists, in the quantum torus of one ideal triangle, the values of
the arcs around a corner for all pairs of signs.  The official `Export.triangleArcValue` has its
values in the Chekhov–Fock algebra of any labelling of sides by edges.  For a surface that is one
ideal triangle with three edges the two algebras and the two values agree.

## Main results

* `Published3.Links.exists_algEquiv_cornerMatrix`
-/

namespace Published3.Links

open Canon Canon.QuantumTrace Skein

variable {F E R : Type*} [Fintype F] [Unique F] [CommRing R]

/-- The edge form of one triangle with three edges is given by the matrix of the triangle. -/
private theorem dotProduct_faceMatrix_mulVec (side : F → Fin 3 → E) (a b : E → ℤ) :
    dotProduct (a ∘ side default) (faceMatrix.mulVec (b ∘ side default)) =
      Surface.edgeForm side a b := by
  rw [faceMatrix_form]
  simp [Surface.edgeForm, Fin.sum_univ_three]
  ring

/-- **The values of an ideal triangle on its corner arcs.**  Let a surface consist of one ideal
triangle, whose sides are three different edges.  The quantum torus of the triangle is isomorphic to
the Chekhov–Fock algebra of the surface, Weyl ordered monomials going to Weyl ordered monomials, and
the isomorphism sends the matrix of the corner between the sides `n` and `n + 1` to the official
values of the stated arcs around this corner. -/
theorem exists_algEquiv_cornerMatrix (side : F → Fin 3 → E)
    (h : Function.Bijective (side default)) (ω : Rˣ) :
    ∃ f : BasedQuantumTorus ω faceMatrix ≃ₐ[R] ChekhovFock R ω side,
      (∀ a : E → ℤ, f (BasedQuantumTorus.monomial ω faceMatrix (a ∘ side default)) =
        ChekhovFock.monomial ω side a) ∧
      ∀ (n : Fin 3) (p q : ℤˣ),
        f (cornerMatrix ω n p q) = Export.triangleArcValue ω side default n p q := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 ≃ E, ⇑s = side default := ⟨.ofBijective _ h, rfl⟩
  have hB (a b : Fin 3 → ℤ) : dotProduct a (faceMatrix.mulVec b) =
      Surface.edgeForm side (a ∘ s.symm) (b ∘ s.symm) := by
    rw [← dotProduct_faceMatrix_mulVec, ← hs]
    simp [Function.comp_assoc]
  let f : BasedQuantumTorus ω faceMatrix →ₐ[R] QuantumTorus R ω (Surface.edgeForm side) :=
    BasedQuantumTorus.lift (fun a => QuantumTorus.e ω _ (a ∘ s.symm)) QuantumTorus.e_zero
      fun a b => by rw [QuantumTorus.e_mul_e, hB]; rfl
  let g : QuantumTorus R ω (Surface.edgeForm side) →ₐ[R] BasedQuantumTorus ω faceMatrix :=
    QuantumTorus.lift (fun a => BasedQuantumTorus.monomial ω faceMatrix (a ∘ side default))
      (fun a b => by
        rw [BasedQuantumTorus.monomial_mul_monomial, dotProduct_faceMatrix_mulVec]; rfl)
      (BasedQuantumTorus.monomial_zero ω _)
  have hf (a : E → ℤ) : f (BasedQuantumTorus.monomial ω faceMatrix (a ∘ side default)) =
      QuantumTorus.e ω _ a := by
    rw [BasedQuantumTorus.lift_monomial, ← hs, Function.comp_assoc, s.self_comp_symm,
      Function.comp_id]
  have hg (a : E → ℤ) : g (QuantumTorus.e ω _ a) =
      BasedQuantumTorus.monomial ω faceMatrix (a ∘ side default) := QuantumTorus.lift_e _ _ _ a
  let φ : BasedQuantumTorus ω faceMatrix ≃ₐ[R] ChekhovFock R ω side :=
    AlgEquiv.ofAlgHom f g (QuantumTorus.algHom_ext fun a => (congrArg f (hg a)).trans (hf a))
      (BasedQuantumTorus.algHom_ext fun a => by
        obtain ⟨b, rfl⟩ : ∃ b : E → ℤ, b ∘ side default = a :=
          ⟨a ∘ s.symm, by rw [← hs, Function.comp_assoc, s.symm_comp_self, Function.comp_id]⟩
        exact (congrArg g (hf b)).trans (hg b))
  have hφ (a : E → ℤ) : φ (BasedQuantumTorus.monomial ω faceMatrix (a ∘ side default)) =
      ChekhovFock.monomial ω side a := (hf a).trans (ChekhovFock.monomial_eq_e ω side a).symm
  refine ⟨φ, hφ, fun n p q => ?_⟩
  rw [cornerMatrix, Export.triangleArcValue, IsQuantumTrace.cornerValue, apply_ite φ, map_zero,
    ← hφ]
  congr 3
  rw [cornerExponent_eq_single_add]
  funext k
  simp [Pi.single_apply, h.1.eq_iff]

end Published3.Links
