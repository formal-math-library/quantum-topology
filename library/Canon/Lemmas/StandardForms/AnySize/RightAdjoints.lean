import Canon.Lemmas.StandardForms.AnySize.AdjointEnds
import Canon.Lemmas.StandardForms.AnySize.IdentityAdjoint

/-!
# Invertible 1-morphisms and their inverses, in any universe

In a symmetric monoidal complete 2-fold Segal space the inverse of an isomorphism of the homotopy
category is right adjoint to it: identities are adjoint to themselves, and the ends of a right
adjoint may be moved along isomorphisms.
-/

universe w

open CategoryTheory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace StandardForms.AnySize

/-- In a symmetric monoidal complete 2-fold Segal space the inverse of an isomorphism is right
adjoint to it. -/
theorem isRightAdjointHom_iso {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
    (hC : IsSymmetricMonoidalComplete C) {a b : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))}
    (i : a ≅ b) : IsRightAdjointHom (C.obj (1 : ℕ)) i.hom i.inv := by
  have h : IsRightAdjointHom (C.obj (1 : ℕ)) (𝟙 b) (𝟙 b) :=
    ⟨_, _, hoCat.homMk_idHom _, hoCat.homMk_idHom _, isRightAdjointArrow_idHom _ _⟩
  simpa using isRightAdjointHom_conj_iso_of_complete hC i (Iso.refl b) h

end StandardForms.AnySize
