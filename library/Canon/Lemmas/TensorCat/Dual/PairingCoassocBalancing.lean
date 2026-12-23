/-
The comparison of transposed evaluation and coevaluation, for the chosen left duals, takes
the lineator of the internal co-Hom to the balancing of the internal Hom.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.Dual.PairingCoassoc

/-!
# The comparison `m₁ ⊙ᵣ ᘁ⟨m₂, m⟩ ⟶ ᘁHom(m₁, m) ⊙ₗ m₂` and the balancing of the internal Hom

Let `M` be a bimodule category, with left rigid monoidal categories `A` acting on the left
and `B` acting on the right, and let `ih` and `ch` be choices of internal Homs `Hom(m₁, m)`
in `A` and of internal co-Homs `⟨m₂, m⟩` in `B`. For the left duals chosen by the rigid
structures, `TensorCat.pairingCoassoc_leftDual_ihomBalancing` states that the comparison
`TensorCat.pairingCoassoc` takes the left dual of the lineator
`⟨m₂, m ⊙ᵣ β⟩ ⟶ ⟨m₂, m⟩ ⊗ β` of the internal co-Hom, together with the comparison of the
left dual of a tensor product with the tensor product of the left duals, to the left dual of
the balancing `Hom(m₁, m ⊙ᵣ β) ⟶ Hom(m₁ ⊙ᵣ ᘁβ, m)` of the internal Hom.

On the opposite category of `M`, with the actions twisted by left duals, this is the
compatibility of the comparison of the two pairings `(op m₂, m) ↦ ⟨m₂, m⟩` and
`(m, op m₁) ↦ Hom(m₁, m)` with the balancings over `B`: the third clause of
`TensorCat.IsColaxAssociator`, read in `M`.
-/

universe v u

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [LeftRigidCategory A]
  [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B] [Category.{v} M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
  (ih : ∀ m₁ m : M, InternalHom A m₁ m) (ch : ∀ m₁ m : M, CoHom B m₁ m)

open Ostrik

/-- For the chosen left duals, the comparison of transposed evaluation and coevaluation takes
the lineator `⟨m₂, m ⊙ᵣ β⟩ ⟶ ⟨m₂, m⟩ ⊗ β` of the internal co-Hom to the balancing
`Hom(m₁, m ⊙ᵣ β) ⟶ Hom(m₁ ⊙ᵣ ᘁβ, m)` of the internal Hom. -/
theorem pairingCoassoc_leftDual_ihomBalancing (β : B) (m₁ m m₂ : M) :
    (((αᵣ m₁ (ᘁβ : B) (ᘁ(ch m₂ m).obj : B)).inv ≫
            m₁ ⊴ᵣ (leftDualTensorIso (ch m₂ m).obj β).inv) ≫
          m₁ ⊴ᵣ (ᘁ(CoHom.sigma ch m₂ m β))) ≫
        pairingCoassoc ih ch m₁ (m ⊙ᵣ β) m₂ (ᘁ(ih m₁ (m ⊙ᵣ β)).obj : A)
          (ᘁ(ch m₂ (m ⊙ᵣ β)).obj : B) =
      pairingCoassoc ih ch (m₁ ⊙ᵣ (ᘁβ : B)) m m₂ (ᘁ(ih (m₁ ⊙ᵣ (ᘁβ : B)) m).obj : A)
          (ᘁ(ch m₂ m).obj : B) ≫
        (ᘁ(ihomBalancing ih β (ᘁβ : B) m₁ m)) ⊵ₗ m₂ := by
  have hs := (areMates_leftDualTensorIso_inv (ch m₂ m).obj β).comp
    (ExactPairing.areMates_leftAdjointMate (CoHom.sigma ch m₂ m β))
  rw [Category.comp_id] at hs
  have h := pairingCoassoc_ihomBalancing ih ch β (ᘁβ : B) m₁ m m₂ _ _ _ _
    ((leftDualTensorIso (ch m₂ m).obj β).inv ≫ ᘁ(CoHom.sigma ch m₂ m β)) hs
    (ᘁ(ihomBalancing ih β (ᘁβ : B) m₁ m)) (leftAdjointMate_comp_evaluation _)
  rw [MonoidalRightAction.actionHomRight_comp] at h
  simpa only [Category.assoc] using h

end TensorCat
