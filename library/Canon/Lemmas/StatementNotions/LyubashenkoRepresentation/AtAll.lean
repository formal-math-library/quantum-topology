import Canon.BraidRep.AtFactor
import Canon.BraidRep.AtPair

/-!
# Conjugation in every factor of a tensor power

## Main definitions

* `StatementNotions.atAll`: an automorphism in every factor.

## Main results

* `StatementNotions.atFactor_trans_atAll`, `StatementNotions.atPair_trans_atAll`: it conjugates the
  automorphisms in one factor and in two neighbouring factors.
-/

open CategoryTheory MonoidalCategory BraidRep

universe v u

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The automorphism of a tensor power that applies `f` to every factor. -/
def atAll (f : X ≅ X) : ∀ n, tensorPow X n ≅ tensorPow X n
  | 0 => Iso.refl _
  | n + 1 => f ⊗ᵢ atAll f n

/-- Conjugation by `f` in every factor conjugates an automorphism in one factor. -/
theorem atFactor_trans_atAll {f g g' : X ≅ X} (h : g ≪≫ f = f ≪≫ g') :
    ∀ (n : ℕ) (j : Fin n), atFactor g n j ≪≫ atAll f n = atAll f n ≪≫ atFactor g' n j
  | n + 1, j => by
    have h' := congrArg Iso.hom h
    simp only [Iso.trans_hom] at h'
    ext1
    refine Fin.cases ?_ (fun i => ?_) j
    · change g.hom ▷ tensorPow X n ≫ (f.hom ⊗ₘ (atAll f n).hom) =
        (f.hom ⊗ₘ (atAll f n).hom) ≫ g'.hom ▷ tensorPow X n
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h',
        Category.id_comp, Category.comp_id]
    · have hi := congrArg Iso.hom (atFactor_trans_atAll h n i)
      simp only [Iso.trans_hom] at hi
      change X ◁ (atFactor g n i).hom ≫ (f.hom ⊗ₘ (atAll f n).hom) =
        (f.hom ⊗ₘ (atAll f n).hom) ≫ X ◁ (atFactor g' n i).hom
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hi,
        Category.id_comp, Category.comp_id]

/-- Conjugation by `f` in every factor conjugates an automorphism in two neighbouring factors. -/
theorem atPair_trans_atAll {f : X ≅ X} {g g' : X ⊗ X ≅ X ⊗ X}
    (h : g ≪≫ (f ⊗ᵢ f) = (f ⊗ᵢ f) ≪≫ g') : ∀ (n : ℕ) (j : Fin n),
      atPair g n j ≪≫ atAll f (n + 1) = atAll f (n + 1) ≪≫ atPair g' n j
  | n + 1, j => by
    have h' := congrArg Iso.hom h
    simp only [Iso.trans_hom, tensorIso_hom] at h'
    ext1
    refine Fin.cases ?_ (fun i => ?_) j
    · change ((α_ X X (tensorPow X n)).inv ≫ g.hom ▷ tensorPow X n ≫ (α_ X X (tensorPow X n)).hom) ≫
        (f.hom ⊗ₘ f.hom ⊗ₘ (atAll f n).hom) = (f.hom ⊗ₘ f.hom ⊗ₘ (atAll f n).hom) ≫
          (α_ X X (tensorPow X n)).inv ≫ g'.hom ▷ tensorPow X n ≫ (α_ X X (tensorPow X n)).hom
      rw [Category.assoc, Category.assoc, ← associator_naturality, associator_inv_naturality_assoc,
        ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, h', Category.id_comp, Category.comp_id]
    · have hi := congrArg Iso.hom (atPair_trans_atAll h n i)
      simp only [Iso.trans_hom] at hi
      change X ◁ (atPair g n i).hom ≫ (f.hom ⊗ₘ (atAll f (n + 1)).hom) =
        (f.hom ⊗ₘ (atAll f (n + 1)).hom) ≫ X ◁ (atPair g' n i).hom
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hi,
        Category.id_comp, Category.comp_id]

end StatementNotions
