/-
Natural families of morphisms between right translates, through conjugation coends.
-/
import Canon.Lemmas.Center.ConjCoend
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.Corepresenting

/-!
# Natural families between right translates

For objects `m`, `m'` of a category with a right action of a rigid category `B`, an object `c`
of `B`, a corepresenting `ω : m ⟶ m' ⊙ᵣ Ω` and a conjugation coend `K` of `Ω`, the families
`m ⊙ᵣ Z ⟶ (m' ⊙ᵣ Z) ⊙ᵣ c` natural in `Z` correspond to the morphisms `K.T ⟶ c`
(`TensorCat.Corepresents.existsUnique_family`).
-/

noncomputable section

namespace TensorCat.Corepresents

open CategoryTheory MonoidalCategory

open scoped MonoidalRightAction

universe v u v₂ u₂

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M] {m m' : M} {Ω : B}

/-- The family of a morphism `g : K.T ⟶ c`. -/
def family (ω : m ⟶ m' ⊙ᵣ Ω) (K : ConjCoend Ω) {c : B} (g : K.T ⟶ c) (Z : B) :
    m ⊙ᵣ Z ⟶ (m' ⊙ᵣ Z) ⊙ᵣ c :=
  ω ⊵ᵣ Z ≫ (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ (K.u Z ≫ Z ◁ g) ≫ (αᵣ m' Z c).hom

variable [RightRigidCategory B]

/-- The components of a natural family are those of a unique natural family in `B`. -/
theorem bend_natural {ω : m ⟶ m' ⊙ᵣ Ω} (hω : Corepresents ω) {c : B}
    (x : ∀ Z, m ⊙ᵣ Z ⟶ (m' ⊙ᵣ Z) ⊙ᵣ c) (ν : ∀ Z, Ω ⊗ Z ⟶ Z ⊗ c)
    (hν : ∀ Z, ω ⊵ᵣ Z ≫ (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ ν Z = x Z ≫ (αᵣ m' Z c).inv)
    (hx : ∀ {Z Z' : B} (a : Z ⟶ Z'), m ⊴ᵣ a ≫ x Z' = x Z ≫ (m' ⊴ᵣ a) ⊵ᵣ c)
    {Z Z' : B} (a : Z ⟶ Z') : Ω ◁ a ≫ ν Z' = ν Z ≫ a ▷ c := by
  refine (hω.bijective_bend Z Zᘁ _).1 ?_
  have h1 : ω ⊵ᵣ Z ≫ (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ (Ω ◁ a ≫ ν Z') =
      m ⊴ᵣ a ≫ ω ⊵ᵣ Z' ≫ (αᵣ m' Ω Z').inv ≫ m' ⊴ᵣ ν Z' := by
    have e : (m' ⊙ᵣ Ω) ⊴ᵣ a ≫ (αᵣ m' Ω Z').inv = (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ (Ω ◁ a) := by
      rw [MonoidalRightAction.action_actionHomRight]
      simp
    rw [MonoidalRightAction.action_exchange_assoc, reassoc_of% e,
      MonoidalRightAction.actionHomRight_comp]
  change ω ⊵ᵣ Z ≫ (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ (Ω ◁ a ≫ ν Z') =
    ω ⊵ᵣ Z ≫ (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ (ν Z ≫ a ▷ c)
  rw [h1, hν, reassoc_of% hx, MonoidalRightAction.actionHomRight_comp, reassoc_of% (hν Z)]
  simp [MonoidalRightAction.actionHomRight_whiskerRight]

/-- **Natural families between translates.** A family `m ⊙ᵣ Z ⟶ (m' ⊙ᵣ Z) ⊙ᵣ c` natural in `Z`
comes from exactly one morphism out of the conjugation coend. -/
theorem existsUnique_family {ω : m ⟶ m' ⊙ᵣ Ω} (hω : Corepresents ω) (K : ConjCoend Ω) {c : B}
    (x : ∀ Z, m ⊙ᵣ Z ⟶ (m' ⊙ᵣ Z) ⊙ᵣ c)
    (hx : ∀ {Z Z' : B} (a : Z ⟶ Z'), m ⊴ᵣ a ≫ x Z' = x Z ≫ (m' ⊴ᵣ a) ⊵ᵣ c) :
    ∃! g : K.T ⟶ c, ∀ Z, family ω K g Z = x Z := by
  choose ν hν using fun Z => (hω.bijective_bend Z Zᘁ _).2 (x Z ≫ (αᵣ m' Z c).inv)
  have hn := @bend_natural _ _ _ _ _ _ _ _ _ _ _ hω c x ν hν hx
  refine ⟨K.desc₀ ν hn, fun Z => ?_, fun g hg => K.hom_ext₀ _ _ fun Z => ?_⟩
  · rw [family, K.u_desc₀, reassoc_of% (hν Z), Iso.inv_hom_id, Category.comp_id]
  · rw [K.u_desc₀]
    refine (hω.bijective_bend Z Zᘁ _).1 (Eq.trans ?_ (hν Z).symm)
    rw [← cancel_mono (αᵣ m' Z c).hom]
    simpa [family] using hg Z

end TensorCat.Corepresents
