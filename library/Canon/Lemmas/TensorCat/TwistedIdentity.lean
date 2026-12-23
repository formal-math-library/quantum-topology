/-
The identity functor of a monoidal category as a bimodule functor whose left lineator is
twisted by a monoidal natural automorphism of the identity functor.
-/
import Canon.TensorCat.Bimodule
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctorCategory
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Twisted identity bimodule functors

Let `θ` be a natural automorphism of the identity functor of a monoidal category `A` that is
monoidal: `θ (a ⊗ b) = θ a ⊗ θ b`. The identity functor of `A`, regarded as a bimodule
category over itself, is a bimodule functor with left lineator `θ a ▷ m : a ⊗ m ⟶ a ⊗ m` and
identity right lineator.

* `TensorCat.BimoduleFunctor.twistedId k θ hθ`: this bimodule functor.
* `TensorCat.BimoduleFunctor.app_eq_id_of_iso_twistedId`: when the endomorphisms of the unit
  object are scalars, the twisted identity is isomorphic to the identity bimodule functor
  only if `θ` is the identity.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The left linear structure on the identity functor of a monoidal category `A`, for the
action of `A` on itself, twisted by a monoidal natural automorphism `θ` of the identity
functor: the lineator `a ⊗ m ⟶ a ⊗ m` is `θ a ▷ m`. -/
@[reducible]
def twistedLeftLinearOfNatIso (θ : 𝟭 A ≅ 𝟭 A)
    (hθ : ∀ a b : A, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b)
    (h1 : θ.hom.app (𝟙_ A) = 𝟙 (𝟙_ A)) : (𝟭 A).LeftLinear A :=
  leftLinearOfLineator (𝟭 A) (fun c m => whiskerRightIso (θ.app c) m)
    (fun {c c'} f m => by
      have h : f ≫ θ.hom.app c' = θ.hom.app c ≫ f := θ.hom.naturality f
      change f ▷ m ≫ θ.hom.app c' ▷ m = θ.hom.app c ▷ m ≫ f ▷ m
      rw [← comp_whiskerRight f (θ.hom.app c') m, ← comp_whiskerRight (θ.hom.app c) f m, h])
    (fun c {m m'} f => by
      change c ◁ f ≫ θ.hom.app c ▷ m' = θ.hom.app c ▷ m ≫ c ◁ f
      exact whisker_exchange (θ.hom.app c) f)
    (fun c c' m => by
      change θ.hom.app (c ⊗ c') ▷ m ≫ (α_ c c' m).hom =
        (α_ c c' m).hom ≫ θ.hom.app c ▷ (c' ⊗ m) ≫ c ◁ θ.hom.app c' ▷ m
      rw [hθ, tensorHom_def]
      simp)
    (fun m => by
      change θ.hom.app (𝟙_ A) ▷ m ≫ (λ_ m).hom = (λ_ m).hom
      rw [h1]
      simp)

variable (k : Type w) [Field k] [Preadditive A] [Linear k A]

/-- The identity functor of a monoidal category `A`, as a bimodule functor of `A` regarded as
a bimodule category over itself, with left lineator twisted by a monoidal natural
automorphism `θ` of the identity functor: the left lineator at `a` and `m` is `θ a ▷ m`, and
the right lineator is the identity. -/
def BimoduleFunctor.twistedId (θ : 𝟭 A ≅ 𝟭 A)
    (hθ : ∀ a b : A, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b)
    (h1 : θ.hom.app (𝟙_ A) = 𝟙 (𝟙_ A)) : BimoduleFunctor k A A A A where
  toFunctor := 𝟭 A
  leftLinear := twistedLeftLinearOfNatIso θ hθ h1
  rightLinear := rightLinearId
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle c m d := by
    change (α_ c m d).hom ≫ θ.hom.app c ▷ (m ⊗ d) ≫ c ◁ 𝟙 (m ⊗ d) =
      𝟙 ((c ⊗ m) ⊗ d) ≫ (θ.hom.app c ▷ m) ▷ d ≫ (α_ c m d).hom
    simp

/-- When the endomorphisms of the unit object of `A` are scalars, the identity functor twisted
by `θ` is isomorphic to the identity bimodule functor only if `θ` is the identity: an
isomorphism is a scalar at the unit object, hence everywhere by compatibility with the right
lineators, and then compatibility with the left lineators gives `θ a ▷ 𝟙 = 𝟙`. -/
theorem BimoduleFunctor.app_eq_id_of_iso_twistedId [MonoidalPreadditive A] [MonoidalLinear k A]
    (hend : ∀ f : 𝟙_ A ⟶ 𝟙_ A, ∃ c : k, f = c • 𝟙 (𝟙_ A)) (θ : 𝟭 A ≅ 𝟭 A)
    (hθ : ∀ a b : A, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b)
    (h1 : θ.hom.app (𝟙_ A) = 𝟙 (𝟙_ A))
    (η : BimoduleFunctor.id k A A A ≅ BimoduleFunctor.twistedId k θ hθ h1) (a : A) :
    θ.hom.app a = 𝟙 a := by
  obtain ⟨g, hg⟩ : ∃ g : ∀ x : A, x ⟶ x, ∀ x, g x = η.hom.1.app x := ⟨_, fun _ => rfl⟩
  have hnat : ∀ {x y : A} (f : x ⟶ y), f ≫ g y = g x ≫ f := by
    intro x y f
    rw [hg, hg]
    exact η.hom.1.naturality f
  have hr : ∀ m d : A, g m ▷ d = g (m ⊗ d) := by
    intro m d
    have h := η.hom.2.2 m d
    rw [hg, hg]
    exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))
  have hl : ∀ x m : A, x ◁ g m = g (x ⊗ m) ≫ θ.hom.app x ▷ m := by
    intro x m
    have h := η.hom.2.1 x m
    rw [hg, hg]
    exact (Category.id_comp _).symm.trans h
  have hiso : ∀ x : A, IsIso (g x) := by
    intro x
    rw [hg]
    exact ⟨⟨η.inv.1.app x,
      congrArg (fun t : BimoduleFunctor.id k A A A ⟶ BimoduleFunctor.id k A A A =>
        t.1.app x) η.hom_inv_id,
      congrArg (fun t : BimoduleFunctor.twistedId k θ hθ h1 ⟶
        BimoduleFunctor.twistedId k θ hθ h1 => t.1.app x) η.inv_hom_id⟩⟩
  obtain ⟨c, hc⟩ := hend (g (𝟙_ A))
  have hη : ∀ x : A, g x = c • 𝟙 x := by
    intro x
    have h2 := hnat (λ_ x).hom
    rw [← hr, hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp] at h2
    rw [← cancel_epi (λ_ x).hom, h2, Linear.comp_smul, Category.comp_id]
  have h3 := hl a (𝟙_ A)
  have h3' : g (a ⊗ 𝟙_ A) = g (a ⊗ 𝟙_ A) ≫ θ.hom.app a ▷ 𝟙_ A := by
    rw [← h3, hη (𝟙_ A), hη (a ⊗ 𝟙_ A), MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  have h4 : θ.hom.app a ▷ 𝟙_ A = 𝟙 (a ⊗ 𝟙_ A) := by
    have := hiso (a ⊗ 𝟙_ A)
    rw [← cancel_epi (g (a ⊗ 𝟙_ A)), ← h3', Category.comp_id]
  have h5 : θ.hom.app a ▷ 𝟙_ A ≫ (ρ_ a).hom = (ρ_ a).hom ≫ θ.hom.app a :=
    rightUnitor_naturality (θ.hom.app a)
  have h6 : (ρ_ a).hom ≫ θ.hom.app a = (ρ_ a).hom ≫ 𝟙 a :=
    h5.symm.trans ((congrArg (· ≫ (ρ_ a).hom) h4).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact (cancel_epi (ρ_ a).hom).1 h6

end TensorCat
