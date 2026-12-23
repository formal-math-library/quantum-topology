import Canon.Other.Proofs.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Extension
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Bifunctors out of two categories with projective generators

Transformations between bifunctors that are right exact and linear in each variable are
determined by their component at the pair of generators, and an isomorphism there that commutes
with the endomorphisms of both generators extends to all pairs.
-/

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [CommRing k] {M : Type u₁} [Category.{v₁} M] [Abelian M] [Linear k M]
  {N : Type u₂} [Category.{v₂} N] [Abelian N] [Linear k N]
  {L : Type u₃} [Category.{v₃} L] [Abelian L] [Linear k L]
  {S T : M ⥤ N ⥤ L} (hS₁ : ∀ m, IsRightExactLinear k (S.obj m))
  (hS₂ : ∀ n, IsRightExactLinear k (S.flip.obj n)) {U : M} {V : N}
  (hU : ∀ m : M, ∃ (n : ℕ) (s : Fin n → (U ⟶ m)), ∀ {Z : M} (f g : m ⟶ Z),
    (∀ i, s i ≫ f = s i ≫ g) → f = g)
  (hV : ∀ y : N, ∃ (n : ℕ) (s : Fin n → (V ⟶ y)), ∀ {Z : N} (f g : y ⟶ Z),
    (∀ i, s i ≫ f = s i ≫ g) → f = g)

include hS₁ hS₂ hU hV in
/-- Transformations out of a bifunctor that is right exact in each variable agree if they agree
at the pair of generators. -/
theorem bifunctor_natTrans_ext {η θ : S ⟶ T} (h : (η.app U).app V = (θ.app U).app V) :
    η = θ := by
  have hcol : ∀ m, (η.app m).app V = (θ.app m).app V := by
    obtain ⟨_, _, _⟩ := hS₂ V
    let η' : S.flip.obj V ⟶ T.flip.obj V :=
      { app := fun m ↦ (η.app m).app V, naturality := fun _ _ f ↦ congr_app (η.naturality f) V }
    let θ' : S.flip.obj V ⟶ T.flip.obj V :=
      { app := fun m ↦ (θ.app m).app V, naturality := fun _ _ f ↦ congr_app (θ.naturality f) V }
    exact fun m ↦ congr_app (natTrans_ext_of_generator hU (η := η') (θ := θ') h) m
  ext m : 2
  obtain ⟨_, _, _⟩ := hS₁ m
  exact natTrans_ext_of_generator hV (hcol m)

include hS₁ hS₂ hU hV in
/-- An isomorphism at the pair of generators that commutes with their endomorphisms extends to a
natural isomorphism of bifunctors that are right exact in each variable. -/
theorem exists_bifunctor_natIso [Projective U] [Projective V]
    (hT₁ : ∀ m, IsRightExactLinear k (T.obj m))
    (hT₂ : ∀ n, IsRightExactLinear k (T.flip.obj n)) (φ : (S.obj U).obj V ≅ (T.obj U).obj V)
    (hfst : ∀ f : U ⟶ U, (S.map f).app V ≫ φ.hom = φ.hom ≫ (T.map f).app V)
    (hsnd : ∀ g : V ⟶ V, (S.obj U).map g ≫ φ.hom = φ.hom ≫ (T.obj U).map g) :
    ∃ e : S ≅ T, (e.hom.app U).app V = φ.hom := by
  obtain ⟨γ, hγ⟩ : ∃ γ : S.flip.obj V ≅ T.flip.obj V, γ.hom.app U = φ.hom := by
    obtain ⟨_, _, _⟩ := hS₂ V
    obtain ⟨_, _, _⟩ := hT₂ V
    exact exists_natIso_of_projective_generator (S := S.flip.obj V) (T := T.flip.obj V) hU φ hfst
  have hγV : ∀ m (g : V ⟶ V), (S.obj m).map g ≫ γ.hom.app m = γ.hom.app m ≫ (T.obj m).map g := by
    intro m g
    obtain ⟨_, _, _⟩ := hS₂ V
    have h : S.flip.map g ≫ γ.hom = γ.hom ≫ T.flip.map g := natTrans_ext_of_generator hU (by
      change (S.obj U).map g ≫ γ.hom.app U = γ.hom.app U ≫ (T.obj U).map g
      rw [hγ]
      exact hsnd g)
    exact congr_app h m
  choose δ hδ using fun m ↦ by
    obtain ⟨_, _, _⟩ := hS₁ m
    obtain ⟨_, _, _⟩ := hT₁ m
    exact exists_natIso_of_projective_generator (S := S.obj m) (T := T.obj m) hV (γ.app m)
      fun g ↦ hγV m g
  refine ⟨NatIso.ofComponents δ fun {m m'} f ↦ ?_, ?_⟩
  · obtain ⟨_, _, _⟩ := hS₁ m
    refine natTrans_ext_of_generator hV ?_
    change (S.map f).app V ≫ (δ m').hom.app V = (δ m).hom.app V ≫ (T.map f).app V
    rw [hδ, hδ]
    exact γ.hom.naturality f
  · exact (hδ U).trans hγ

end Canon
