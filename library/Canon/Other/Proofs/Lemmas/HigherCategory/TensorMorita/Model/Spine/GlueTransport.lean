import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageTriangleHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Spine.GlueObjects

/-!
# Restrictions of morphisms along equal maps

Restrictions along equal maps of points are equal, and restriction along a renaming of points is
bijective on morphisms and on icons.

See more: S. Lack, *Icons*.
-/

noncomputable section

open CategoryTheory Simplicial

namespace Canon.CollageHom

universe w

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B B' : Collage k P}
  {F G : CollageHom B B'}

/-- Restriction along a map equal to the identity is bijective. -/
theorem bijective_restrict_of_eq_id {g : P →o P} (hg : g = OrderHom.id) :
    Function.Bijective (fun F : CollageHom B B' ↦ F.restrict g) ∧
      ∀ F G : CollageHom B B', Function.Bijective fun η : F ⟶ G ↦ (restrictFunctor g).map η := by
  subst hg
  exact ⟨Function.bijective_id, fun _ _ ↦ Function.bijective_id⟩

section Congr

variable {p q : Q →o P} (hpq : p = q)

include hpq

/-- Icons of restrictions along equal maps correspond. -/
theorem exists_icon_of_eq (η : F.restrict p ⟶ G.restrict p) :
    ∃ θ : F.restrict q ⟶ G.restrict q, HEq θ η := by
  subst hpq
  exact ⟨η, HEq.rfl⟩

/-- An icon is carried to heterogeneously equal ones by restrictions along equal maps. -/
theorem heq_restrict_map (η : F ⟶ G) :
    HEq ((restrictFunctor p).map η) ((restrictFunctor q).map η) := by
  subst hpq
  rfl

/-- Icons of restrictions along equal maps have the same components when they are equal. -/
theorem heq_app {η : F.restrict p ⟶ G.restrict p} {θ : F.restrict q ⟶ G.restrict q} (h : HEq η θ)
    (i j : Q) (hij : i ≤ j) : HEq (η.app i j hij) (θ.app i j hij) := by
  subst hpq
  cases h
  rfl

/-- An isomorphism with a morphism on a restriction is carried along equal maps. -/
theorem exists_iso_of_eq {t₁ : CollageHom (B.restrict p) (B'.restrict p)}
    {t₂ : CollageHom (B.restrict q) (B'.restrict q)} (ht : HEq t₁ t₂) (v : F.restrict p ≅ t₁) :
    ∃ v' : F.restrict q ≅ t₂, HEq v'.hom v.hom := by
  subst hpq
  cases ht
  exact ⟨v, HEq.rfl⟩

/-- A morphism of restrictions is carried along equal maps. -/
theorem exists_hom_of_eq (t : CollageHom (B.restrict p) (B'.restrict p)) :
    ∃ t' : CollageHom (B.restrict q) (B'.restrict q), HEq t' t := by
  subst hpq
  exact ⟨t, HEq.rfl⟩

end Congr

variable {e : Q →o P} {d : P →o Q} (hed : e.comp d = OrderHom.id) (hde : d.comp e = OrderHom.id)

include hed hde

/-- Restriction along a renaming of the points is surjective on morphisms. -/
theorem surjective_restrict :
    Function.Surjective (fun F : CollageHom B B' ↦ F.restrict e) := fun F' ↦ by
  have h₁ : Function.Injective (fun F : CollageHom (B.restrict e) (B'.restrict e) ↦ F.restrict d) :=
    fun F G h ↦ (bijective_restrict_of_eq_id hde).1.1 (congrArg (fun K ↦ K.restrict e) h)
  obtain ⟨F, hF⟩ := (bijective_restrict_of_eq_id (B := B) (B' := B') hed).1.2 (F'.restrict d)
  exact ⟨F, h₁ hF⟩

/-- Restriction along a renaming of the points is bijective on icons. -/
theorem bijective_restrict_map :
    Function.Bijective fun η : F ⟶ G ↦ (restrictFunctor e).map η := by
  refine ⟨fun η θ h ↦ ((bijective_restrict_of_eq_id hed).2 F G).1
    (congrArg (fun ζ ↦ (restrictFunctor d).map ζ) h), fun η' ↦ ?_⟩
  obtain ⟨η, hη⟩ := ((bijective_restrict_of_eq_id hed).2 F G).2 ((restrictFunctor d).map η')
  refine ⟨η, ?_⟩
  have h₁ : Function.Injective fun ζ : F.restrict e ⟶ G.restrict e ↦ (restrictFunctor d).map ζ :=
    fun ζ ζ' h ↦ ((bijective_restrict_of_eq_id hde).2 _ _).1
      (congrArg (fun κ ↦ (restrictFunctor e).map κ) h)
  exact h₁ hη

end Canon.CollageHom

end
