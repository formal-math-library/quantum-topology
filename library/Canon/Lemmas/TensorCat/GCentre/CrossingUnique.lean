import Canon.Lemmas.TensorCat.GCentre.Hom
import Canon.TensorCat.GCentre.Construction

/-!
# The choice of splittings in the crossing of the centre of a graded category

The crossing functor at an object `V` is defined with a choice of splittings of idempotents.  Two
choices give isomorphic monoidal functors, and only one isomorphism carries the projections of the
one choice to those of the other.

## Main result

* `DefectTQFT.GCentre.CrossingFunctor.exists_iso_forall_iff`: uniqueness of the crossing functor.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal (ε μ)

universe w w' v u

namespace DefectTQFT.GCentre.CrossingFunctor

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [MonoidalPreadditive C] {γ : Grading G C} {g : G} {V : DimensionedObject γ g}

attribute [local instance] CrossingFunctor.monoidal

variable (Φ Ψ : CrossingFunctor γ V) (A B : γ.GCentre)

/-- The inclusion of one choice, cut to the image by the other and included again. -/
theorem incl_proj_incl : (Φ.incl A ≫ Ψ.proj A) ≫ Ψ.incl A = Φ.incl A := by
  rw [Category.assoc, Ψ.proj_incl, ← Φ.proj_incl, ← Category.assoc, Φ.incl_proj, Category.id_comp]

/-- The projection of one choice, included and cut to the image by the other. -/
theorem proj_incl_proj : Φ.proj A ≫ Φ.incl A ≫ Ψ.proj A = Ψ.proj A := by
  rw [← Category.assoc, Φ.proj_incl, ← Ψ.proj_incl, Category.assoc, Ψ.incl_proj, Category.comp_id]

/-- The morphism of the centre from the value for one choice to that for the other. -/
def comparison : Φ.functor.obj A ⟶ Ψ.functor.obj A where
  f := Φ.incl A ≫ Ψ.proj A
  comm X hX := by
    rw [Φ.halfBraiding_eq, Ψ.halfBraiding_eq, ← comp_whiskerRight_assoc, incl_proj_incl]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, proj_incl_proj]

/-- **The crossing functor does not depend on the choice of splittings.**  For two choices there is
a monoidal isomorphism of the functors, and it is the only isomorphism that carries the projections
of the first choice to those of the second. -/
theorem exists_iso_forall_iff : ∃ u : Φ.functor ≅ Ψ.functor, NatTrans.IsMonoidal u.hom ∧
    ∀ v : Φ.functor ≅ Ψ.functor, (∀ A, Φ.proj A ≫ (v.hom.app A).f = Ψ.proj A) ↔ v = u := by
  have hinv (P Q : CrossingFunctor γ V) (A) : P.comparison Q A ≫ Q.comparison P A = 𝟙 _ :=
    Grading.GCentre.hom_ext <| by
      change (P.incl A ≫ Q.proj A) ≫ Q.incl A ≫ P.proj A = 𝟙 _
      rw [Category.assoc, proj_incl_proj, P.incl_proj]
  let u : Φ.functor ≅ Ψ.functor := NatIso.ofComponents
    (fun A => ⟨Φ.comparison Ψ A, Ψ.comparison Φ A, hinv Φ Ψ A, hinv Ψ Φ A⟩) fun {A B} m =>
      Grading.GCentre.hom_ext <| by
        change (Φ.functor.map m).f ≫ Φ.incl B ≫ Ψ.proj B =
          (Φ.incl A ≫ Ψ.proj A) ≫ (Ψ.functor.map m).f
        rw [Φ.map_eq, Ψ.map_eq, ← Category.assoc (Φ.incl A ≫ Ψ.proj A), incl_proj_incl]
        simp only [Category.assoc, proj_incl_proj]
  have hu (A) : (u.hom.app A).f = Φ.incl A ≫ Ψ.proj A := rfl
  have hassoc {X Y Z W T : C} (a : X ⟶ Y) (b : Y ⟶ Z) {p : Z ⟶ W} {t : W ⟶ T} {q : Z ⟶ T}
      (h : p ≫ t = q) : (a ≫ b ≫ p) ≫ t = a ≫ b ≫ q := by
    simp only [Category.assoc, h]
  refine ⟨u, ⟨Grading.GCentre.hom_ext ?_, fun A B => Grading.GCentre.hom_ext ?_⟩, fun v =>
    ⟨fun hv => ?_, ?_⟩⟩
  · change (ε Φ.functor).f ≫ Φ.incl _ ≫ Ψ.proj _ = (ε Ψ.functor).f
    rw [Φ.ε_eq, Ψ.ε_eq]
    exact hassoc _ _ (proj_incl_proj Φ Ψ _)
  · change (μ Φ.functor A B).f ≫ Φ.incl _ ≫ Ψ.proj _ =
      ((Φ.incl A ≫ Ψ.proj A) ⊗ₘ (Φ.incl B ≫ Ψ.proj B)) ≫ (μ Ψ.functor A B).f
    rw [Φ.μ_eq, Ψ.μ_eq, tensorHom_comp_tensorHom_assoc, incl_proj_incl, incl_proj_incl]
    exact hassoc _ _ (proj_incl_proj Φ Ψ _)
  · refine Iso.ext (NatTrans.ext (funext fun A => Grading.GCentre.hom_ext ?_))
    rw [hu, ← hv, ← Category.assoc, Φ.incl_proj, Category.id_comp]
  · rintro rfl A
    exact proj_incl_proj Φ Ψ A

end DefectTQFT.GCentre.CrossingFunctor
