import Canon.Lemmas.ClassicalLanglands.Bun.TrivialTranslation
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.Lemmas.StatementNotions.InducedBundle.BunIso

/-!
# Families induced from trivial families

The family induced from a trivial family of torsors along a homomorphism `π` is trivial, and the
map of trivial families given by a function `σ` with values in the group induces the one given by
`π ∘ σ`.

## Main results

* `StatementNotions.exists_inducedAlong_trivial`
* `StatementNotions.exists_iso_inducedAlong_trivial`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard
open scoped MonObj

namespace StatementNotions

variable {B : Scheme.{u}} {G G' C : Over B} [GrpObj G] [GrpObj G'] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom] (π : G ⟶ G') [IsMonHom π]

/-- The family induced from a trivial family is trivial. -/
theorem exists_inducedAlong_trivial (S : Over B) :
    ∃ e : (⟨S, inducedAlong π (.trivial G (C ⊗ S))⟩ : Bun C G') ≅ ⟨S, .trivial G' (C ⊗ S)⟩,
      e.hom.base = 𝟙 S ∧ toInducedAlong π (.trivial G (C ⊗ S)) ≫ e.hom.map.hom =
        lift (fst (C ⊗ S) G) (snd (C ⊗ S) G ≫ π) := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc π
    (toInducedAlong π (SchemeTorsor.trivial G (C ⊗ S)))
    (toInducedAlong_proj π _) (act_toInducedAlong π _) (F := SchemeTorsor.trivial G' (C ⊗ S))
    (q := C ◁ 𝟙 S) (lift (fst (C ⊗ S) G) (snd (C ⊗ S) G ≫ π)) (by
      rw [whiskerLeft_id, Category.comp_id]
      exact lift_fst _ _) (by
      change lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
          lift (fst (C ⊗ S) G) (snd (C ⊗ S) G ≫ π) =
        lift (fst ((C ⊗ S) ⊗ G) G ≫ lift (fst (C ⊗ S) G) (snd (C ⊗ S) G ≫ π))
            (snd ((C ⊗ S) ⊗ G) G ≫ π) ≫
          lift (fst ((C ⊗ S) ⊗ G') G' ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp])
  let f : (⟨S, inducedAlong π (.trivial G (C ⊗ S))⟩ : Bun C G') ⟶ ⟨S, .trivial G' (C ⊗ S)⟩ :=
    ⟨𝟙 S, ⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩⟩
  have : IsIso f := isIso_of_isIso_base f (inferInstanceAs (IsIso (𝟙 S)))
  exact ⟨asIso f, rfl, h₁⟩

/-- The map of trivial families by a function `σ` induces the one by `π ∘ σ`. -/
theorem exists_iso_inducedAlong_trivial :
    ∃ e : ∀ S : Over B, (⟨S, inducedAlong π (.trivial G (C ⊗ S))⟩ : Bun C G') ≅
        ⟨S, .trivial G' (C ⊗ S)⟩,
      (∀ S, (e S).hom.base = 𝟙 S) ∧ ∀ {S' S : Over B} (f : S' ⟶ S) (σ : C ⊗ S' ⟶ G),
        (⟨f, inducedMapOver π (Bun.translation f σ).map⟩ :
          (⟨S', inducedAlong π (.trivial G (C ⊗ S'))⟩ : Bun C G') ⟶
            ⟨S, inducedAlong π (.trivial G (C ⊗ S))⟩) ≫ (e S).hom =
          (e S').hom ≫ Bun.translation f (σ ≫ π) := by
  choose e he he' using exists_inducedAlong_trivial (C := C) π
  refine ⟨e, he, fun {S' S} f σ => ?_⟩
  have hb : f ≫ (e S).hom.base = f := (congrArg (f ≫ ·) (he S)).trans (Category.comp_id f)
  have hb' : (e S').hom.base ≫ f = f := (congrArg (· ≫ f) (he S')).trans (Category.id_comp f)
  have key : lift (fst (C ⊗ S') G ≫ (C ◁ f)) ((fst (C ⊗ S') G ≫ σ) * snd (C ⊗ S') G) ≫
        lift (fst (C ⊗ S) G) (snd (C ⊗ S) G ≫ π) =
      lift (fst (C ⊗ S') G) (snd (C ⊗ S') G ≫ π) ≫
        lift (fst (C ⊗ S') G' ≫ (C ◁ f)) ((fst (C ⊗ S') G' ≫ σ ≫ π) * snd (C ⊗ S') G') := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp]
  have h : (inducedMapOver π (Bun.translation f σ).map).compOver (e S).hom.map (f' := C ◁ f)
        ((whiskerLeft_comp _ _ _).symm.trans (congrArg (C ◁ ·) hb)) =
      (e S').hom.map.compOver (Bun.translation f (σ ≫ π)).map
        ((whiskerLeft_comp _ _ _).symm.trans (congrArg (C ◁ ·) hb')) := by
    refine SatakeTheory.Tori.mapOver_ext_of_induced π ?_
    change _ ≫ _ ≫ _ = _ ≫ _ ≫ _
    rw [toInducedAlong_inducedMapOver_assoc, he', reassoc_of% he']
    exact key
  exact Bun.Hom.ext' (hb.trans hb'.symm) (congrArg MapOver.hom h)

end StatementNotions
end
