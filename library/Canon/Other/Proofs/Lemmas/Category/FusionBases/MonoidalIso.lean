import Canon.Other.Proofs.Lemmas.Category.FusionBases.Basic
import Canon.Other.Proofs.Lemmas.Category.Splitting.Natural
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal isomorphisms from bases of the fusion spaces

Two linear monoidal functors out of a category with bases of its fusion spaces are monoidally
isomorphic as soon as their values at the simple objects are isomorphic compatibly with the unit
and with the projections to the summands.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace Canon.FusionBases

universe v v' u u' w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {L : Type w} {fusion : L → L → Finset L} {unit : L} (B : FusionBases k C fusion unit)
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] [F.Additive] [G.Additive]
  [F.Linear k] [G.Linear k]

/-- Isomorphisms at the simple objects compatible with the unit and the projections give a
monoidal natural isomorphism. -/
theorem exists_monoidal_natIso (φ : ∀ x, F.obj (B.obj x) ≅ G.obj (B.obj x))
    (hu : ε F ≫ F.map B.unitIso.inv ≫ (φ unit).hom ≫ G.map B.unitIso.hom = ε G)
    (hp : ∀ x y z, z ∈ fusion x y →
      μ F (B.obj x) (B.obj y) ≫ F.map (B.proj x y z) ≫ (φ z).hom =
        ((φ x).hom ⊗ₘ (φ y).hom) ≫ μ G (B.obj x) (B.obj y) ≫ G.map (B.proj x y z)) :
    ∃ η : F ≅ G, NatTrans.IsMonoidal η.hom := by
  have hs := B.isSplittingFamily
  obtain ⟨η, hη⟩ := hs.exists_natIso φ
  refine ⟨η, { unit := ?_, tensor := fun X Y => ?_ }⟩
  · conv_lhs => rw [← Category.id_comp (η.hom.app (𝟙_ C)), ← F.map_id, ← B.unitIso.inv_hom_id]
    rw [F.map_comp, Category.assoc, η.hom.naturality, hη]
    exact hu
  · refine hs.natural_ext (F := F ⋙ tensorRight (F.obj Y)) (G := tensorRight Y ⋙ G)
      (η := fun X => μ F X Y ≫ η.hom.app (X ⊗ Y))
      (η' := fun X => (η.hom.app X ⊗ₘ η.hom.app Y) ≫ μ G X Y) (fun {X X'} f => ?_)
      (fun {X X'} f => ?_) (fun x => ?_) X
    · show F.map f ▷ F.obj Y ≫ μ F X' Y ≫ η.hom.app _ = (μ F X Y ≫ η.hom.app _) ≫ G.map (f ▷ Y)
      rw [μ_natural_left_assoc, η.hom.naturality, Category.assoc]
    · show F.map f ▷ F.obj Y ≫ (η.hom.app X' ⊗ₘ η.hom.app Y) ≫ μ G X' Y =
        ((η.hom.app X ⊗ₘ η.hom.app Y) ≫ μ G X Y) ≫ G.map (f ▷ Y)
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, η.hom.naturality, Category.id_comp,
        Category.assoc, ← μ_natural_left, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Category.comp_id]
    refine hs.natural_ext (F := F ⋙ tensorLeft (F.obj (B.obj x)))
      (G := tensorLeft (B.obj x) ⋙ G) (η := fun Y => μ F (B.obj x) Y ≫ η.hom.app (B.obj x ⊗ Y))
      (η' := fun Y => (η.hom.app (B.obj x) ⊗ₘ η.hom.app Y) ≫ μ G (B.obj x) Y)
      (fun {X X'} f => ?_) (fun {X X'} f => ?_) (fun y => ?_) Y
    · show F.obj _ ◁ F.map f ≫ μ F _ X' ≫ η.hom.app _ =
        (μ F _ X ≫ η.hom.app _) ≫ G.map (B.obj x ◁ f)
      rw [μ_natural_right_assoc, η.hom.naturality, Category.assoc]
    · show F.obj _ ◁ F.map f ≫ (η.hom.app _ ⊗ₘ η.hom.app X') ≫ μ G _ X' =
        ((η.hom.app _ ⊗ₘ η.hom.app X) ≫ μ G _ X) ≫ G.map (B.obj x ◁ f)
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, η.hom.naturality, Category.id_comp,
        Category.assoc, ← μ_natural_right, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.comp_id]
    rw [← Category.id_comp (η.hom.app (B.obj x ⊗ B.obj y)), ← F.map_id,
      ← Category.comp_id (μ G (B.obj x) (B.obj y)), ← G.map_id, ← B.total x y, F.map_sum, G.map_sum]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [F.map_comp, G.map_comp, Category.assoc, η.hom.naturality, hη, hη, hη,
      reassoc_of% (hp x y z hz)]

end Canon.FusionBases
