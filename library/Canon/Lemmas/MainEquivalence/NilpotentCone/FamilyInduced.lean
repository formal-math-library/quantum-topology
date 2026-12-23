import Canon.Lemmas.MainEquivalence.NilpotentCone.FamilyMap

/-!
# Torsors induced along a family of homomorphisms

Let `c` be a family of homomorphisms `G → G'` parametrised by `S`, and `E` a torsor under `G` on a
scheme `Y` over `S`.  Then the torsor under `G'` induced from `E` along the member of the family at
the image of each point of `Y` exists.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_familyMap`: induced torsors exist.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' S Y : Over B} [GrpObj G] [GrpObj G'] [IsAffineHom G'.hom]
  [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- **The torsor induced along a family of homomorphisms exists.** -/
theorem exists_familyMap {c₀ : S ⊗ G ⟶ G'} (hc₀ : IsHomFamily c₀) (r : Y ⟶ S)
    (E : SchemeTorsor G Y) : ∃ T : SchemeTorsor G' Y, Nonempty (FamilyMap c₀ r (𝟙 Y) E T) := by
  let κ : E.tot ⊗ G ⟶ G' := lift (fst E.tot G ≫ E.proj ≫ r) (snd E.tot G) ≫ c₀
  have h {V : Over B} (x : V ⟶ E.tot) (g : V ⟶ G) :
      lift x g ≫ κ = lift (x ≫ E.proj ≫ r) g ≫ c₀ := by
    simp [κ, comp_lift_assoc]
  obtain ⟨T, t, h₁, h₂⟩ := E.exists_equivariant (κ := κ) fun x g g' => by
    rw [h, h, h, hc₀, Category.assoc, reassoc_of% E.act_proj, lift_fst_assoc]
  refine ⟨T, ⟨⟨t, h₁.trans (Category.comp_id _).symm, fun x g => ?_⟩⟩⟩
  rw [h₂, comp_lift_assoc, lift_fst_assoc, h]

end AlgebraicGeometry.SchemeTorsor

end
