import Canon.Lemmas.MainEquivalence.Push.EquivariantMaps
import Canon.MainEquivalence.LinePush

/-!
# Torsors induced along a cocycle, as maps equivariant along it

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_cocycleMap`: the induced torsor exists.
* `AlgebraicGeometry.SchemeTorsor.CocycleMap.existsUnique_mapOver`: it is universal.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {Y Y' : Over B}
  {E : SchemeTorsor G Y'} {κ : E.tot ⊗ G ⟶ G'}

/-- **The torsor induced along a cocycle exists.** -/
theorem exists_cocycleMap [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    (hκ : E.IsCocycle κ) : ∃ T : SchemeTorsor G' Y', Nonempty (E.CocycleMap κ (𝟙 Y') T) := by
  obtain ⟨T, t, h₁, h₂⟩ := E.exists_equivariant hκ
  exact ⟨T, ⟨⟨t, h₁.trans (Category.comp_id _).symm, h₂⟩⟩⟩

/-- **Maps out of the torsor induced along a cocycle.** -/
theorem CocycleMap.existsUnique_mapOver {T : SchemeTorsor G' Y'} (t : E.CocycleMap κ (𝟙 Y') T)
    {q : Y' ⟶ Y} {F : SchemeTorsor G' Y} (h : E.CocycleMap κ q F) :
    ∃! m : MapOver q T F, t.hom ≫ m.hom = h.hom :=
  existsUnique_mapOver_of_equivariant (t.hom_proj.trans (Category.comp_id _)) t.act_hom h.hom_proj
    h.act_hom

end AlgebraicGeometry.SchemeTorsor

end
