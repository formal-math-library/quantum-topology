import Canon.Lemmas.SatakeTheory.ModuleNotions.EquivariantStructure

/-!
# The category of equivariant D-modules

For the action of a connected linear algebraic group on a smooth scheme the functor which forgets
the equivariant structure of a D-module is fully faithful, and its essential image consists of the
D-modules whose inverse images along the action and the projection are isomorphic.

## Main definitions

* `SatakeTheory.EquivariantModule`: the category, with the functor
  `SatakeTheory.EquivariantModule.forget` to D-modules.

## Main results

* `SatakeTheory.EquivariantModule.full_forget`, `SatakeTheory.EquivariantModule.essImage_forget`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SatakeTheory

section Definition

variable {k : Type u} [CommRing k] (G X : Over (Spec (CommRingCat.of k))) [MonObj G] [ModObj G X]

/-- A quasi-coherent D-module on `X` with an equivariant structure for the action of `G`. -/
structure EquivariantModule where
  /-- The D-module. -/
  module : SheafOfModules.{u} (differentialOperatorSheaf X)
  quasicoherent : isQuasicoherentDModule X module
  /-- The equivariant structure. -/
  equivariance : EquivariantStructure G module

namespace EquivariantModule

variable {G X}

/-- A map of equivariant D-modules: one that commutes with the identifications of the inverse
images along the action and the projection. -/
@[ext]
structure Hom (M N : EquivariantModule G X) where
  /-- The map of D-modules. -/
  hom : M.module ⟶ N.module
  comm : ∃ g : M.equivariance.module ⟶ N.equivariance.module,
    DModuleMap.postHom M.equivariance.action g = DModuleMap.preHom hom N.equivariance.action ∧
      DModuleMap.postHom M.equivariance.projection g =
        DModuleMap.preHom hom N.equivariance.projection

instance : Category (EquivariantModule G X) where
  Hom := Hom
  id M := ⟨𝟙 _, 𝟙 _, rfl, rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    obtain ⟨a, ha, ha'⟩ := f.comm
    obtain ⟨b, hb, hb'⟩ := g.comm
    exact ⟨a ≫ b,
      (congrArg (DModuleMap.postHom · b) ha).trans (congrArg (DModuleMap.preHom f.hom) hb),
      (congrArg (DModuleMap.postHom · b) ha').trans (congrArg (DModuleMap.preHom f.hom) hb')⟩⟩

variable (G X) in
/-- The functor which forgets the equivariant structure. -/
@[simps]
def forget : EquivariantModule G X ⥤ SheafOfModules.{u} (differentialOperatorSheaf X) where
  obj M := M.module
  map f := f.hom

instance faithful_forget : (forget G X).Faithful :=
  ⟨fun h => Hom.ext h⟩

end EquivariantModule

end Definition

namespace EquivariantModule

variable {k : Type u} [Field k] [CharZero k] {G X : Over (Spec (CommRingCat.of k))}
  [IsAffine G.left] [Smooth G.hom] [ConnectedSpace G.left] [Smooth X.hom] [MonObj G] [ModObj G X]

/-- **For a connected linear algebraic group every map of D-modules is equivariant.** -/
instance full_forget : (forget G X).Full where
  map_surjective {M N} h := by
    obtain ⟨g, hg, -⟩ := M.equivariance.existsUnique_map M.quasicoherent N.quasicoherent
      N.equivariance h
    exact ⟨⟨h, g, hg⟩, rfl⟩

variable (G X) in
/-- **For a connected linear algebraic group the equivariant D-modules are those whose inverse
images along the action and the projection agree.** -/
theorem essImage_forget :
    (forget G X).essImage = isQuasicoherentDModule X ⊓ IsInvariantAlong γ[G, X] (snd G X) := by
  ext M
  refine ⟨fun ⟨E, ⟨e⟩⟩ => ⟨(isQuasicoherentDModule X).prop_of_iso e E.quasicoherent, ?_⟩,
    fun ⟨hM, h⟩ => ?_⟩
  · exact ((isInvariantAlong_iff_nonempty_equivariantStructure E.quasicoherent).2
      ⟨E.equivariance⟩).of_iso e
  · obtain ⟨E⟩ := (isInvariantAlong_iff_nonempty_equivariantStructure hM).1 h
    exact ⟨⟨M, hM, E⟩, ⟨Iso.refl _⟩⟩

end EquivariantModule

end SatakeTheory

end
