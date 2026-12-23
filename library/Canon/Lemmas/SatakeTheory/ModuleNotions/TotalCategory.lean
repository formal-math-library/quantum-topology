import Canon.Lemmas.SatakeTheory.ModuleNotions.IdentityMaps
import Canon.Lemmas.SatakeTheory.ModuleNotions.UniversalComposition

/-!
# The category of D-modules on varying schemes

A D-module on a scheme and a D-module on another have maps over the maps of schemes in the other
direction. On smooth schemes over a field of characteristic zero the universal maps, which exhibit
inverse images, are the co-Cartesian ones: a map out of a module which lies over a composite factors
through the inverse image along the first map, in one way.

## Main definitions

* `SatakeTheory.SchemeModule`: the category of schemes with a D-module.

## Main results

* `SatakeTheory.SchemeModule.existsUnique_comp_eq`: universal maps are co-Cartesian.
* `SatakeTheory.SchemeModule.isUniversal_of_comp`: universal maps can be cancelled.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace

namespace SatakeTheory

/-- A scheme over `k` with a D-module. -/
structure SchemeModule (k : Type u) [CommRing k] where
  /-- The scheme. -/
  scheme : Over (Spec (CommRingCat.of k))
  /-- The D-module. -/
  module : SheafOfModules.{u} (differentialOperatorSheaf scheme)

namespace SchemeModule

section Ring

variable {k : Type u} [CommRing k]

/-- A map of D-modules over a map of schemes in the other direction. -/
@[ext]
structure Hom (A B : SchemeModule k) where
  /-- The map of schemes. -/
  base : B.scheme ⟶ A.scheme
  /-- The map of D-modules. -/
  map : DModuleMap base A.module B.module

instance : Category (SchemeModule k) where
  Hom := Hom
  id A := ⟨𝟙 _, DModuleMap.id _⟩
  comp f g := ⟨g.base ≫ f.base, f.map.comp g.map⟩

/-- A map of D-modules over a map of schemes, as a morphism. -/
abbrev homMk {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (φ : DModuleMap f M N) :
    (⟨X, M⟩ : SchemeModule k) ⟶ ⟨Y, N⟩ :=
  ⟨f, φ⟩

variable {A B C : SchemeModule k}

theorem base_comp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).base = g.base ≫ f.base :=
  rfl

end Ring

variable {k : Type u} [Field k] [CharZero k] {A B C : SchemeModule k} [Smooth A.scheme.hom]
  [Smooth B.scheme.hom] [Smooth C.scheme.hom]

/-- **Universal maps are co-Cartesian**: a map over a composite factors through the inverse image
along the first map. -/
theorem existsUnique_comp_eq (hA : isQuasicoherentDModule A.scheme A.module) {f : A ⟶ B}
    (hf : f.map.IsUniversal) (h : A ⟶ C) (u : C.scheme ⟶ B.scheme) (hu : u ≫ f.base = h.base) :
    ∃! g : B ⟶ C, g.base = u ∧ f ≫ g = h := by
  obtain ⟨v, φ⟩ := h
  obtain rfl : u ≫ f.base = v := hu
  have hB : isQuasicoherentDModule B.scheme B.module :=
    haveI : ((forgetAction A.scheme).obj A.module).IsQuasicoherent := hA
    hf.isQuasicoherent
  have ht := isUniversal_transferUnit u hB
  obtain ⟨γ, hγ, hγu⟩ := isUniversal_comp hA hf ht _ φ
  refine ⟨⟨u, DModuleMap.postHom (transferUnit u B.module) γ⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact congrArg (Hom.mk _) (DModuleMap.ext (funext fun U => AddMonoidHom.ext (hγ U)))
  · rintro ⟨w, ψ⟩ ⟨rfl, hψ⟩
    obtain ⟨δ, hδ, -⟩ := ht _ ψ
    have h1 : f.map.comp ψ = φ := eq_of_heq (Hom.mk.inj hψ).2
    have h2 : δ = γ := hγu δ fun U m => (hδ (f.base.left ⁻¹ᵁ U) (f.map.app U m)).trans
      (DFunLike.congr_fun (congrFun (congrArg DModuleMap.app h1) U) m)
    exact congrArg (Hom.mk _) (DModuleMap.ext (funext fun U => AddMonoidHom.ext fun m =>
      (h2 ▸ hδ U m).symm))

/-- Universal maps can be cancelled on the left. -/
theorem isUniversal_of_comp (hA : isQuasicoherentDModule A.scheme A.module) {f : A ⟶ B}
    (hf : f.map.IsUniversal) {g : B ⟶ C} (h : (f ≫ g).map.IsUniversal) : g.map.IsUniversal := by
  obtain ⟨u, ψ⟩ := g
  have hB : isQuasicoherentDModule B.scheme B.module :=
    haveI : ((forgetAction A.scheme).obj A.module).IsQuasicoherent := hA
    hf.isQuasicoherent
  have ht := isUniversal_transferUnit u hB
  obtain ⟨e, he⟩ := exists_iso_of_isUniversal (isUniversal_comp hA hf ht) h
  have key : (⟨u, DModuleMap.postHom (transferUnit u B.module) e.hom⟩ : B ⟶ C) = ⟨u, ψ⟩ :=
    (existsUnique_comp_eq hA hf (f ≫ (⟨u, ψ⟩ : B ⟶ C)) u rfl).unique
      ⟨rfl, congrArg (Hom.mk _) he⟩ ⟨rfl, rfl⟩
  exact eq_of_heq (Hom.mk.inj key).2 ▸ ht.postHom_iso e

end SchemeModule

end SatakeTheory

end
