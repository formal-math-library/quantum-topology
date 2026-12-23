/-
The categories of surfaces with flags of filling systems.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FlagSystem
import Canon.Lemmas.StatementNotions.OpenModuli.SystemMaps

/-!
# Surfaces with flags of filling systems

The category of oriented surfaces with chains of filling systems maps to the category of oriented
surfaces, where the filling systems are forgotten, and to the category of chains of filling systems,
where the complex structures are forgotten.

## Main definitions

* `StatementNotions.OpenModuli.flaggedSurfaces`: surfaces with chains of filling systems.
* `StatementNotions.OpenModuli.fillingFlags`: chains of filling systems.
* `StatementNotions.OpenModuli.flaggedSurfacesToSurfaces`, `flaggedSurfacesToFlags`: the two functors.
-/

open CategoryTheory ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The linearly ordered sets `{0, …, n}`. -/
def simplexPreord : SimplexCategory ⥤ Preord.{0} where
  obj c := .of (Fin (c.len + 1))
  map θ := Preord.ofHom θ.toOrderHom

variable {L : Type u} (T : OrientationTheory L)

/-- The category of oriented surfaces with chains of filling systems. -/
def flaggedSurfaces : OrientedCategory L :=
  ((flagSystem T).restrict ((𝟭 _).prod' simplexPreord)).category

/-- The category of chains of filling systems of oriented surfaces: the complex structures are
forgotten, only the components of their moduli spaces count. -/
def fillingFlags : OrientedCategory L :=
  ((flagSystem T).components.restrict simplexPreord).category

/-- Complex structures are forgotten. -/
def flaggedSurfacesToFlags : (flaggedSurfaces T).Hom (fillingFlags T) :=
  ((flagSystem T).toComponents simplexPreord).functor

/-- Filling systems are forgotten. -/
def flaggedSurfacesToSurfaces : (flaggedSurfaces T).Hom (orientedSystem T).category :=
  GluingSystem.FamilyMap.functor
    { map := fun x => ⟨x.surface, x.orientation⟩
      map_iso := fun ⟨φ, h⟩ => ⟨φ, h.1, h.2.1⟩
      map_pull := fun _ _ => ⟨_, .refl _, T.carries_refl _⟩
      map_reverse := fun _ => ⟨_, .refl _, T.carries_refl _⟩
      degree_map := fun _ => rfl
      map_isStrip := id
      map_isComposite := fun ⟨i, j, h⟩ => ⟨i, j, h.1, h.2.1⟩
      map_isUnion := fun ⟨i, j, h⟩ => ⟨i, j, h.1, h.2.1⟩ }

end StatementNotions.OpenModuli
