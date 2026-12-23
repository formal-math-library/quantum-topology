import Canon.Models.NervePushoutLegs

universe u

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet NervePushout

/-- The cone space of a diagram in an edge-separated simplicial set is edge-separated. -/
theorem esep_coneSpace {K X : SSet.{u}} (p : K ⟶ X) (hX : ESep X) : ESep (coneSpace p) :=
  esep_pullback _ _ (esep_ihom K (esep_sHom Δ[1] hX)) hX

/-- In an edge-separated simplicial set (a nerve), a cone with exactly one edge of the cone space
from every cone is a limit cone. -/
theorem isLimitCone_of_esep {K X : SSet.{u}} {p : K ⟶ X} (hX : ESep X)
    (c : (coneSpace p) _⦋0⦌) (hu : ∀ d, ∀ e e' : (coneSpace p).Edge d c, e = e')
    (he : ∀ d, Nonempty ((coneSpace p).Edge d c)) : IsLimitCone c :=
  isHomTerminal_of_esep (esep_coneSpace p hX) c hu he

/-- In the nerve of a small category, a cone with exactly one edge of the cone space from every
cone is a limit cone. -/
theorem isLimitCone_nerve {C : Type u} [SmallCategory C] {K : SSet.{u}} {p : K ⟶ nerve C}
    (c : (coneSpace p) _⦋0⦌) (hu : ∀ d, ∀ e e' : (coneSpace p).Edge d c, e = e')
    (he : ∀ d, Nonempty ((coneSpace p).Edge d c)) : IsLimitCone c :=
  isLimitCone_of_esep (esep_nerve C) c hu he

end NerveFiberLegs
