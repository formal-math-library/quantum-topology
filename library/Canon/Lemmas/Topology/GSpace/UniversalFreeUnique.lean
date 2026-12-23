/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.GSpace.MapsToContractible
import Canon.Topology.GSpace.UniversalFree

/-!
# The universal free `G`-space is unique up to equivariant homotopy equivalence

## Main results

* `TopGSpace.IsUniversalFree.exists_homotopyEquiv`: any two are equivariantly homotopy equivalent.
-/

universe u

open CategoryTheory

namespace TopGSpace.IsUniversalFree

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The universal free `G`-space is unique up to equivariant homotopy equivalence.**  Equivariant
maps `f : E ⟶ E'` and `f' : E' ⟶ E` exist, and for all such `f` and `f'` both composites are
equivariantly homotopic to the identity. -/
theorem exists_homotopyEquiv {E E' : TopGSpace G} (hE : IsUniversalFree G E)
    (hE' : IsUniversalFree G E') :
    Nonempty ((E ⟶ E') × (E' ⟶ E)) ∧ ∀ (f : E ⟶ E') (f' : E' ⟶ E),
      (∃ H : C(unitInterval × E.obj.V, E.obj.V),
        (∀ x, H (0, x) = f'.hom.hom (f.hom.hom x)) ∧ (∀ x, H (1, x) = x) ∧
          ∀ (g : G) t x, H (t, (E.obj.ρ g).hom x) = (E.obj.ρ g).hom (H (t, x))) ∧
      ∃ H : C(unitInterval × E'.obj.V, E'.obj.V),
        (∀ x, H (0, x) = f.hom.hom (f'.hom.hom x)) ∧ (∀ x, H (1, x) = x) ∧
          ∀ (g : G) t x, H (t, (E'.obj.ρ g).hom x) = (E'.obj.ρ g).hom (H (t, x)) :=
  have := hE.2
  have := hE'.2
  ⟨⟨(hE.1.nonempty_hom E').some, (hE'.1.nonempty_hom E).some⟩, fun f f' =>
    ⟨hE.1.exists_homotopy (f ≫ f') (𝟙 E), hE'.1.exists_homotopy (f' ≫ f) (𝟙 E')⟩⟩

end TopGSpace.IsUniversalFree
