/-
Sheaves of modules that are locally constant on a subset.
-/
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Sheaves.Stalks

/-!
# Sheaves that are locally constant on a subset

A sheaf of modules is locally constant on a set of points if every point of the set has a
neighbourhood to which the germs at all its points extend uniquely.

## Main definitions

* `TopCat.Sheaf.Microlocal.IsLocallyConstantOn`

## Main results

* `TopCat.Sheaf.Microlocal.IsLocallyConstantOn.nonempty_stalk_iso`
-/

universe u

open CategoryTheory TopologicalSpace Topology

namespace TopCat.Sheaf.Microlocal

variable {k : Type u} [Ring k] {M : TopCat.{u}}

/-- Every point of `X` has a neighbourhood to which the germs at its points extend uniquely. -/
def IsLocallyConstantOn (A : TopCat.Sheaf (ModuleCat.{u} k) M) (X : Set M) : Prop :=
  ∀ x ∈ X, ∃ U : Opens M, x ∈ U ∧
    ∀ (y : M) (hy : y ∈ U), Function.Bijective (A.presheaf.germ U y hy)

/-- A sheaf that is locally constant on a set is so on its subsets. -/
theorem IsLocallyConstantOn.mono {A : TopCat.Sheaf (ModuleCat.{u} k) M} {X X' : Set M}
    (h : IsLocallyConstantOn A X) (hX : X' ⊆ X) : IsLocallyConstantOn A X' :=
  fun x hx => h x (hX hx)

/-- On a connected set the stalks of a locally constant sheaf are isomorphic. -/
theorem IsLocallyConstantOn.nonempty_stalk_iso {A : TopCat.Sheaf (ModuleCat.{u} k) M} {X : Set M}
    (h : IsLocallyConstantOn A X) (hX : _root_.IsPreconnected X) {x y : M} (hx : x ∈ X)
    (hy : y ∈ X) : Nonempty (A.presheaf.stalk x ≅ A.presheaf.stalk y) := by
  refine hX.induction₂ (fun x y => Nonempty (A.presheaf.stalk x ≅ A.presheaf.stalk y))
    (fun x hx => ?_) (fun x y z _ _ _ ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩) (fun x y _ _ ⟨e⟩ => ⟨e.symm⟩) hx hy
  obtain ⟨U, hxU, hU⟩ := h x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hxU)] with y hy
  have key (z : M) (hz : z ∈ U) : IsIso (A.presheaf.germ U z hz) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (hU z hz)
  have := key x hxU
  have := key y hy
  exact ⟨(asIso (A.presheaf.germ U x hxU)).symm ≪≫ asIso (A.presheaf.germ U y hy)⟩

end TopCat.Sheaf.Microlocal
