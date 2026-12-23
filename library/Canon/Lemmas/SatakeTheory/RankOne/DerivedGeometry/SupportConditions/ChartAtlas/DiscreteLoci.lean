import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Loci of invertibility at points over discrete algebras

Points without higher homotopy are equivalent to points over discrete algebras.  When a point
over a discrete algebra corepresents a left fibration, its push along a universal inversion of an
element corepresents the part where that element becomes invertible.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An isomorphism of algebras detects units. -/
theorem isUnit_hom_iff {R S : CommAlgCat.{u} k} (κ : R ≅ S) (v : R) :
    IsUnit (κ.hom.hom v) ↔ IsUnit v :=
  ⟨fun h ↦ by
    have h' := h.map κ.inv.hom
    rwa [← AlgHom.comp_apply, ← CommAlgCat.hom_comp, κ.hom_inv_id] at h',
    fun h ↦ h.map κ.hom.hom⟩

end SatakeTheory.RankOne.DerivedGeometry
