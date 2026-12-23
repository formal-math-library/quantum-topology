import Canon.Lemmas.DerivedGeometry.FlatDescent.LocalisationFlat
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.Localisation

/-!
# Localisations of animated algebras are smooth

When semifree algebras model animated algebras, every element of `π₀` of an animated algebra is
inverted universally by a smooth map that is coCartesian over `π₀`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map on `π₀` of an edge has a property stable under isomorphisms when the edge has it. -/
theorem piZeroMap_of_edgeMap {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    {x y : (animatedAlgebras k) _⦋0⦌} (e : Edge x y)
    (h : P (edgeMap (animatedAlgebras.piZero k) e).hom.toRingHom) :
    P (animatedAlgebras.piZeroMap e.edge) := by
  by_contra hn
  exact nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
    (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ ¬ P f.hom.toRingHom)
    (e.map (𝟙 _ ≫ animatedAlgebras.piZero k)) hn h

end SatakeTheory.RankOne.DerivedGeometry
