import Canon.Lemmas.Links3.Knot.MultilinkClass
import Canon.Lemmas.Links3.Proofs.SeibergWitten.PeripheralClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingRecord
import Canon.Published3.Knot.MultilinkClass

/-!
# Links of the three-sphere with tubes

The records of crossings in the comparison with the torsion are made from links of the three-sphere
with tubes, and from the class one on every meridian of their exteriors.

## Main results

* `exists_equiv_tube`: a link with a tube is a tube of a link with at least one component that
  preserves orientation.
* `isMultilinkClass_iff`: the class one on every meridian is the class of the multilink with all
  multiplicities one.
-/

open scoped Manifold
open Knot SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

namespace Published3.Links.TubedLinks

/-- **A link with a tube** is a tube of a link of the three-sphere, with at least one component,
that preserves orientation. -/
theorem exists_equiv_tube :
    ∃ e : TubedLink ≃ {T : Σ (n : ℕ)
        (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n), Knot.Tube L //
        0 < T.1 ∧ T.2.2.PreservesOrientation (Manifold.sphereOrientation 3)},
      ∀ d, (e d).1 = ⟨d.numComponents, d.link, d.tube⟩ :=
  ⟨⟨fun d => ⟨⟨d.numComponents, d.link, d.tube⟩, d.numComponents_pos, d.preservesOrientation⟩,
    fun T => ⟨T.1.1, T.1.2.1, T.1.2.2, T.2.2, T.2.1⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- **The class one on every meridian** of the exterior of a link with a tube is the class of the
multilink with multiplicities one: it is the only homomorphism on the homology of the exterior that
gives this class. -/
theorem isMultilinkClass_iff (d : TubedLink)
    (c : (linkPiece d.tube (Manifold.sphereOrientation 3)).H →+ ℤ) :
    IsMultilinkClass (Manifold.sphereOrientation 3) d.link (fun _ => 1)
      (c.comp (linkPiece d.tube (Manifold.sphereOrientation 3)).classMap) ↔
        c = d.meridianClass := by
  have h (i : Fin d.numComponents) : d.tube.pieceMeridian i =
      (linkPiece d.tube (Manifold.sphereOrientation 3)).classMap (peripheralClass d.tube i 1 0) :=
    (d.tube.pieceMeridian_eq i).trans (linkMeridian_eq_peripheralClass _ _ i)
  refine ⟨fun hc => (d.meridianClass_eq fun i => ?_).symm, ?_⟩
  · exact (congrArg c (h i)).trans (hc d.tube d.preservesOrientation i)
  · rintro rfl T hT i
    rw [Multilink.meridian_eq T d.tube hT d.preservesOrientation i]
    exact (congrArg d.meridianClass (h i).symm).trans
      ((d.tube.existsUnique_hom_pieceMeridian fun _ => 1).choose_spec.1 i)

end Published3.Links.TubedLinks
