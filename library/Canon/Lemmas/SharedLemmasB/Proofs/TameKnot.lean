import Canon.Bridge.Proofs.Knot.Tame
import Canon.Knot.TameKnot
import Canon.Lemmas.Knot.PolygonalApproximation
import Canon.Lemmas.Knot.PolygonRounding
import Canon.Lemmas.Knot.TameOfTube
import Canon.StandardForms.KnotEncodings.Proofs.Encodings

/-!
# Tame knots by tubes and by polygons

The library has a second notion of a tame knot inside its proofs: the core of an embedded solid
torus with an open collar. In the 3-sphere it is the notion of a subset that is ambient isotopic
to a polygonal knot.
-/

open Metric StandardForms.KnotEncodings

namespace SharedLemmasB

/-- A subset of the 3-sphere is the core of an embedded solid torus with a collar exactly when it is
ambient isotopic to a polygonal knot. -/
theorem isTameKnot_iff_isTameKnot {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    Canon.IsTameKnot C ↔ Knot.IsTameKnot C := by
  rw [← Knot.isTame_iff_isTameKnot]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_orientationPreservingEquivalent_carrier h
    obtain ⟨P, hP, hkP⟩ := k.exists_isPolygonal_ambientIsotopic
    exact ⟨P, hP, (ambientIsotopic_of_orientationPreservingEquivalent hk).trans hkP⟩
  · rintro ⟨P, hP, hCP⟩
    obtain ⟨K, hK⟩ := hP.exists_link_ambientIsotopic
    obtain ⟨φ, -, -, hφ⟩ := hCP.trans hK
    obtain ⟨ν, hν, hcore, -⟩ := isTame_carrier K.toSphere
    refine .of_isEmbedding ((φ 1).symm.isEmbedding.comp hν) ?_
    rw [Set.image_comp, hcore, ← hφ, Homeomorph.image_symm, Homeomorph.preimage_image]

end SharedLemmasB
