/-
Tame knots of the 3-sphere as tame links in the tube sense.
-/
import Canon.Knot.TameKnot
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.PolygonRounding
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold3.TubeSolidTorus
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Tame knots of the 3-sphere have tubes

A tame knot is ambient isotopic to a smooth knot, whose tubular neighbourhood the isotopy carries
over; so it is a tame link in the sense of `QuantumHyperbolic.IsTameLink`.

## Main results

* `SpineCalculus.isTameLink_of_isTameKnot`: a tame knot is a tame link.
* `SpineCalculus.nonempty_of_isTameKnot`: a tame knot is not empty.
-/

open Set Metric
open scoped Manifold

namespace SpineCalculus

/-- A homeomorphism of the 3-sphere carries a set with a tube to a set with a tube. -/
theorem exists_isTube_image {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : Knot.IsTube K ν) : ∃ ν', Knot.IsTube (f '' K) ν' :=
  ⟨f ∘ ν, Knot.IsTube.of_isEmbedding (f.isEmbedding.comp hν.1) (by rw [image_comp, hν.2.1])⟩

/-- A set with a tube is a tame link with one component. -/
theorem isTameLink_of_isTube {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (hν : Knot.IsTube K ν) :
    QuantumHyperbolic.IsTameLink K :=
  ⟨1, fun _ => K, fun i j h => absurd (Subsingleton.elim i j) h, iUnion_const K, fun _ => ⟨ν, hν⟩⟩

/-- The image of a smooth knot is not empty. -/
theorem nonempty_carrier {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (K : Knot.Link I M 1) : K.carrier.Nonempty :=
  ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩

/-- A tame knot is the image of a smooth knot under a homeomorphism of the sphere. -/
theorem exists_link_image_eq {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : Knot.IsTameKnot C) :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      f '' K.carrier = C := by
  obtain ⟨P, hP, hCP⟩ := hC
  obtain ⟨K₀, hK₀⟩ := hP.exists_link_ambientIsotopic
  exact ⟨K₀.toSphere, (hCP.trans hK₀).symm.exists_homeomorph⟩

/-- A tame knot of the 3-sphere is a tame link. -/
theorem isTameLink_of_isTameKnot {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : Knot.IsTameKnot C) : QuantumHyperbolic.IsTameLink C := by
  obtain ⟨K, f, rfl⟩ := exists_link_image_eq hC
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨ν, hν⟩ := exists_isTube_image f (Manifold3.isTube_tubeSolidTorus T)
  exact isTameLink_of_isTube hν

/-- A tame knot of the 3-sphere is not empty. -/
theorem nonempty_of_isTameKnot {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : Knot.IsTameKnot C) : C.Nonempty := by
  obtain ⟨K, f, rfl⟩ := exists_link_image_eq hC
  exact (nonempty_carrier K).image f

end SpineCalculus
