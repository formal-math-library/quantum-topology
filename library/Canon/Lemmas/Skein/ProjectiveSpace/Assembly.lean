/-
The Kauffman bracket skein module of real projective three-space: assembly.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.ModelConclusion
import Canon.Lemmas.Skein.ProjectiveSpace.Surjection
import Canon.Lemmas.Skein.ProjectiveSpace.GeneralPosition
import Canon.Lemmas.Skein.ProjectiveSpace.Meridian
import Canon.Lemmas.Skein.ProjectiveSpace.Diagonal
import Canon.Lemmas.Skein.ProjectiveSpace.OtherSide
import Canon.Lemmas.Skein.ProjectiveSpace.LongitudePow
import Canon.Lemmas.Skein.ProjectiveSpace.Independence
import Canon.Lemmas.Skein.ProjectiveSpace.PointRemoval
import Canon.Lemmas.Skein.ProjectiveSpace.PlaneProjection
import Canon.Lemmas.Skein.ProjectiveSpace.PlaneFibred
import Canon.Lemmas.Skein.ProjectiveSpace.Line
import Canon.Lemmas.Skein.ProjectiveSpace.CoreBand
import Canon.Lemmas.Skein.ProjectiveSpace.Symmetries
import Canon.Lemmas.Skein.ProjectiveSpace.Transfer

/-!
# The skein module of projective space: assembly

The pieces of the computation of the Kauffman bracket skein module of real projective
three-space `Skein.RP3.Space` are put together.

* Independence: the classes of the empty link and of the framed core `Skein.RP3.coreLink` of
  the solid torus `|w| ≤ |z|` are linearly independent.  Removing the point `[0, 0, 0, 1]` does
  not change the skein module, and the punctured space is fibred over the projective plane with a
  section, so that the basis theorem for fibred maps applies.
* Spanning and the relation: the torus chart induces a surjection of the skein algebra of the
  torus onto the skein module of projective space which kills the meridian and diagonal
  relations of the two solid tori, so that the algebraic model of the skein module of the lens
  space `L(2, 1)` surjects onto it, the powers of the generator going to the cables of the core.

Together they give `Skein.RP3.Conclusion` for projective space with the orientation of the torus
chart, and a reflection gives it for the other orientation.

## Main results

* `Skein.RP3.linearIndependent_mk_empty_coreLink`: the two classes are linearly independent.
* `Skein.RP3.conclusion_space`: the conclusion for projective space, for each orientation.
-/

open Function
open scoped Manifold ContDiff

namespace Skein.RP3

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- In the skein module of projective space the classes of the empty link and of the framed core
of the solid torus `|w| ≤ |z|` are linearly independent. -/
theorem linearIndependent_mk_empty_coreLink :
    LinearIndependent R ![SkeinModule.mk modelOrientation R A ∅,
      SkeinModule.mk modelOrientation R A coreLink] :=
  linearIndependent_mk_empty_coreLink_of isSectioned_proj_sect isFibred_proj
    isSmoothMulticurve_line image_sect_line isFramingOf_coreLink R A
    (bijective_map_val_punctured modelOrientation R A).1

/-- **The skein module of projective space.**  For each orientation of real projective
three-space, the classes of the empty link and of a framing `K` of the circle `w = 0` form a
basis of the Kauffman bracket skein module, and the class of two parallel copies of `K` is
`A³ (A + A⁻¹) (A² + A⁻²)` times the class of the empty link. -/
theorem conclusion_space (o : Manifold.Orientation (𝓡 3) Space) : Conclusion o coreA R A := by
  have hmo : Conclusion modelOrientation coreA R A :=
    conclusion_modelOrientation R A
      (exists_lensSkein_surjection R A (surjective_map_torusChart R A)
        (map_torusChart_mul_meridian R A) (map_torusChart_mul_diagonal R A)
        (map_torusChart_meridian_mul R A exists_swap (map_torusChart_mul_meridian R A))
        (map_torusChart_diagonal_mul R A exists_swap (map_torusChart_mul_meridian R A)
          (map_torusChart_mul_diagonal R A))
        (map_torusChart_longitude_pow R A))
      (linearIndependent_mk_empty_coreLink R A) isFramingOf_coreLink (isCableOf_coreCable 2)
      coreCable_zero coreCable_one
  rcases eq_or_eq_neg_modelOrientation o with rfl | rfl
  · exact hmo
  · obtain ⟨ρ, hρ, -, hρc⟩ := exists_reflection
    have h := Conclusion.map ρ hρ hmo
    rwa [hρc] at h

end Skein.RP3
