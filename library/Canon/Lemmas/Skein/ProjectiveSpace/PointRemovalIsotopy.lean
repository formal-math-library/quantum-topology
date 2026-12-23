/-
Isotopy of framed links in the punctured projective space.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Model
import Canon.Lemmas.Skein.PunctureIsotopy

/-!
# Isotopy in the punctured projective space

Framed links of real projective three-space which miss the point `[0, 0, 0, 1]` and are isotopic
in projective space are isotopic in its complement: the case of projective space of
`Skein.FramedLink.isotopicB_of_isotopicB_map_val_compl_singleton`.
-/

open scoped Manifold ContDiff

namespace Skein.RP3

/-- Framed links of the punctured projective space whose images are isotopic in projective
space are isotopic in the punctured space. -/
theorem isotopicB_of_isotopicB_map_val (L₀ L₁ : FramedLink (𝓡 3) punctured)
    (h : (L₀.map (Subtype.val : punctured → Space) : FramedLink (𝓡 3) Space).IsotopicB
      (L₁.map Subtype.val)) : L₀.IsotopicB L₁ :=
  FramedLink.isotopicB_of_isotopicB_map_val_compl_singleton
    (by rw [finrank_euclideanSpace_fin]; norm_num) (x₀ := basePoint) rfl h

end Skein.RP3
