import Canon.Geometry.Manifold.Bordism.Local.Embedded
import Mathlib.CategoryTheory.Limits.Presheaf

/-!
# The extension of the embedded bordisms through the vertices of a structure

The colimit-preserving extension of the embedded bordisms along the Yoneda embedding, applied to
the vertices of a geometric structure, agrees with them on the representable structures.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace StructuredManifoldSite

variable (S : StructuredManifoldSite) (d : ℕ) (j : S.CartesianEmbedding)

/-- The colimit-preserving extension of the embedded bordisms, applied to the vertices of a
structure. -/
def vertexExtension : S.GeometricStructure d ⥤ SmoothMultisimplicialPresheaf (Fin d) :=
  (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op ⦋0⦌) ⋙ uliftFunctor.{0}) ⋙
    uliftYoneda.{0}.leftKanExtension (j.embeddedBordisms d)

/-- The extension agrees with the embedded bordisms on the representables. -/
def vertexExtensionIso : representableStructure S d ⋙ vertexExtension S d j ≅
    j.embeddedBordisms d :=
  (asIso (uliftYoneda.{0}.leftKanExtensionUnit (j.embeddedBordisms d))).symm

end StructuredManifoldSite

end
