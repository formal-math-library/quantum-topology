/-
The spaces of open embeddings are Kan complexes.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.Induction
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.KanComplex
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.FamilySpaces

/-!
# Spaces of open embeddings are Kan complexes

By isotopy extension every space of conically smooth open embeddings is a Kan complex, so the
simplicial categories of singular manifolds, of basics and of finite families of singular
manifolds have Kan mapping objects, and their coherent nerves are quasicategories.

## Main results

* `Topology.kanComplex_embeddingSpace`.
* `Topology.SnglrFam.kanComplex_sHom`.
* `Topology.quasicategory_snglrNerve`, `Topology.quasicategory_bscNerve`,
  `Topology.quasicategory_snglrTensorNerve`.
-/

open CategoryTheory Simplicial SimplicialCategory

noncomputable section

namespace Topology

/-- **The space of conically smooth open embeddings is a Kan complex.** -/
instance kanComplex_embeddingSpace (X Y : ConicallySmoothStratifiedSpace) :
    SSet.KanComplex (embeddingSpace X Y) :=
  (isotopyExtensionIn_univ Y).kanComplex_embeddingSpace

instance kanComplex_sHom_snglrInfty (X Y : SnglrInfty) : SSet.KanComplex (sHom X Y) :=
  kanComplex_embeddingSpace X.space Y.space

instance kanComplex_sHom_bscInfty (X Y : BscInfty) : SSet.KanComplex (sHom X Y) :=
  kanComplex_embeddingSpace X.toSnglr.space Y.toSnglr.space

/-- **Morphisms of families of singular manifolds form a Kan complex.** -/
instance SnglrFam.kanComplex_sHom (X Y : SnglrFam) : SSet.KanComplex (sHom X Y) :=
  kanComplex_sHom_of_embeddingSpace kanComplex_embeddingSpace X Y

/-- **The coherent nerve of singular manifolds is a quasicategory.** -/
instance quasicategory_snglrNerve : SSet.Quasicategory snglrNerve :=
  quasicategory_snglrNerve_of_embeddingSpace kanComplex_embeddingSpace

/-- **The coherent nerve of basics is a quasicategory.** -/
instance quasicategory_bscNerve : SSet.Quasicategory bscNerve :=
  CoherentNerve.quasicategory_simplicialNerve (C := BscInfty)

/-- **The coherent nerve of families of singular manifolds is a quasicategory.** -/
instance quasicategory_snglrTensorNerve : SSet.Quasicategory snglrTensorNerve :=
  quasicategory_snglrTensorNerve_of_embeddingSpace kanComplex_embeddingSpace

end Topology
