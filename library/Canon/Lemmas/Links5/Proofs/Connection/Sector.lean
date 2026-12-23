import Canon.Lemmas.Links5.Proofs.Connection.Functor
import Mathlib.CategoryTheory.EssentialImage

/-!
# Sectors and bimodules of connections

In the proofs the sector of a connection is a homomorphism from the string algebra of the graph, in
which the paths start at all vertices of one side and which is not completed, to matrices over this
algebra. The published bimodule of a connection is a Hilbert space with two actions of the completed
string algebra of the paths from one vertex. The two kinds of objects are different, but their maps
are the same: both are the flat fields between the connections.

## Main definitions

* `Links5.sectorEquivalence`: the sectors of connections and the bimodules of connections form
  equivalent categories.
* `Links5.sectorEquivalenceObj`: the sector of a connection corresponds to its bimodule.
-/

open CategoryTheory
open Subfactor

noncomputable section

namespace Links5

open Published5

variable {K : StringGraph} (hK : K.IsConnected) {b : K.V} (hb : K.start b)

/-- The published bimodule of a connection of the proofs. -/
abbrev toBimodule : ConnCat K ⥤
    EndMonoidal (BimoduleBicategory.of (pointedGraph hK hb).standardForm) :=
  toPublished hK hb ⋙ ConnectionCategory.toSector (pointedGraph hK hb)

/-- **The sectors of connections and the bimodules of connections form equivalent categories.** -/
def sectorEquivalence :
    (ConnCat.toSect K).EssImageSubcategory ≌ (toBimodule hK hb).EssImageSubcategory :=
  (ConnCat.toSect K).toEssImage.asEquivalence.symm.trans (toBimodule hK hb).toEssImage.asEquivalence

/-- The sector of a connection corresponds to its bimodule. -/
def sectorEquivalenceObj (γ : ConnCat K) :
    (sectorEquivalence hK hb).functor.obj ((ConnCat.toSect K).toEssImage.obj γ) ≅
      (toBimodule hK hb).toEssImage.obj γ :=
  (toBimodule hK hb).toEssImage.mapIso
    ((ConnCat.toSect K).toEssImage.asEquivalence.unitIso.symm.app γ)

end Links5
