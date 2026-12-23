import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StructuredSymmetricMonoidal

/-!
# Disjoint union makes framed bordisms symmetric monoidal

Framings are fields of `n` vectors, so this is a case of bordisms with fields.

## Main results

* `Canon.isWeakEquivalence_segalMap_pBordFr`: the Segal maps of `PBordFr n` are weak equivalences.
-/

open CategoryTheory Opposite

namespace Canon

open Bordism

/-- The Segal maps of the Gamma-space of framed bordisms are weak equivalences: disjoint union of
framed bordisms is a symmetric monoidal structure. -/
theorem isWeakEquivalence_segalMap_pBordFr {n : ℕ} (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence ((PBordFr n).segalMap m k) :=
  have := isIso_ofFraming n
  ((isSymmetricMonoidalNFoldSegalSpace_fieldStructure (frameType n n)).of_iso
    (asIso (ofFraming n)).symm).segal m k

end Canon
