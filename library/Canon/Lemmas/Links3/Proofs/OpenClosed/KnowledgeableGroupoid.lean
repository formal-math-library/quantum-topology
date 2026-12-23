import Canon.Lemmas.OpenClosedTFT.Reconstruction
import Canon.Published3.OpenClosed.KnowledgeableGroupoid

/-!
# Inverses and composites of isomorphisms of knowledgeable Frobenius algebras

The reconstruction of open-closed theories uses inverses and composites of isomorphisms of
knowledgeable Frobenius algebras.  They are the inverses and the composites of the official groupoid
`Published3.OpenClosed.knowledgeableGroupoid`.

## Main results

* `Published3.Links.KnowledgeableGroupoid.symm_eq_inv`: inverses.
* `Published3.Links.KnowledgeableGroupoid.trans_eq_comp`: composites.
-/

namespace Published3.Links.KnowledgeableGroupoid

open CategoryTheory Published3.OpenClosed

universe u

variable {k : Type u} [Field k] {K L M : _root_.OpenClosed.KnowledgeableAlgebra.{u, u} k}

/-- **Inverses**: the inverse of an isomorphism of knowledgeable Frobenius algebras is its inverse
in the official groupoid. -/
theorem symm_eq_inv (e : K.Iso L) : e.symm = (knowledgeableGroupoid k).inv e := rfl

/-- **Composites**: the composite of two isomorphisms of knowledgeable Frobenius algebras is their
composite in the official groupoid. -/
theorem trans_eq_comp (e : K.Iso L) (e' : L.Iso M) :
    e.trans e' = (knowledgeableGroupoid k).comp e e' := rfl

end Published3.Links.KnowledgeableGroupoid
