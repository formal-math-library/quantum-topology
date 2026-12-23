/-
The glued extension of extension data is the glued category of the proofs.
-/
import Canon.Lemmas.Published5.GluedRigid
import Canon.Published5.GluedExtension

/-!
# The glued extension

* `Links5.isTensorEquivalent_total`: the glued extension of extension data and the glued category of
  the same gluing data are tensor equivalent.
-/

noncomputable section

open CategoryTheory TensorCat Published5

namespace Links5

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G] [Finite G]
  (D : ExtensionData C G)

/-- **The glued extension is the glued category of the proofs**, as a finite tensor category. -/
theorem isTensorEquivalent_total (hC : IsFusion k C.carrier)
    (h : Nonempty (RigidCategory D.gluingData.Total)) :
    IsTensorEquivalent k (D.total hC).carrier (D.gluingData.total hC h).carrier :=
  ⟨D.toGluing, D.monoidal_toGluing, D.isTensorFunctor_toGluing, D.isEquivalence_toGluing⟩

end Links5
