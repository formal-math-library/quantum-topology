import Canon.Lemmas.Links3.PDG.TensorTriangle
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Lemmas.PDG.Morita.K0
import Canon.Lemmas.PDG.Morita.TensorComm
import Canon.Published3.PDG.DerivedTensorAssoc
import Canon.Published3.PDG.DerivedTensorMap
import Canon.Published3.PDG.MoritaEquivalence
import Canon.Published3.PDG.TensorAssoc

/-!
# Maps and associativity of tensor functors of p-DG modules

The maps between the tensor functors of p-DG modules, on modules and on derived categories, their
associativity, and the derived Morita equivalences.

## Main results

* `Published3.Links.TensorFunctorMap.tensorMap_app`, `tensorMap_eq`: the map `f ⊗ id`.
* `Published3.Links.TensorFunctorMap.derivedTensorMapIso_hom`: the isomorphism of derived tensor
  functors that a quasi-isomorphism gives.
* `Published3.Links.TensorFunctorMap.tensorAssoc_app`, `tensorAssoc_eq`, `derivedTensorAssoc_eq`:
  associativity.
* `Published3.Links.TensorFunctorMap.isMorita_iff`: derived Morita equivalences.
-/

open CategoryTheory

namespace Published3.Links.TensorFunctorMap

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]
  {P Q : PDG.Mod A}

/-- **The morphism `f ⊗ id`** is the component of the transformation of tensor functors. -/
theorem tensorMap_app (f : P ⟶ Q) (V : PDG.Mod B) :
    (PDG.tensorFunctor.map f).app V = PDG.Mod.rTensorHom f V := rfl

/-- **The transformation of tensor functors** given by a morphism of p-DG modules. -/
theorem tensorMap_eq (f : P ⟶ Q) :
    (PDG.tensorFunctor (B := B)).map f = PDG.Mod.tensorFunctorMap f := rfl

/-- **The isomorphism of derived tensor functors** given by a quasi-isomorphism `f` is the
transformation that every morphism gives. -/
theorem derivedTensorMapIso_hom {f : P ⟶ Q} (hf : PDG.IsQuasiIso f) :
    (PDG.Mod.derivedTensorMapIso (B := B) hf).hom = PDG.derivedTensorMap f := rfl

/-- **The isomorphism of `(P ⊗ W) ⊗ V` and `P ⊗ (W ⊗ V)`** is the component of the associativity. -/
theorem tensorAssoc_app (P : PDG.Mod A) (V W : PDG.Mod B) :
    (PDG.tensorAssoc P W).app V = P.tensorTensorIso V W := rfl

/-- **The associativity of the tensor product**, as an isomorphism of functors. -/
theorem tensorAssoc_eq (P : PDG.Mod A) (W : PDG.Mod B) :
    PDG.tensorAssoc P W = P.tensorFunctorTensorIso W := rfl

/-- **The associativity of the derived tensor product.** -/
theorem derivedTensorAssoc_eq (P : PDG.Mod A) (W : PDG.Mod B) :
    PDG.derivedTensorAssoc P W = P.derivedTensorTensorIso W := rfl

/-- **Derived Morita equivalences** with the ground field.  Both notions ask that the derived tensor
functor is an equivalence of categories.  The official one asks besides that it is a triangulated
functor, which holds for every module, and that of the proofs that exact triangles lift along it,
which follows. -/
theorem isMorita_iff (P : PDG.Mod A) :
    P.IsMorita (PDG.Ground.alg k p δ) ↔ PDG.IsMoritaEquivalence P :=
  ⟨fun h => ⟨h.isEquivalence, P.derivedTensorSuspension, fun _ _ _ _ _ _ =>
      P.isExactTriple_derivedTensor⟩,
    fun h => ⟨h.1, fun ⟨_, _, _, hT⟩ => P.exists_isExactTriple_of_isEquivalence h.1 hT⟩⟩

end Published3.Links.TensorFunctorMap
