import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.TrivialInvariant

/-!
# Trivial representations are sums of trivial lines

The trivial representation on a vector space with a basis is the coproduct of the trivial lines
through the members of the basis.

## Main definitions

* `FDComod.toTrivialRep`: an element as a map from the trivial line.
* `FDComod.isColimitTrivialRep`: the coproduct.
-/

universe u v

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] (A : Type v) [CommRing A] [Bialgebra k A] {M : Type u}
  [AddCommGroup M] [Module k M] [Module.Finite k M] {Λ : Type*}

variable {A} in
/-- Maps from the trivial line to a comodule are given by invariants. -/
theorem coact_unit_apply {V : FDComod k A} (f : 𝟙_ (FDComod k A) ⟶ V) :
    V.coact (Hom.toLinearMap f (1 : k)) = Hom.toLinearMap f (1 : k) ⊗ₜ[k] 1 :=
  Hom.comm_apply f (1 : k)

/-- An element of a trivial representation as a map from the trivial line. -/
def toTrivialRep (v : M) : 𝟙_ (FDComod k A) ⟶ trivialRep (k := k) A M :=
  ofHom (M := 𝟙_ (FDComod k A)) (N := trivialRep (k := k) A M) (LinearMap.toSpanSingleton k M v)
    (LinearMap.ext fun c : k => by
      change (LinearMap.toSpanSingleton k M v c) ⊗ₜ[k] (1 : A) =
        (LinearMap.toSpanSingleton k M v).rTensor A (c ⊗ₜ[k] 1)
      rw [LinearMap.rTensor_tmul])

/-- **A trivial representation is a sum of trivial lines**, one for each member of a basis. -/
def isColimitTrivialRep (b : Module.Basis Λ k M) :
    IsColimit (Cofan.mk (trivialRep (k := k) A M) fun l => toTrivialRep (k := k) A (b l)) :=
  let d (s : Cofan fun _ : Λ => 𝟙_ (FDComod k A)) : M →ₗ[k] s.pt :=
    b.constr k fun l => Hom.toLinearMap (s.inj l) (1 : k)
  have hd (s) (l) : d s (b l) = Hom.toLinearMap (s.inj l) (1 : k) := b.constr_basis k _ l
  Cofan.IsColimit.mk _
    (fun s => ofHom (M := trivialRep (k := k) A M) (N := s.pt) (d s) (b.ext fun l =>
      (congrArg s.pt.coact (hd s l)).trans ((coact_unit_apply (s.inj l)).trans
        (congrArg (· ⊗ₜ[k] (1 : A)) (hd s l).symm))))
    (fun s l => hom_ext (LinearMap.ext_ring ((congrArg (d s) (one_smul k (b l))).trans (hd s l))))
    fun s m hm => hom_ext (b.ext fun l =>
      (congrArg (Hom.toLinearMap m) (one_smul k (b l)).symm).trans
        ((congrArg (fun f => Hom.toLinearMap f (1 : k)) (hm l)).trans (hd s l).symm))

end FDComod

end
