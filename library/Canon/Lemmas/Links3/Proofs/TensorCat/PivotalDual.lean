import Canon.Lemmas.Links3.Proofs.TensorCat.Pivotalization
import Canon.Other.Proofs.Category.Fusion.Pivotalization.Dual
import Canon.TensorCat.PivotalCover

/-!
# Duals in the pivotal cover: two versions that agree

The objects of the pivotal cover of a fusion category are its objects with an isomorphism to the
double dual that is a square root of the canonical isomorphism with the fourth dual. The dual of
such an object in a proof of the library (`Canon.Pivotalization.dualObj`) is the official one,
`TensorCat.PivotalCover.Obj.dual`.

## Main results

* `Published3.Links.PivotalDual.family_eq`: the canonical isomorphisms with the fourth dual are
  equal.
* `Published3.Links.PivotalDual.objEquiv`: the objects of the two pivotal covers are the same.
* `Published3.Links.PivotalDual.objEquiv_dualObj`: the duals are the same.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace Published3.Links.PivotalDual

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [Canon.IsFusionCategory k C]

attribute [local instance] TensorCat.IsFusion.of_otherFusionCategory

/-- The canonical isomorphism of the proof with the fourth dual has the properties that single out
the official one. -/
def family : TensorCat.canonicalFourthDual.Family C :=
  ⟨fun X => Canon.fourthDualComponent k X, fun f => Canon.fourthDualComponent_naturality k f,
    fun X Y => Canon.fourthDualComponent_tensor k X Y, by
      obtain ⟨t, ht, ht1⟩ := TensorCat.exists_natural_iso_quantumTrace_eq_one (C := C) k
      exact ⟨t, ht, ht1, fun X => TensorCat.hom_eq_comp_mate_inv k
        (g := fun X => Canon.fourthDualComponent k X)
        (fun f => Canon.fourthDualComponent_naturality k f)
        (fun X _ a ha => Pivotalization.isCanonical_fourthDualIso k C X a (by rw [ha]))
        ht ht1 X⟩⟩

/-- The canonical isomorphism of the proof with the fourth dual is the official one. -/
theorem family_eq : family k C = TensorCat.canonicalFourthDual.family k C :=
  Subtype.ext <| funext fun V => Iso.ext <|
    TensorCat.hom_eq_of_natural_of_simple k (family k C).naturality
      (TensorCat.canonicalFourthDual.FamilyOver.simple (k := k) (family k C))
      (TensorCat.canonicalFourthDual.family k C).naturality
      (TensorCat.canonicalFourthDual.FamilyOver.simple (k := k)
        (TensorCat.canonicalFourthDual.family k C)) V

variable {k C}

/-- The objects of the two pivotal covers are the same: an object of the category with an
isomorphism to its double dual that is a square root of the canonical isomorphism. -/
def objEquiv : Canon.Pivotalization k C ≃
    TensorCat.PivotalCover.Obj (TensorCat.canonicalFourthDual.family k C) where
  toFun X := .mk X.obj X.iso (X.iso_comp_component.trans
    (congrArg (fun g : TensorCat.canonicalFourthDual.Family C => (g.iso X.obj).hom)
      (family_eq k C)))
  invFun X := ⟨X.obj, X.iso, X.comp_eq.trans
    (congrArg (fun g : TensorCat.canonicalFourthDual.Family C => (g.iso X.obj).hom)
      (family_eq k C)).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The dual of an object of the pivotal cover in the sense of the proof is the official one. -/
theorem objEquiv_dualObj (X : Canon.Pivotalization k C) :
    objEquiv X.dualObj = (objEquiv X).dual :=
  rfl

end Published3.Links.PivotalDual
