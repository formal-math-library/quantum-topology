import Canon.Bridge.Proofs.TensorCat.TC.Cells

/-!
# Finite tensor categories and finite bimodule categories

The proofs on the 3-category of finite tensor categories bundle its objects and 1-morphisms in their
own way.  Their finite tensor categories carry a choice of duals; otherwise the data are the
official ones.

## Main definitions

* `Published3.Links.FiniteCells.tensorEquiv`: finite tensor categories.
* `Published3.Links.FiniteCells.bimoduleEquiv`: finite bimodule categories.
-/

universe w v u

open CategoryTheory TensorCat

noncomputable section

namespace Published3.Links.FiniteCells

variable (k : Type w) [Field k]

/-- **Finite tensor categories.**  Those of the proofs are the official ones with a choice of a
right and a left dual of every object. -/
def tensorEquiv : Canon.FiniteTensorCat.{w, v, u} k ≃
    Σ C : FinTensorCat.{w, v, u} k, RigidCategory C.carrier where
  toFun S := ⟨.ofOther S, S.rigid⟩
  invFun C := { C.1.toOther with rigid := C.2 }
  left_inv _ := rfl
  right_inv _ := rfl

variable {k}

/-- **Finite bimodule categories** between two finite tensor categories: those of the proofs are the
official ones. -/
def bimoduleEquiv (C D : FinTensorCat.{w, v, u} k) :
    Canon.FiniteBimoduleCat.{w, v, u} k C.carrier D.carrier ≃ FinBimodCat k C D where
  toFun := FinBimodCat.ofOther
  invFun := FinBimodCat.toOther
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.FiniteCells
