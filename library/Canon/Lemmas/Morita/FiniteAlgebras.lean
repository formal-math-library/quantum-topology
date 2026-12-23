/-
Finite-dimensional algebras in the Morita bicategory.
-/
import Canon.Lemmas.Bicategory.SubBicategory
import Canon.Morita.SymmetricMonoidal
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite-dimensional algebras in the Morita bicategory

The finite-dimensional algebras over a field are a symmetric monoidal bicategory under the tensor
product, with all bimodules between them, and also with the finite-dimensional ones.

## Main definitions

* `Morita.Alg2.finiteAlgebras`: with all bimodules.
* `Morita.Alg2.finiteBimodules`: with the finite-dimensional bimodules.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory
open scoped TensorProduct

noncomputable section

namespace Morita.Alg2

variable (k : Type u) [Field k]

/-- The finite-dimensional algebras, with all bimodules between them.

See more: reutter-semisimple-4-dimensional p.11 -/
def finiteAlgebras : (symMonBicat.{u} k).SubBicategory where
  mem (A : Alg2 k) := Module.Finite k A.carrier
  hom _ := True
  mem_unit := Module.Finite.self k
  mem_tensor {A B : Alg2 k} (_ : Module.Finite k A.carrier) (_ : Module.Finite k B.carrier) :=
    inferInstanceAs (Module.Finite k (A.carrier ⊗[k] B.carrier))
  hom_id _ := trivial
  hom_comp _ _ := trivial
  hom_tensor _ _ := trivial
  hom_associator _ _ _ := ⟨trivial, trivial⟩
  hom_leftUnitor _ := ⟨trivial, trivial⟩
  hom_rightUnitor _ := ⟨trivial, trivial⟩
  hom_braiding _ _ := ⟨trivial, trivial⟩

/-- The finite-dimensional algebras, with the finite-dimensional bimodules between them.

See more: bdsv-modular-categories-bordism p.57 -/
def finiteBimodules : (symMonBicat.{u} k).SubBicategory where
  mem (A : Alg2 k) := Module.Finite k A.carrier
  hom {A B : Alg2 k} (X : A ⟶ B) := Module.Finite k X.carrier
  mem_unit := Module.Finite.self k
  mem_tensor {A B : Alg2 k} (_ : Module.Finite k A.carrier) (_ : Module.Finite k B.carrier) :=
    inferInstanceAs (Module.Finite k (A.carrier ⊗[k] B.carrier))
  hom_id h := h
  hom_comp {A B C : Alg2 k} {X : A ⟶ B} {Y : B ⟶ C} (_ : Module.Finite k X.carrier)
      (_ : Module.Finite k Y.carrier) :=
    inferInstanceAs (Module.Finite k (X.carrier ⊗[k] Y.carrier ⧸ Bimodule.balancing X.str Y.str))
  hom_tensor {A B A' B' : Alg2 k} {X : A ⟶ A'} {Y : B ⟶ B'} (_ : Module.Finite k X.carrier)
      (_ : Module.Finite k Y.carrier) :=
    inferInstanceAs (Module.Finite k (X.carrier ⊗[k] Y.carrier))
  hom_associator {A B C : Alg2 k} (_ : Module.Finite k A.carrier) (_ : Module.Finite k B.carrier)
      (_ : Module.Finite k C.carrier) :=
    ⟨inferInstanceAs (Module.Finite k ((A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier)),
      inferInstanceAs (Module.Finite k (A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier)))⟩
  hom_leftUnitor {A : Alg2 k} (_ : Module.Finite k A.carrier) :=
    ⟨inferInstanceAs (Module.Finite k (k ⊗[k] A.carrier)), ‹_›⟩
  hom_rightUnitor {A : Alg2 k} (_ : Module.Finite k A.carrier) :=
    ⟨inferInstanceAs (Module.Finite k (A.carrier ⊗[k] k)), ‹_›⟩
  hom_braiding {A B : Alg2 k} (_ : Module.Finite k A.carrier) (_ : Module.Finite k B.carrier) :=
    ⟨inferInstanceAs (Module.Finite k (A.carrier ⊗[k] B.carrier)),
      inferInstanceAs (Module.Finite k (B.carrier ⊗[k] A.carrier))⟩

end Morita.Alg2
