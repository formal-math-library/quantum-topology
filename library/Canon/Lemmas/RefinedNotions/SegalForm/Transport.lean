/-
The axioms of a monoidal homomorphism at equivalent objects.
-/
import Canon.Lemmas.Bicategory.HomomorphismPentagonNaturality
import Canon.Lemmas.Bicategory.HomomorphismUnitNaturality
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport

/-!
# The axioms of a monoidal homomorphism at equivalent objects

Both sides of the axioms (HTA1) and (HTA2) of a monoidal homomorphism are natural in the objects.
So each axiom holds at given objects if it holds at equivalent ones.

## Main results

* `RefinedNotions.SegalForm.hta1_of_isEquivalence`.
* `RefinedNotions.SegalForm.hta2_of_isEquivalence`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory TensorComparison SymBicatGeneral
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

/-- Two 2-cells that commute with the same squares, along an equivalence, are equal if the 2-cells
at the other end are. -/
theorem eq_of_squareComm {D : Type*} [Bicategory D] {a b a' b' : D} {u : a ⟶ a'} {v : b ⟶ b'}
    {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {e d : x ⟶ y}
    {e' d' : x' ⟶ y'} (hv : Bicategory.IsEquivalence v) (he : SquareComm n m e e')
    (hd : SquareComm n m d d') (h : e' = d') : e = d := by
  obtain ⟨r, ⟨η⟩, -⟩ := hv
  refine eq_of_whiskerRight η.symm ((cancel_epi n.hom).1 ?_)
  subst h
  exact he.symm.trans hd

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  (K : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit) {A B C D A' B' C' D' : M}
  {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'} {k : D ⟶ D'} (hf : Bicategory.IsEquivalence f)
  (hg : Bicategory.IsEquivalence g)

include hf hg

/-- (HTA1) holds at four objects if it holds at equivalent ones. -/
theorem hta1_of_isEquivalence (hh : Bicategory.IsEquivalence h) (hk : Bicategory.IsEquivalence k)
    (e : K.hta1Left MB'.pentagonator A' B' C' D' = K.hta1Right MB.pentagonator A' B' C' D') :
    K.hta1Left MB'.pentagonator A B C D = K.hta1Right MB.pentagonator A B C D :=
  eq_of_squareComm (isEquivalence_pseudofunctor_map _ (isEquivalence_tensorHom _ hf
      (isEquivalence_tensorHom _ hg (isEquivalence_tensorHom _ hh hk))))
    (hta1Left_squareComm K.χ.hom K.ω K.ω_naturality MB'.pentagonator)
    (hta1Right_squareComm K.χ.hom K.ω K.ω_naturality MB.pentagonator) e

/-- (HTA2) holds at two objects if it holds at equivalent ones. -/
theorem hta2_of_isEquivalence
    (e : K.hta2Left MB'.twoUnitors A' B' = K.hta2Right MB.twoUnitors A' B') :
    K.hta2Left MB'.twoUnitors A B = K.hta2Right MB.twoUnitors A B :=
  eq_of_squareComm (isEquivalence_pseudofunctor_map _ (isEquivalence_tensorHom _ hf hg))
    (hta2Left_squareComm K.χ.hom K.ι.hom K.ω K.ω_naturality K.γ K.γ_naturality K.δ K.δ_naturality
      MB'.twoUnitors)
    (hta2Right_squareComm K.χ.hom MB.twoUnitors) e

end RefinedNotions.SegalForm
