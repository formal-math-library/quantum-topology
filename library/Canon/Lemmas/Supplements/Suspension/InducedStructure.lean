import Canon.Lemmas.FurtherNotions.DeloopingExtension
import Canon.TensorCat.Suspension.Basic

/-!
# The induced monoidal structure is unique

Let `B` be a braided fusion category over an algebraically closed field of characteristic zero. The
monoidal structure that the delooping of `B` induces on the module categories of `B` is determined
by the two data of `HigherFusion.DeloopingExtension`: the identity is monoidal from one such
structure to any other, and carries the one extension of the delooping to the other.

## Main results

* `Supplements.DeloopingExtension.exists_monoidalTransformation`: uniqueness, over the inclusion
  of the delooping.
* `HigherFusion.DeloopingExtension.exists_toPseudofunctor_eq_id`: the identity is monoidal.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion
open scoped Pseudofunctor.StrongTrans

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]
  {M M' : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}

/-- **The induced structure is unique**: between two structures that extend the delooping the
identity is a monoidal homomorphism `L`, the second extension is the first followed by `L`, and
their equivalence over the inclusion is a monoidal transformation. -/
theorem Supplements.DeloopingExtension.exists_monoidalTransformation (d : DeloopingExtension M)
    (d' : DeloopingExtension M') :
    ∃ (L : MonoidalHomomorphism M M') (hL : L.toPseudofunctor = Pseudofunctor.id _)
      (θ : MonoidalTransformation d'.extension (FurtherNotions.compHomomorphism d.extension L)),
      θ.toStrongTrans = d'.extensionIso.hom ≫ d.extensionIso.inv ≫ eqToHom
        ((congrArg d.extension.toPseudofunctor.comp hL).trans (Pseudofunctor.comp_id _)).symm :=
  @FurtherNotions.exists_over_inclusion.{w, v, u} k _ B _ _ _ _ (reverseBraiding B) _ _ _ M M' _ _
    d.extension d.extensionIso d'.extension d'.extensionIso

/-- The identity is monoidal from a structure that extends the delooping to every structure for
which the inclusion of the delooping is monoidal. -/
theorem HigherFusion.DeloopingExtension.exists_toPseudofunctor_eq_id (d : DeloopingExtension M)
    (extension' : MonoidalHomomorphism (braidedDelooping B) M')
    (extensionIso' : Bicategory.Equivalence extension'.toPseudofunctor
      (FurtherTheory.onSingleObj (FurtherTheory.deloopingInclusion k Bᴹᵒᵖ))) :
    ∃ L : MonoidalHomomorphism M M', L.toPseudofunctor = Pseudofunctor.id _ :=
  have ⟨L, hL, _⟩ := Supplements.DeloopingExtension.exists_monoidalTransformation.{w, v, u} d
    ⟨extension', extensionIso'⟩
  ⟨L, hL⟩
