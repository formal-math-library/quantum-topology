/-
The braiding and the twist of the R-matrix on the tensor products of tilting modules of quantum
`sl₂`.
-/
import Canon.Lemmas.Tilting.TwistBalanced
import Canon.Lemmas.Tilting.RankOneTwist
import Canon.Tilting.QuantumGroupCategory
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.RootSystem.RankOneWord
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided category of tilting modules of quantum `sl₂`

For the Cartan datum of type `A₁` and a unit `s` of a field of characteristic zero, the braidings
of the R-matrix along the one-letter word make the category of tensor products of tilting
modules of the restricted quantum group at `q = s ^ 2` a braided monoidal category, at every `s`,
and the twists of the R-matrix form an automorphism of its identity functor.

* `Tilting.quantumGroupCategory.isTypeOne_of_tilting`: the tensor products of tilting modules
  are of type 1, for every Cartan datum.
* `QuantumGroup.CartanDatum.eq_singleton_of_isLongestWord`: in rank one the one-letter word is
  the only reduced word of the longest element of the Weyl group.
* `Tilting.quantumGroupCategory.rankOneBraidedCategory`: the braided structure of the R-matrix.
* `Tilting.quantumGroupCategory.rankOneTwist`: the twist of the R-matrix.
-/

universe v u

namespace QuantumGroup.CartanDatum

/-- In rank one the one-letter word is the only reduced word of the longest element of the Weyl
group. -/
theorem eq_singleton_of_isLongestWord {I : Type*} [Unique I] (C : CartanDatum I) {w : List I}
    (hw : C.IsLongestWord w) : w = [default] := by
  match w, hw with
  | [], hw => exact absurd hw C.not_isLongestWord_nil
  | [i], _ => rw [Unique.eq_default i]
  | i :: j :: w, hw =>
    obtain rfl : i = j := Subsingleton.elim _ _
    exact absurd hw (C.not_isLongestWord_cons_cons_self i w)

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct

/-- The tensor products of tilting modules of the restricted quantum group are of type 1. -/
theorem quantumGroupCategory.isTypeOne_of_tilting {I : Type v} (C : CartanDatum I) {k : Type u}
    [Field k] [Algebra ℚ k] (ζ : kˣ)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : quantumGroupCategory.tilting C ζ M) : RestrictedUq.IsTypeOne M.ρ :=
  hM (fun N => RestrictedUq.IsTypeOne N.ρ)
    { prop_unit := isTypeOne_trivialRep C k ζ
      prop_tensor := fun _ _ h₁ h₂ => RestrictedUq.isTypeOne_tensorRep h₁ h₂ }
    fun _ h => h.1

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)

/-- The braiding of the R-matrix of two tensor products of tilting modules of quantum `sl₂` at
`q = s ^ 2`, an isomorphism of modules `X ⊗ Y ≅ Y ⊗ X`. -/
noncomputable def quantumGroupCategory.rankOneBraiding
    (X Y : (quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).FullSubcategory) : X ⊗ Y ≅ Y ⊗ X :=
  ObjectProperty.isoMk _ (RestrictedUq.braidingIsoTypeAOne s
    (quantumGroupCategory.isTypeOne_of_tilting _ _ X.property)
    (quantumGroupCategory.isTypeOne_of_tilting _ _ Y.property))

/-- The braided monoidal category of the tensor products of tilting modules of quantum `sl₂`
at `q = s ^ 2`, for every unit `s` of a field of characteristic zero: the braiding of `X` and
`Y` is the action of the R-matrix on `X ⊗ Y`, along the one-letter word, followed by the
exchange of the factors.  It is the braided structure of the R-matrix on a class of modules of
type 1, `RestrictedUq.braidedCategoryTypeAOne`, for the tensor products of tilting modules. -/
@[instance_reducible]
noncomputable def quantumGroupCategory.rankOneBraidedCategory :
    BraidedCategory (quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).FullSubcategory :=
  RestrictedUq.braidedCategoryTypeAOne s _
    fun _ h => quantumGroupCategory.isTypeOne_of_tilting _ _ h

/-- The twist of the R-matrix on the tensor products of tilting modules of quantum `sl₂` at
`q = s ^ 2`: the automorphism of the identity functor whose component at `X` is the twist of the
module `X` along the one-letter word. -/
noncomputable def quantumGroupCategory.rankOneTwist :
    𝟭 (quantumGroupCategory.tilting (CartanDatum.typeA 1)
        (s ^ (CartanDatum.typeA 1).index)).FullSubcategory ≅
      𝟭 (quantumGroupCategory.tilting (CartanDatum.typeA 1)
        (s ^ (CartanDatum.typeA 1).index)).FullSubcategory :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (Hopf.FDRep.isoOfLinearEquiv (M := X.obj) (N := X.obj)
      (LinearEquiv.ofBijective (RestrictedUq.twist (CartanDatum.typeA 1) s X.obj.ρ [0])
        (RestrictedUq.bijective_twist_typeA_one s
          (quantumGroupCategory.isTypeOne_of_tilting _ _ X.property)))
      (RestrictedUq.isRepHom_twist_typeA_one s
        (quantumGroupCategory.isTypeOne_of_tilting _ _ X.property))))
    fun {X Y} f => ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext
      (RestrictedUq.twist_typeA_one_naturality s
        (quantumGroupCategory.isTypeOne_of_tilting _ _ X.property)
        (quantumGroupCategory.isTypeOne_of_tilting _ _ Y.property) f.hom.2).symm)

end Tilting
