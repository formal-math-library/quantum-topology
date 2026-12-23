import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightTensor
import Canon.MainEquivalence.RightInvariants
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Highest parts of graded representations

Let `ψ` be a one-parameter group of an affine group `G`. In a representation of `G × 𝔾ₘ` the part of
degree `w` is a representation of `G`. If all its weights under `ψ` are at most `w`, for all `w`, the
highest part is the sum of the parts of degree `w` and weight `w`. It is a representation of each
subgroup that commutes with `ψ`.

## Main definitions

* `MainEquivalence.levelRepresentations ψ`: the graded representations with these bounds.
* `MainEquivalence.HighestPart ψ j`: their highest parts, as a monoidal functor.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (ψ : H →ₐc[k] AddMonoidAlgebra k ℤ)

/-- The one-parameter group of the pairs `(ψ t, t⁻¹)`. -/
def levelCocharacter : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k ℤ :=
  graphHom ψ ⟨.single 1 1, AddMonoidAlgebra.isGroupLikeElem_single_one 1⟩

/-- The graded representations whose part of degree `w` has weights at most `w` under the
one-parameter group `ψ`. -/
def levelRepresentations : ObjectProperty (FDComod.{u, u} k (H ⊗[k] AddMonoidAlgebra k ℤ)) :=
  fun V => ∀ n, 0 < n → weightSpace (levelCocharacter ψ) V n = ⊥

instance : (levelRepresentations ψ).IsMonoidal where
  prop_unit n hn := by
    refine (Submodule.eq_bot_iff _).2 fun (v : k) hv => ?_
    have h : v ⊗ₜ[k] levelCocharacter ψ 1 = v ⊗ₜ[k] AddMonoidAlgebra.single n 1 := hv
    have h' := congrArg (fun t => (TensorProduct.lid k _ t).coeff n) h
    rw [map_one] at h'
    have h₁ : (1 : AddMonoidAlgebra k ℤ).coeff n = 0 := Finsupp.single_eq_of_ne hn.ne'
    simpa [h₁] using h'.symm
  prop_tensor V W hV hW n hn := by
    by_contra h
    obtain ⟨a, b, ha, hb, rfl⟩ := SatakeCategory.exists_add_eq_of_weightSpace_tensorObj _ h
    have ha' : a ≤ 0 := not_lt.1 fun h => ha (hV a h)
    have hb' : b ≤ 0 := not_lt.1 fun h => hb (hW b h)
    omega

variable {L : Type u} [CommRing L] [HopfAlgebra k L] (j : H →ₐc[k] L)

/-- The highest parts of graded representations, the sums of the parts of degree `w` and weight `w`,
as representations of a group with a map `j` to `G` that commutes with `ψ`. -/
structure HighestPart where
  /-- The functor. -/
  functor : (levelRepresentations ψ).FullSubcategory ⥤ FDComod.{u, u} k L
  braided : functor.Braided
  /-- The inclusion of the highest part. -/
  incl : functor ⟶ (levelRepresentations ψ).ι ⋙ corestrict (graphHom j 1).toCoalgHom
  isMonoidal : NatTrans.IsMonoidal incl
  injective (V) : Function.Injective (Hom.toLinearMap (incl.app V))
  range_eq (V) : LinearMap.range (Hom.toLinearMap (incl.app V)) =
    weightSpace (levelCocharacter ψ) V.obj 0

instance (P : HighestPart ψ j) : P.functor.Braided := P.braided

instance (P : HighestPart ψ j) : NatTrans.IsMonoidal P.incl := P.isMonoidal

end MainEquivalence

end
