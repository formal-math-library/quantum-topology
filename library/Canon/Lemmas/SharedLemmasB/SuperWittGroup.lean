import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup

/-!
# The super Witt group is the group of super Witt classes

The super Witt group `TensorCat.SuperWittGroup k` is given by generators and relations. The group
`TensorCat.SuperBraidedFusionCat.SuperClass k` consists of the braided fusion categories over
super vector spaces up to braided equivalence, with the tensor product over super vector spaces,
modulo the relative centres. For an algebraically closed field of characteristic zero in the
universe of the morphisms the two groups are isomorphic, and the isomorphism sends the class of a
category to its class.

## Main definitions

* `SharedLemmasB.superWittGroupEquiv`: the isomorphism.
-/

universe v

open TensorCat TensorCat.SuperBraidedFusionCat

namespace SharedLemmasB

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- The super Witt group given by generators and relations is the group of the classes of
categories modulo relative centres. -/
noncomputable def superWittGroupEquiv : SuperWittGroup.{v, v} k ≃* SuperClass k :=
  MulEquiv.ofBijective (superClassHom k)
    ⟨fun x y h => by
      obtain ⟨C, rfl⟩ := of_surjective x
      obtain ⟨D, rfl⟩ := of_surjective y
      rw [superClassHom_of, superClassHom_of, superClass_eq_iff] at h
      exact of_eq_of_iff.2 h,
    fun x => by
      obtain ⟨C, rfl⟩ := superClass_surjective x
      exact ⟨_, superClassHom_of C⟩⟩

variable {k}

/-- The isomorphism sends the class of a category in the super Witt group to its class modulo
relative centres. -/
@[simp]
theorem superWittGroupEquiv_of (C : SuperBraidedFusionCat.{v, v} k) :
    superWittGroupEquiv k (PresentedGroup.of C) = superClass C :=
  superClassHom_of C

/-- The isomorphism back sends the class of a category modulo relative centres to its class in the
super Witt group. -/
@[simp]
theorem superWittGroupEquiv_symm_superClass (C : SuperBraidedFusionCat.{v, v} k) :
    (superWittGroupEquiv k).symm (superClass C) = PresentedGroup.of C :=
  (superWittGroupEquiv k).symm_apply_eq.2 (superWittGroupEquiv_of C).symm

end SharedLemmasB
