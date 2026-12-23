import Canon.Lemmas.CategoryTheory.KaroubiPivotal
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.AdditiveSpherical

/-!
# The Karoubi envelope of a spherical category

The Karoubi envelope of a pivotal category is pivotal: the right dual of `(X, p)` is `(Xᘁ, pᘁ)`,
and the pairings of the pivotal structure are cut down by the idempotents.  The two traces of an
endomorphism of the envelope are those of the underlying endomorphism, so that the envelope of a
spherical category is spherical, and the envelope of an additive spherical category over a field
is additive spherical over this field.

* `Idempotents.Karoubi.pivotalCategory`: the pivotal structure. It is a definition and not an
  instance, as the monoidal structure of the envelope.
* `Idempotents.Karoubi.leftTrace_f`, `Idempotents.Karoubi.rightTrace_f`: the traces.
* `Idempotents.Karoubi.isAdditiveSpherical`: the envelope of an additive spherical category.
* `Idempotents.Karoubi.forall_leftTrace_comp_eq_zero_iff`: a morphism of the envelope pairs to
  zero with every morphism in the opposite direction exactly when the underlying morphism does.
-/

universe w v u

namespace CategoryTheory.Idempotents.Karoubi

open MonoidalCategory

attribute [local instance] monoidalCategory rightRigidCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The Karoubi envelope of a pivotal category is pivotal, by the pairings of the pivotal
structure cut down by the idempotents. -/
@[instance_reducible]
noncomputable def pivotalCategory : PivotalCategoryB (Karoubi C) :=
  pivotalOfMatesAgree PivotalCategoryB.leftDualPairing PivotalCategoryB.matesAgree fun X Y =>
    let _ := PivotalCategoryB.leftDualPairing (C := C)
    CenterInduction.matesAgree_id_symm (PivotalCategoryB.matesAgree_id_tensor_rightDual X Y)

attribute [local instance] pivotalCategory

/-- The left trace of an endomorphism of the Karoubi envelope is the left trace of the underlying
endomorphism. -/
theorem leftTrace_f {P : Karoubi C} (f : P ⟶ P) :
    (PivotalCategoryB.leftTrace f).f = PivotalCategoryB.leftTrace f.f :=
  (leftTrace_pivotalOfMatesAgree_f _ _ _ f).trans (PivotalCategoryB.leftTrace_eq f.f).symm

/-- The right trace of an endomorphism of the Karoubi envelope is the right trace of the
underlying endomorphism. -/
theorem rightTrace_f {P : Karoubi C} (f : P ⟶ P) :
    (PivotalCategoryB.rightTrace f).f = PivotalCategoryB.rightTrace f.f :=
  (rightTrace_pivotalOfMatesAgree_f _ _ _ f).trans (PivotalCategoryB.rightTrace_eq f.f).symm

/-- The Karoubi envelope of a spherical category is spherical. -/
theorem isSpherical [IsSpherical C] : IsSpherical (Karoubi C) where
  leftTrace_eq_rightTrace f := Hom.ext <| by
    rw [leftTrace_f, rightTrace_f, IsSpherical.leftTrace_eq_rightTrace]

variable [Preadditive C]

/-- A morphism of the Karoubi envelope pairs to zero with every morphism in the opposite
direction exactly when the underlying morphism does. -/
theorem forall_leftTrace_comp_eq_zero_iff {P Q : Karoubi C} (f : P ⟶ Q) :
    (∀ g : Q ⟶ P, PivotalCategoryB.leftTrace (f ≫ g) = 0) ↔
      ∀ g : Q.X ⟶ P.X, PivotalCategoryB.leftTrace (f.f ≫ g) = 0 := by
  refine ⟨fun h g => ?_, fun h g => Hom.ext ((leftTrace_f _).trans (h g.f))⟩
  have h1 := (leftTrace_f _).symm.trans (congrArg Hom.f
    (h ⟨Q.p ≫ g ≫ P.p, by simp only [Category.assoc, P.idem, Q.idem_assoc]⟩))
  rw [comp_f] at h1
  have h2 : f.f ≫ Q.p ≫ g ≫ P.p = (f.f ≫ g) ≫ P.p := by
    rw [← Category.assoc, comp_p, Category.assoc]
  rw [h2, PivotalCategoryB.leftTrace_comp_comm, ← Category.assoc, p_comp] at h1
  exact h1

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The Karoubi envelope of an additive spherical category over `k` is additive spherical over
`k`. -/
theorem isAdditiveSpherical [hC : IsAdditiveSpherical k C] :
    let _ : Linear k (Karoubi C) := linear k
    let _ : MonoidalLinear k (Karoubi C) := monoidalLinear k
    IsAdditiveSpherical k (Karoubi C) := by
  intro _ _
  have := isSpherical (C := C)
  refine { algebraMap_bijective := ⟨fun a b hab => ?_, fun f => ?_⟩, finite_hom := fun P Q => ?_ }
  · exact hC.algebraMap_bijective.1 (congrArg Hom.f hab)
  · obtain ⟨a, ha⟩ := hC.algebraMap_bijective.2 f.f
    exact ⟨a, Hom.ext ha⟩
  · have := hC.finite_hom P.X Q.X
    exact Module.Finite.of_injective
      ({ toFun := Hom.f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (P ⟶ Q) →ₗ[k] (P.X ⟶ Q.X)) fun _ _ => Hom.ext

end CategoryTheory.Idempotents.Karoubi
