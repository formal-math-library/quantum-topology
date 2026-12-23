import Canon.Lemmas.StringNet.ExtendedStateSpace
import Canon.Lemmas.StringNet.PuncturedSphere
import Canon.Lemmas.TensorCat.FreeFunctorFPdim

/-!
# The state space of a sphere with one embedded disc

For a fusion category over an algebraically closed field, the state space of the sphere with
one embedded disc coloured by an object `y` of the Drinfeld centre has the dimension of the sum,
over the classes `x` of simple objects, of the spaces of morphisms from the unit object to
`x ⊗ y ⊗ xᘁ`: the label of the loop around the disc is summed away by semisimplicity.

## Main results

* `StringNet.finrank_unit_hom_tensor_tensor_eq_sum`: the middle factor of a product of three
  objects may be decomposed into simple objects.
* `StringNet.finrank_extendedStateSpace_onePuncturedSphere`: the dimension of the state space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
  CategoryTheory.Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFusion k C]

/-- In a fusion category over an algebraically closed field, `dim Hom(1, A ⊗ Z ⊗ B*)` is the
sum over the classes `m` of simple objects of `dim Hom(1, A ⊗ m ⊗ B*)` times
`dim Hom(1, Z ⊗ m*)`. -/
theorem finrank_unit_hom_tensor_tensor_eq_sum [Fintype (SimpleClass C)] (A B Z : C) :
    Module.finrank k (𝟙_ C ⟶ A ⊗ Z ⊗ (Bᘁ : C)) =
      ∑ m : SimpleClass C, Module.finrank k (𝟙_ C ⟶ A ⊗ m.out ⊗ (Bᘁ : C)) *
        Module.finrank k (𝟙_ C ⟶ Z ⊗ ((m.out)ᘁ : C)) := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have h : ∀ W : C, Module.finrank k (𝟙_ C ⟶ A ⊗ W ⊗ (Bᘁ : C)) =
      Module.finrank k (((Aᘁ : C) ⊗ 𝟙_ C) ⊗ B ⟶ W) := fun W => by
    rw [← (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) A (Aᘁ : C) (W ⊗ (Bᘁ : C))).finrank_eq]
    exact (tensorRightHomLinearEquiv (k := k) ((Aᘁ : C) ⊗ 𝟙_ C) B (Bᘁ : C) W).finrank_eq.symm
  rw [h, finrank_hom_eq_sum_simpleClass k hsplit]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h, ← (tensorRightHomLinearEquiv (k := k) (𝟙_ C) m.out ((m.out)ᘁ : C) Z).finrank_eq]
  exact congrArg _ (Linear.homCongr k (λ_ m.out).symm (Iso.refl Z)).finrank_eq

variable [PivotalCategoryB C]

/-- The sphere with one embedded disc, coloured by `y`: the state space has the dimension of
`⊕ₓ Hom(1, x ⊗ y ⊗ x*)`, the sum over the classes of simple objects. -/
theorem finrank_extendedStateSpace_onePuncturedSphere [Fintype (SimpleClass C)]
    (y : Center C) :
    Module.finrank k (extendedStateSpace k C onePuncturedSphere onePuncturedSphereOrientation
        ⟨![0, 2], by decide⟩ ![none, some y]) =
      ∑ x : SimpleClass C, Module.finrank k (𝟙_ C ⟶ x.out ⊗ y.1 ⊗ ((x.out)ᘁ : C)) := by
  classical
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  rw [finrank_extendedStateSpace]
  have hl : ∀ l : Fin 2 → SimpleClass C,
      Module.finrank k (extendedLabelledStateSpace k onePuncturedSphere
          onePuncturedSphereOrientation ⟨![0, 2], by decide⟩ ![none, some y]
          fun e => (l e).out) =
        Module.finrank k (𝟙_ C ⟶ (l 0).out ⊗ (l 1).out ⊗ (((l 0).out)ᘁ : C)) *
          Module.finrank k (𝟙_ C ⟶ y.1 ⊗ (((l 1).out)ᘁ : C)) := by
    intro l
    rw [finrank_extendedLabelledStateSpace, Fin.prod_univ_two]
    show Module.finrank k (𝟙_ C ⟶ listObj (leg onePuncturedSphere onePuncturedSphereOrientation
          fun e => (l e).out) (walk onePuncturedSphere (![0, 2] 0))) *
        Module.finrank k (𝟙_ C ⟶ y.1 ⊗ listObj (leg onePuncturedSphere
          onePuncturedSphereOrientation fun e => (l e).out) (walk onePuncturedSphere (![0, 2] 1))) =
      _
    rw [walk_onePuncturedSphere, walk_onePuncturedSphere]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact (Linear.homCongr k (Iso.refl (𝟙_ C))
        (Iso.refl (l 0).out ⊗ᵢ (Iso.refl (l 1).out ⊗ᵢ ρ_ (((l 0).out)ᘁ : C)))).finrank_eq
    · exact (Linear.homCongr k (Iso.refl (𝟙_ C))
        (Iso.refl y.1 ⊗ᵢ ρ_ (((l 1).out)ᘁ : C))).finrank_eq
  simp only [hl]
  rw [← (finTwoArrowEquiv (SimpleClass C)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [finrank_unit_hom_tensor_tensor_eq_sum k x.out x.out y.1]
  refine Finset.sum_congr rfl fun u _ => ?_
  rfl

end StringNet
