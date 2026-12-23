import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# A spherical fusion category with a simple object of dimension `-1`

For a character `χ` of a group `G`, the pivotal structure of `TensorCat.VecG k ω` twisted by `χ`
gives the one-dimensional object of degree `g` the dimension `(χ g)⁻¹`.  For the group with two
elements and its sign character this is a spherical fusion category with two classes of simple
objects, the class of the unit object and a class of dimension `-1`: the sum of the dimensions
of the classes is `0`, the sum of their squares is `2`.  It separates formulas in the dimensions
of the simple objects that agree whenever all dimensions are `1`.

## Main statements

* `TensorCat.VecG.scalarDim_characterPivotal_out`: the dimensions for the pivotal structure
  twisted by a character.
* `TensorCat.VecG.exists_sphericalFusion_scalarDim_eq_neg_one`: a spherical fusion category
  with two classes of simple objects, of dimensions `1` and `-1`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- For the pivotal structure twisted by the character `χ`, the chosen representative of the
class of simple objects of degree `g` has dimension `(χ g)⁻¹`. -/
theorem scalarDim_characterPivotal_out (χ : G →* kˣ) (g : G) :
    @PivotalCategoryB.scalarDim (VecG k ω) _ _ _ k _ _ _ (characterPivotal χ)
      (simpleClassEquiv k ω g).out = (((χ g)⁻¹ : kˣ) : k) := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  refine (@PivotalCategoryB.scalarDim_eq_of_iso k _ (VecG k ω) _ _ _ (characterPivotal χ) _ _
    _ _ e).trans ?_
  exact (congrArg (endScalar k) (characterPivotal_leftTrace_id_single χ g)).trans
    (endScalar_smul_id k (id_unit_ne_zero ω) _)

variable (k) in
/-- **A spherical fusion category with a simple object of dimension `-1`.**  Over every field
there is a spherical fusion category with exactly two classes of simple objects: the class of
the unit object, of dimension `1`, and a class of dimension `-1`. -/
theorem exists_sphericalFusion_scalarDim_eq_neg_one :
    ∃ (C : Type 1) (_ : Category.{u} C) (_ : Preadditive C) (_ : Linear k C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear k C)
      (_ : RigidCategory C) (_ : PivotalCategoryB C) (_ : IsSpherical C) (_ : IsFusion k C)
      (a b : SimpleClass C), a ≠ b ∧ (∀ i, i = a ∨ i = b) ∧ Nonempty (a.out ≅ 𝟙_ C) ∧
        PivotalCategoryB.scalarDim k a.out = 1 ∧ PivotalCategoryB.scalarDim k b.out = -1 := by
  let χ : ℤˣ →* kˣ := Units.map (Int.castRingHom k).toMonoidHom
  have hχ : ∀ g : ℤˣ, χ g * χ g = 1 := fun g => by
    rw [← map_mul, Int.units_mul_self, map_one]
  let ω : mulCocycles₃ ℤˣ kˣ := 1
  refine ⟨VecG k ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, characterPivotal χ,
    isSpherical_characterPivotal_of_sq_eq_one χ hχ, inferInstance,
    simpleClassEquiv k ω 1, simpleClassEquiv k ω (-1), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => absurd ((simpleClassEquiv k ω).injective h) (by decide)
  · intro i
    obtain ⟨g, rfl⟩ := (simpleClassEquiv k ω).surjective i
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω (1 : ℤˣ)
    obtain ⟨e'⟩ := nonempty_unit_iso_single (k := k) (ω := ω)
    exact ⟨e ≪≫ e'.symm⟩
  · rw [scalarDim_characterPivotal_out, map_one, inv_one, Units.val_one]
  · rw [scalarDim_characterPivotal_out]
    simp [χ]

end VecG

end TensorCat
