/-
From finite braid group images on the centralising object to scalars on the object.
-/
import Canon.Lemmas.BraidRep.TensorProduct
import Canon.Lemmas.PropertyF.Basic
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.ScalarAction
import Canon.Lemmas.TensorCat.TensorFactorScalar
import Mathlib.GroupTheory.Index

/-!
# From finite braid group images on `hat χ X` to scalars on `X`

Let `X` be a nonzero object of a braided fusion category `C` over an algebraically closed field
and `χ` a character of `ℤˣ`.  The object `TensorCat.hat χ X` of the centre of the category of
objects of `C` with an action of `ℤˣ` is the tensor product of two objects that centralise each
other: `X` with the action through `χ` and the braiding as half-braiding, and `X` with the
trivial action and the inverse braiding as half-braiding.  The braid group therefore acts on the
tensor powers of `hat χ X` by the tensor product of its actions on the tensor powers of the two
factors, and a braid in the kernel acts on each factor by a scalar.

## Main results

* `BraidRep.map_rep_hom`: a braided functor carries the action of a braid on `X^{⊗n}` to its
  action on `(F X)^{⊗n}`, conjugated by the comparison isomorphism.
* `TensorCat.not_isZero_tensorPow_of_isFusion`: the tensor powers of a nonzero object of a
  fusion category are not zero.
* `TensorCat.exists_finiteIndex_smul_of_finite_range_hat`: if the braid group `B_n` has finite
  image on the `n`-th tensor power of `hat χ X`, a subgroup of finite index of `B_n` acts on
  `X^{⊗n}` by scalars.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- A braided functor carries the action of a braid on `X^{⊗n}` to its action on
`(F X)^{⊗n}`, conjugated by the comparison isomorphism. -/
theorem map_rep_hom (F : C ⥤ D) [F.Braided] (X : C) (n : ℕ) (b : Braid.BraidGroup n) :
    F.map (rep X n b).hom =
      (tensorPowIso F X n).inv ≫ (rep (F.obj X) n b).hom ≫ (tensorPowIso F X n).hom := by
  rw [← mapAutTensorPow_rep F X n b, mapAutTensorPow_hom]
  simp

end BraidRep

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

omit [IsAlgClosed k] [BraidedCategory C] in
include k in
/-- In a fusion category the tensor powers of a nonzero object are not zero. -/
theorem not_isZero_tensorPow_of_isFusion {X : C} (hX : ¬ Limits.IsZero X) :
    ∀ n : ℕ, ¬ Limits.IsZero (BraidRep.tensorPow X n)
  | 0 => by
    have : Simple (𝟙_ C) := IsFusion.simple_unit k C
    exact Simple.not_isZero (𝟙_ C)
  | n + 1 => not_isZero_tensor_of_isFusion k hX (not_isZero_tensorPow_of_isFusion hX n)

/-- If the braid group `B_n` has finite image on the `n`-th tensor power of `hat χ X`, a
subgroup of finite index of `B_n` acts on `X^{⊗n}` by scalars: the kernel of the action on the
tensor power of `hat χ X`. -/
theorem exists_finiteIndex_smul_of_finite_range_hat (χ : ℤˣ →* k) (X : C)
    (hX : ¬ Limits.IsZero X) (n : ℕ) (hfin : (Set.range (BraidRep.rep (hat χ X) n)).Finite) :
    ∃ K : Subgroup (Braid.BraidGroup n), K.FiniteIndex ∧
      ∀ b ∈ K, ∃ c : k, (BraidRep.rep X n b).hom = c • 𝟙 (BraidRep.tensorPow X n) := by
  have hfin' : Finite (BraidRep.rep (hat χ X) n).range := hfin
  refine ⟨(BraidRep.rep (hat χ X) n).ker, Subgroup.finiteIndex_ker _, fun b hb => ?_⟩
  -- the two factors of `hat χ X` in the centre of `Action C ℤˣ`
  let S : Action C ℤˣ := scalarAction χ X
  let U : Center (Action C ℤˣ) := (Center.ofBraided (Action C ℤˣ)).obj S
  let V : Center (Action C ℤˣ) := Center.ofBraidedRev (⟨X, 1⟩ : Action C ℤˣ)
  -- the forgetful functor to `C`
  let Φ : Center (Action C ℤˣ) ⥤ C := Center.forget (Action C ℤˣ) ⋙ Action.forget C ℤˣ
  -- on the kernel the tensor product of the two actions is the identity
  have hb1 : (BraidRep.rep (U ⊗ V) n b).hom = 𝟙 _ := by
    have h1 : BraidRep.rep (U ⊗ V) n b = 1 := hb
    rw [h1]
    rfl
  have key := BraidRep.rep_tensor_of_monodromy_eq_id U V (hat_monodromy χ X) n b
  rw [hb1, Category.id_comp] at key
  have key' : (BraidRep.rep U n b).hom ⊗ₘ (BraidRep.rep V n b).hom = 𝟙 _ := by
    have := congrArg (fun f => (BraidRep.tensorPowTensorIso U V n).inv ≫ f) key
    simpa using this.symm
  have htens : Φ.map (BraidRep.rep U n b).hom ⊗ₘ Φ.map (BraidRep.rep V n b).hom = 𝟙 _ :=
    congrArg (fun f => Φ.map f) key'
  -- the underlying object of the tensor power of `V` is not zero
  have hW : 𝟙 (Φ.obj (BraidRep.tensorPow V n)) ≠ 0 := by
    intro h0
    have hz : Limits.IsZero (Φ.obj (BraidRep.tensorPow V n)) :=
      (Limits.IsZero.iff_id_eq_zero _).mpr h0
    exact not_isZero_tensorPow_of_isFusion (k := k) hX n
      (hz.of_iso (BraidRep.tensorPowIso Φ V n))
  obtain ⟨c, hc⟩ := exists_smul_of_tensorHom_eq_id (k := k) hW _ _ htens
  refine ⟨c, ?_⟩
  -- transport along the braided functors `Center.ofBraided` and `Action.forget`
  let _ := PropertyF.ofBraidedBraided (Action C ℤˣ)
  have h₁ := congrArg (fun f => Φ.map f)
    (BraidRep.map_rep_hom (Center.ofBraided (Action C ℤˣ)) S n b)
  have h₂ := BraidRep.map_rep_hom (Action.forget C ℤˣ) S n b
  have h₃ : (Action.forget C ℤˣ).map (BraidRep.rep S n b).hom = c • 𝟙 _ := by
    refine h₁.trans ?_
    change Φ.map (_ ≫ (BraidRep.rep U n b).hom ≫ _) = _
    rw [Φ.map_comp, Φ.map_comp, hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      ← Φ.map_comp, Iso.inv_hom_id, Φ.map_id]
    rfl
  rw [h₃] at h₂
  have h₄ := congrArg (fun f => (BraidRep.tensorPowIso (Action.forget C ℤˣ) S n).hom ≫ f ≫
    (BraidRep.tensorPowIso (Action.forget C ℤˣ) S n).inv) h₂
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h₄
  exact h₄.symm

end TensorCat
