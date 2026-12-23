import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.DrinfeldCenter.Rigid
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# An equivalence that carries objects to their duals

Passing to the dual is contravariant. A fusion category is semisimple, so there is also a covariant
linear equivalence of it with itself that carries every object to an object isomorphic to its dual:
it permutes the simple objects.

## Main results

* `RefinedNotions.StringNet.exists_dualEquivalence`: this equivalence.
* `RefinedNotions.StringNet.exists_centreDualEquivalence`: the case of the Drinfeld centre.
-/

namespace RefinedNotions.StringNet

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple TensorCat

universe w v u

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] (Z : Type u) [Category.{v} Z] [Preadditive Z]
  [Linear k Z] [MonoidalCategory Z] [RightRigidCategory Z] [IsFusion k Z]

/-- **An equivalence that carries objects to their duals**: a fusion category has a linear
equivalence with itself that carries every object to an object isomorphic to its right dual. -/
theorem exists_dualEquivalence : ∃ (F : Z ≌ Z) (_ : F.functor.Additive) (_ : F.functor.Linear k),
    ∀ Y : Z, Nonempty (F.functor.obj Y ≅ (Yᘁ : Z)) := by
  have := IsLocallyFinite.hasKernels k Z
  have := IsLocallyFinite.hasFiniteBiproducts k Z
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Z)
  let X : SimpleClass Z → Z := fun a => a.out
  let X' : SimpleClass Z → Z := fun a => (SimpleClass.dual k a).out
  have o : HomOrthogonal X := SimpleClass.homOrthogonal_out
  have o' : HomOrthogonal X' :=
    (SimpleClass.homOrthogonal_out (C := Z)).comp_of_injective
      (SimpleClass.dual_involutive k).injective
  have hX : ∀ a, Function.Bijective (algebraMap k (End (X a))) := fun a =>
    IsLocallyFinite.bijective_algebraMap_end k a.out
  have hX' : ∀ a, Function.Bijective (algebraMap k (End (X' a))) := fun a =>
    IsLocallyFinite.bijective_algebraMap_end k (SimpleClass.dual k a).out
  have d : ∀ Y : Z, Nonempty (Decomposition X Y) := nonempty_decomposition_out k
  have d' : ∀ Y : Z, Nonempty (Decomposition X' Y) := fun Y => by
    obtain ⟨e⟩ := nonempty_decomposition_out k Y
    exact ⟨e.mapIso (SimpleClass.dual k) fun b =>
      eqToIso (congrArg SimpleClass.out (SimpleClass.dual_dual k b).symm)⟩
  obtain ⟨F, hA, hL, hF⟩ := exists_equivalence_of_families o hX X' o' hX' d d'
  refine ⟨F, hA, hL, fun Y => ?_⟩
  obtain ⟨D⟩ := d Y
  have e : ∀ a, Nonempty (F.functor.obj (X a) ≅ ((X a)ᘁ : Z)) := fun a => by
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
    exact ⟨(hF a).some ≪≫ rightDualIso p inferInstance⟩
  let e : ∀ a, F.functor.obj (X a) ≅ ((X a)ᘁ : Z) := fun a => (e a).some
  let m : ∀ A B : Z, (A ⟶ B) →+ ((Bᘁ : Z) ⟶ Aᘁ) := fun _ _ =>
    AddMonoidHom.mk' (fun f => fᘁ) rightAdjointMate_add
  have h0 : ∀ {A B : Z}, ((0 : A ⟶ B)ᘁ) = 0 := fun {A B} => (m A B).map_zero
  refine ⟨⟨∑ j, F.functor.map (D.π j) ≫ (e (D.idx j)).hom ≫ (D.π j)ᘁ,
    ∑ j, (D.ι j)ᘁ ≫ (e (D.idx j)).inv ≫ F.functor.map (D.ι j), ?_, ?_⟩⟩
  · rw [Preadditive.sum_comp, ← F.functor.map_id, ← D.total, Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · rw [Category.assoc, Category.assoc, ← comp_rightAdjointMate_assoc, D.ι_π, rightAdjointMate_id,
        Category.id_comp, Iso.hom_inv_id_assoc, Functor.map_comp]
    · rw [Category.assoc, Category.assoc, ← comp_rightAdjointMate_assoc, D.ι_π_ne j i hj, h0,
        zero_comp, comp_zero, comp_zero]
  · rw [Preadditive.sum_comp, ← rightAdjointMate_id, ← D.total]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum (m Y Y) _ _).symm
    rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, D.ι_π, F.functor.map_id,
        Category.id_comp, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate]
      rfl
    · rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, D.ι_π_ne i j hj.symm,
        Functor.map_zero, zero_comp, comp_zero, comp_zero]

end Fusion

section Centre

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFusion k C]

include k in
/-- The Drinfeld centre of a fusion category has an equivalence with itself that carries every
object to an object isomorphic to its dual. -/
theorem exists_centreDualEquivalence : ∃ F : DrinfeldCenter C ≌ DrinfeldCenter C,
    ∀ Y : DrinfeldCenter C, Nonempty (F.functor.obj Y ≅ (Yᘁ : DrinfeldCenter C)) := by
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero k (C := C)
  obtain ⟨F, -, -, hF⟩ := exists_dualEquivalence k (DrinfeldCenter C)
  exact ⟨F, hF⟩

end Centre

end RefinedNotions.StringNet
