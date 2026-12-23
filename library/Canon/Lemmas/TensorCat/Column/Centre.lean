import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Column.Dual
import Canon.Lemmas.TensorCat.DoubleCentralizer.Multifusion
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.Lemmas.TensorCat.UnitComponentSimple

/-!
# The centre of a connected multifusion category

Let `U` be a simple direct summand of the unit object of a multifusion category `C` over an
algebraically closed field, with idempotent `p`, and suppose that the column of `U` meets every
component of the unit object: for every component `𝟙_i` there is a nonzero object of `C_{ip}`.
Then the centre of `C` is braided equivalent to the centre of the fusion category `C_pp`: the
column is a module category on an object of which the endomorphisms of the unit object act
faithfully, and its dual category with the reversed tensor product is `C_pp`. So in
characteristic zero the centre of `C` is a fusion category with trivial Müger centre.

* `TensorCat.Column.exists_faithful_obj`: the object of the column;
* `TensorCat.Column.isBraidedEquivalent_center_diag`: the equivalence of centres;
* `TensorCat.Column.isFusion_center`, `TensorCat.Column.hasTrivialMugerCenter_center`: the
  consequences.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.Column

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsMultifusion k C] {U : C} (R : Retract U (𝟙_ C))
  (hR : ∀ c : UnitComponent C, ∃ X, componentSubcategory c.idem (R.r ≫ R.i) X ∧ ¬ IsZero X)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An endomorphism of the unit object followed by the idempotent of a component is a multiple
of this idempotent, as the component is simple. -/
theorem exists_comp_idem_eq_smul (c : UnitComponent C) (e : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ t : k, e ≫ c.idem = t • c.idem := by
  have := c.simple_obj k
  obtain ⟨t, ht⟩ := (IsLocallyFinite.bijective_algebraMap_end k c.obj).2 (c.ι ≫ e ≫ c.π)
  refine ⟨t, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one] at ht
  have h : c.π ≫ (c.ι ≫ e ≫ c.π) ≫ c.ι = t • c.idem := by
    rw [← ht, End.one_def, Linear.smul_comp, Category.id_comp, Linear.comp_smul, c.π_comp_ι]
  rw [Category.assoc, Category.assoc, c.π_comp_ι, ← Category.assoc, c.π_comp_ι, unit_end_comm,
    Category.assoc, c.idem_comp_idem] at h
  exact h

include hR k in
/-- Some object of the column is acted on faithfully by the endomorphisms of the unit object,
namely a direct sum of nonzero objects of the `C_{ip}`. -/
theorem exists_faithful_obj :
    ∃ m : Col R, ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ⊵ₗ m = 0 → e = 0 := by
  classical
  obtain ⟨n, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := C)
  choose X hX hX0 using fun a => hR (c a)
  have := isFiniteAbelian (R.r ≫ R.i) k
  have : HasFiniteBiproducts (Col R) := IsLocallyFinite.hasFiniteBiproducts k (Col R)
  let Y : Fin n → Col R := fun a => ⟨X a, (hX a).toColumn⟩
  refine ⟨⨁ Y, fun e he => ?_⟩
  have hY : ∀ a, e ⊵ₗ Y a = 0 := fun a => by
    rw [← Category.comp_id (e ⊵ₗ Y a), ← actionHomRight_id, ← biproduct.ι_π_self Y a,
      actionHomRight_comp, ← action_exchange_assoc, he, zero_comp, comp_zero]
  rw [← Category.comp_id e, ← hsum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨t, ht⟩ := exists_comp_idem_eq_smul k (c a) e
  have h1 : t • ((c a).idem ▷ X a) = 0 := by
    have h2 : e ▷ X a = 0 := congrArg (fun g => g.hom) (hY a)
    rw [← MonoidalLinear.smul_whiskerRight, ← ht, comp_whiskerRight, h2, zero_comp]
  rcases eq_or_ne t 0 with ht0 | ht0
  · rw [ht, ht0, zero_smul]
  · exfalso
    rw [(hX a).1, smul_eq_zero_iff_right ht0] at h1
    exact hX0 a (((IsZero.iff_id_eq_zero _).2 h1).of_iso (λ_ (X a)).symm)

include hR in
/-- **The centre of a connected multifusion category is the centre of a diagonal component.** -/
theorem isBraidedEquivalent_center_diag :
    IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter (Diag R)) := by
  have := isFiniteAbelian (R.r ≫ R.i) k
  have := isSemisimple (R.r ≫ R.i) k
  obtain ⟨m, hm⟩ := exists_faithful_obj k R hR
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C (Col R)
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k C (Col R)
  exact (DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop_of_faithful k C (Col R) m
    hm).trans (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
      (DrinfeldCenter.isInherited k _) (DrinfeldCenter.isInherited k _)
      (isTensorEquivalent_diag R k)).symm

variable [CharZero k] [Simple U]

include hR in
/-- In characteristic zero the centre of a connected multifusion category is a fusion
category. -/
theorem isFusion_center : IsFusion k (DrinfeldCenter C) := by
  have : IsFusion k (Diag R) := isFusion_component k R inferInstance
  have : IsFusion k (DrinfeldCenter (Diag R)) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  exact (isBraidedEquivalent_center_diag k R hR).isTensorEquivalent.symm.isFusion

omit [CharZero k] in
include hR k in
/-- The centre of a connected multifusion category has trivial Müger centre. -/
theorem hasTrivialMugerCenter_center : HasTrivialMugerCenter (DrinfeldCenter C) := by
  have hF : IsFusion k (Diag R) := isFusion_component k R inferInstance
  let _ : RigidCategory (Diag R) := IsMultitensor.rigidCategory k (Diag R)
  exact (isBraidedEquivalent_center_diag k R hR).hasTrivialMugerCenter_iff.2
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hF)

end TensorCat.Column
