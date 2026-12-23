import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite groups of natural endomorphisms of the identity

Let a finite group act on all objects of a category that is linear over a field of characteristic
zero, compatibly with all morphisms. If idempotents split, every object has a greatest summand on
which the group acts trivially, and one on which it acts by a given character.

## Main definitions

* `SatakeTheory.MainEquivalence.restrictCentre`: natural endomorphisms of the identity restrict to
  full subcategories.
* `SatakeTheory.MainEquivalence.fixedPart`: the summand on which the group acts trivially.
* `SatakeTheory.MainEquivalence.isotypicPart`: the summand on which it acts by a character.
-/

noncomputable section

universe v v' u u'

open CategoryTheory
open scoped IsMulCommutative

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- The centre of a category acts on its full subcategories. -/
def restrictCentre (F : C ⥤ D) [F.Full] [F.Faithful] : CatCenter D →* CatCenter C where
  toFun β :=
    { app := fun X => F.preimage (β.app (F.obj X))
      naturality := fun X Y f => F.map_injective (by simpa using β.naturality (F.map f)) }
  map_one' := NatTrans.ext (funext fun X => F.map_injective (by simp))
  map_mul' β γ := NatTrans.ext (funext fun X => F.map_injective
    ((F.map_preimage _).trans (((congrArg₂ (· ≫ ·) (F.map_preimage (γ.app (F.obj X)))
      (F.map_preimage (β.app (F.obj X)))).symm).trans (F.map_comp _ _).symm)))

/-- The restriction of an element of the centre is its value in the larger category. -/
@[simp]
theorem map_restrictCentre_app (F : C ⥤ D) [F.Full] [F.Faithful] (β : CatCenter D) (X : C) :
    F.map ((restrictCentre F β).app X) = β.app (F.obj X) :=
  F.map_preimage _

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] {F : Type*} [Group F]

/-- The average of a finite group that acts on all objects. -/
def centreAverage (ρ : F →* CatCenter C) : CatCenter C :=
  Linear.toCatCenter k C (Nat.card F : k)⁻¹ * ∑ᶠ z, ρ z

variable {k} in
/-- The product of an action with the inverse of a character. -/
def twistAction (ρ : F →* CatCenter C) (α : F →* kˣ) : F →* CatCenter C where
  toFun z := Linear.toCatCenter k C (α z)⁻¹ * ρ z
  map_one' := by simp
  map_mul' z w := by
    rw [map_mul, map_mul, Units.val_mul, mul_inv, map_mul]
    exact mul_mul_mul_comm _ _ _ _

variable {k} in
/-- The twisted action on an object. -/
theorem twistAction_app (ρ : F →* CatCenter C) (α : F →* kˣ) (z : F) (N : C) :
    (twistAction ρ α z).app N = (α z : k)⁻¹ • (ρ z).app N := by
  simp [twistAction]

variable [Finite F] (ρ : F →* CatCenter C)

theorem centreAverage_mul (z : F) : centreAverage k ρ * ρ z = centreAverage k ρ := by
  have := Fintype.ofFinite F
  rw [centreAverage, finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul]
  simp_rw [← map_mul]
  rw [Fintype.sum_equiv (Equiv.mulRight z) (fun w => ρ (w * z)) ρ fun _ => rfl]

variable [CharZero k]

theorem centreAverage_mul_self : centreAverage k ρ * centreAverage k ρ = centreAverage k ρ := by
  have := Fintype.ofFinite F
  have hn : (Nat.card F : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h : centreAverage k ρ * ∑ᶠ z, ρ z =
      Linear.toCatCenter k C (Nat.card F) * centreAverage k ρ := by
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum,
      Finset.sum_congr rfl fun z _ => centreAverage_mul k ρ z]
    simp
  calc centreAverage k ρ * centreAverage k ρ
      = Linear.toCatCenter k C (Nat.card F : k)⁻¹ * (centreAverage k ρ * ∑ᶠ z, ρ z) :=
        mul_left_comm _ _ _
    _ = centreAverage k ρ := by
        rw [h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

variable [IsIdempotentComplete C]

theorem exists_fixedPart : ∃ (E : C ⥤ C) (i : E ⟶ 𝟭 C) (r : 𝟭 C ⟶ E),
    i ≫ r = 𝟙 E ∧ r ≫ i = centreAverage k ρ :=
  IsIdempotentComplete.idempotents_split (𝟭 C) (centreAverage k ρ) (centreAverage_mul_self k ρ)

/-- **The summand on which a finite group acts trivially.** -/
def fixedPart : C ⥤ C :=
  (exists_fixedPart k ρ).choose

/-- The inclusion of the fixed summand. -/
def fixedPartι : fixedPart k ρ ⟶ 𝟭 C :=
  (exists_fixedPart k ρ).choose_spec.choose

/-- The projection to the fixed summand. -/
def fixedPartπ : 𝟭 C ⟶ fixedPart k ρ :=
  (exists_fixedPart k ρ).choose_spec.choose_spec.choose

/-- The fixed part is a summand. -/
@[reassoc (attr := simp)]
theorem fixedPartι_π_app (N : C) :
    (fixedPartι k ρ).app N ≫ (fixedPartπ k ρ).app N = 𝟙 ((fixedPart k ρ).obj N) :=
  congrArg (fun t : fixedPart k ρ ⟶ fixedPart k ρ => t.app N)
    (exists_fixedPart k ρ).choose_spec.choose_spec.choose_spec.1

theorem fixedPartπ_ι : fixedPartπ k ρ ≫ fixedPartι k ρ = centreAverage k ρ :=
  (exists_fixedPart k ρ).choose_spec.choose_spec.choose_spec.2

/-- The group acts trivially on the fixed part. -/
theorem app_fixedPart (N : C) (z : F) : (ρ z).app ((fixedPart k ρ).obj N) = 𝟙 _ := by
  have h : (fixedPartι k ρ).app N ≫ (ρ z).app N = (fixedPartι k ρ).app N := by
    have e : (fixedPartπ k ρ).app N ≫ (fixedPartι k ρ).app N ≫ (ρ z).app N =
        (fixedPartπ k ρ).app N ≫ (fixedPartι k ρ).app N := by
      have e := congrArg (CatCenter.app · N) (centreAverage_mul k ρ z)
      simpa only [CatCenter.mul_app, ← fixedPartπ_ι, NatTrans.comp_app, Category.assoc] using e
    exact ((fixedPartι_π_app_assoc k ρ N _).symm.trans ((fixedPartι k ρ).app N ≫= e)).trans
      (fixedPartι_π_app_assoc k ρ N _)
  have h' := (((ρ z).naturality ((fixedPartι k ρ).app N)).symm.trans h) =≫ (fixedPartπ k ρ).app N
  simpa only [Category.assoc, fixedPartι_π_app, Category.comp_id] using h'

/-- **Maps on which the group acts trivially factor through the fixed part.** -/
theorem comp_fixedPartπ_ι {M N : C} {f : M ⟶ N} (hf : ∀ z, f ≫ (ρ z).app N = f) :
    f ≫ (fixedPartπ k ρ).app N ≫ (fixedPartι k ρ).app N = f := by
  have := Fintype.ofFinite F
  have h : f ≫ (∑ z, ρ z).app N = (Nat.card F : k) • f := by
    rw [show (∑ z, ρ z).app N = ∑ z, (ρ z).app N from NatTrans.app_sum _ _ _, Preadditive.comp_sum,
      Finset.sum_congr rfl fun z _ => hf z]
    simp [Nat.cast_smul_eq_nsmul]
  rw [← NatTrans.comp_app, fixedPartπ_ι, centreAverage, finsum_eq_sum_of_fintype]
  simp [h, smul_smul]

variable {k}

/-- **The summand on which a finite group acts by a character.** -/
abbrev isotypicPart (α : F →* kˣ) : C ⥤ C :=
  fixedPart k (twistAction ρ α)

/-- The group acts on the summand of a character by the character. -/
theorem app_isotypicPart (α : F →* kˣ) (N : C) (z : F) :
    (ρ z).app ((isotypicPart ρ α).obj N) = (α z : k) • 𝟙 _ :=
  (inv_smul_eq_iff₀ (α z).ne_zero).1
    ((twistAction_app ρ α z _).symm.trans (app_fixedPart k (twistAction ρ α) N z))

end SatakeTheory.MainEquivalence

end
