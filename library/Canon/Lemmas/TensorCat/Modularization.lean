import Canon.TensorCat.Modular
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.ModularityCriterion
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Retract

/-!
# Dominant ribbon functors to modular categories

A dominant braided functor carries transparent objects to transparent objects.  In a modular
category with split simple objects a transparent object is a sum of copies of the unit object,
on which every twist is the identity.  So a dominant linear ribbon functor to such a category
cannot exist when the source has a transparent object that is not killed by the functor and
on which the twist is a scalar other than `1`.

## Main results

* `TensorCat.Centralize.of_retract_right`: centralizing passes to retracts.
* `TensorCat.mugerCenter_map_of_dominant`: a dominant braided functor preserves transparency.
* `TensorCat.IsTwist.app_eq_id_of_isBilimit`: a twist is the identity on a finite sum of
  copies of the unit object.
* `TensorCat.false_of_dominant_of_mugerCenter_of_twist`: the obstruction.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

section Braided

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]

/-- If `X` centralizes `Y`, it centralizes every retract of `Y`. -/
theorem Centralize.of_retract_right {X Y Y' : B} (h : Centralize X Y) (r : Retract Y' Y) :
    Centralize X Y' := by
  unfold Centralize at h ⊢
  have h1 : X ◁ r.i ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫ X ◁ r.r =
      (β_ X Y').hom ≫ (β_ Y' X).hom := by
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp, r.retract,
      whiskerLeft_id, Category.comp_id]
  rw [← h1, reassoc_of% h, ← whiskerLeft_comp, r.retract, whiskerLeft_id]

/-- A braided functor for which every object of the target is a retract of a value carries
transparent objects to transparent objects. -/
theorem mugerCenter_map_of_dominant (F : B ⥤ M) [F.Braided]
    (hdom : ∀ Y : M, ∃ X : B, Nonempty (Retract Y (F.obj X))) {X : B}
    (hX : mugerCenter B X) : mugerCenter M (F.obj X) := by
  rw [mugerCenter_iff]
  intro Y
  obtain ⟨Z, ⟨r⟩⟩ := hdom Y
  exact (Centralize.map F ((mugerCenter_iff B).1 hX Z)).of_retract_right r

/-- A twist is the identity on a finite direct sum of copies of the unit object. -/
theorem IsTwist.app_eq_id_of_isBilimit [Preadditive B] {θ : 𝟭 B ≅ 𝟭 B} (h : IsTwist θ) {n : ℕ}
    (b : Bicone (fun _ : Fin n => 𝟙_ B)) (hb : b.IsBilimit) : θ.hom.app b.pt = 𝟙 b.pt := by
  have hπ : ∀ j, θ.hom.app b.pt ≫ b.π j = b.π j := by
    intro j
    have hn := θ.hom.naturality (b.π j)
    simp only [Functor.id_obj, Functor.id_map] at hn
    rw [← hn, h.app_unit, Category.comp_id]
  calc θ.hom.app b.pt = θ.hom.app b.pt ≫ ∑ j, b.π j ≫ b.ι j := by
        rw [IsBilimit.total hb]
        exact (Category.comp_id _).symm
    _ = ∑ j, b.π j ≫ b.ι j := by
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [reassoc_of% hπ j]
    _ = 𝟙 b.pt := IsBilimit.total hb

end Braided

section Obstruction

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- There is no dominant linear braided functor `F`, carrying `θ` to `θ'`, to a modular
category with split simple objects from a category with a transparent object `X` on which the
twist `θ` is a scalar `a ≠ 1`, if the unit object is a retract of `X ⊗ Y` for some `Y`. -/
theorem false_of_dominant_of_mugerCenter_of_twist {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (hD : IsModular k θ')
    (hsplit : ∀ Y : D, Simple Y → Function.Bijective (algebraMap k (End Y)))
    (hF : PreservesTwist F θ θ') (hdom : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X)))
    {X Y : C} (hX : mugerCenter C X) (r : Retract (𝟙_ C) (X ⊗ Y)) {a : k} (ha : a ≠ 1)
    (hθ : θ.hom.app X = a • 𝟙 X) : False := by
  have hM : mugerCenter D (F.obj X) := mugerCenter_map_of_dominant F hdom hX
  have hT : HasTrivialMugerCenter D :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ' hD.1 hsplit).1 hD).2
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hT _ hM
  have hfus : IsFusion k D := hD.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  -- the twist of `D` is the identity on `F X`
  have h1 : θ'.hom.app (F.obj X) = 𝟙 (F.obj X) := by
    have hn := θ'.hom.naturality e.hom
    simp only [Functor.id_obj, Functor.id_map] at hn
    rw [hD.1.2.1.app_eq_id_of_isBilimit b hb, Category.comp_id] at hn
    rw [← cancel_mono e.hom]
    exact hn.symm.trans (Category.id_comp _).symm
  -- it is also the scalar `a`
  have h2 : θ'.hom.app (F.obj X) = a • 𝟙 (F.obj X) := by
    rw [← hF X, hθ]
    exact (F.map_smul a (𝟙 X)).trans (congrArg (a • ·) (F.map_id X))
  -- so `F X` is a zero object
  have h3 : 𝟙 (F.obj X) = 0 := by
    have h4 : (a - 1) • 𝟙 (F.obj X) = 0 := by rw [sub_smul, one_smul, ← h2, h1, sub_self]
    exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 ha)
  -- and so is the unit object of `D`
  have h5 : 𝟙 (F.obj (X ⊗ Y)) = 0 := by
    rw [← Functor.Monoidal.δ_μ F X Y, ← Category.id_comp (μ F X Y), ← id_tensorHom_id, h3,
      MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]
  have h6 : 𝟙 (F.obj (𝟙_ C)) = 0 := by
    have h7 := (r.map F).retract
    rw [← h7, ← Category.comp_id (r.map F).i, h5, comp_zero, zero_comp]
  have h8 : 𝟙 (𝟙_ D) = 0 := by
    rw [← Functor.Monoidal.ε_η F, ← Category.comp_id (ε F), h6, comp_zero, zero_comp]
  exact (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := D))) h8

end Obstruction

end TensorCat
