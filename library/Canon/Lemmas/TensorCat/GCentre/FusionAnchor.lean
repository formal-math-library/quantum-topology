/-
Anchors of a faithfully graded fusion category.
-/
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.GCentre.Anchor
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.TensorCat.RadfordFourth.Invertible
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Anchors of a faithfully graded fusion category

In a fusion category over an algebraically closed field every simple object has a two-sided
dual and a non-zero loop, with no pivotal structure.

* `Grading.nonempty_anchor_of_isFaithful`: every component of a faithful grading has an anchor.
* `IsFusion.isIdempotentComplete`: idempotents split.
* `IsFusion.eq_of_whiskerRight_eq`, `IsFusion.eq_of_whiskerLeft_eq`: whiskering with a non-zero
  object is faithful.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- Idempotents split in a fusion category. -/
theorem IsFusion.isIdempotentComplete : IsIdempotentComplete C := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  infer_instance

include k in
/-- Whiskering with a non-zero object of a fusion category on the right is faithful. -/
theorem IsFusion.eq_of_whiskerRight_eq {D : C} (hD : ¬ IsZero D) {X Y : C} {f g : X ⟶ Y}
    (h : f ▷ D = g ▷ D) : f = g := by
  have : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let _ := IsMultitensor.rigidCategory k C
  refine sub_eq_zero.1 (eq_zero_of_whiskerRight_eq_zero hD _ ?_)
  rw [sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, h,
    ← MonoidalPreadditive.add_whiskerRight, add_neg_cancel,
    MonoidalPreadditive.zero_whiskerRight]

/-- If the unit is simple, only the zero morphism becomes zero after whiskering on the left with
a non-zero object that has a left dual. -/
theorem eq_zero_of_whiskerLeft_of_not_isZero {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Simple (𝟙_ C)] {D : C}
    (hD : ¬ IsZero D) {X Y : C} (h : X ⟶ Y) (h0 : D ◁ h = 0) : h = 0 := by
  have hη : η_ (ᘁD : C) D ≠ 0 := fun e => hD <| by
    rw [IsZero.iff_id_eq_zero]
    have h1 := ExactPairing.coevaluation_evaluation (ᘁD : C) D
    rw [e, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h1
    have h2 := congrArg (fun t => (ρ_ D).inv ≫ t ≫ (λ_ D).hom) h1
    simpa using h2.symm
  have : Mono (η_ (ᘁD : C) D) := mono_of_nonzero_from_simple hη
  have : (tensorRight Y).IsRightAdjoint := (tensorRightAdjunction (ᘁY : C) Y).isRightAdjoint
  have : Mono (η_ (ᘁD : C) D ▷ Y) := (tensorRight Y).map_mono _
  have e : 𝟙_ C ◁ h ≫ η_ (ᘁD : C) D ▷ Y = 0 := by
    rw [whisker_exchange]
    calc η_ (ᘁD : C) D ▷ X ≫ ((ᘁD : C) ⊗ D) ◁ h
        = η_ (ᘁD : C) D ▷ X ≫ (α_ _ _ _).hom ≫ (ᘁD : C) ◁ D ◁ h ≫ (α_ _ _ _).inv := by simp
      _ = 0 := by simp [h0]
  have e' : 𝟙_ C ◁ h = 0 := (cancel_mono (η_ (ᘁD : C) D ▷ Y)).1 (by rw [e, zero_comp])
  rw [← cancel_epi (λ_ X).hom, ← leftUnitor_naturality, e', zero_comp, comp_zero]

include k in
/-- Whiskering with a non-zero object of a fusion category on the left is faithful. -/
theorem IsFusion.eq_of_whiskerLeft_eq {D : C} (hD : ¬ IsZero D) {X Y : C} {f g : X ⟶ Y}
    (h : D ◁ f = D ◁ g) : f = g := by
  have : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let _ := IsMultitensor.rigidCategory k C
  refine sub_eq_zero.1 (eq_zero_of_whiskerLeft_of_not_isZero hD _ ?_)
  rw [sub_eq_add_neg, MonoidalPreadditive.whiskerLeft_add, h,
    ← MonoidalPreadditive.whiskerLeft_add, add_neg_cancel,
    MonoidalPreadditive.whiskerLeft_zero]

variable [IsAlgClosed k] {G : Type w'} [Group G]

/-- Every component of a faithful grading of a fusion category has an anchor. -/
theorem Grading.nonempty_anchor_of_isFaithful (γ : Grading G C) (hγ : γ.IsFaithful) :
    Nonempty (∀ g, Grading.Anchor k γ g) := by
  refine ⟨fun g => Classical.choice ?_⟩
  obtain ⟨Z, hZg, hZ⟩ := hγ g
  obtain ⟨S, hS, i, p, hip⟩ := (IsSemisimple.isSemisimpleObject Z).exists_simple_retract hZ
  obtain ⟨S', ⟨q⟩⟩ := IsMultitensor.exists_rightDual k S
  obtain ⟨S'', ⟨q''⟩⟩ := IsMultitensor.exists_leftDual k S
  obtain ⟨e⟩ := IsMultifusion.nonempty_iso_of_exactPairing k S S' S''
  let q' : ExactPairing S' S := exactPairingCongrLeft e
  have hne : Pivotal.rightTrace S S' (𝟙 S) ≠ 0 := rightTrace_id_ne_zero_of_simple k
    (IsLocallyFinite.exists_eq_smul_id_of_simple k) S S'
  obtain ⟨d, hd⟩ := (IsFusion.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace S S' (𝟙 S))
  exact ⟨{
    V := S
    V' := S'
    mem := γ.of_retract i p hip hZg
    pair := q
    pair' := q'
    d := d
    d_ne_zero := fun h => hne (by rw [← hd, h, map_zero])
    loop := hd.symm.trans (Algebra.algebraMap_eq_smul_one _) }⟩

end TensorCat
