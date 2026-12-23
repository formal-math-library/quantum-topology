import Canon.Lemmas.CategoryTheory.EpiMonoIdempotent
import Canon.Lemmas.FurtherTheory.Orbifold.UnitScalars
import Canon.Other.Proofs.Category.Fusion.Component.Basic
import Canon.TensorCat.Component
import Canon.TensorCat.UnitComponent
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Components of the unit object: two versions that agree

A proof in the library takes for a component of the unit object of an abelian monoidal category an
indecomposable object with the split inclusion of a direct summand (`Canon.UnitComponent`). The
official notion `TensorCat.UnitComponent` is the image of a primitive idempotent of the ring of
endomorphisms of the unit object. The endomorphisms of the unit object commute, so the projection
onto a summand is determined by its inclusion, and the two notions have the same terms.

## Main results

* `Published3.Links.UnitComponent.equiv`: the components in the two senses correspond to each other,
  with the same object and the same inclusion.
* `Published3.Links.UnitComponent.component_eq_componentSubcategory` and
  `Published3.Links.UnitComponent.prop_eq_componentSubcategory`: the component subcategories have
  the same objects.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v u

noncomputable section

namespace Published3.Links.UnitComponent

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A retract `Y` of `X` with inclusion `i` and projection `r` is indecomposable exactly when the
idempotent `r ≫ i` is not zero and is not the sum of two orthogonal idempotents other than zero. -/
theorem indecomposable_iff {X Y : C} (r : X ⟶ Y) (i : Y ⟶ X) (h : i ≫ r = 𝟙 Y) :
    Indecomposable Y ↔ r ≫ i ≠ 0 ∧ ∀ e f : X ⟶ X, e ≫ e = e → f ≫ f = f → e ≫ f = 0 →
      f ≫ e = 0 → e + f = r ≫ i → e = 0 ∨ f = 0 := by
  have hz : IsZero Y ↔ r ≫ i = 0 := by
    rw [IsZero.iff_id_eq_zero]
    refine ⟨fun h0 => by rw [← Category.id_comp i, h0, zero_comp, comp_zero], fun h0 => ?_⟩
    calc 𝟙 Y = i ≫ (r ≫ i) ≫ r := by rw [Category.assoc, h, Category.comp_id, h]
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  refine and_congr hz.not ⟨fun hY e f he hf hef hfe hs => ?_, fun hp A B φ => ?_⟩
  · obtain ⟨A, a, s, has, hsa⟩ := IsIdempotentComplete.idempotents_split X e he
    obtain ⟨B, b, t, hbt, htb⟩ := IsIdempotentComplete.idempotents_split X f hf
    have hat : a ≫ t = 0 := by
      calc a ≫ t = (a ≫ s) ≫ a ≫ t ≫ b ≫ t := by rw [has, hbt]; simp
        _ = a ≫ (e ≫ f) ≫ t := by simp [← hsa, ← htb]
        _ = 0 := by rw [hef, zero_comp, comp_zero]
    have hbs : b ≫ s = 0 := by
      calc b ≫ s = (b ≫ t) ≫ b ≫ s ≫ a ≫ s := by rw [has, hbt]; simp
        _ = b ≫ (f ≫ e) ≫ s := by simp [← hsa, ← htb]
        _ = 0 := by rw [hfe, zero_comp, comp_zero]
    have hri : r ≫ i = s ≫ a + t ≫ b := by rw [hsa, htb, hs]
    have φ : Y ≅ A ⊞ B :=
      { hom := biprod.lift (i ≫ s) (i ≫ t)
        inv := biprod.desc (a ≫ r) (b ≫ r)
        hom_inv_id := by
          calc biprod.lift (i ≫ s) (i ≫ t) ≫ biprod.desc (a ≫ r) (b ≫ r)
              = i ≫ (s ≫ a + t ≫ b) ≫ r := by simp
            _ = 𝟙 Y := by rw [← hri, Category.assoc, h, Category.comp_id, h]
        inv_hom_id := by
          ext <;> simp [reassoc_of% hri, has, hbt, hat, hbs] }
    refine (hY A B φ).imp (fun hA => ?_) fun hB => ?_
    · rw [← hsa, hA.eq_of_src a 0, comp_zero]
    · rw [← htb, hB.eq_of_src b 0, comp_zero]
  · refine (hp (r ≫ φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv ≫ i)
      (r ≫ φ.hom ≫ biprod.snd ≫ biprod.inr ≫ φ.inv ≫ i) ?_ ?_ ?_ ?_ ?_).imp (fun h0 => ?_)
      fun h0 => ?_
    · simp [reassoc_of% h]
    · simp [reassoc_of% h]
    · simp [reassoc_of% h]
    · simp [reassoc_of% h]
    · calc _ = r ≫ φ.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ φ.inv ≫ i := by
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        _ = r ≫ i := by rw [biprod.total]; simp
    · rw [IsZero.iff_id_eq_zero]
      calc 𝟙 A = biprod.inl ≫ φ.inv ≫ i ≫ (r ≫ φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv ≫ i) ≫
            r ≫ φ.hom ≫ biprod.fst := by simp [reassoc_of% h]
        _ = 0 := by rw [h0]; simp
    · rw [IsZero.iff_id_eq_zero]
      calc 𝟙 B = biprod.inr ≫ φ.inv ≫ i ≫ (r ≫ φ.hom ≫ biprod.snd ≫ biprod.inr ≫ φ.inv ≫ i) ≫
            r ≫ φ.hom ≫ biprod.snd := by simp [reassoc_of% h]
        _ = 0 := by rw [h0]; simp

variable [MonoidalCategory C]

/-- The inclusion of a component followed by its projection is the identity. -/
theorem ι_π (P : TensorCat.UnitComponent C) : P.ι ≫ P.π = 𝟙 P.obj :=
  have := P.epi_π
  have := P.mono_ι
  comp_eq_id_of_epi_of_mono_of_idem P.π P.ι (by rw [P.π_comp_ι, P.idem_comp_idem])

omit [Abelian C] in
/-- The projection onto a direct summand of the unit object is determined by the inclusion. -/
theorem retraction_unique {X : C} {i : X ⟶ 𝟙_ C} {r s : 𝟙_ C ⟶ X} (hr : i ≫ r = 𝟙 X)
    (hs : i ≫ s = 𝟙 X) : r = s := by
  have h := FurtherTheory.UnitScalars.comp_comm (r ≫ i) (s ≫ i)
  simp only [Category.assoc, reassoc_of% hr, reassoc_of% hs] at h
  calc r = (r ≫ i) ≫ r := by rw [Category.assoc, hr, Category.comp_id]
    _ = s := by rw [h, Category.assoc, hr, Category.comp_id]

/-- The indecomposable direct summand of the unit object which is the image of a primitive
idempotent. -/
def toProof (P : TensorCat.UnitComponent C) : Canon.UnitComponent C where
  obj := P.obj
  ι := P.ι
  indecomposable := (indecomposable_iff P.π P.ι (ι_π P)).2
    (by rw [P.π_comp_ι]; exact ⟨P.idem_ne_zero, P.eq_zero_or_eq_zero⟩)
  split := ⟨⟨P.π, ι_π P⟩⟩

/-- The projection onto the summand is the one given with the primitive idempotent. -/
theorem retraction_toProof (P : TensorCat.UnitComponent C) : (toProof P).retraction = P.π :=
  retraction_unique (toProof P).ι_retraction (ι_π P)

/-- The primitive idempotent is the projection onto the summand followed by the inclusion. -/
theorem retraction_comp_ι (P : TensorCat.UnitComponent C) :
    (toProof P).retraction ≫ (toProof P).ι = P.idem :=
  (congrArg (· ≫ P.ι) (retraction_toProof P)).trans P.π_comp_ι

/-- The components of the unit object in the official sense are the indecomposable direct summands
of the unit object, given by their inclusions. -/
def equiv : TensorCat.UnitComponent C ≃ Canon.UnitComponent C where
  toFun := toProof
  invFun U :=
    have h := (indecomposable_iff U.retraction U.ι U.ι_retraction).1 U.indecomposable
    { idem := U.retraction ≫ U.ι
      idem_comp_idem := by rw [Category.assoc, reassoc_of% U.ι_retraction]
      idem_ne_zero := h.1
      eq_zero_or_eq_zero := h.2
      obj := U.obj
      π := U.retraction
      ι := U.ι
      epi_π := epi_of_epi_fac U.ι_retraction
      mono_ι := mono_of_mono_fac U.ι_retraction
      π_comp_ι := rfl }
  left_inv P := by
    have h := retraction_toProof P
    obtain ⟨p, _, _, _, X, π, ι, _, _, rfl⟩ := P
    simp only [h]
    rfl
  right_inv _ := rfl

/-- The component subcategory of two direct summands of the unit object consists of the objects on
which the two idempotents act as the identity. -/
theorem component_eq_componentSubcategory (P Q : TensorCat.UnitComponent C) :
    (equiv P).component (equiv Q) = TensorCat.componentSubcategory P.idem Q.idem := by
  ext X
  refine ((toProof P).component_iff (toProof Q) X).trans ?_
  rw [retraction_comp_ι, retraction_comp_ι]
  rfl

/-- The diagonal component subcategory of a direct summand of the unit object consists of the
objects on which the idempotent acts as the identity from both sides. -/
theorem prop_eq_componentSubcategory (P : TensorCat.UnitComponent C) :
    (equiv P).prop = TensorCat.componentSubcategory P.idem P.idem :=
  component_eq_componentSubcategory P P

end Published3.Links.UnitComponent
