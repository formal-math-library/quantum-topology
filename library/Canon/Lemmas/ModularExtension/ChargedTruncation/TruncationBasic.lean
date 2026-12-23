import Canon.Lemmas.ModularExtension.ChargedTruncation.Charged
import Canon.Lemmas.TensorCat.ThickMonoidal

/-!
# The two parts of a truncation

* `HigherFusion.Truncation.inD_tensor`, `HigherFusion.Truncation.inX_tensor_left`,
  `HigherFusion.Truncation.inX_tensor_right`: `D` is closed under tensor products and acts on `X`.
* `HigherFusion.Truncation.isThickMonoidal_inD`: `D` is a thick monoidal class of objects.
* `HigherFusion.Truncation.hom_eq_zero`, `HigherFusion.Truncation.hom_eq_zero'`: there are no
  non-zero morphisms between the two parts.
* `HigherFusion.Truncation.p_eq`, `HigherFusion.Truncation.p₁₂_eq`,
  `HigherFusion.Truncation.p₂₃_eq`: the projectors on objects of `X`.
-/

universe w v u

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- An object is `D`'s when it is a retract of one. -/
theorem inD_of_retract {a b : Z} (i : a ⟶ b) (r : b ⟶ a) (h : i ≫ r = 𝟙 a) (hb : T.inD b) :
    T.inD a := by
  unfold inD at hb ⊢
  calc T.d.app a = (T.d.app a ≫ i) ≫ r := by simp [h]
    _ = i ≫ r := by rw [← app_comp, hb]; simp
    _ = 𝟙 a := h

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- An object is `X`'s when it is a retract of one. -/
theorem inX_of_retract {a b : Z} (i : a ⟶ b) (r : b ⟶ a) (h : i ≫ r = 𝟙 a) (hb : T.inX b) :
    T.inX a := by
  unfold inX at hb ⊢
  calc T.x.app a = (T.x.app a ≫ i) ≫ r := by simp [h]
    _ = i ≫ r := by rw [← app_comp, hb]; simp
    _ = 𝟙 a := h

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- `D` is closed under isomorphisms. -/
theorem inD_of_iso {a b : Z} (e : a ≅ b) (ha : T.inD a) : T.inD b :=
  T.inD_of_retract e.inv e.hom e.inv_hom_id ha

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- `X` is closed under isomorphisms. -/
theorem inX_of_iso {a b : Z} (e : a ≅ b) (ha : T.inX a) : T.inX b :=
  T.inX_of_retract e.inv e.hom e.inv_hom_id ha

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The tensor product of two objects of `D` is in `D`. -/
theorem inD_tensor {a b : Z} (ha : T.inD a) (hb : T.inD b) : T.inD (a ⊗ b) := by
  have h := T.whiskerRight_d_comp_d a b
  unfold inD at ha hb ⊢
  rw [ha, hb] at h
  simpa using h

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The product of an object of `D` and one of `X` is in `X`. -/
theorem inX_tensor_left {e a : Z} (he : T.inD e) (ha : T.inX a) : T.inX (e ⊗ a) := by
  have h := T.whiskerRight_d_comp_x e a
  unfold inD at he
  unfold inX at ha ⊢
  rw [he, ha] at h
  simpa using h

omit [MonoidalPreadditive Z] in
/-- The product of an object of `X` and one of `D` is in `X`. -/
theorem inX_tensor_right {e a : Z} (he : T.inD e) (ha : T.inX a) : T.inX (a ⊗ e) :=
  T.inX_of_iso (β_ e a) (T.inX_tensor_left he ha)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- There is no non-zero morphism from `D` to `X`. -/
theorem hom_eq_zero {a b : Z} (ha : T.inD a) (hb : T.inX b) (g : a ⟶ b) : g = 0 := by
  calc g = (T.d.app a ≫ g) ≫ T.x.app b := by rw [ha, hb]; simp
    _ = g ≫ T.d.app b ≫ T.x.app b := by rw [← app_comp, Category.assoc]
    _ = 0 := by rw [T.d_comp_x, comp_zero]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- There is no non-zero morphism from `X` to `D`. -/
theorem hom_eq_zero' {a b : Z} (ha : T.inX a) (hb : T.inD b) (g : a ⟶ b) : g = 0 := by
  calc g = T.x.app a ≫ g ≫ T.d.app b := by rw [ha, hb]; simp
    _ = (T.d.app a ≫ T.x.app a) ≫ g := by
      rw [app_comp, ← Category.assoc, app_comp T.d (T.x.app a)]
      rfl
    _ = 0 := by rw [T.d_comp_x, zero_comp]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- `D` is a thick monoidal class: it contains the unit object and is closed under tensor
products, retracts and direct sums. -/
theorem isThickMonoidal_inD : TensorCat.IsThickMonoidal T.inD where
  prop_unit := T.d_unit
  prop_tensor _ _ ha hb := T.inD_tensor ha hb
  of_retract r hb := T.inD_of_retract r.i r.r r.retract hb
  prop_biprod := by
    intro a b c hc ha hb
    have h : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt := IsBilimit.binary_total hc
    unfold inD at ha hb ⊢
    calc T.d.app c.pt = T.d.app c.pt ≫ (c.fst ≫ c.inl + c.snd ≫ c.inr) := by
          rw [h]; exact (Category.comp_id _).symm
      _ = c.fst ≫ c.inl + c.snd ≫ c.inr := by
          rw [Preadditive.comp_add, ← reassoc_of% (app_comp T.d c.fst),
            ← reassoc_of% (app_comp T.d c.snd), ha, hb]
          simp
      _ = 𝟙 c.pt := h

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- On objects of `X` the projector `p` is the projector to `D`. -/
theorem p_eq {a b : Z} (ha : T.inX a) (hb : T.inX b) : T.p a b = T.d.app (a ⊗ b) := by
  rw [p, ha, hb, id_tensorHom_id, Category.id_comp]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The first projector on three objects of `X`. -/
theorem p₁₂_eq {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.p₁₂ a b c = T.d.app (a ⊗ b) ▷ c := by
  rw [p₁₂, T.p_eq ha hb, hc, tensorHom_id]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The second projector on three objects of `X`. -/
theorem p₂₃_eq {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.p₂₃ a b c = (α_ a b c).hom ≫ a ◁ T.d.app (b ⊗ c) ≫ (α_ a b c).inv := by
  rw [p₂₃, T.p_eq hb hc, ha, id_tensorHom]

end Truncation

end HigherFusion
