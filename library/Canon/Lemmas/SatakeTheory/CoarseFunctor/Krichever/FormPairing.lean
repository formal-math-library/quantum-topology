import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormValues

/-!
# Forms as pairings of vectors

A form on the tensor product of two pulled back objects is a map to the unit.  It pairs vectors, the
maps from the unit to pullbacks of the objects.  The pairing is bilinear and compatible with
pullbacks; its value at vectors of a point is the value of the form at the point.

## Main definitions

* `SatakeTheory.CoarseFunctor.restrictVector`: pullbacks of vectors.
* `SatakeTheory.CoarseFunctor.formPairing`: the pairing of a form.

## Main results

* `SatakeTheory.CoarseFunctor.formPairing_restrict`: it is compatible with pullbacks.
* `SatakeTheory.CoarseFunctor.formValue_eq_formPairing`: the values at a point.
* `SatakeTheory.CoarseFunctor.formPairing_eq_sum`: combinations of vectors of a point.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {G : C ⥤ D} [G.LaxMonoidal] {A B : C}

theorem vectorMul_comp_left (κ : End (𝟙_ D)) (a : 𝟙_ D ⟶ G.obj A) (b : 𝟙_ D ⟶ G.obj B) :
    vectorMul G (κ ≫ a) b = κ ≫ vectorMul G a b := by
  have h : (κ ≫ a) ⊗ₘ b = κ ▷ _ ≫ (a ⊗ₘ b) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [vectorMul, vectorMul, h, unitors_inv_equal, Category.assoc,
    rightUnitor_inv_naturality_assoc]

theorem vectorMul_comp_right (κ : End (𝟙_ D)) (a : 𝟙_ D ⟶ G.obj A) (b : 𝟙_ D ⟶ G.obj B) :
    vectorMul G a (κ ≫ b) = κ ≫ vectorMul G a b := by
  have h : a ⊗ₘ (κ ≫ b) = _ ◁ κ ≫ (a ⊗ₘ b) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [vectorMul, vectorMul, h, Category.assoc, leftUnitor_inv_naturality_assoc]

end

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {T T' Z B B' : 𝒮} {O : 𝒜 B} {D : 𝒜 B'}

/-- The pullback of a vector. -/
def restrictVector {q : T' ⟶ T} {m : T ⟶ B} {m' : T' ⟶ B} (w : q ≫ m = m')
    (u : 𝟙_ (𝒜 T) ⟶ (F.map m).obj O) : 𝟙_ (𝒜 T') ⟶ (F.map m').obj O :=
  ε (F.map q) ≫ (F.map q).map u ≫ (F.comp w).hom.app O

variable {h : T ⟶ Z} {m : Z ⟶ B} {n : Z ⟶ B'} {m₁ : T ⟶ B} {n₁ : T ⟶ B'} (w : h ≫ m = m₁)
  (w' : h ≫ n = n₁) (g : (F.map m).obj O ⊗ (F.map n).obj D ⟶ 𝟙_ (𝒜 Z))

/-- **The pairing of a form.** -/
def formPairing (u : 𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O) (a : 𝟙_ (𝒜 T) ⟶ (F.map n₁).obj D) :
    End (𝟙_ (𝒜 T)) :=
  vectorMul (F.map h) (u ≫ (F.comp w).inv.app O) (a ≫ (F.comp w').inv.app D) ≫ (F.map h).map g ≫
    η (F.map h)

theorem formPairing_comp_left (κ : End (𝟙_ (𝒜 T))) (u : 𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O)
    (a : 𝟙_ (𝒜 T) ⟶ (F.map n₁).obj D) :
    formPairing F w w' g (κ ≫ u) a = κ ≫ formPairing F w w' g u a := by
  rw [formPairing, formPairing, Category.assoc, vectorMul_comp_left, Category.assoc]

theorem formPairing_comp_right (κ : End (𝟙_ (𝒜 T))) (u : 𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O)
    (a : 𝟙_ (𝒜 T) ⟶ (F.map n₁).obj D) :
    formPairing F w w' g u (κ ≫ a) = κ ≫ formPairing F w w' g u a := by
  rw [formPairing, formPairing, Category.assoc, vectorMul_comp_right, Category.assoc]

section Additive

variable [Preadditive (𝒜 T)] [MonoidalPreadditive (𝒜 T)] {ι : Type*} (s : Finset ι)

theorem formPairing_sum_left (u : ι → (𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O))
    (a : 𝟙_ (𝒜 T) ⟶ (F.map n₁).obj D) :
    formPairing F w w' g (∑ i ∈ s, u i) a = ∑ i ∈ s, formPairing F w w' g (u i) a := by
  simp only [formPairing, vectorMul, sum_tensor, Preadditive.sum_comp, Preadditive.comp_sum]

theorem formPairing_sum_right (u : 𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O)
    (a : ι → (𝟙_ (𝒜 T) ⟶ (F.map n₁).obj D)) :
    formPairing F w w' g u (∑ i ∈ s, a i) = ∑ i ∈ s, formPairing F w w' g u (a i) := by
  simp only [formPairing, vectorMul, tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]

end Additive

/-- **Pairings are compatible with pullbacks.** -/
theorem formPairing_restrict {q : T' ⟶ T} {h' : T' ⟶ Z} {m₂ : T' ⟶ B} {n₂ : T' ⟶ B'}
    (e : q ≫ m₁ = m₂) (e' : q ≫ n₁ = n₂) (hq : q ≫ h = h') (w₂ : h' ≫ m = m₂) (w₂' : h' ≫ n = n₂)
    (u : 𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O) (a : 𝟙_ (𝒜 T) ⟶ (F.map n₁).obj D) :
    formPairing F w₂ w₂' g (restrictVector F e u) (restrictVector F e' a) =
      ε (F.map q) ≫ (F.map q).map (formPairing F w w' g u a) ≫ η (F.map q) := by
  have key {B : 𝒮} {O : 𝒜 B} {m : Z ⟶ B} {m₁ : T ⟶ B} {m₂ : T' ⟶ B} (w : h ≫ m = m₁)
      (e : q ≫ m₁ = m₂) (w₂ : h' ≫ m = m₂) (u : 𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O) :
      restrictVector F e u ≫ (F.comp w₂).inv.app O = (ε (F.map q) ≫ (F.map q).map
        (u ≫ (F.comp w).inv.app O)) ≫ (F.comp hq).hom.app ((F.map m).obj O) := by
    rw [← cancel_mono ((F.comp w₂).hom.app O), Category.assoc, Category.assoc,
      ← F.comp_assoc hq w e w₂, Iso.inv_hom_id_app, restrictVector]
    simp only [Category.assoc, Category.comp_id, Functor.map_comp]
    rw [← (F.map q).map_comp_assoc ((F.comp w).inv.app O), Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h₁ := vectorMul_app (F.comp hq).hom (ε (F.map q) ≫ (F.map q).map (u ≫ (F.comp w).inv.app O))
    (ε (F.map q) ≫ (F.map q).map (a ≫ (F.comp w').inv.app D))
  have h₂ := app_map_form (F.comp hq).hom g
  have h₃ : η (F.map h ⋙ F.map q) = (F.map q).map (η (F.map h)) ≫ η (F.map q) := rfl
  rw [formPairing, key w e w₂, key w' e' w₂', ← h₁, ← map_vectorMul, Category.assoc, h₂, h₃]
  simp only [formPairing, Functor.map_comp, Category.assoc, Functor.comp_map]

/-- The value of a form at a point is the pairing of the pullbacks of the vectors. -/
theorem formValue_eq_formPairing {A : 𝒮} {a : T ⟶ A} {o : A ⟶ B} {p : A ⟶ B'} (hg : a ≫ o = h ≫ m)
    (hz : a ≫ p = h ≫ n) (v : 𝟙_ (𝒜 A) ⟶ (F.map o).obj O) (c : 𝟙_ (𝒜 A) ⟶ (F.map p).obj D) :
    formValue F hg hz v c g =
      formPairing F rfl rfl g (restrictVector F hg v) (restrictVector F hz c) := by
  simp only [formValue, formPairing, moveVector, restrictVector, Category.assoc]

/-- Pullbacks of vectors compose. -/
theorem restrictVector_restrictVector {P : 𝒮} {a : T ⟶ P} {q : T' ⟶ T} {b : T' ⟶ P}
    (hb : q ≫ a = b) {l : P ⟶ B} {m : T ⟶ B} {m' : T' ⟶ B} (w : a ≫ l = m) (w' : q ≫ m = m')
    (w'' : b ≫ l = m') (u : 𝟙_ (𝒜 P) ⟶ (F.map l).obj O) :
    restrictVector F w' (restrictVector F w u) = restrictVector F w'' u := by
  have h₁ := F.comp_assoc hb w w' w'' O
  have h₂ := NatTrans.IsMonoidal.unit (τ := (F.comp hb).hom)
  have h₃ := (F.comp hb).hom.naturality u
  rw [comp_ε, Category.assoc] at h₂
  dsimp only [Functor.comp_map] at h₃
  rw [restrictVector, restrictVector, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [h₁, reassoc_of% h₃, reassoc_of% h₂, restrictVector]

/-- **Pairings of combinations of vectors of a point** are combinations of the values of the
form. -/
theorem formPairing_eq_sum [Preadditive (𝒜 T')] [MonoidalPreadditive (𝒜 T')] {A : 𝒮} {a : T ⟶ A}
    {o : A ⟶ B} {p : A ⟶ B'} (hg : a ≫ o = h ≫ m) (hz : a ≫ p = h ≫ n) {q : T' ⟶ T}
    {h' : T' ⟶ Z} (hq : q ≫ h = h') {b : T' ⟶ A} (hb : q ≫ a = b) {m₂ : T' ⟶ B} {n₂ : T' ⟶ B'}
    (w : h' ≫ m = m₂) (w' : h' ≫ n = n₂) (e : b ≫ o = m₂) (e' : b ≫ p = n₂) {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (α : ι → End (𝟙_ (𝒜 T'))) (β : κ → End (𝟙_ (𝒜 T')))
    (v : ι → (𝟙_ (𝒜 A) ⟶ (F.map o).obj O)) (c : κ → (𝟙_ (𝒜 A) ⟶ (F.map p).obj D)) :
    formPairing F w w' g (∑ i ∈ s, α i ≫ restrictVector F e (v i))
        (∑ j ∈ t, β j ≫ restrictVector F e' (c j)) =
      ∑ i ∈ s, α i ≫ ∑ j ∈ t, β j ≫ ε (F.map q) ≫
        (F.map q).map (formValue F hg hz (v i) (c j) g) ≫ η (F.map q) := by
  rw [formPairing_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [formPairing_comp_left, formPairing_sum_right]
  refine congrArg (α i ≫ ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [formPairing_comp_right, formValue_eq_formPairing, ← formPairing_restrict F rfl rfl g
    (by rw [← w, ← hq, Category.assoc]) (by rw [← w', ← hq, Category.assoc]) hq w w',
    restrictVector_restrictVector F hb, restrictVector_restrictVector F hb]

end SatakeTheory.CoarseFunctor

end
