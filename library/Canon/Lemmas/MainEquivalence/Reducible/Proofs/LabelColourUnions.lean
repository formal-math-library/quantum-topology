import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColourMaps

/-!
# Colours of words beside a further colour

Let the values of a word stand beside the value of a further label.  Where the point of the further
label is the first point of the word, they are the values of the word with a further factor of its
first label.  This commutes with the maps of words.

## Main definitions and results

* `MainEquivalence.LabelWord.valuesMul`, `MainEquivalence.LabelWord.Hom.map_valuesMul`: on one
  prestack.
* `MainEquivalence.LabelWord.unionValues`, `MainEquivalence.LabelWord.Hom.map_unionValues`: values
  that come from two prestacks.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Factors change places over a braided functor. -/
private theorem map_braiding_comp_δ {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [BraidedCategory 𝒜] [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] (F : 𝒜 ⥤ 𝒞)
    [F.Braided] {a b : 𝒜} {x y z : 𝒞} (u : F.obj a ⟶ x) (w : F.obj b ⟶ y) (m : y ⊗ x ⟶ z) :
    F.map (β_ a b).hom ≫ δ F b a ≫ (w ⊗ₘ u) ≫ m = δ F a b ≫ (u ⊗ₘ w) ≫ (β_ x y).hom ≫ m := by
  rw [Functor.map_braiding, BraidedCategory.braiding_naturality_assoc]
  simp

/-- Products of maps over a square of monoidal functors. -/
private theorem map_δ_comp_square {𝒜 ℬ 𝒜' ℬ' : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [Category* ℬ] [MonoidalCategory ℬ] [Category* 𝒜'] [MonoidalCategory 𝒜'] [Category* ℬ']
    [MonoidalCategory ℬ'] {F : ℬ ⥤ 𝒜} [F.Monoidal] {F' : ℬ' ⥤ 𝒜'} [F'.Monoidal] {R : 𝒜' ⥤ 𝒜}
    [R.Monoidal] {T : ℬ' ⥤ ℬ} [T.Monoidal] (τ : F' ⋙ R ⟶ T ⋙ F) [NatTrans.IsMonoidal τ]
    {a' c' : ℬ'} {a c : ℬ} {α : T.obj a' ⟶ a} {κ : T.obj c' ⟶ c} {x' y' z' : 𝒜'} {x y z : 𝒜}
    {p' : F'.obj a' ⟶ x'} {q' : F'.obj c' ⟶ y'} {m' : x' ⊗ y' ⟶ z'} {p : F.obj a ⟶ x}
    {q : F.obj c ⟶ y} {m : x ⊗ y ⟶ z} {i : R.obj x' ⟶ x} {j : R.obj y' ⟶ y} {l : R.obj z' ⟶ z}
    (h : R.map m' ≫ l = δ R x' y' ≫ (i ⊗ₘ j) ≫ m)
    (hp : R.map p' ≫ i = τ.app a' ≫ F.map α ≫ p) (hq : R.map q' ≫ j = τ.app c' ≫ F.map κ ≫ q) :
    R.map (δ F' a' c' ≫ (p' ⊗ₘ q') ≫ m') ≫ l =
      τ.app (a' ⊗ c') ≫ F.map (δ T a' c' ≫ (α ⊗ₘ κ)) ≫ δ F a c ≫ (p ⊗ₘ q) ≫ m := by
  have hτ := NatTrans.IsMonoidal.tensor (τ := τ) a' c'
  simp only [comp_μ] at hτ
  have h₁ : τ.app (a' ⊗ c') ≫ F.map (δ T a' c') ≫ δ F _ _ =
      R.map (δ F' a' c') ≫ δ R _ _ ≫ (τ.app a' ⊗ₘ τ.app c') := by
    have h₂ : τ.app (a' ⊗ c') = R.map (δ F' a' c') ≫ δ R _ _ ≫ (τ.app a' ⊗ₘ τ.app c') ≫
        μ F _ _ ≫ F.map (μ T a' c') := by
      rw [← hτ, Category.assoc, Functor.Monoidal.δ_μ_assoc]
      simp [← Functor.map_comp_assoc]
    rw [h₂]
    simp [← Functor.map_comp_assoc]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h, ← δ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, hp, hq, Functor.map_comp, Category.assoc, ← δ_natural_assoc,
    reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

end SatakeTheory.MainEquivalence

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  {Y Y' Y₀ Y₁ Y₁' Z Z' B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal] {g : Y ⟶ Y'}

/-- **The values of a word and a further value** at its first point. -/
def valuesMul (K : 𝒱) (a : LabelWord x 𝒱) (v : Fin (a.length + 1) → (Y ⟶ B)) :
    a.valuesAt V v ⊗ (colourPullback (v 0)).obj (V.obj (op K)) ⟶
      valuesAt (x := x) V { a with labels := (K ⊗ a.labels.1, a.labels.2) } v :=
  (β_ _ _).hom ≫ a.mulValues V K v

instance isIso_valuesMul (K : 𝒱) (a : LabelWord x 𝒱) (v : Fin (a.length + 1) → (Y ⟶ B)) :
    IsIso (a.valuesMul V K v) := by
  unfold valuesMul
  infer_instance

variable {V}

/-- Further values commute with maps of words. -/
theorem Hom.map_valuesMul (K : 𝒱) {a b : LabelWord x 𝒱} (i : a.Hom b)
    {v : Fin (a.length + 1) → (Y ⟶ B)} {v' : Fin (b.length + 1) → (Y' ⟶ B)}
    (h : ∀ j, g ≫ v' j = v (i.labelMap j)) (h' : ∀ j, g ≫ v' j = v ((i.mul K).labelMap j)) :
    (colourPullback g).map (b.valuesMul V K v') ≫ (i.mul K).pullValues h' =
      δ (colourPullback g) _ _ ≫
        (i.pullValues h ⊗ₘ eqToHom (colourPullback_obj_of_comp (h 0) (V.obj (op K))).symm) ≫
          a.valuesMul V K v := by
  have h₁ := i.pullValues_mul (V := V) K h h'
  unfold valuesMul
  rw [Functor.map_comp, Category.assoc, h₁]
  exact map_braiding_comp_δ (colourPullback g) _ _ _

variable {φ : Y ⟶ Z} {φ' : Y' ⟶ Z'} {s : Z ⟶ Y₁} {s' : Z' ⟶ Y₁'} {f : Z ⟶ Y₀} {f' : Z' ⟶ Y₀}

/-- **The values of a word beside a further value**, where its point is the first one of the
word. -/
def unionValues (K : 𝒱) (a : LabelWord x 𝒱) {v : Fin (a.length + 1) → (Y ⟶ B)}
    {v₁ : Fin (a.length + 1) → (Y₁ ⟶ B)} {v₀ : Y₀ ⟶ B} (h : ∀ j, (φ ≫ s) ≫ v₁ j = v j)
    (h₀ : (φ ≫ f) ≫ v₀ = v 0) :
    (colourPullback φ).obj ((colourPullback s).obj (a.valuesAt V v₁) ⊗
      (colourPullback f).obj ((colourPullback v₀).obj (V.obj (op K)))) ⟶
        valuesAt (x := x) V { a with labels := (K ⊗ a.labels.1, a.labels.2) } v :=
  δ (colourPullback φ) _ _ ≫ (eqToHom (colourPullback_obj_of_comp rfl _).symm ≫
    inv (pullProduct (h 0) (fun j => h j.succ) _ _) ⊗ₘ eqToHom
      ((colourPullback_obj_of_comp h₀ _).trans (colourPullback_obj_of_comp rfl _)).symm) ≫
        a.valuesMul V K v

instance isIso_unionValues (K : 𝒱) (a : LabelWord x 𝒱) {v : Fin (a.length + 1) → (Y ⟶ B)}
    {v₁ : Fin (a.length + 1) → (Y₁ ⟶ B)} {v₀ : Y₀ ⟶ B} (h : ∀ j, (φ ≫ s) ≫ v₁ j = v j)
    (h₀ : (φ ≫ f) ≫ v₀ = v 0) : IsIso (unionValues (V := V) K a h h₀) := by
  unfold unionValues
  infer_instance

variable {r : Y ⟶ Y'} {t : Z ⟶ Z'} {r₁ : Y₁ ⟶ Y₁'}

/-- **The values of words beside a further value** commute with maps of words. -/
theorem Hom.map_unionValues (w : r ≫ φ' = φ ≫ t) (w₁ : t ≫ s' = s ≫ r₁) (w₀ : t ≫ f' = f) (K : 𝒱)
    {a b : LabelWord x 𝒱} (i : a.Hom b) {v : Fin (a.length + 1) → (Y ⟶ B)}
    {v₁ : Fin (a.length + 1) → (Y₁ ⟶ B)} {v' : Fin (b.length + 1) → (Y' ⟶ B)}
    {v₁' : Fin (b.length + 1) → (Y₁' ⟶ B)} {v₀ : Y₀ ⟶ B} (h : ∀ j, (φ ≫ s) ≫ v₁ j = v j)
    (h₀ : (φ ≫ f) ≫ v₀ = v 0) (h' : ∀ j, (φ' ≫ s') ≫ v₁' j = v' j) (h₀' : (φ' ≫ f') ≫ v₀ = v' 0)
    (hr : ∀ j, r ≫ v' j = v (i.labelMap j)) (hm : ∀ j, r ≫ v' j = v ((i.mul K).labelMap j))
    (h₁ : ∀ j, r₁ ≫ v₁' j = v₁ (i.labelMap j)) :
    (colourPullback r).map (b.unionValues (V := V) K h' h₀') ≫ (i.mul K).pullValues hm =
      eqToHom (colourPullback_obj_comm w _) ≫ (colourPullback φ).map (δ (colourPullback t) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s).map (i.pullValues h₁) ⊗ₘ
          eqToHom (colourPullback_obj_of_comp w₀ _).symm)) ≫ a.unionValues K h h₀ := by
  obtain ⟨τ, _, hτ⟩ := exists_colourPullback_square w
  rw [← hτ]
  refine map_δ_comp_square τ.hom (i.map_valuesMul K hr hm) ?_ ?_
  · have w' : (φ ≫ s) ≫ r₁ = r ≫ φ' ≫ s' := by
      rw [← Category.assoc r, w, Category.assoc, Category.assoc, w₁]
    have e₁ := i.pullValues_comp_pullProduct (V := V) w' h₁ hr h h'
    rw [← IsIso.eq_comp_inv] at e₁
    have e₂ : (colourPullback (φ ≫ s)).map (i.pullValues (V := V) h₁) =
        eqToHom (colourPullback_obj_of_comp rfl _) ≫ (colourPullback φ).map
          ((colourPullback s).map (i.pullValues h₁)) ≫
            eqToHom (colourPullback_obj_of_comp rfl _).symm := by
      have e₂ := colourPullback_map_eqToHom (f := φ) (g := s) rfl (i.pullValues (V := V) h₁)
      rw [← Category.assoc, ← e₂, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [e₁, e₂, hτ]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, Functor.map_inv,
      IsIso.inv_hom_id_assoc, eqToHom_trans_assoc]
  · rw [hτ]
    simp only [eqToHom_map, eqToHom_trans]
    exact eqToHom_trans _ _

end MainEquivalence.LabelWord

end
