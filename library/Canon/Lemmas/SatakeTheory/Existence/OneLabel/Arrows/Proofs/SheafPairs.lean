import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.DetectedProducts

/-!
# Pairs over steps from products of pullbacks

Let the values of a functor over one step be pullbacks of objects over one space.  Then the values
of pairs are products of pullbacks, and every such product is that of a pair.

## Main definitions and results

* `SatakeTheory.PlacedValues.pulledProduct`: the product of a pair as a map between pullbacks, with
  `SatakeTheory.PlacedValues.pullMul_pulledProduct` on a face.
* `SatakeTheory.PlacedValues.exists_pulledProduct_eq`: pairs from products of pullbacks.
* `SatakeTheory.PlacedValues.induces_of_pulledProduct`,
  `SatakeTheory.PlacedValues.associates_of_pulledProduct`: maps and associativity.
-/

noncomputable section

universe w u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsStatement
open InfinityCat.SymmetricMonoidalInfinityCategory (IsSymmetricMonoidalFunctor)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.PlacedSteps (toOperad)

namespace SatakeTheory

section Conjugates

open Functor.LaxMonoidal (μ)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (R : C ⥤ D) [R.LaxMonoidal] {x y z x' y' z' : C} {i₁ : x ≅ x'} {i₂ : y ≅ y'}
  {i₃ : z ≅ z'} {f : x ⊗ y ⟶ z} {a b c a' b' c' : D}

/-- The image of a conjugate of a product. -/
theorem μ_map_homCongr {j₁ : a ≅ R.obj x} {j₂ : b ≅ R.obj y} {j₃ : c ≅ R.obj z} {k₁ : R.obj x' ≅ a'}
    {k₂ : R.obj y' ≅ b'} {k₃ : R.obj z' ≅ c'} {l₁ : a ≅ a'} {l₂ : b ≅ b'} {l₃ : c ≅ c'}
    (h₁ : l₁.hom = j₁.hom ≫ R.map i₁.hom ≫ k₁.hom) (h₂ : l₂.hom = j₂.hom ≫ R.map i₂.hom ≫ k₂.hom)
    (h₃ : l₃.hom = j₃.hom ≫ R.map i₃.hom ≫ k₃.hom) {g : a ⊗ b ⟶ c}
    (h : (j₁.hom ⊗ₘ j₂.hom) ≫ μ R _ _ ≫ R.map f = g ≫ j₃.hom) :
    (k₁.inv ⊗ₘ k₂.inv) ≫ μ R _ _ ≫ R.map ((tensorIso i₁ i₂).homCongr i₃ f) ≫ k₃.hom =
      (tensorIso l₁ l₂).homCongr l₃ g := by
  have e₁ : l₁.inv ≫ j₁.hom = k₁.inv ≫ R.map i₁.inv := by
    rw [Iso.inv_comp_eq, h₁]
    simp
  have e₂ : l₂.inv ≫ j₂.hom = k₂.inv ≫ R.map i₂.inv := by
    rw [Iso.inv_comp_eq, h₂]
    simp
  simp only [Iso.homCongr_apply, h₃, ← reassoc_of% h, tensorIso_inv, Functor.map_comp,
    Category.assoc, tensorHom_comp_tensorHom_assoc, e₁, e₂]
  simp only [← tensorHom_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc]

/-- Maps between conjugates of products. -/
theorem tensor_comp_homCongr_iff {x₁ y₁ z₁ x₁' y₁' z₁' : C} {k₁ : x₁ ≅ x₁'} {k₂ : y₁ ≅ y₁'}
    {k₃ : z₁ ≅ z₁'} {a : x ⟶ x₁} {b : y ⟶ y₁} {c : z ⟶ z₁} {a' : x' ⟶ x₁'} {b' : y' ⟶ y₁'}
    {c' : z' ⟶ z₁'} (ha : a ≫ k₁.hom = i₁.hom ≫ a') (hb : b ≫ k₂.hom = i₂.hom ≫ b')
    (hc : c ≫ k₃.hom = i₃.hom ≫ c') {f₁ : x₁ ⊗ y₁ ⟶ z₁} :
    (a' ⊗ₘ b') ≫ (tensorIso k₁ k₂).homCongr k₃ f₁ = (tensorIso i₁ i₂).homCongr i₃ f ≫ c' ↔
      (a ⊗ₘ b) ≫ f₁ = f ≫ c := by
  have ha' : a' = i₁.inv ≫ a ≫ k₁.hom := by rw [ha, Iso.inv_hom_id_assoc]
  have hb' : b' = i₂.inv ≫ b ≫ k₂.hom := by rw [hb, Iso.inv_hom_id_assoc]
  have hc' : c' = i₃.inv ≫ c ≫ k₃.hom := by rw [hc, Iso.inv_hom_id_assoc]
  subst ha' hb' hc'
  simp only [Iso.homCongr_apply, tensorIso_inv, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorIso_inv, Iso.cancel_iso_inv_left,
    ← Category.assoc, ← Category.assoc, Iso.cancel_iso_hom_right]

/-- Associative conjugates of products. -/
theorem homCongr_assoc_iff {u v s u' v' s' : C} {i₁₂ : u ≅ u'} {i₂₃ : v ≅ v'} {i : s ≅ s'}
    {g : u ⊗ z ⟶ s} {f' : y ⊗ z ⟶ v} {g' : x ⊗ v ⟶ s} {f : x ⊗ y ⟶ u} :
    (tensorIso i₁ i₂).homCongr i₁₂ f ▷ z' ≫ (tensorIso i₁₂ i₃).homCongr i g =
        (α_ x' y' z').hom ≫ x' ◁ (tensorIso i₂ i₃).homCongr i₂₃ f' ≫
          (tensorIso i₁ i₂₃).homCongr i g' ↔
      f ▷ z ≫ g = (α_ x y z).hom ≫ x ◁ f' ≫ g' := by
  have h : (tensorIso i₁ i₂).homCongr i₁₂ f ▷ z' ≫ (tensorIso i₁₂ i₃).homCongr i g =
      (tensorIso (tensorIso i₁ i₂) i₃).inv ≫ (f ▷ z ≫ g) ≫ i.hom := by
    simp only [Iso.homCongr_apply, tensorIso_inv, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have h' : (α_ x' y' z').hom ≫ x' ◁ (tensorIso i₂ i₃).homCongr i₂₃ f' ≫
      (tensorIso i₁ i₂₃).homCongr i g' =
        (tensorIso (tensorIso i₁ i₂) i₃).inv ≫ ((α_ x y z).hom ≫ x ◁ f' ≫ g') ≫ i.hom := by
    simp only [Iso.homCongr_apply, tensorIso_inv, ← id_tensorHom, associator_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  rw [h, h', Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right]

end Conjugates

namespace PlacedValues

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{w}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
  {Q : ℕ → ℬ} {face : ∀ {n m : ℕ}, (Fin (m + 2) ↪o Fin (n + 2)) → (Q n ⟶ Q m)}
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  (E : PlacedValues hF face P) {n m l : ℕ}
  (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f)
  (hface : ∀ {n m l : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) (d : Fin (l + 2) ↪o Fin (m + 2)),
    face c ≫ face d = face (d.trans c))
  {𝒟 : Type u₃} [Category.{v₃} 𝒟] {G : 𝒟 ⥤ 𝒳} (hG : ∀ {M N : 𝒟} (f : M ⟶ N),
    P.IsHomLift (𝟙 (steps 1)) (G.map f)) {L : ℬ} (q : Q 0 ⟶ L)
  {A : 𝒟 ⥤ Colours (isOperatorCategory_homotopyIndex (T L))}
  (κ₀ : E.colours hG (OrderIso.refl (Fin 2)).toOrderEmbedding ≅ A ⋙ colourMap (hF q))
  {e : Fin 3 ↪o Fin (n + 2)} {e₁ e₂ e₃ : Fin 2 ↪o Fin (n + 2)} {M N O M' N' O' : 𝒟}

/-- The product of a pair as a map between pullbacks. -/
def pulledProduct (h : IsTriangle e e₁ e₂ e₃) (p : StepPair P (G.obj M) (G.obj N) (G.obj O)) :
    (colourMap (hF (face (m := 0) e₁ ≫ q))).obj (A.obj M) ⊗
        (colourMap (hF (face (m := 0) e₂ ≫ q))).obj (A.obj N) ⟶
      (colourMap (hF (face (m := 0) e₃ ≫ q))).obj (A.obj O) :=
  (tensorIso (E.placeIso hF' hG q κ₀ e₁ M) (E.placeIso hF' hG q κ₀ e₂ N)).homCongr
    (E.placeIso hF' hG q κ₀ e₃ O)
      (E.product p (obj_eq_steps hG M) (obj_eq_steps hG N) (obj_eq_steps hG O) h)

include hface in
/-- **Products on a face** are pullbacks of products. -/
theorem pullMul_pulledProduct (c : Fin (m + 2) ↪o Fin (n + 2)) {e : Fin 3 ↪o Fin (m + 2)}
    {e₁ e₂ e₃ : Fin 2 ↪o Fin (m + 2)} (h : IsTriangle e e₁ e₂ e₃)
    (p : StepPair P (G.obj M) (G.obj N) (G.obj O)) (w : ∀ e : Fin 2 ↪o Fin (m + 2),
      face c ≫ face (m := 0) e ≫ q = face (m := 0) (e.trans c) ≫ q) :
    (PullbackComp.ofStrict T F hF hF').pullMul (w e₁) (w e₂) (w e₃)
      (E.pulledProduct hF' hG q κ₀ h p) = E.pulledProduct hF' hG q κ₀ (h.trans c) p :=
  μ_map_homCongr (colourMap (hF (face c))) (E.placeIso_face hF' hface hG q κ₀ c e₁ M)
    (E.placeIso_face hF' hface hG q κ₀ c e₂ N) (E.placeIso_face hF' hface hG q κ₀ c e₃ O)
    (E.colourFace_comp_map_product p _ _ _ c h)

section Detected

variable {E} {𝒬 : ObjectProperty 𝒳} (hE : E.DetectsArrows 𝒬) (h𝒬 : IsTupleClass P 𝒬)
  (hP : HasStepTuples P) (hG' : ∀ M, 𝒬 (G.obj M))

include hE h𝒬 hP hG'

section Pairs

variable {e₁ e₂ e₃ : Fin 2 ↪o Fin 3}
  (ht : IsTriangle (OrderIso.refl (Fin 3)).toOrderEmbedding e₁ e₂ e₃)

/-- **Every product of pullbacks** is that of a pair. -/
theorem exists_pulledProduct_eq (y : (colourMap (hF (face (m := 0) e₁ ≫ q))).obj (A.obj M) ⊗
    (colourMap (hF (face (m := 0) e₂ ≫ q))).obj (A.obj N) ⟶
      (colourMap (hF (face (m := 0) e₃ ≫ q))).obj (A.obj O)) :
    ∃ p : StepPair P (G.obj M) (G.obj N) (G.obj O), E.pulledProduct hF' hG q κ₀ ht p = y := by
  obtain ⟨p, hp⟩ := exists_product_eq hE h𝒬 hP (obj_eq_steps hG M) (obj_eq_steps hG N)
    (obj_eq_steps hG O) (hG' M) (hG' N) (hG' O) ht (((tensorIso (E.placeIso hF' hG q κ₀ e₁ M)
      (E.placeIso hF' hG q κ₀ e₂ N)).homCongr (E.placeIso hF' hG q κ₀ e₃ O)).symm y)
  exact ⟨p, (congrArg _ hp).trans (Equiv.apply_symm_apply _ _)⟩

/-- **Maps between products of pullbacks** are maps between products. -/
theorem induces_of_pulledProduct {p : StepPair P (G.obj M) (G.obj N) (G.obj O)}
    {p' : StepPair P (G.obj M') (G.obj N') (G.obj O')} {f : M ⟶ M'} {g : N ⟶ N'} {d : O ⟶ O'}
    (h : ((colourMap (hF (face (m := 0) e₁ ≫ q))).map (A.map f) ⊗ₘ
        (colourMap (hF (face (m := 0) e₂ ≫ q))).map (A.map g)) ≫
          E.pulledProduct hF' hG q κ₀ ht p' =
      E.pulledProduct hF' hG q κ₀ ht p ≫ (colourMap (hF (face (m := 0) e₃ ≫ q))).map (A.map d)) :
    p.Induces p' (G.map f) (G.map g) (G.map d) :=
  induces_of_product hE h𝒬 hP (obj_eq_steps hG M) (obj_eq_steps hG N) (obj_eq_steps hG O) (hG' M)
    (hG' N) ht (obj_eq_steps hG M') (obj_eq_steps hG N') (obj_eq_steps hG O') (hG' O') (hG f) (hG g)
    (hG d) ((tensor_comp_homCongr_iff (E.placeIso_naturality hF' hG q κ₀ e₁ f)
      (E.placeIso_naturality hF' hG q κ₀ e₂ g) (E.placeIso_naturality hF' hG q κ₀ e₃ d)).1 h)

end Pairs

/-- **Products are associative** when the products of pullbacks are. -/
theorem associates_of_pulledProduct {U V S : 𝒟} {a a' b b' : Fin 3 ↪o Fin 4}
    {e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃ : Fin 2 ↪o Fin 4} (h₀₁₂ : IsTriangle a e₀₁ e₁₂ e₀₂)
    (h₁₂₃ : IsTriangle a' e₁₂ e₂₃ e₁₃) (h₀₂₃ : IsTriangle b e₀₂ e₂₃ e₀₃)
    (h₀₁₃ : IsTriangle b' e₀₁ e₁₃ e₀₃) {p : StepPair P (G.obj M) (G.obj N) (G.obj U)}
    {r : StepPair P (G.obj U) (G.obj O) (G.obj S)} {p' : StepPair P (G.obj N) (G.obj O) (G.obj V)}
    {r' : StepPair P (G.obj M) (G.obj V) (G.obj S)}
    (h : E.pulledProduct hF' hG q κ₀ h₀₁₂ p ▷ _ ≫ E.pulledProduct hF' hG q κ₀ h₀₂₃ r =
      (α_ _ _ _).hom ≫ _ ◁ E.pulledProduct hF' hG q κ₀ h₁₂₃ p' ≫
        E.pulledProduct hF' hG q κ₀ h₀₁₃ r') : p.Associates r p' r' (𝟙 _) :=
  associates_of_product hE h𝒬 hP (obj_eq_steps hG M) (obj_eq_steps hG N) (obj_eq_steps hG O)
    (obj_eq_steps hG U) (obj_eq_steps hG V) (obj_eq_steps hG S) (hG' M) (hG' N) (hG' O) (hG' S) h₀₁₂
    h₁₂₃ h₀₂₃ h₀₁₃ (homCongr_assoc_iff.1 h)

end Detected

end PlacedValues

end SatakeTheory

end
