import Canon.Lemmas.MainEquivalence.LinearFunctions.TensoredArrows
import Canon.Lemmas.MainEquivalence.Reducible.Pairings

/-!
# Duality along universal arrows

Let `x : W ⊗ Q ⟶ F K` present `K` as the homology of a product along a monoidal functor `F`, and let
`W'` be dual to `W`.  Then the maps `K ⊗ A ⟶ Z` are the maps `F A ⊗ Q ⟶ W' ⊗ F Z`.  This is natural
for maps of universal arrows, and a further factor `L` of `W` is a factor of `K`.

## Main definitions

* `MainEquivalence.evaluate`: evaluation in a product.
* `MainEquivalence.IsTensorUniversal.dualEquiv`: duality along a universal arrow.

## Main results

* `MainEquivalence.IsTensorUniversal.dualEquiv_map`: duality is natural.
* `MainEquivalence.IsTensorUniversal.evaluate_dualEquiv_symm`: a further factor.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open SatakeTheory.MainEquivalence (mapPairing)

namespace MainEquivalence

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory D']

/-- Evaluation in a product. -/
def evaluate {W W' : D} [ExactPairing W' W] {Q Y : D} (r : Q ⟶ W' ⊗ Y) : W ⊗ Q ⟶ Y :=
  W ◁ r ≫ (α_ _ _ _).inv ≫ (ε_ W' W) ▷ _ ≫ (λ_ _).hom

theorem evaluate_comp {W W' : D} [ExactPairing W' W] {Q Y Y' : D} (r : Q ⟶ W' ⊗ Y) (y : Y ⟶ Y') :
    evaluate (W := W) (r ≫ W' ◁ y) = evaluate r ≫ y := by
  simp only [evaluate, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

theorem comp_evaluate {W W' : D} [ExactPairing W' W] {Q Q' Y : D} (q : Q' ⟶ Q) (r : Q ⟶ W' ⊗ Y) :
    evaluate (W := W) (q ≫ r) = W ◁ q ≫ evaluate r := by
  simp only [evaluate, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Evaluation and monoidal functors. -/
theorem evaluate_map {G : D ⥤ D'} [G.Monoidal] {W W' : D} [ExactPairing W' W] {W₁ W₁' : D'}
    [ExactPairing W₁' W₁] {φ : W₁ ⟶ G.obj W} {φ' : G.obj W' ⟶ W₁'}
    (hφ : φ ▷ _ ≫ mapPairing G (ε_ W' W) = W₁ ◁ φ' ≫ ε_ W₁' W₁) {Q Y : D}
    {Q₁ Y₁ : D'} (s : Q₁ ⟶ G.obj Q) (r : Q ⟶ W' ⊗ Y) (y : G.obj Y ⟶ Y₁) :
    evaluate (s ≫ G.map r ≫ δ G W' Y ≫ (φ' ⊗ₘ y)) = arrowMul G φ s ≫ G.map (evaluate r) ≫ y := by
  have h₁ : W₁ ◁ (φ' ▷ G.obj Y) ≫ (α_ _ _ _).inv ≫ (ε_ W₁' W₁) ▷ _ ≫ (λ_ _).hom =
      φ ▷ _ ≫ G.obj W ◁ μ G W' Y ≫ μ G _ _ ≫
        G.map ((α_ _ _ _).inv ≫ (ε_ W' W) ▷ _ ≫ (λ_ _).hom) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← hφ]
    simp [mapPairing]
  simp only [evaluate, arrowMul, tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    reassoc_of% h₁, ← whisker_exchange_assoc, G.map_comp (W ◁ r), Category.assoc,
    ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc _ (δ G W' Y),
    Functor.Monoidal.δ_μ, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    whisker_exchange_assoc, whisker_exchange_assoc]

/-- Evaluation in two factors. -/
theorem whiskerLeft_evaluate {F : C ⥤ D} [F.Monoidal] {W W' V V' : D} [ExactPairing W' W]
    [ExactPairing V' V] {L L' : C} [ExactPairing L' L] {i : F.obj L ⊗ W ⟶ V}
    {j : V' ⟶ W' ⊗ F.obj L'} (h : i ▷ V' ≫ ε_ V' V = (α_ _ _ _).hom ≫
      F.obj L ◁ evaluate j ≫ mapPairing F (ε_ L' L)) {Q : D} {Z : C} (r : Q ⟶ V' ⊗ F.obj Z) :
    F.obj L ◁ evaluate (W := W) (r ≫ j ▷ _ ≫ (α_ _ _ _).hom ≫ W' ◁ μ F L' Z) ≫ μ F L (L' ⊗ Z) ≫
      F.map (evaluate (𝟙 (L' ⊗ Z))) = (α_ _ _ _).inv ≫ i ▷ Q ≫ evaluate r := by
  have h₁ : evaluate (W := W) (j ▷ F.obj Z ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ evaluate j ▷ F.obj Z := by
    simp only [evaluate]
    monoidal
  have h₂ : F.obj L ◁ μ F L' Z ≫ μ F L (L' ⊗ Z) ≫ F.map (evaluate (𝟙 (L' ⊗ Z))) =
      (α_ _ _ _).inv ≫ mapPairing F (ε_ L' L) ▷ F.obj Z ≫ (λ_ _).hom := by
    simp [evaluate, mapPairing]
  have h₃ : F.obj L ◁ evaluate j ≫ mapPairing F (ε_ L' L) = (α_ _ _ _).inv ≫ i ▷ V' ≫ ε_ V' V := by
    rw [h, Iso.inv_hom_id_assoc]
  rw [comp_evaluate, ← Category.assoc (j ▷ _), evaluate_comp, h₁]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h₂, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h₃, evaluate,
    ← whisker_exchange_assoc]
  monoidal

namespace IsTensorUniversal

variable [BraidedCategory D] {F : C ⥤ D} [F.Monoidal] {W W' Q : D} [ExactPairing W' W] {K : C}
  {x : W ⊗ Q ⟶ F.obj K}

/-- **Duality along a universal arrow.** -/
def dualEquiv (hx : IsTensorUniversal F x) (A Z : C) :
    (K ⊗ A ⟶ Z) ≃ (F.obj A ⊗ Q ⟶ W' ⊗ F.obj Z) :=
  ((Equiv.ofBijective _ (hx A Z)).trans
    ((α_ _ _ _) ≪≫ whiskerLeftIso W (β_ Q (F.obj A))).homFromEquiv).trans
      (tensorLeftHomEquiv _ _ _ _)

theorem dualEquiv_eq_iff (hx : IsTensorUniversal F x) {A Z : C} (g : K ⊗ A ⟶ Z)
    (r : F.obj A ⊗ Q ⟶ W' ⊗ F.obj Z) : hx.dualEquiv A Z g = r ↔
      arrowMul F x (𝟙 (F.obj A)) ≫ F.map g =
        (α_ _ _ _).hom ≫ W ◁ (β_ _ _).hom ≫ evaluate r := by
  rw [dualEquiv, Equiv.trans_apply, ← Equiv.eq_symm_apply]
  refine (Iso.inv_comp_eq _).trans ?_
  rw [Iso.trans_hom, Category.assoc]
  rfl

theorem dualEquiv_comp (hx : IsTensorUniversal F x) {A Z Z' : C} (g : K ⊗ A ⟶ Z) (f : Z ⟶ Z') :
    hx.dualEquiv (W' := W') A Z' (g ≫ f) = hx.dualEquiv A Z g ≫ W' ◁ F.map f := by
  rw [dualEquiv_eq_iff, evaluate_comp, F.map_comp,
    reassoc_of% (hx.dualEquiv_eq_iff (W' := W') g _).1 rfl]

theorem dualEquiv_whiskerLeft (hx : IsTensorUniversal F x) {A A' Z : C} (f : A' ⟶ A)
    (g : K ⊗ A ⟶ Z) :
    hx.dualEquiv (W' := W') A' Z (K ◁ f ≫ g) = F.map f ▷ Q ≫ hx.dualEquiv A Z g := by
  have h₁ := arrowMul_comp_map (F := F) (a := x) (b := 𝟙 (F.obj A')) (𝟙 K) f
  have h₂ := comp_arrowMul (F := F) (a := x) (b := 𝟙 (F.obj A)) (𝟙 _) (F.map f)
  rw [F.map_id, Category.comp_id, Category.id_comp, id_tensorHom] at h₁
  rw [Category.id_comp, Category.comp_id, id_tensorHom] at h₂
  rw [dualEquiv_eq_iff, comp_evaluate, F.map_comp, ← reassoc_of% h₁, h₂, Category.assoc,
    (hx.dualEquiv_eq_iff (W' := W') g _).1 rfl, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- **Duality is natural** for maps of universal arrows. -/
theorem dualEquiv_map [BraidedCategory D'] {F' : C ⥤ D'} [F'.Monoidal] {G : D ⥤ D'} [G.Braided]
    (e : F ⋙ G ≅ F') [NatTrans.IsMonoidal e.hom] (hx : IsTensorUniversal F x) {W₁ W₁' Q₁ : D'}
    [ExactPairing W₁' W₁] {K₁ : C} {x₁ : W₁ ⊗ Q₁ ⟶ F'.obj K₁} (hx₁ : IsTensorUniversal F' x₁)
    {φ : W₁ ⟶ G.obj W} {φ' : G.obj W' ⟶ W₁'}
    (hφ : φ ▷ _ ≫ mapPairing G (ε_ W' W) = W₁ ◁ φ' ≫ ε_ W₁' W₁) {q : Q₁ ⟶ G.obj Q}
    {k : K₁ ⟶ K} (hk : x₁ ≫ F'.map k = arrowMul G φ q ≫ G.map x ≫ e.hom.app K) {A Z : C}
    (g : K ⊗ A ⟶ Z) : hx₁.dualEquiv A Z (k ▷ A ≫ g) = arrowMul G (e.inv.app A) q ≫
      G.map (hx.dualEquiv (W' := W') A Z g) ≫ δ G W' (F.obj Z) ≫ (φ' ⊗ₘ e.hom.app Z) := by
  have h₀ : e.inv.app A ≫ G.map (𝟙 (F.obj A)) = e.inv.app A :=
    (congrArg (e.inv.app A ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  have h₁ := arrowMul_comp (F := G) (a := arrowMul G φ q) (b := e.inv.app A) x (𝟙 (F.obj A))
  have h₂ := arrowMul_comp_app (F := F ⋙ G) (X := K) (Y := A) e.hom
    (a := arrowMul G φ q ≫ G.map x) (b := e.inv.app A)
  have h₃ := arrowMul_comp_map (F := F') (a := x₁) (b := 𝟙 (F'.obj A)) k (𝟙 A)
  have h₄ : e.hom.app (K ⊗ A) ≫ F'.map g = G.map (F.map g) ≫ e.hom.app Z :=
    (e.hom.naturality g).symm
  have h₅ : (β_ _ _).hom ≫ arrowMul G (e.inv.app A) q = arrowMul G q (e.inv.app A) ≫
      G.map (β_ _ _).hom := by
    rw [arrowMul, arrowMul, ← BraidedCategory.braiding_naturality_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (Functor.LaxBraided.braided Q (F.obj A)).symm
  have h₆ : W₁ ◁ (β_ _ _).hom ≫ arrowMul G φ (arrowMul G (e.inv.app A) q) =
      arrowMul G φ (arrowMul G q (e.inv.app A)) ≫ G.map (W ◁ (β_ _ _).hom) := by
    have h := arrowMul_comp_map (F := G) (a := φ) (b := arrowMul G q (e.inv.app A)) (𝟙 W)
      (β_ _ _).hom
    rw [G.map_id, Category.comp_id, id_tensorHom, ← h₅] at h
    rw [← h, ← id_tensorHom, ← comp_arrowMul, Category.id_comp]
  have h₇ := (hx.dualEquiv_eq_iff (W' := W') g _).1 rfl
  rw [h₀] at h₁
  rw [h₁, Iso.inv_hom_id_app, Category.assoc, ← hk] at h₂
  rw [dualEquiv_eq_iff, evaluate_map hφ, F'.map_comp, ← tensorHom_id, ← reassoc_of% h₃, F'.map_id,
    h₂, Category.assoc, Category.assoc, h₄, ← G.map_comp_assoc, h₇, reassoc_of% h₆,
    reassoc_of% associator_comp_arrowMul]
  simp only [Functor.map_comp, Category.assoc]

/-- **Duality in two factors.** -/
theorem evaluate_dualEquiv_symm [BraidedCategory C] {F : C ⥤ D} [F.Braided]
    {x : W ⊗ Q ⟶ F.obj K} (hx : IsTensorUniversal F x) {V V' : D} [ExactPairing V' V]
    {K' : C} {y : V ⊗ Q ⟶ F.obj K'} (hy : IsTensorUniversal F y) {L L' : C} [ExactPairing L' L]
    {i : F.obj L ⊗ W ⟶ V} {j : V' ⟶ W' ⊗ F.obj L'} (h : i ▷ V' ≫ ε_ V' V = (α_ _ _ _).hom ≫
      F.obj L ◁ evaluate j ≫ mapPairing F (ε_ L' L)) {τ : L ⊗ K ⟶ K'}
    (hτ : arrowMul F (𝟙 (F.obj L)) x ≫ F.map τ = (α_ _ _ _).inv ≫ i ▷ Q ≫ y) {A Z : C}
    (r : F.obj A ⊗ Q ⟶ V' ⊗ F.obj Z) :
    evaluate ((hx.dualEquiv A (L' ⊗ Z)).symm
      (r ≫ j ▷ _ ≫ (α_ _ _ _).hom ≫ W' ◁ μ F L' Z)) =
        (α_ _ _ _).inv ≫ τ ▷ A ≫ (hy.dualEquiv A Z).symm r := by
  set g := (hx.dualEquiv A (L' ⊗ Z)).symm (r ≫ j ▷ _ ≫ (α_ _ _ _).hom ≫ W' ◁ μ F L' Z) with hg
  set g' := (hy.dualEquiv A Z).symm r with hg'
  have h₁ := (hx.dualEquiv_eq_iff g _).1 ((Equiv.symm_apply_eq _).1 hg.symm).symm
  have h₂ := (hy.dualEquiv_eq_iff g' _).1 ((Equiv.symm_apply_eq _).1 hg'.symm).symm
  refine (((hx.tensor A).tensorLeft L).isUniversalArrowTo Z).1 ?_
  beta_reduce
  have h₃ : evaluate g = L ◁ g ≫ evaluate (𝟙 (L' ⊗ Z)) := by
    rw [← comp_evaluate, Category.comp_id]
  have h₄ := arrowMul_comp_map (F := F) (a := 𝟙 (F.obj L)) (b := arrowMul F x (𝟙 (F.obj A))) (𝟙 L) g
  have h₅ := arrowMul_comp_map (F := F) (a := arrowMul F (𝟙 (F.obj L)) x) (b := 𝟙 (F.obj A)) τ (𝟙 A)
  have h₆ := comp_arrowMul (F := F) (a := y) (b := 𝟙 (F.obj A)) ((α_ _ _ _).inv ≫ i ▷ Q) (𝟙 _)
  have h₇ := associator_comp_arrowMul (F := F) (a := 𝟙 (F.obj L)) (b := x) (c := 𝟙 (F.obj A))
  rw [← Iso.eq_inv_comp] at h₇
  rw [F.map_id, Category.id_comp, id_tensorHom] at h₄
  rw [F.map_id, Category.id_comp, tensorHom_id] at h₅
  rw [Category.comp_id, Category.assoc, tensorHom_id] at h₆
  rw [h₃, F.map_comp, ← reassoc_of% h₄, h₁, arrowMul, id_tensorHom, h₇,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  simp only [F.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
  rw [whiskerLeft_evaluate h, ← reassoc_of% h₅, hτ, h₆, Category.assoc, h₂,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  monoidal

end IsTensorUniversal

end MainEquivalence

end
