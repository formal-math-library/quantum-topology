import Canon.Lemmas.MainEquivalence.Reducible.LabelMaps

/-!
# Functors that agree on the images of labels

Let a braided monoidal functor `G` take products of labels to products of labels. If two functors
agree on labels after `G`, then they agree on the images of these labels.

## Main result

* `SatakeTheory.MainEquivalence.AgreeOnLabels.of_images`
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Squares

variable {𝒞 𝒞' : Type*} [Category* 𝒞] [Category* 𝒞'] {G : 𝒞 ⥤ 𝒞'} {x y z x₁ y₁ : 𝒞}
  {x' y' z' x₁' y₁' : 𝒞'} {a : G.obj x ⟶ x'} {b : G.obj y ⟶ y'} {c : G.obj z ⟶ z'}
  {a₁ : G.obj x₁ ⟶ x₁'} {b₁ : G.obj y₁ ⟶ y₁'}

private theorem map_inv_comp {i : x ≅ y} {i' : x' ≅ y'} (h : G.map i.hom ≫ b = a ≫ i'.hom) :
    G.map i.inv ≫ a = b ≫ i'.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← h, ← G.map_comp_assoc, i.inv_hom_id, G.map_id,
    Category.id_comp]

variable [MonoidalCategory 𝒞] [MonoidalCategory 𝒞']

private theorem map_tensorHom_comp [G.OplaxMonoidal] {f : x ⟶ x₁} {g : y ⟶ y₁} {f' : x' ⟶ x₁'}
    {g' : y' ⟶ y₁'} (hf : G.map f ≫ a₁ = a ≫ f') (hg : G.map g ≫ b₁ = b ≫ g') :
    G.map (f ⊗ₘ g) ≫ δ G _ _ ≫ (a₁ ⊗ₘ b₁) = (δ G _ _ ≫ (a ⊗ₘ b)) ≫ (f' ⊗ₘ g') := by
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom, hf, hg, Category.assoc, tensorHom_comp_tensorHom]

variable (a b c)

private theorem map_associator_comp [G.OplaxMonoidal] :
    G.map (α_ x y z).hom ≫ δ G _ _ ≫ (a ⊗ₘ (δ G _ _ ≫ (b ⊗ₘ c))) =
      (δ G _ _ ≫ ((δ G _ _ ≫ (a ⊗ₘ b)) ⊗ₘ c)) ≫ (α_ x' y' z').hom := by
  have h₁ : a ⊗ₘ (δ G y z ≫ (b ⊗ₘ c)) = G.obj x ◁ δ G y z ≫ (a ⊗ₘ (b ⊗ₘ c)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : (δ G x y ≫ (a ⊗ₘ b)) ⊗ₘ c = δ G x y ▷ G.obj z ≫ ((a ⊗ₘ b) ⊗ₘ c) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h₁, h₂, ← Functor.OplaxMonoidal.associativity_assoc, Category.assoc, Category.assoc,
    associator_naturality]

private theorem map_leftUnitor_comp [G.OplaxMonoidal] :
    G.map (λ_ x).hom ≫ a = (δ G _ _ ≫ (η G ⊗ₘ a)) ≫ (λ_ x').hom := by
  simp [tensorHom_def]

private theorem map_braiding_comp [BraidedCategory 𝒞] [BraidedCategory 𝒞'] [G.Braided] :
    G.map (β_ x y).hom ≫ δ G _ _ ≫ (b ⊗ₘ a) = (δ G _ _ ≫ (a ⊗ₘ b)) ≫ (β_ x' y').hom := by
  simp

variable {𝒟 𝒟' : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒟'] [MonoidalCategory 𝒟']
  {K : 𝒟' ⥤ 𝒟} {Ψ : 𝒟 ⥤ 𝒞} {Ψ' : 𝒟' ⥤ 𝒞'} [G.Monoidal]

private theorem map_ε_comp [K.LaxMonoidal] [Ψ.LaxMonoidal] [Ψ'.LaxMonoidal] (ψ : K ⋙ Ψ ⋙ G ⟶ Ψ')
    [NatTrans.IsMonoidal ψ] : G.map (ε Ψ ≫ Ψ.map (ε K)) ≫ ψ.app (𝟙_ 𝒟') = η G ≫ ε Ψ' := by
  rw [← NatTrans.IsMonoidal.unit (τ := ψ)]
  simp

private theorem map_μ_comp [K.LaxMonoidal] [Ψ.LaxMonoidal] [Ψ'.LaxMonoidal] (ψ : K ⋙ Ψ ⋙ G ⟶ Ψ')
    [NatTrans.IsMonoidal ψ] (A B : 𝒟') : G.map (μ Ψ _ _ ≫ Ψ.map (μ K A B)) ≫ ψ.app (A ⊗ B) =
      (δ G _ _ ≫ (ψ.app A ⊗ₘ ψ.app B)) ≫ μ Ψ' A B := by
  rw [Category.assoc, ← NatTrans.IsMonoidal.tensor (τ := ψ)]
  simp

private theorem map_δ_comp [K.OplaxMonoidal] [Ψ.OplaxMonoidal] (A B : 𝒟') {x' y' : 𝒞'}
    {a : G.obj (Ψ.obj (K.obj A)) ⟶ x'} {b : G.obj (Ψ.obj (K.obj B)) ⟶ y'} :
      G.map (Ψ.map (δ K A B) ≫ δ Ψ _ _) ≫ δ G _ _ ≫ (a ⊗ₘ b) = δ (K ⋙ Ψ ⋙ G) A B ≫ (a ⊗ₘ b) := by
  simp

end Squares

section Trees

variable {𝒟 𝒲 𝒟' 𝒲' 𝒞 𝒞' : Type*} [Category* 𝒟] [Category* 𝒲] [Category* 𝒟'] [Category* 𝒲']
  [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒞'] [MonoidalCategory 𝒞'] (K : 𝒟' ⥤ 𝒟)
  (L : 𝒲' ⥤ 𝒲)

/-- The images of the labels of a product. -/
private def imageTree : FreeMonoidalCategory (𝒟' ⊕ 𝒲') → FreeMonoidalCategory (𝒟 ⊕ 𝒲)
  | .of (.inl A) => fixedLabel (K.obj A)
  | .of (.inr W) => movingLabel (L.obj W)
  | .unit => .unit
  | .tensor s t => .tensor (imageTree s) (imageTree t)

variable {K L} {Ψ : 𝒟 ⥤ 𝒞} {C : 𝒲 ⥤ 𝒞} {Ψ' : 𝒟' ⥤ 𝒞'} {C' : 𝒲' ⥤ 𝒞'} {G : 𝒞 ⥤ 𝒞'} [G.Monoidal]

/-- The image of a product of images of labels. -/
private def imageTreeIso (ψ : K ⋙ Ψ ⋙ G ≅ Ψ') (c : L ⋙ C ⋙ G ≅ C') :
    ∀ s, G.obj (labelProduct Ψ C (imageTree K L s)) ≅ labelProduct Ψ' C' s
  | .of (.inl A) => ψ.app A
  | .of (.inr W) => c.app W
  | .unit => (Functor.Monoidal.εIso G).symm
  | .tensor s t => (Functor.Monoidal.μIso G _ _).symm ≪≫ (imageTreeIso ψ c s ⊗ᵢ imageTreeIso ψ c t)

end Trees

variable {𝒟 𝒲 𝒥 𝒞 𝒰 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲]
  [MonoidalCategory 𝒲] [Category* 𝒥] [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
  [Category* 𝒰] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲}
  {ι : e ⋙ Ψ ⟶ j ⋙ C}
  {𝒟' 𝒲' 𝒥' 𝒞' : Type*} [Category* 𝒟'] [MonoidalCategory 𝒟'] [Category* 𝒲']
  [MonoidalCategory 𝒲'] [Category* 𝒥'] [Category* 𝒞'] [MonoidalCategory 𝒞'] [BraidedCategory 𝒞']
  {Ψ' : 𝒟' ⥤ 𝒞'} [Ψ'.Monoidal] {C' : 𝒲' ⥤ 𝒞'} [C'.OplaxMonoidal] {e' : 𝒥' ⥤ 𝒟'} {j' : 𝒥' ⥤ 𝒲'}
  {ι' : e' ⋙ Ψ' ⟶ j' ⋙ C'} {G : 𝒞 ⥤ 𝒞'} [G.Braided] {K : 𝒟' ⥤ 𝒟} [K.Monoidal] {L : 𝒲' ⥤ 𝒲}
  [L.Monoidal]

/-- The maps of products of images. -/
private theorem exists_isLabelMap {ψ : K ⋙ Ψ ⋙ G ≅ Ψ'} [NatTrans.IsMonoidal ψ.hom]
    {c : L ⋙ C ⋙ G ≅ C'} (hc : ∀ W W', δ (L ⋙ C ⋙ G) W W' ≫ (c.hom.app W ⊗ₘ c.hom.app W') =
      c.hom.app (W ⊗ W') ≫ δ C' W W')
    (hι : ∀ J, ∃ f : labelProduct Ψ C (fixedLabel (K.obj (e'.obj J))) ⟶
      labelProduct Ψ C (movingLabel (L.obj (j'.obj J))), IsLabelMap ι f ∧
        G.map f ≫ c.hom.app (j'.obj J) = ψ.hom.app (e'.obj J) ≫ ι'.app J) {s t}
    {f' : labelProduct Ψ' C' s ⟶ labelProduct Ψ' C' t} (hf : IsLabelMap ι' f') :
    ∃ f : labelProduct Ψ C (imageTree K L s) ⟶ labelProduct Ψ C (imageTree K L t),
      IsLabelMap ι f ∧ G.map f ≫ (imageTreeIso ψ c t).hom = (imageTreeIso ψ c s).hom ≫ f' := by
  induction hf with
  | id s => exact ⟨_, .id _, by simp⟩
  | comp hf hg h₁ h₂ =>
    obtain ⟨f, hf, e₁⟩ := h₁
    obtain ⟨g, hg, e₂⟩ := h₂
    exact ⟨_, hf.comp hg, by rw [G.map_comp, Category.assoc, e₂, reassoc_of% e₁]⟩
  | tensor hf hf' h₁ h₂ =>
    obtain ⟨f, hf, e₁⟩ := h₁
    obtain ⟨g, hg, e₂⟩ := h₂
    exact ⟨_, hf.tensor hg, map_tensorHom_comp e₁ e₂⟩
  | associator r s t => exact ⟨_, .associator _ _ _, map_associator_comp _ _ _⟩
  | associator_inv r s t =>
    exact ⟨_, .associator_inv _ _ _, map_inv_comp (map_associator_comp _ _ _)⟩
  | leftUnitor s => exact ⟨_, .leftUnitor _, map_leftUnitor_comp _⟩
  | leftUnitor_inv s => exact ⟨_, .leftUnitor_inv _, map_inv_comp (map_leftUnitor_comp _)⟩
  | braiding s t => exact ⟨_, .braiding _ _, map_braiding_comp _ _⟩
  | fixed f => exact ⟨_, .fixed (K.map f), ψ.hom.naturality f⟩
  | moving f => exact ⟨_, .moving (L.map f), c.hom.naturality f⟩
  | unit => exact ⟨_, .comp .unit (.fixed (ε K)), map_ε_comp ψ.hom⟩
  | counit =>
    exact ⟨_, .comp (.fixed (η K)) .counit, map_inv_comp
      (i := Functor.Monoidal.εIso Ψ ≪≫ Ψ.mapIso (Functor.Monoidal.εIso K))
      (i' := Functor.Monoidal.εIso Ψ') (map_ε_comp ψ.hom)⟩
  | mul A B => exact ⟨_, .comp (.mul _ _) (.fixed (μ K A B)), map_μ_comp ψ.hom A B⟩
  | comul A B =>
    exact ⟨_, .comp (.fixed (δ K A B)) (.comul _ _), map_inv_comp
      (i := Functor.Monoidal.μIso Ψ _ _ ≪≫ Ψ.mapIso (Functor.Monoidal.μIso K A B))
      (i' := Functor.Monoidal.μIso Ψ' A B) (map_μ_comp ψ.hom A B)⟩
  | insert J => exact hι J
  | join W W' =>
    exact ⟨_, .comp (.moving (δ L W W')) (.join _ _), (map_δ_comp W W').trans (hc W W')⟩

/-- **Functors that agree on labels** after a functor agree on the images of the labels. -/
theorem AgreeOnLabels.of_images {ψ : K ⋙ Ψ ⋙ G ≅ Ψ'} [NatTrans.IsMonoidal ψ.hom]
    {c : L ⋙ C ⋙ G ≅ C'} (hc : ∀ W W', δ (L ⋙ C ⋙ G) W W' ≫ (c.hom.app W ⊗ₘ c.hom.app W') =
      c.hom.app (W ⊗ W') ≫ δ C' W W')
    (hι : ∀ J, ∃ f : labelProduct Ψ C (fixedLabel (K.obj (e'.obj J))) ⟶
      labelProduct Ψ C (movingLabel (L.obj (j'.obj J))), IsLabelMap ι f ∧
        G.map f ≫ c.hom.app (j'.obj J) = ψ.hom.app (e'.obj J) ≫ ι'.app J) {F F' : 𝒞' ⥤ 𝒰}
    (h : AgreeOnLabels ι (G ⋙ F) (G ⋙ F')) : AgreeOnLabels ι' F F' := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun s => F.mapIso (imageTreeIso ψ c s).symm ≪≫ φ (imageTree K L s) ≪≫
    F'.mapIso (imageTreeIso ψ c s), fun {s t f'} hf => ?_⟩
  obtain ⟨f, hf, e⟩ := exists_isLabelMap hc hι hf
  have h₁ : f' ≫ (imageTreeIso ψ c t).inv = (imageTreeIso ψ c s).inv ≫ G.map f := by
    rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]
  have h₂ := hφ hf
  simp only [Functor.comp_map] at h₂
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← F.map_comp_assoc, h₁]
  simp only [F.map_comp, Category.assoc, reassoc_of% h₂, ← F'.map_comp, e]

end SatakeTheory.MainEquivalence

end
