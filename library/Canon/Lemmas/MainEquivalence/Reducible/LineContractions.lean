import Canon.Lemmas.MainEquivalence.Reducible.ExteriorForms

/-!
# Contractions with the powers of a form

Let `r` and `q` be monoidal functors to a braided category.  A form on the exterior product of `L`
and `V` contracts products with `V`.  Let the forms on the products of the powers of `L` with
objects `V n` be the powers of a form that factors over an invertible object `l`.  Then the
contraction with the form of degree `n` is the contraction with `l`, `n` times.

## Main definition and results

* `MainEquivalence.exists_lineIsos`: sequences of invertible objects with the same steps.
* `MainEquivalence.contraction_step`: contraction with a product of forms.
* `MainEquivalence.lineContraction`: contraction with a form on an invertible object.
* `MainEquivalence.contraction_eq`: contraction with a form that factors.
* `MainEquivalence.exteriorMul_comp_value`: values of products of forms.
* `MainEquivalence.chainContraction_eq`, `MainEquivalence.exists_chainContraction_eq`: contractions
  with the powers of a form.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

section Lines

variable {W : Type*} [Category* W] [MonoidalCategory W] {l : W} {A B : ℕ → W}

/-- **Sequences of invertible objects with the same steps** are isomorphic. -/
theorem exists_lineIsos [(tensorRight l).Full] [(tensorRight l).Faithful]
    (a : ∀ n, A (n + 1) ⊗ l ≅ A n) (b : ∀ n, B (n + 1) ⊗ l ≅ B n) (x₀ : A 0 ≅ B 0) :
    ∃ x : ∀ n, A n ≅ B n, x 0 = x₀ ∧
      ∀ n, (a n).hom ≫ (x n).hom = (x (n + 1)).hom ▷ l ≫ (b n).hom := by
  let x (n : ℕ) : A n ≅ B n := n.rec x₀ fun n x => (tensorRight l).preimageIso
    (a n ≪≫ x ≪≫ (b n).symm)
  refine ⟨x, rfl, fun n => ?_⟩
  have h : (x (n + 1)).hom ▷ l = (a n).hom ≫ (x n).hom ≫ (b n).inv := (tensorRight l).map_preimage _
  rw [h]
  simp

end Lines

variable {D T W : Type*} [Category* D] [MonoidalCategory D] [Category* T] [MonoidalCategory T]
  [Category* W] [MonoidalCategory W] [BraidedCategory W] (r : T ⥤ W) [r.Monoidal] (q : D ⥤ W)
  [q.Monoidal]

/-- **Contraction with a product of forms** is one contraction after the other. -/
theorem contraction_step {L₁ L₂ L K₀ K' K : T} {c₁₂ : L₁ ⊗ L₂ ⟶ L} {c₃ : L ⊗ K₀ ⟶ K} [IsIso c₃]
    {c₂ : L₂ ⊗ K₀ ⟶ K'} [IsIso c₂] {c₁ : L₁ ⊗ K' ⟶ K} [IsIso c₁]
    (h : c₁₂ ▷ K₀ ≫ c₃ = (α_ _ _ _).hom ≫ L₁ ◁ c₂ ≫ c₁) {V₁ V₂ V : D} {π : V₁ ⊗ V₂ ⟶ V}
    {e₁ : r.obj L₁ ⊗ q.obj V₁ ⟶ 𝟙_ W} {e₂ : r.obj L₂ ⊗ q.obj V₂ ⟶ 𝟙_ W}
    {e : r.obj L ⊗ q.obj V ⟶ 𝟙_ W} (he : exteriorMul r q c₁₂ π ≫ e = (e₁ ⊗ₘ e₂) ≫ (λ_ _).hom)
    (Y : D) : r.obj K ◁ q.map ((α_ V₁ V₂ Y).inv ≫ π ▷ Y) ≫ contraction r q c₃ e Y =
      contraction r q c₁ e₁ (V₂ ⊗ Y) ≫ contraction r q c₂ e₂ Y := by
  have h₁ := exteriorMul_associativity r q h (π := π) (π₃ := 𝟙 (V ⊗ Y)) (π₂ := 𝟙 (V₂ ⊗ Y))
    (π₁ := (α_ V₁ V₂ Y).inv ≫ π ▷ Y) (by simp)
  have h₂ : exteriorMul r q c₁ ((α_ V₁ V₂ Y).inv ≫ π ▷ Y) =
      exteriorMul r q c₁ (𝟙 (V₁ ⊗ V₂ ⊗ Y)) ≫ r.obj K ◁ q.map ((α_ V₁ V₂ Y).inv ≫ π ▷ Y) := by
    rw [exteriorMul, exteriorMul, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, q.map_id, Category.comp_id]
  rw [← cancel_epi (exteriorMul r q c₁ (𝟙 (V₁ ⊗ V₂ ⊗ Y))), ← reassoc_of% h₂,
    ← cancel_epi (_ ◁ exteriorMul r q c₂ (𝟙 (V₂ ⊗ Y))), ← cancel_epi (α_ _ _ _).hom,
    ← reassoc_of% h₁]
  simp only [contraction, IsIso.hom_inv_id_assoc, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, IsIso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, he, tensorHom_def]
  monoidal

private theorem tensorμ_comp_braiding {l K' A Y : W} (e : A ⊗ l ⟶ 𝟙_ W) :
    tensorμ A l K' Y ≫ (α_ _ _ _).inv ≫
        ((β_ A K').hom ▷ l ≫ (α_ _ _ _).hom ≫ K' ◁ e ≫ (ρ_ _).hom) ▷ Y =
      e ▷ (K' ⊗ Y) ≫ (λ_ _).hom := by
  have h : e ▷ K' ≫ (λ_ K').hom = (β_ (A ⊗ l) K').hom ≫ K' ◁ e ≫ (ρ_ _).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
    simp
  have h' : e ▷ (K' ⊗ Y) ≫ (λ_ _).hom = (α_ _ _ _).inv ≫ (e ▷ K' ≫ (λ_ K').hom) ▷ Y := by
    simp
  rw [h', h, BraidedCategory.braiding_tensor_left_hom, tensorμ]
  monoidal

/-- **Contraction with a form on an invertible object** `l`. -/
def lineContraction {L₁ K' K : T} (c : L₁ ⊗ K' ≅ K) {l : W} (e : r.obj L₁ ⊗ l ≅ 𝟙_ W) :
    r.obj K ⊗ l ≅ r.obj K' :=
  whiskerRightIso ((Functor.Monoidal.μIso r _ _ ≪≫ r.mapIso c).symm ≪≫ β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ e ≪≫ ρ_ _

private theorem whiskerRight_lineContraction {L₁ K' K : T} (c : L₁ ⊗ K' ≅ K) {l : W}
    (e : r.obj L₁ ⊗ l ≅ 𝟙_ W) : (μ r _ _ ≫ r.map c.hom) ▷ l ≫ (lineContraction r c e).hom =
      (β_ _ _).hom ▷ l ≫ (α_ _ _ _).hom ≫ _ ◁ e.hom ≫ (ρ_ _).hom := by
  change (Functor.Monoidal.μIso r _ _ ≪≫ r.mapIso c).hom ▷ l ≫
    ((Functor.Monoidal.μIso r _ _ ≪≫ r.mapIso c).inv ≫ (β_ _ _).hom) ▷ l ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
  rfl

/-- **Contraction with a form that factors.** -/
theorem contraction_eq {L₁ K' K : T} (c : L₁ ⊗ K' ≅ K) {l : W} {e : r.obj L₁ ⊗ l ≅ 𝟙_ W}
    {V : D} (θ : q.obj V ⟶ l) (Y : D) : contraction r q c.hom (r.obj L₁ ◁ θ ≫ e.hom) Y =
      r.obj K ◁ (δ q V Y ≫ θ ▷ _) ≫ (α_ _ _ _).inv ≫ (lineContraction r c e).hom ▷ _ := by
  have h : exteriorMul r q c.hom (𝟙 (V ⊗ Y)) ≫ r.obj K ◁ (δ q V Y ≫ θ ▷ _) =
      tensorμ _ _ _ _ ≫ _ ◁ θ ▷ _ ≫ (μ r _ _ ≫ r.map c.hom) ▷ _ := by
    rw [exteriorMul, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, q.map_id]
    simp [tensorHom_def']
  have h₁ := tensorμ_natural_left (𝟙 (r.obj L₁)) θ (r.obj K') (q.obj Y)
  rw [id_tensorHom, id_whiskerRight, id_tensorHom] at h₁
  rw [contraction, IsIso.inv_comp_eq, reassoc_of% h, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, whiskerRight_lineContraction, ← reassoc_of% h₁, tensorμ_comp_braiding,
    comp_whiskerRight_assoc]

/-- Contraction is natural in the second factor. -/
theorem whiskerLeft_contraction {L₁ K' K : T} (c : L₁ ⊗ K' ⟶ K) [IsIso c] {V : D}
    (e : r.obj L₁ ⊗ q.obj V ⟶ 𝟙_ W) {Y Y' : D} (g : Y ⟶ Y') :
    r.obj K ◁ q.map (V ◁ g) ≫ contraction r q c e Y' = contraction r q c e Y ≫ _ ◁ q.map g := by
  have h : exteriorMul r q c (𝟙 (V ⊗ Y)) ≫ r.obj K ◁ q.map (V ◁ g) =
      _ ◁ _ ◁ q.map g ≫ exteriorMul r q c (𝟙 (V ⊗ Y')) :=
    (exteriorMul_naturality r q c (by simp)).symm
  rw [contraction, contraction, ← cancel_epi (exteriorMul r q c (𝟙 (V ⊗ Y))), reassoc_of% h,
    IsIso.hom_inv_id_assoc, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

section Values

variable {A D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* D'] [MonoidalCategory D'] [Category* T'] [MonoidalCategory T'] {E : A ⥤ W} [E.Braided]
  {F' : D' ⥤ A} [F'.Monoidal] {G' : T' ⥤ A} [G'.Monoidal] {d : D' ⥤ D} [d.Monoidal] {t : T' ⥤ T}
  [t.Monoidal] {r q} (ω : F' ⋙ E ≅ d ⋙ q) (θ : G' ⋙ E ≅ t ⋙ r) [NatTrans.IsMonoidal ω.hom]
  [NatTrans.IsMonoidal θ.hom]

/-- Values of products of forms. -/
theorem exteriorMul_comp_value {K₁ K₂ K₃ : T'} {c : K₁ ⊗ K₂ ⟶ K₃} {X₁ X₂ X₃ : D'}
    {π : X₁ ⊗ X₂ ⟶ X₃} {φ₁ : G'.obj K₁ ⊗ F'.obj X₁ ⟶ 𝟙_ A} {φ₂ : G'.obj K₂ ⊗ F'.obj X₂ ⟶ 𝟙_ A}
    {φ₃ : G'.obj K₃ ⊗ F'.obj X₃ ⟶ 𝟙_ A}
    (h : exteriorMul G' F' c π ≫ φ₃ = (φ₁ ⊗ₘ φ₂) ≫ (λ_ _).hom) :
    exteriorMul r q (μ t _ _ ≫ t.map c) (μ d _ _ ≫ d.map π) ≫ (exteriorIso ω θ K₃ X₃).inv ≫
        E.map φ₃ ≫ η E =
      (((exteriorIso ω θ K₁ X₁).inv ≫ E.map φ₁ ≫ η E) ⊗ₘ
        ((exteriorIso ω θ K₂ X₂).inv ≫ E.map φ₂ ≫ η E)) ≫ (λ_ _).hom := by
  have h₁ := μ_comp_exteriorIso ω θ c π
  rw [← Iso.eq_comp_inv, Category.assoc] at h₁
  have h₂ := Functor.OplaxMonoidal.left_unitality_hom E (𝟙_ A)
  rw [← cancel_epi ((exteriorIso ω θ K₁ X₁).hom ⊗ₘ (exteriorIso ω θ K₂ X₂).hom), ← reassoc_of% h₁,
    ← E.map_comp_assoc, h, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, E.map_comp, Category.assoc, ← μ_natural_assoc, ← h₂, Category.assoc,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, ← leftUnitor_naturality, ← tensorHom_comp_tensorHom,
    tensorHom_def (η E), Category.assoc, Category.assoc]

end Values

variable {r q} {𝒳 𝒴 : Type*} [Category* 𝒳] [MonoidalCategory 𝒳] [Category* 𝒴] [MonoidalCategory 𝒴]
  {v : 𝒴 ⥤ D} [v.Monoidal] {v' : 𝒳 ⥤ T} [v'.Monoidal] {χ : ℕ → 𝒳} (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1))
  (i : 𝟙_ _ ≅ χ 0) {K : ℕ → T} (c : ∀ n, v'.obj (χ 1) ⊗ K n ≅ K (n + 1)) {𝒱 : ℕ → 𝒴}
  {π : ∀ n, 𝒱 1 ⊗ 𝒱 n ⟶ 𝒱 (n + 1)} {e : ∀ n, r.obj (v'.obj (χ n)) ⊗ q.obj (v.obj (𝒱 n)) ⟶ 𝟙_ W}
  (he : ∀ n, exteriorMul r q (μ v' _ _ ≫ v'.map (p n).hom) (μ v _ _ ≫ v.map (π n)) ≫ e (n + 1) =
    (e 1 ⊗ₘ e n) ≫ (λ_ _).hom) {Y : D} {B : ℕ → D} (β : ∀ n, v.obj (𝒱 n) ⊗ Y ≅ B n)
  {s : ∀ n, v.obj (𝒱 1) ⊗ B n ⟶ B (n + 1)} (hs : ∀ n, _ ◁ (β n).hom ≫ s n =
    (α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (π n)) ▷ Y ≫ (β (n + 1)).hom)

include he hs in
/-- One step of the contraction with the powers of a form. -/
theorem whiskerLeft_comp_chainContraction (n : ℕ) : r.obj (K (n + 1)) ◁ q.map (s n) ≫
      _ ◁ q.map (β (n + 1)).inv ≫ contraction r q (chainIso v' p i c (n + 1)).hom (e (n + 1)) Y =
    contraction r q (c n).hom (e 1) (B n) ≫ _ ◁ q.map (β n).inv ≫
      contraction r q (chainIso v' p i c n).hom (e n) Y := by
  have h := contraction_step r q (whiskerRight_chainIso v' p i c n) (he n) Y
  have h₁ : s n ≫ (β (n + 1)).inv = _ ◁ (β n).inv ≫ (α_ _ _ _).inv ≫
      (μ v _ _ ≫ v.map (π n)) ▷ Y := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← hs,
      MonoidalCategory.whiskerLeft_inv_hom_assoc]
  have h₂ := whiskerLeft_contraction r q (c n).hom (e 1) (β n).inv
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← q.map_comp, h₁, q.map_comp,
    MonoidalCategory.whiskerLeft_comp_assoc, h, reassoc_of% h₂]

variable [∀ n, Epi (r.obj (K (n + 1)) ◁ q.map (s n))] {l : W} {θ : q.obj (v.obj (𝒱 1)) ⟶ l}
  {e₁ : r.obj (v'.obj (χ 1)) ⊗ l ≅ 𝟙_ W} (h₁ : e 1 = _ ◁ θ ≫ e₁.hom) {G' : ℕ → W}
  {Φ : ∀ n, q.obj (B n) ⟶ G' n} {s' : ∀ n, l ⊗ G' n ⟶ G' (n + 1)}
  (hΦ : ∀ n, q.map (s n) ≫ Φ (n + 1) = δ q _ _ ≫ (θ ⊗ₘ Φ n) ≫ s' n) {N : W}
  {u : ∀ n, r.obj (K n) ⊗ G' n ⟶ N} (hu : ∀ n, r.obj (K (n + 1)) ◁ s' n ≫ u (n + 1) =
    (α_ _ _ _).inv ≫ (lineContraction r (c n) e₁).hom ▷ _ ≫ u n)

include he hs h₁ hΦ hu in
/-- **Contractions with the powers of a form** are powers of the contraction with an
invertible object. -/
theorem chainContraction_eq {f : r.obj (K 0) ⊗ q.obj Y ⟶ N} (h₀ : _ ◁ q.map (β 0).inv ≫
      contraction r q (chainIso v' p i c 0).hom (e 0) Y ≫ f = _ ◁ Φ 0 ≫ u 0) :
    ∀ n, r.obj (K n) ◁ q.map (β n).inv ≫ contraction r q (chainIso v' p i c n).hom (e n) Y ≫ f =
      _ ◁ Φ n ≫ u n
  | 0 => h₀
  | n + 1 => by
    have h := whiskerLeft_comp_chainContraction p i c he β hs n
    rw [← cancel_epi (r.obj (K (n + 1)) ◁ q.map (s n)), reassoc_of% h,
      chainContraction_eq h₀ n, h₁, contraction_eq]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (q.map _), hΦ]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hu]
    rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc, tensorHom_def,
      MonoidalCategory.whiskerLeft_comp_assoc]

instance {L K₀ K : T} (c : L ⊗ K₀ ⟶ K) [IsIso c] {V : D} (e : r.obj L ⊗ q.obj V ⟶ 𝟙_ W) [IsIso e]
    (Y : D) : IsIso (contraction r q c e Y) := by
  unfold contraction
  infer_instance

include he hs h₁ hΦ hu in
/-- **A map from the contractions with the powers of a form**, if that of degree zero is an
isomorphism. -/
theorem exists_chainContraction_eq [IsIso (e 0)] :
    ∃ (f : r.obj (K 0) ⊗ q.obj Y ⟶ N) (j : r.obj (K 0) ⊗ q.obj Y ≅ r.obj (K 0) ⊗ q.obj (B 0)),
      f = j.hom ≫ _ ◁ Φ 0 ≫ u 0 ∧ ∀ n, r.obj (K n) ◁ q.map (β n).inv ≫
        contraction r q (chainIso v' p i c n).hom (e n) Y ≫ f = _ ◁ Φ n ≫ u n := by
  let A := r.obj (K 0) ◁ q.map (β 0).inv ≫ contraction r q (chainIso v' p i c 0).hom (e 0) Y
  have : IsIso A := inferInstance
  exact ⟨(asIso A).inv ≫ _ ◁ Φ 0 ≫ u 0, (asIso A).symm, rfl, chainContraction_eq p i c he β hs h₁ hΦ
    hu ((Category.assoc _ _ _).symm.trans ((asIso A).hom_inv_id_assoc _))⟩

end MainEquivalence
