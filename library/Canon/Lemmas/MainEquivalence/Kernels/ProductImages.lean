import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Images of arrows to products

A monoidal functor sends arrows to a product to arrows to a product.  Up to equalities of objects
these images are unique, natural and compatible with composites of functors.

## Main definitions

* `MainEquivalence.IsProductImage`: an arrow to a product is the image of another one.

## Main results

* `MainEquivalence.IsProductImage.comp`: composites of functors.
* `MainEquivalence.IsProductImage.naturality`: images of equal composites.
* `MainEquivalence.IsProductImage.comp_of_images`: the same for images computed in two ways.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

section

variable {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* E] [MonoidalCategory E]

/-- An arrow to a product is the image of another one under a monoidal functor, up to equalities of
objects. -/
def IsProductImage (F : C ⥤ D) [F.Monoidal] {M A B : C} (φ : M ⟶ A ⊗ B) {M' A' B' : D}
    (φ' : M' ⟶ A' ⊗ B') : Prop :=
  ∃ (h : M' = F.obj M) (hA : F.obj A = A') (hB : F.obj B = B'),
    φ' = eqToHom h ≫ F.map φ ≫ δ F A B ≫ (eqToHom hA ⊗ₘ eqToHom hB)

variable {F : C ⥤ D} [F.Monoidal] {G : D ⥤ E} [G.Monoidal] {H : C ⥤ E} [H.Monoidal]

/-- Comparisons with products under composites of functors. -/
theorem map_δ_comp_δ (e : F ⋙ G = H) [NatTrans.IsMonoidal (eqToHom e)] (A B : C) :
    G.map (δ F A B) ≫ δ G _ _ = eqToHom (Functor.congr_obj e (A ⊗ B)) ≫ δ H A B ≫
      (eqToHom (Functor.congr_obj e A).symm ⊗ₘ eqToHom (Functor.congr_obj e B).symm) := by
  have h := NatTrans.IsMonoidal.tensor (τ := eqToHom e) A B
  rw [eqToHom_app, eqToHom_app, eqToHom_app, comp_μ, Category.assoc] at h
  have h₁ : (eqToHom (Functor.congr_obj e A).symm ⊗ₘ eqToHom (Functor.congr_obj e B).symm) ≫
      (eqToHom (Functor.congr_obj e A) ⊗ₘ eqToHom (Functor.congr_obj e B)) = 𝟙 _ := by simp
  have h₂ : G.map (δ F A B) ≫ δ G _ _ ≫ μ G _ _ ≫ G.map (μ F A B) = 𝟙 _ := by simp
  refine (cancel_mono ((eqToHom (Functor.congr_obj e A) ⊗ₘ eqToHom (Functor.congr_obj e B)) ≫
    μ H A B)).1 ?_
  simp only [Category.assoc]
  rw [← h, reassoc_of% h₂, h, reassoc_of% h₁, Functor.Monoidal.δ_μ, Category.comp_id]

variable {M A B : C} {φ : M ⟶ A ⊗ B} {M' A' B' : D} {φ' : M' ⟶ A' ⊗ B'} {M'' A'' B'' : E}
  {φ'' : M'' ⟶ A'' ⊗ B''}

/-- Images of images are images under the composite. -/
theorem IsProductImage.comp (e : F ⋙ G = H) [NatTrans.IsMonoidal (eqToHom e)]
    (h : IsProductImage F φ φ') (h' : IsProductImage G φ' φ'') : IsProductImage H φ φ'' := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
  refine ⟨Functor.congr_obj e M, (Functor.congr_obj e A).symm, (Functor.congr_obj e B).symm, ?_⟩
  have h₁ := Functor.congr_hom e φ
  rw [Functor.comp_map] at h₁
  simp [h₁, map_δ_comp_δ e]

theorem IsProductImage.eq {φ₁ : M' ⟶ A' ⊗ B'} (h : IsProductImage F φ φ')
    (h' : IsProductImage F φ φ₁) : φ' = φ₁ := by
  obtain ⟨_, _, _, rfl⟩ := h
  obtain ⟨_, _, _, rfl⟩ := h'
  rfl

theorem exists_isProductImage (hM : M' = F.obj M) (hA : F.obj A = A') (hB : F.obj B = B') :
    ∃ φ' : M' ⟶ A' ⊗ B', IsProductImage F φ φ' :=
  ⟨_, hM, hA, hB, rfl⟩

/-- Images under a composite are images of images. -/
theorem IsProductImage.of_comp (e : F ⋙ G = H) [NatTrans.IsMonoidal (eqToHom e)]
    (h : IsProductImage F φ φ') (h' : IsProductImage H φ φ'') : IsProductImage G φ' φ'' := by
  obtain ⟨rfl, rfl, rfl, h₁⟩ := id h
  obtain ⟨rfl, rfl, rfl, h₂⟩ := id h'
  obtain ⟨φ₁, h₃⟩ := exists_isProductImage (F := G) (φ := φ') (Functor.congr_obj e M).symm
    (Functor.congr_obj e A) (Functor.congr_obj e B)
  exact (h.comp e h₃).eq h' ▸ h₃

/-- Images of equal composites are equal. -/
theorem IsProductImage.naturality {N A₁ B₁ : C} {ψ : N ⟶ A₁ ⊗ B₁} {N' A₁' B₁' : D}
    {ψ' : N' ⟶ A₁' ⊗ B₁'} (h : IsProductImage F φ φ') (h' : IsProductImage F ψ ψ') {m : M ⟶ N}
    {a : A ⟶ A₁} {b : B ⟶ B₁} (hm : φ ≫ (a ⊗ₘ b) = m ≫ ψ) {m' : M' ⟶ N'} {a' : A' ⟶ A₁'}
    {b' : B' ⟶ B₁'}
    (h₁ : ∃ h h', m' = eqToHom h ≫ F.map m ≫ eqToHom h')
    (h₂ : ∃ h h', a' = eqToHom h ≫ F.map a ≫ eqToHom h')
    (h₃ : ∃ h h', b' = eqToHom h ≫ F.map b ≫ eqToHom h') : φ' ≫ (a' ⊗ₘ b') = m' ≫ ψ' := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
  obtain ⟨_, _, rfl⟩ := h₁
  obtain ⟨_, _, rfl⟩ := h₂
  obtain ⟨_, _, rfl⟩ := h₃
  have := congrArg F.map hm
  simp only [Functor.map_comp] at this
  simp [← reassoc_of% this]

/-- Images of arrows with a changed second factor. -/
theorem IsProductImage.exists_comp_whiskerLeft {B₁ : C} {b : B ⟶ B₁}
    (h : IsProductImage F (φ ≫ A ◁ b) φ') : ∃ (φ₁ : M' ⟶ A' ⊗ F.obj B) (e : F.obj B₁ = B'),
      IsProductImage F φ φ₁ ∧ φ' = φ₁ ≫ A' ◁ (F.map b ≫ eqToHom e) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, by simp⟩

variable {C' B₀ : Type*} [Category* C'] [MonoidalCategory C'] [Category* B₀] [MonoidalCategory B₀]
  {o : C ⥤ C'} [o.Monoidal] {g : C' ⥤ E} [g.Monoidal] {v : B₀ ⥤ D} [v.Monoidal] {w : B₀ ⥤ E}
  [w.Monoidal] (h₁ : o ⋙ g = H) (h₂ : F ⋙ G = H) (h₃ : v ⋙ G = w) [NatTrans.IsMonoidal (eqToHom h₁)]
  [NatTrans.IsMonoidal (eqToHom h₂)] [NatTrans.IsMonoidal (eqToHom h₃)]

include h₁ h₂ h₃ in
/-- Images of equal composites, computed in two ways: over `D`, and over `C'`, where the second
factor has been changed by an arrow `t`. -/
theorem IsProductImage.comp_of_images {N P Q : B₀} {ψ : N ⟶ P ⊗ Q}
    -- over `D`
    {M₀ A₀ L₀ N₀ P₀ Q₀ : D} (hM : M₀ = F.obj M) (hA : F.obj A = A₀) (hB : F.obj B = L₀)
    (hN : N₀ = v.obj N) (hP : v.obj P = P₀) (hQ : v.obj Q = Q₀) {m : M₀ ⟶ N₀} {a : A₀ ⟶ P₀}
    {b : L₀ ⟶ Q₀} (hm : ∀ {φ' : M₀ ⟶ A₀ ⊗ L₀} (_ : IsProductImage F φ φ') {ψ' : N₀ ⟶ P₀ ⊗ Q₀}
      (_ : IsProductImage v ψ ψ'), φ' ≫ (a ⊗ₘ b) = m ≫ ψ')
    -- over `C'`
    {M₁ A₁ L₁ K₁ : C'} {φ₁ : M₁ ⟶ A₁ ⊗ L₁} (hφ₁ : IsProductImage o φ φ₁) {t : L₁ ⟶ K₁}
    {N'' P'' Q'' : E} (hφ'' : IsProductImage g (φ₁ ≫ A₁ ◁ t) φ'') {ψ'' : N'' ⟶ P'' ⊗ Q''}
    (hψ'' : IsProductImage w ψ ψ'') {m'' : M'' ⟶ N''} {a'' : A'' ⟶ P''} {b'' : B'' ⟶ Q''}
    (hm'' : ∃ h h', m'' = eqToHom h ≫ G.map m ≫ eqToHom h')
    (ha'' : ∃ h h', a'' = eqToHom h ≫ G.map a ≫ eqToHom h')
    (hb'' : ∃ h h' h'', g.map t ≫ eqToHom h ≫ b'' = eqToHom h' ≫ G.map b ≫ eqToHom h'') :
    φ'' ≫ (a'' ⊗ₘ b'') = m'' ≫ ψ'' := by
  obtain ⟨φ₂, e, hφ₂, rfl⟩ := hφ''.exists_comp_whiskerLeft
  obtain ⟨φ', hφ'⟩ := exists_isProductImage (φ := φ) hM hA hB
  obtain ⟨ψ', hψ'⟩ := exists_isProductImage (φ := ψ) hN hP hQ
  obtain ⟨h, h', h'', hb⟩ := hb''
  rw [← (hφ'.of_comp h₂ (hφ₁.comp h₁ hφ₂)).naturality (hψ'.of_comp h₃ hψ'') (hm hφ' hψ') hm'' ha''
    ⟨h', h'', hb⟩, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.assoc]

end

end MainEquivalence
