/-
Two tools for computing in a localized category: maps joined by a cylinder are identified, and a
criterion for an object to corepresent a functor.
-/
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Tools for hom-sets of a localized category

Let `W` be a class of morphisms of a category `C`.

* `CategoryTheory.MorphismProperty.IsInvertedBy.map_eq_of_cylinder`: if `i₀ i₁ : X ⟶ Z` have a
  common retraction `p : Z ⟶ X` in `W`, then every functor inverting `W` identifies `i₀` and `i₁`;
  hence it identifies `i₀ ≫ H` and `i₁ ≫ H` for every `H : Z ⟶ Y` ("homotopic maps become equal").
* `CategoryTheory.MorphismProperty.IsInvertedBy.map_eq_of_section`: dually, two morphisms
  `e₀ e₁ : Z ⟶ X` with a common section in `W` are identified ("path object").
* `CategoryTheory.Localization.Construction.bijective_of_corepresents`: a criterion for
  `W.Q.obj S` to corepresent a functor `F` on `W.Localization`, in terms of maps
  `θ X : F (Q X) → (Q S ⟶ Q X)` that are natural for the morphisms of `C` only.
-/

universe w v u v' u'

namespace CategoryTheory

open Category

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Two morphisms `i₀ i₁ : X ⟶ Z` with a common retraction `p : Z ⟶ X` that lies in `W` are
identified by every functor inverting `W`. -/
theorem MorphismProperty.IsInvertedBy.map_eq_of_cylinder {W : MorphismProperty C} {L : C ⥤ D}
    (hL : W.IsInvertedBy L) {X Z : C} {i₀ i₁ : X ⟶ Z} {p : Z ⟶ X} (hp : W p)
    (h₀ : i₀ ≫ p = 𝟙 X) (h₁ : i₁ ≫ p = 𝟙 X) : L.map i₀ = L.map i₁ := by
  have : IsIso (L.map p) := hL p hp
  rw [← cancel_mono (L.map p), ← L.map_comp, ← L.map_comp, h₀, h₁]

/-- If `i₀ i₁ : X ⟶ Z` have a common retraction in `W`, a functor inverting `W` identifies the
two ends `i₀ ≫ H` and `i₁ ≫ H` of every morphism `H : Z ⟶ Y` out of `Z`. -/
theorem MorphismProperty.IsInvertedBy.map_comp_eq_of_cylinder {W : MorphismProperty C}
    {L : C ⥤ D} (hL : W.IsInvertedBy L) {X Z Y : C} {i₀ i₁ : X ⟶ Z} {p : Z ⟶ X} (hp : W p)
    (h₀ : i₀ ≫ p = 𝟙 X) (h₁ : i₁ ≫ p = 𝟙 X) (H : Z ⟶ Y) :
    L.map (i₀ ≫ H) = L.map (i₁ ≫ H) := by
  rw [L.map_comp, L.map_comp, hL.map_eq_of_cylinder hp h₀ h₁]

/-- Two morphisms `e₀ e₁ : Z ⟶ X` with a common section `c : X ⟶ Z` that lies in `W` are
identified by every functor inverting `W`. -/
theorem MorphismProperty.IsInvertedBy.map_eq_of_section {W : MorphismProperty C} {L : C ⥤ D}
    (hL : W.IsInvertedBy L) {X Z : C} {e₀ e₁ : Z ⟶ X} {c : X ⟶ Z} (hc : W c)
    (h₀ : c ≫ e₀ = 𝟙 X) (h₁ : c ≫ e₁ = 𝟙 X) : L.map e₀ = L.map e₁ := by
  have : IsIso (L.map c) := hL c hc
  rw [← cancel_epi (L.map c), ← L.map_comp, ← L.map_comp, h₀, h₁]

/-- If `e₀ e₁ : Z ⟶ X` have a common section in `W`, a functor inverting `W` identifies the two
ends `H ≫ e₀` and `H ≫ e₁` of every morphism `H : A ⟶ Z` into `Z` ("maps joined by a path object
become equal"). -/
theorem MorphismProperty.IsInvertedBy.map_comp_eq_of_section {W : MorphismProperty C}
    {L : C ⥤ D} (hL : W.IsInvertedBy L) {A X Z : C} {e₀ e₁ : Z ⟶ X} {c : X ⟶ Z} (hc : W c)
    (h₀ : c ≫ e₀ = 𝟙 X) (h₁ : c ≫ e₁ = 𝟙 X) (H : A ⟶ Z) :
    L.map (H ≫ e₀) = L.map (H ≫ e₁) := by
  rw [L.map_comp, L.map_comp, hL.map_eq_of_section hc h₀ h₁]

/-- For a set-valued functor `G`, an isomorphism `e : P ≅ Q` and a morphism `g : P ⟶ R`, the map
`G (e⁻¹ ≫ g)` takes `G e a` to `G g a`. -/
theorem Functor.map_inv_comp_apply_map_hom (G : C ⥤ Type w) {P Q R : C} (e : P ≅ Q) (g : P ⟶ R)
    (a : G.obj P) : G.map (e.inv ≫ g) (G.map e.hom a) = G.map g a := by
  rw [Functor.map_comp_apply, ← Functor.map_comp_apply G e.hom e.inv, Iso.hom_inv_id,
    Functor.map_id_apply]

namespace Localization.Construction

variable (W : MorphismProperty C)

/-- A criterion for the image `W.Q.obj S` of an object to corepresent a functor `F` on the
localized category. Suppose given an element `ι` of `F (Q S)` and maps
`θ X : F (Q X) → (Q S ⟶ Q X)` that are natural with respect to the morphisms of `C`, send `ι`
to the identity, and satisfy `F (θ X x) ι = x`. Then every morphism `φ : Q S ⟶ Q X` of the
localized category is `θ X (F φ ι)`. -/
theorem eq_of_corepresents (F : W.Localization ⥤ Type w) (S : C) (ι : F.obj (W.Q.obj S))
    (θ : ∀ X : C, F.obj (W.Q.obj X) → (W.Q.obj S ⟶ W.Q.obj X))
    (hθ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : F.obj (W.Q.obj X)),
      θ X x ≫ W.Q.map f = θ Y (F.map (W.Q.map f) x))
    (hι : θ S ι = 𝟙 _) {X : C} (φ : W.Q.obj S ⟶ W.Q.obj X) : θ X (F.map φ ι) = φ := by
  let θ' : ∀ A : W.Localization, F.obj A → (W.Q.obj S ⟶ A) := fun A x =>
    θ ((objEquiv W).symm A) x
  let P : MorphismProperty W.Localization := fun A B ψ =>
    ∀ x : F.obj A, θ' A x ≫ ψ = θ' B (F.map ψ x)
  have hPc : P.IsStableUnderComposition := ⟨fun {A B E} f g hf hg x => by
    have h1 : θ' A x ≫ f = θ' B (F.map f x) := hf x
    have h2 : θ' B (F.map f x) ≫ g = θ' E (F.map g (F.map f x)) := hg _
    show θ' A x ≫ f ≫ g = θ' E (F.map (f ≫ g) x)
    rw [← Category.assoc, h1, h2, Functor.map_comp_apply]⟩
  have hP : P = ⊤ := by
    refine morphismProperty_eq_top P (fun X Y f x => hθ f x) (fun X Y w hw x => ?_)
    have h : θ X (F.map (wInv w hw) x) ≫ W.Q.map w
        = θ Y (F.map (W.Q.map w) (F.map (wInv w hw) x)) := hθ w (F.map (wInv w hw) x)
    have h' : wInv w hw ≫ W.Q.map w = 𝟙 _ := (wIso w hw).inv_hom_id
    have h'' : W.Q.map w ≫ wInv w hw = 𝟙 _ := (wIso w hw).hom_inv_id
    rw [← Functor.map_comp_apply, h', Functor.map_id_apply] at h
    show θ Y x ≫ wInv w hw = θ X (F.map (wInv w hw) x)
    rw [← h, Category.assoc, h'', Category.comp_id]
  have hφ : P φ := by rw [hP]; trivial
  have h3 : θ S ι ≫ φ = θ X (F.map φ ι) := hφ ι
  rw [hι, Category.id_comp] at h3
  exact h3.symm

/-- Under the hypotheses of `eq_of_corepresents` and `F (θ X x) ι = x`, each map
`θ X : F (Q X) → (Q S ⟶ Q X)` is a bijection, with inverse `φ ↦ F φ ι`: the object `W.Q.obj S`
corepresents `F` on the image of `W.Q`. -/
theorem bijective_of_corepresents (F : W.Localization ⥤ Type w) (S : C)
    (ι : F.obj (W.Q.obj S)) (θ : ∀ X : C, F.obj (W.Q.obj X) → (W.Q.obj S ⟶ W.Q.obj X))
    (hθ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : F.obj (W.Q.obj X)),
      θ X x ≫ W.Q.map f = θ Y (F.map (W.Q.map f) x))
    (hι : θ S ι = 𝟙 _) (hev : ∀ (X : C) (x : F.obj (W.Q.obj X)), F.map (θ X x) ι = x) (X : C) :
    Function.Bijective (θ X) :=
  ⟨fun x y h => by rw [← hev X x, ← hev X y, h],
    fun φ => ⟨F.map φ ι, eq_of_corepresents W F S ι θ hθ hι φ⟩⟩

end Localization.Construction

end CategoryTheory
