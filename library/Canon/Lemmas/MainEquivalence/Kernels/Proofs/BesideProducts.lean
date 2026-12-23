import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.EquivariantProducts

/-!
# Sheaves with actions beside sheaves from a base

Products of sheaves with actions are commutative, and so are their products with sheaves from a
base.  Direct images with actions are universal maps from products with the unit of a base.

## Main definitions and results

* `ActedSheaf.besideIso`: products with sheaves from a base, in both orders.
* `ActedSheaf.exists_besideUnit`: direct images beside the unit.
* `ActedSheaf.exists_fromBeside`: universal maps from products in the other order.
-/

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Equal values of two functors that the group fixes. -/
theorem ActedObject.isEquivariant_eqToHom {C A A' H : Type*} [Category* C] [Category* A]
    [Category* A'] [Group H] {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {s : A ⥤ C}
    {s' : A' ⥤ C} (hs : ∀ σ, s ⋙ P σ = s) (hs' : ∀ σ, s' ⋙ P σ = s') {M : A} {M' : A'}
    (e : s.obj M = s'.obj M') :
    IsEquivariant (ofFixed (hP := hP) hs M) (ofFixed hs' M') (eqToHom e) :=
  fun σ => by simp [ofFixed, eqToHom_map]

namespace ActedSheaf

variable {k : Type u} [Field k] [CharZero k] {H : Type*} [Group H] {P P₁ P₂ Q : Prestack k}
  {t : H → (P ⟶ P)} {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)}

/-- Products are commutative. -/
theorem isEquivariant_braiding (M N : ActedSheaf ht) :
    (M.tensor N).IsEquivariant (N.tensor M) (β_ M.obj N.obj).hom := fun σ => by
  change (((M.move σ).hom ⊗ₘ (N.move σ).hom) ≫ μ (colourPullback (t σ)) M.obj N.obj) ≫
      (colourPullback (t σ)).map (β_ M.obj N.obj).hom =
    (β_ M.obj N.obj).hom ≫ ((N.move σ).hom ⊗ₘ (M.move σ).hom) ≫
      μ (colourPullback (t σ)) N.obj M.obj
  rw [Category.assoc, Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]

section Beside

variable {r : P ⟶ P₁} {q : P₁ ⟶ P₂} {s : P ⟶ P₂} (h : r ≫ q = s) {D : sheafColours P₁}
  {E : sheafColours P₂} (i : D ≅ (colourPullback q).obj E)

/-- Inverse images of sheaves that come from a second base. -/
def ofBaseIso : (colourPullback r).obj D ≅ (colourPullback s).obj E :=
  (colourPullback r).mapIso i ≪≫ eqToIso (Functor.congr_obj (colourPullback_of_comp h) E)

/-- **Products with sheaves from a base**, in both orders. -/
def besideIso (A : sheafColours P) :
    A ⊗ (colourPullback r).obj D ≅ (colourPullback s).obj E ⊗ A :=
  β_ _ _ ≪≫ (ofBaseIso h i ⊗ᵢ Iso.refl A)

theorem whiskerRight_comp_besideIso {A B : sheafColours P} (φ : A ⟶ B) :
    φ ▷ _ ≫ (besideIso h i B).hom = (besideIso h i A).hom ≫ _ ◁ φ := by
  simp [besideIso, ← whisker_exchange]

variable (hr : ∀ σ, t σ ≫ r = r) (hs : ∀ σ, t σ ≫ s = s)

/-- They respect the actions. -/
theorem isEquivariant_besideIso (M : ActedSheaf ht) : (M.tensor (ofBase hr D)).IsEquivariant
    ((ofBase (ht := ht) hs E).tensor M) (besideIso h i M.obj).hom := by
  have h₁ : (ofBase (ht := ht) hr D).IsEquivariant (ofBase (ht := ht) hs E) (ofBaseIso h i).hom := by
    exact ActedObject.IsEquivariant.comp (c' := ofBase (ht := ht) hr _)
      (ActedObject.isEquivariant_ofFixed (fun σ => colourPullback_of_comp (hr σ)) i.hom)
        (ActedObject.isEquivariant_eqToHom (fun σ => colourPullback_of_comp (hr σ))
          (fun σ => colourPullback_of_comp (hs σ))
            (Functor.congr_obj (colourPullback_of_comp h) E))
  exact (isEquivariant_braiding M (ofBase hr D)).comp
    (isEquivariant_tensorHom h₁ (ActedObject.isEquivariant_id M))

end Beside

section Unit

variable {s : H → (Q ⟶ Q)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {p : Q ⟶ P}
  (hp : ∀ σ, s σ ≫ p = p ≫ t σ) {r : Q ⟶ P₁} (hr : ∀ σ, s σ ≫ r = r) {M : ActedSheaf ht}
  {R R' : ActedSheaf hs}

/-- **Direct images with actions** are universal maps from products with the unit of a base. -/
theorem exists_besideUnit {α : (colourPullback p).obj M.obj ⟶ R.obj} (hα : IsDirectImage p α)
    (hM : ∀ σ, (colourPullback p).map (M.move σ).hom ≫ pullImage (hp σ) α = α ≫ (R.move σ).hom)
    {θ : R.obj ≅ R'.obj} (hθ : R.IsEquivariant R' θ.hom) :
    ∃ β : ((M.pullback hs p hp).tensor (ofBase (ht := hs) hr (𝟙_ _))).obj ⟶ R'.obj,
      (∀ A, Function.Bijective fun φ : A ⟶ M.obj => (colourPullback p).map φ ▷ _ ≫ β) ∧
        ((M.pullback hs p hp).tensor (ofBase (ht := hs) hr (𝟙_ _))).IsEquivariant R' β := by
  let u (A : sheafColours Q) : A ≅ A ⊗ (colourPullback r).obj (𝟙_ _) :=
    (ρ_ A).symm ≪≫ whiskerLeftIso A (Functor.Monoidal.εIso (colourPullback r))
  have hu {A B : sheafColours Q} (φ : A ⟶ B) : φ ▷ _ ≫ (u B).inv = (u A).inv ≫ φ := by
    simp [u, ← whisker_exchange_assoc]
  have h₁ : (M.pullback hs p hp).IsEquivariant R α := fun σ =>
    (Category.assoc _ _ _).trans (hM σ)
  have h₂ : ((M.pullback hs p hp).tensor (ofBase (ht := hs) hr (𝟙_ _))).IsEquivariant (M.pullback hs p hp)
      (u _).inv :=
    ActedObject.IsEquivariant.inv (c := M.pullback hs p hp)
      (c' := (M.pullback hs p hp).tensor (ofBase hr (𝟙_ _))) (θ := u _) (isEquivariant_unit hr _)
  refine ⟨(u _).inv ≫ α ≫ θ.hom, fun A => ?_, h₂.comp (h₁.comp hθ)⟩
  have e (φ : A ⟶ M.obj) : (colourPullback p).map φ ▷ _ ≫ (u _).inv ≫ α ≫ θ.hom =
      (u _).inv ≫ ((colourPullback p).map φ ≫ α) ≫ θ.hom := by
    rw [← Category.assoc, hu]
    simp only [Category.assoc]
  have b : Function.Bijective fun x : (colourPullback p).obj A ⟶ R.obj => (u _).inv ≫ x ≫ θ.hom :=
    ⟨fun x y hxy => (cancel_mono θ.hom).1 ((cancel_epi (u _).inv).1 hxy),
      fun y => ⟨(u _).hom ≫ y ≫ θ.inv, by simp⟩⟩
  exact (funext e : (fun φ => _) = _ ∘ _) ▸ b.comp (hα A)

variable {P₂ : Prestack k} {q : P₁ ⟶ P₂} {r' : Q ⟶ P₂} (h : r ≫ q = r') (hr' : ∀ σ, s σ ≫ r' = r')
  {D : sheafColours P₁} {E : sheafColours P₂}

include h in
/-- Universal maps from products with sheaves from a base, in the other order. -/
theorem exists_fromBeside (i : D ≅ (colourPullback q).obj E)
    {β : ((M.pullback hs p hp).tensor (ofBase (ht := hs) hr D)).obj ⟶ R.obj}
    (hβ : ∀ A, Function.Bijective fun φ : A ⟶ M.obj => (colourPullback p).map φ ▷ _ ≫ β)
    (hβ' : ((M.pullback hs p hp).tensor (ofBase (ht := hs) hr D)).IsEquivariant R β) :
    ∃ ε : ((ofBase (ht := hs) hr' E).tensor (M.pullback hs p hp)).obj ⟶ R.obj,
      (∀ A, Function.Bijective fun φ : A ⟶ M.obj => _ ◁ (colourPullback p).map φ ≫ ε) ∧
        ((ofBase (ht := hs) hr' E).tensor (M.pullback hs p hp)).IsEquivariant R ε := by
  let u (A : sheafColours Q) := besideIso h i A
  have hu {A B : sheafColours Q} (φ : A ⟶ B) : _ ◁ φ ≫ (u B).inv = (u A).inv ≫ φ ▷ _ := by
    rw [Iso.comp_inv_eq, Category.assoc, whiskerRight_comp_besideIso, Iso.inv_hom_id_assoc]
  have h₂ : ((ofBase (ht := hs) hr' E).tensor (M.pullback hs p hp)).IsEquivariant
      ((M.pullback hs p hp).tensor (ofBase (ht := hs) hr D)) (u _).inv :=
    ActedObject.IsEquivariant.inv (c := (M.pullback hs p hp).tensor (ofBase (ht := hs) hr D))
      (c' := (ofBase (ht := hs) hr' E).tensor (M.pullback hs p hp)) (θ := u _)
        (isEquivariant_besideIso h i hr hr' _)
  refine ⟨(u _).inv ≫ β, fun A => ?_, h₂.comp hβ'⟩
  have e (φ : A ⟶ M.obj) : _ ◁ (colourPullback p).map φ ≫ (u _).inv ≫ β =
      (u _).inv ≫ (colourPullback p).map φ ▷ _ ≫ β :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β) (hu _)).trans (Category.assoc _ _ _))
  have b : Function.Bijective fun x : (colourPullback p).obj A ⊗ (colourPullback r).obj D ⟶ R.obj =>
      (u _).inv ≫ x :=
    ⟨fun x y hxy => (cancel_epi (u _).inv).1 hxy, fun y => ⟨(u _).hom ≫ y, by simp⟩⟩
  exact (funext e : (fun φ => _) = _ ∘ _) ▸ b.comp (hβ A)

end Unit

end ActedSheaf

end SatakeTheory.MainEquivalence
