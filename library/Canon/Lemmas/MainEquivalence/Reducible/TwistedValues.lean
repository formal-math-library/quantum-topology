import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Order.Nat

/-!
# Values at twisted objects

Let each object `U` of a category of labels be `K n ⊗ D U'` for some `n`.  Isomorphisms of the
values of two functors at the objects `K n ⊗ D U'` that are natural and do not change from `n` to
`n + 1` give isomorphisms at all objects.

## Main definition and result

* `MainEquivalence.transportValue`: conjugates of isomorphisms of values.
* `MainEquivalence.exists_values_of_twists`: isomorphisms at all objects.
-/

open CategoryTheory MonoidalCategory

namespace MainEquivalence

section Transport

variable {𝒮 𝒜 : Type*} [Category* 𝒮] [Category* 𝒜] {F F' : 𝒮 ⥤ 𝒜}

/-- The conjugate of an isomorphism of values. -/
def transportValue {A A' : 𝒮} (e : A ≅ A') (t : F.obj A ≅ F'.obj A) : F.obj A' ≅ F'.obj A' :=
  (F.mapIso e).symm ≪≫ t ≪≫ F'.mapIso e

/-- Conjugates of isomorphisms of values are natural. -/
theorem transportValue_naturality {A₁ A₁' A₂ A₂' : 𝒮} {e₁ : A₁ ≅ A₁'} {e₂ : A₂ ≅ A₂'}
    {t₁ : F.obj A₁ ≅ F'.obj A₁} {t₂ : F.obj A₂ ≅ F'.obj A₂} {g : A₁ ⟶ A₂} {f : A₁' ⟶ A₂'}
    (h : g ≫ e₂.hom = e₁.hom ≫ f) (h' : F.map g ≫ t₂.hom = t₁.hom ≫ F'.map g) :
    F.map f ≫ (transportValue e₂ t₂).hom = (transportValue e₁ t₁).hom ≫ F'.map f := by
  have h₁ : f ≫ e₂.inv = e₁.inv ≫ g := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h]
  simp only [transportValue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc]
  rw [← F'.map_comp, ← h, F'.map_comp, ← reassoc_of% h', ← F.map_comp_assoc, ← F.map_comp_assoc, h₁]

end Transport

variable {𝒰 𝒱 𝒲 𝒞 𝒮 𝒜 : Type*} [Category* 𝒰] [MonoidalCategory 𝒰] [Category* 𝒱] [Category* 𝒲]
  [Category* 𝒞] [Category* 𝒮] [Category* 𝒜]

/-- An isomorphism of the first labels. -/
abbrev firstIso {U U₁ : 𝒰} (r : U ≅ U₁) (W : 𝒲) (C : 𝒞) : ((U, W), C) ≅ ((U₁, W), C) :=
  Iso.prod (Iso.prod r (Iso.refl W)) (Iso.refl C)

/-- **Values at twisted objects give values at all objects.** -/
theorem exists_values_of_twists (G : (𝒰 × 𝒲) × 𝒞 ⥤ 𝒮) {F F' : 𝒮 ⥤ 𝒜} {D : 𝒱 ⥤ 𝒰} [D.Full]
    {K : ℕ → 𝒰} (hK : ∀ n, (tensorLeft (K n)).Full) {R : ℕ → 𝒱 → 𝒲 → Prop} {c : 𝒞 → Prop}
    {Q : 𝒰 → 𝒲 → Prop} (hQ : ∀ {U W}, Q U W → ∃ n U', R n U' W ∧ Nonempty (K n ⊗ D.obj U' ≅ U))
    (θ : ∀ {n U' W C}, R n U' W → c C →
      (F.obj (G.obj ((K n ⊗ D.obj U', W), C)) ≅ F'.obj (G.obj ((K n ⊗ D.obj U', W), C))))
    (hθ : ∀ {n U' U₁' W W₁ C C₁} (u : U' ⟶ U₁') (w : W ⟶ W₁) (p : C ⟶ C₁) (h : R n U' W)
      (h₁ : R n U₁' W₁) (hC : c C) (hC₁ : c C₁),
      F.map (G.map (Prod.mkHom (Prod.mkHom (K n ◁ D.map u) w) p)) ≫ (θ h₁ hC₁).hom =
        (θ h hC).hom ≫ F'.map (G.map (Prod.mkHom (Prod.mkHom (K n ◁ D.map u) w) p)))
    {V₀ : 𝒱 → 𝒱} (hR : ∀ {n U' W}, R n U' W → R (n + 1) (V₀ U') W)
    (s : ∀ n U', K (n + 1) ⊗ D.obj (V₀ U') ≅ K n ⊗ D.obj U')
    (hθ' : ∀ {n U' W C} (h : R n U' W) (hC : c C),
      F.map (G.map (Prod.mkHom (Prod.mkHom (s n U').hom (𝟙 W)) (𝟙 C))) ≫ (θ h hC).hom =
        (θ (hR h) hC).hom ≫ F'.map (G.map (Prod.mkHom (Prod.mkHom (s n U').hom (𝟙 W)) (𝟙 C)))) :
    ∃ Φ : ∀ {U W}, Q U W → ∀ {C}, c C → (F.obj (G.obj ((U, W), C)) ≅ F'.obj (G.obj ((U, W), C))),
      (∀ {U W} (h : Q U W) {n U'} (h' : R n U' W) (r : K n ⊗ D.obj U' ≅ U) {C} (hC : c C),
        Φ h hC = transportValue (G.mapIso (firstIso r W C)) (θ h' hC)) ∧
      ∀ {U U₁ W W₁} (h : Q U W) (h₁ : Q U₁ W₁) {C C₁} (hC : c C) (hC₁ : c C₁)
        (f : ((U, W), C) ⟶ ((U₁, W₁), C₁)),
        F.map (G.map f) ≫ (Φ h₁ hC₁).hom = (Φ h hC).hom ≫ F'.map (G.map f) := by
  -- presentations at one level
  have one {n U U₁ W W₁ U' U₁'} (h : R n U' W) (h₁ : R n U₁' W₁) (r : K n ⊗ D.obj U' ≅ U)
      (r₁ : K n ⊗ D.obj U₁' ≅ U₁) {C C₁} (hC : c C) (hC₁ : c C₁)
      (f : ((U, W), C) ⟶ ((U₁, W₁), C₁)) :
      F.map (G.map f) ≫ (transportValue (G.mapIso (firstIso r₁ W₁ C₁)) (θ h₁ hC₁)).hom =
        (transportValue (G.mapIso (firstIso r W C)) (θ h hC)).hom ≫ F'.map (G.map f) := by
    obtain ⟨v, hv⟩ := (hK n).map_surjective (r.hom ≫ f.1.1 ≫ r₁.inv)
    obtain ⟨u, rfl⟩ := D.map_surjective v
    refine transportValue_naturality ?_ (hθ u f.1.2 f.2 h h₁ hC hC₁)
    refine (G.map_comp _ _).symm.trans ((congrArg G.map (Prod.ext (Prod.ext ?_ ?_) ?_)).trans
      (G.map_comp _ _))
    · exact (congrArg (· ≫ r₁.hom) hv).trans (by simp)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  -- presentations at higher levels
  have up {n U W U'} (h : R n U' W) (r : K n ⊗ D.obj U' ≅ U) {N} (hN : n ≤ N) :
      ∃ (U₁' : 𝒱) (h₁ : R N U₁' W) (r₁ : K N ⊗ D.obj U₁' ≅ U), ∀ {C} (hC : c C),
        transportValue (G.mapIso (firstIso r₁ W C)) (θ h₁ hC) =
          transportValue (G.mapIso (firstIso r W C)) (θ h hC) := by
    induction N, hN using Nat.le_induction with
    | base => exact ⟨U', h, r, fun _ => rfl⟩
    | succ N hN ih =>
      obtain ⟨U₁', h₁, r₁, e⟩ := ih
      refine ⟨V₀ U₁', hR h₁, s N U₁' ≪≫ r₁, fun {C} hC => Eq.trans (Iso.ext ?_) (e hC)⟩
      have := transportValue_naturality (e₁ := G.mapIso (firstIso (s N U₁' ≪≫ r₁) W C))
        (e₂ := G.mapIso (firstIso r₁ W C)) (f := 𝟙 _) ?_ (hθ' h₁ hC)
      · rw [F.map_id, F'.map_id, Category.id_comp, Category.comp_id] at this
        exact this.symm
      · have h₂ : Prod.mkHom (Prod.mkHom (s N U₁').hom (𝟙 W)) (𝟙 C) ≫ (firstIso r₁ W C).hom =
            (firstIso (s N U₁' ≪≫ r₁) W C).hom :=
          Prod.ext (Prod.ext rfl (Category.comp_id _)) (Category.comp_id _)
        exact (G.map_comp _ _).symm.trans ((congrArg G.map h₂).trans (Category.comp_id _).symm)
  have all {n n₁ U U₁ W W₁ U' U₁'} (h : R n U' W) (h₁ : R n₁ U₁' W₁) (r : K n ⊗ D.obj U' ≅ U)
      (r₁ : K n₁ ⊗ D.obj U₁' ≅ U₁) {C C₁} (hC : c C) (hC₁ : c C₁)
      (f : ((U, W), C) ⟶ ((U₁, W₁), C₁)) :
      F.map (G.map f) ≫ (transportValue (G.mapIso (firstIso r₁ W₁ C₁)) (θ h₁ hC₁)).hom =
        (transportValue (G.mapIso (firstIso r W C)) (θ h hC)).hom ≫ F'.map (G.map f) := by
    obtain ⟨_, h₂, r₂, e₂⟩ := up h r (le_max_left n n₁)
    obtain ⟨_, h₃, r₃, e₃⟩ := up h₁ r₁ (le_max_right n n₁)
    rw [← e₂ hC, ← e₃ hC₁]
    exact one h₂ h₃ r₂ r₃ hC hC₁ f
  choose n U' h' r using @hQ
  refine ⟨fun h _ hC => transportValue (G.mapIso (firstIso (r h).some _ _)) (θ (h' h) hC),
    fun {U W} h {_ _} h₁ r₁ {C} hC => Iso.ext ?_, fun {_ _ _ _} h h₁ {_ _} hC hC₁ f =>
      all _ _ _ _ hC hC₁ f⟩
  have := all h₁ (h' h) r₁ (r h).some hC hC (𝟙 ((U, W), C))
  rwa [G.map_id, F.map_id, F'.map_id, Category.id_comp, Category.comp_id] at this

end MainEquivalence
