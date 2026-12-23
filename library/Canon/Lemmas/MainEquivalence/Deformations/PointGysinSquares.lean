import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Gysin maps at a point, for monoidal functors

Let `Δ` be restriction of sheaves to a section, and `P` inverse image from its source.  A map `g`
from `E ⊗ G` to the inverse image of the restriction of `E` with coefficients may be the identity
along the section.  Then sections of `E` go to the inverse images of their restrictions, and inverse
images of `g` have the same form.

## Main results

* `SatakeTheory.MainEquivalence.section_comp_eq`: sections.
* `SatakeTheory.MainEquivalence.exists_baseChange`: inverse images.
-/

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {S S' B B' : Type*} [Category* S] [Category* S'] [Category* B] [Category* B']
  [MonoidalCategory S] [MonoidalCategory S'] [MonoidalCategory B] [MonoidalCategory B']

/-- **Sections** go to the inverse images of their restrictions. -/
theorem section_comp_eq {P : B ⥤ S} {Δ : S ⥤ B} [Δ.Monoidal] (r : P ⋙ Δ ≅ 𝟭 B) {E G : S} {ℓ : B}
    {t : 𝟙_ S ⟶ G} {x : G ⟶ P.obj ℓ} {g : E ⊗ G ⟶ P.obj (Δ.obj E ⊗ ℓ)}
    (hg : μ Δ E G ≫ Δ.map g ≫ r.hom.app _ = Δ.obj E ◁ (Δ.map x ≫ r.hom.app ℓ))
    (hΔ : Function.Injective (Δ.map : (𝟙_ S ⊗ G ⟶ P.obj (Δ.obj E ⊗ ℓ)) → _)) (s : 𝟙_ S ⟶ E) :
    s ≫ (ρ_ E).inv ≫ E ◁ t ≫ g = t ≫ x ≫ P.map ((λ_ ℓ).inv ≫ (ε Δ ≫ Δ.map s) ▷ ℓ) := by
  have h : s ▷ G ≫ g = (λ_ G).hom ≫ x ≫ P.map ((λ_ ℓ).inv ≫ (ε Δ ≫ Δ.map s) ▷ ℓ) := by
    refine hΔ ((cancel_epi (μ Δ _ _)).1 ((cancel_mono (r.hom.app _)).1
      ((cancel_epi (ε Δ ▷ _)).1 ?_)))
    have h₁ := r.hom.naturality ((λ_ ℓ).inv ≫ (ε Δ ≫ Δ.map s) ▷ ℓ)
    dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h₁ hg ⊢
    simp only [Δ.map_comp (s ▷ G), Δ.map_comp (λ_ G).hom, Δ.map_comp x, assoc]
    rw [← μ_natural_left_assoc, hg, h₁, ← Functor.LaxMonoidal.left_unitality_assoc,
      ← whisker_exchange, ← whisker_exchange_assoc]
    simp
  have h' : s ≫ (ρ_ E).inv ≫ E ◁ t = t ≫ (λ_ G).inv ≫ s ▷ G := by
    rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, ← whisker_exchange,
      unitors_inv_equal]
  rw [reassoc_of% h', h, Iso.inv_hom_id_assoc]

/-- Monoidal functors take tensor products with maps from the unit to such products. -/
theorem map_rightUnitor_inv_comp (K : S ⥤ S') [K.Monoidal] (E : S) {G : S} (t : 𝟙_ S ⟶ G) :
    (ρ_ (K.obj E)).inv ≫ K.obj E ◁ (ε K ≫ K.map t) ≫ μ K E G = K.map ((ρ_ E).inv ≫ E ◁ t) := by
  rw [whiskerLeft_comp, assoc, μ_natural_right, K.map_comp,
    ← Functor.LaxMonoidal.right_unitality_inv, assoc, assoc]

/-- **Inverse images** along a base change have the same form. -/
theorem exists_baseChange {T : Type*} [Category* T] [MonoidalCategory T] {P : B ⥤ S} {Δ : S ⥤ B}
    [Δ.Monoidal] {P' : B' ⥤ S'} {Δ' : S' ⥤ B'} [Δ'.Monoidal] {K : S ⥤ S'} [K.Monoidal] {Q : B ⥤ B'}
    [Q.Monoidal] {R : T ⥤ S} [R.Monoidal] {R' : T ⥤ S'} [R'.Monoidal] {r : P ⋙ Δ ≅ 𝟭 B}
    {r' : P' ⋙ Δ' ≅ 𝟭 B'} {e : P ⋙ K ≅ Q ⋙ P'} {a : K ⋙ Δ' ≅ Δ ⋙ Q} [NatTrans.IsMonoidal a.hom]
    {m : R ⋙ K ≅ R'} [NatTrans.IsMonoidal m.hom]
    (hs : ∀ M, Δ'.map (e.hom.app M) ≫ r'.hom.app (Q.obj M) =
      a.hom.app (P.obj M) ≫ Q.map (r.hom.app M)) {E : S} {G N : T} {τ : 𝟙_ T ⟶ G} {χ : G ⟶ N}
    {ℓ : B} {ℓ' : B'} {y : Δ.obj (R.obj N) ⟶ ℓ} {y' : Δ'.obj (R'.obj N) ⟶ ℓ'} {d : Q.obj ℓ ⟶ ℓ'}
    (hy : a.hom.app (R.obj N) ≫ Q.map y ≫ d = Δ'.map (m.hom.app N) ≫ y')
    {g : E ⊗ R.obj G ⟶ P.obj (Δ.obj E ⊗ ℓ)}
    (hg : μ Δ E (R.obj G) ≫ Δ.map g ≫ r.hom.app _ = Δ.obj E ◁ (Δ.map (R.map χ) ≫ y)) :
    ∃ g' : K.obj E ⊗ R'.obj G ⟶ P'.obj (Δ'.obj (K.obj E) ⊗ ℓ'),
      (ρ_ (K.obj E)).inv ≫ K.obj E ◁ (ε R' ≫ R'.map τ) ≫ g' =
          K.map ((ρ_ E).inv ≫ E ◁ (ε R ≫ R.map τ) ≫ g) ≫ e.hom.app _ ≫
            P'.map (δ Q _ _ ≫ (a.inv.app E ⊗ₘ d)) ∧
        μ Δ' _ _ ≫ Δ'.map g' ≫ r'.hom.app _ =
          Δ'.obj (K.obj E) ◁ (Δ'.map (R'.map χ) ≫ y') := by
  refine ⟨K.obj E ◁ m.inv.app G ≫ μ K _ _ ≫ K.map g ≫ e.hom.app _ ≫
    P'.map (δ Q _ _ ≫ (a.inv.app E ⊗ₘ d)), ?_, ?_⟩
  · have h₁ : (ε R' ≫ R'.map τ) ≫ m.inv.app G = ε K ≫ K.map (ε R ≫ R.map τ) := by
      have h := NatTrans.IsMonoidal.unit (τ := m.inv)
      have h' := m.inv.naturality τ
      rw [comp_ε] at h
      dsimp only [Functor.comp_map] at h'
      rw [assoc, h', reassoc_of% h, Functor.map_comp]
    have h₂ := map_rightUnitor_inv_comp K E (ε R ≫ R.map τ)
    rw [← h₁, whiskerLeft_comp, assoc] at h₂
    rw [reassoc_of% h₂, ← Functor.map_comp_assoc, assoc]
  · have h₁ := r'.hom.naturality (δ Q (Δ.obj E) ℓ ≫ (a.inv.app E ⊗ₘ d))
    have h₂ := a.hom.naturality g
    have h₃ := NatTrans.IsMonoidal.tensor (τ := a.hom) E (R.obj G)
    have h₄ := congrArg Q.map hg
    have h₅ := a.hom.naturality (R.map χ)
    have h₆ := m.inv.naturality χ
    dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj]
      at h₁ h₂ h₃ h₄ h₅ h₆ hs ⊢
    simp only [comp_μ, assoc] at h₃
    simp only [Functor.map_comp, assoc] at h₁ h₄ ⊢
    have h₇ : (a.hom.app E ⊗ₘ a.hom.app (R.obj G)) ≫
        Q.obj (Δ.obj E) ◁ Q.map (Δ.map (R.map χ) ≫ y) ≫ (a.inv.app E ⊗ₘ d) =
          Δ'.obj (K.obj E) ◁ (a.hom.app (R.obj G) ≫ Q.map (Δ.map (R.map χ) ≫ y) ≫ d) := by
      refine (congrArg (_ ≫ ·) (whiskerLeft_comp_tensorHom _ _ _)).trans
        ((tensorHom_comp_tensorHom _ _ _ _).trans ?_)
      rw [a.hom_inv_id_app]
      exact id_tensorHom _ _
    rw [← μ_natural_right_assoc, h₁, reassoc_of% hs, reassoc_of% h₂, reassoc_of% h₃,
      reassoc_of% h₄, ← μ_natural_right_assoc, Functor.Monoidal.μ_δ_assoc, h₇, ← whiskerLeft_comp,
      Functor.map_comp, assoc, ← reassoc_of% h₅, hy, ← Functor.map_comp_assoc, ← h₆,
      ← Functor.map_comp_assoc, assoc, Iso.inv_hom_id_app, comp_id]

end SatakeTheory.MainEquivalence
