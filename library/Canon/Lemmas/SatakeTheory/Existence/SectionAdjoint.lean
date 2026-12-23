import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Left adjoints seen on a section

Let a functor `t` have a left adjoint `L`, and let a functor `s` be bijective on the maps from some
objects `B` to the images of `t`, while `t ⋙ s` is fully faithful.  Where the images of `B` and of
`t` under `s` agree, the left adjoint is thus known.

## Main results

* `SatakeTheory.nonempty_comp_iso_of_section`
-/

open CategoryTheory

namespace SatakeTheory

/-- **The values of a left adjoint** on objects that a functor does not distinguish from images of
the right adjoint. -/
theorem nonempty_comp_iso_of_section {𝒜 𝒲 𝒵 𝒮 : Type*} [Category* 𝒜] [Category* 𝒲] [Category* 𝒵]
    [Category* 𝒮] {L : 𝒲 ⥤ 𝒵} {t : 𝒵 ⥤ 𝒲} (adj : L ⊣ t) {s : 𝒲 ⥤ 𝒮}
    (hs : (t ⋙ s).FullyFaithful) {B : 𝒜 ⥤ 𝒲} {N : 𝒜 ⥤ 𝒵} (φ : B ⋙ s ≅ N ⋙ t ⋙ s)
    {P : ObjectProperty 𝒵} (hB : ∀ A, ∃ Z, P Z ∧ Nonempty (L.obj (B.obj A) ≅ Z))
    (hN : ∀ A, P (N.obj A))
    (h : ∀ A {Z}, P Z → Function.Bijective (s.map : (B.obj A ⟶ t.obj Z) → _)) :
    Nonempty (B ⋙ L ≅ N) := by
  choose θ hθ using fun A => (h A (hN A)).2 (φ.hom.app A)
  have hnat {A A' : 𝒜} (f : A ⟶ A') : B.map f ≫ θ A' = θ A ≫ t.map (N.map f) :=
    (h A (hN A')).1 (by
      rw [s.map_comp, s.map_comp, hθ, hθ]
      exact φ.hom.naturality f)
  let τ : B ⋙ L ⟶ N :=
    { app A := (adj.homEquiv _ _).symm (θ A)
      naturality A A' f := by
        refine (adj.homEquiv_naturality_left_symm _ _).symm.trans (Eq.trans ?_
          (adj.homEquiv_naturality_right_symm _ _))
        exact congrArg _ (hnat f) }
  have hτ (A : 𝒜) {Z : 𝒵} (hZ : P Z) :
      Function.Bijective ((τ.app A ≫ ·) : (N.obj A ⟶ Z) → (L.obj (B.obj A) ⟶ Z)) := by
    have e (g : N.obj A ⟶ Z) : s.map (adj.homEquiv _ _ (τ.app A ≫ g)) =
        φ.hom.app A ≫ (t ⋙ s).map g := by
      rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, s.map_comp, hθ]
      rfl
    refine (Function.Bijective.of_comp_iff' ((h A hZ).comp (adj.homEquiv _ _).bijective) _).1 ?_
    refine (congrArg Function.Bijective (funext e)).mpr ?_
    exact ((φ.app A).homFromEquiv (Z := (t ⋙ s).obj Z)).symm.bijective.comp (hs.map_bijective _ _)
  have (A : 𝒜) : IsIso (τ.app A) := by
    obtain ⟨Z, hZ, ⟨e⟩⟩ := hB A
    obtain ⟨g, hg : τ.app A ≫ g = e.hom⟩ := (hτ A hZ).2 e.hom
    have hg' : τ.app A ≫ g ≫ e.inv = 𝟙 (L.obj (B.obj A)) := by rw [reassoc_of% hg, e.hom_inv_id]
    exact ⟨g ≫ e.inv, hg', (hτ A (hN A)).1 (by
      change τ.app A ≫ (g ≫ e.inv) ≫ τ.app A = τ.app A ≫ 𝟙 _
      rw [← Category.assoc, hg', Category.comp_id]
      exact Category.id_comp _)⟩
  have := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ⟩

end SatakeTheory
