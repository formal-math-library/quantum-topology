import Canon.Lemmas.LanglandsSpectral.SL.ExtendableStrict

/-!
# Pushforwards along spaces with restrictions extend along enlargements

Let a space over the finite subsets be restricted along enlargements to their smaller ends, and let
an arrow out of a pullback from it, through which all such arrows factor uniquely, keep this
property after base change along the larger ends.  If the target of the arrow extends along
enlargements, so does its source: the extension of the target, after restriction, factors through
the arrow.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.isExtendable_of_couniversal`: the statement.
-/

namespace SatakeTheory

open CategoryTheory LanglandsSpectral

variable {A M B N : Type*} [Category* A] [Category* M] [Category* B] [Category* N]

/-- **The source of a couniversal arrow extends along enlargements** when its target does. -/
theorem isExtendable_of_couniversal {src tgt : A ⥤ M} {s : M ⥤ A} {a : src ⋙ s ≅ 𝟭 A}
    {b : tgt ⋙ s ≅ 𝟭 A} {r : B ⥤ A} {r' : N ⥤ M} {χ t : B ⥤ N} {sB : N ⥤ B}
    (eS : r ⋙ src ≅ χ ⋙ r') (eT : r ⋙ tgt ≅ t ⋙ r') (eτ : r' ⋙ s ≅ sB ⋙ r)
    (aχ : χ ⋙ sB ≅ 𝟭 B) (at' : t ⋙ sB ≅ 𝟭 B)
    (ha : ∀ X, ∃ h, a.hom.app X = eqToHom h) (hb : ∀ X, ∃ h, b.hom.app X = eqToHom h)
    (hS : ∀ X, ∃ h, eS.hom.app X = eqToHom h) (hT : ∀ X, ∃ h, eT.hom.app X = eqToHom h)
    (hτ : ∀ X, ∃ h, eτ.hom.app X = eqToHom h) (hχ : ∀ X, ∃ h, aχ.hom.app X = eqToHom h)
    (ht : ∀ X, ∃ h, at'.hom.app X = eqToHom h) {P : A} (hP : IsExtendable a b P) {g : B}
    {θ : r.obj g ⟶ P} (hθ : Function.Injective fun φ : g ⟶ g => r.map φ ≫ θ)
    (hθ' : Function.Surjective fun ψ : χ.obj g ⟶ t.obj g =>
      r'.map ψ ≫ eT.inv.app g ≫ tgt.map θ) : IsExtendable a b (r.obj g) := by
  obtain ⟨κ, hκ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hθ' (eS.inv.app g ≫ src.map θ ≫ κ)
  dsimp only at hψ
  let φ : g ⟶ g := aχ.inv.app g ≫ sB.map ψ ≫ at'.hom.app g
  obtain ⟨_, ha'⟩ := ha (r.obj g)
  obtain ⟨_, hb'⟩ := hb (r.obj g)
  obtain ⟨_, hS'⟩ := hS g
  obtain ⟨_, hT'⟩ := hT g
  obtain ⟨_, hτ₁⟩ := hτ (χ.obj g)
  obtain ⟨_, hτ₂⟩ := hτ (t.obj g)
  obtain ⟨_, hχ'⟩ := hχ g
  obtain ⟨_, ht'⟩ := ht g
  let ξ : src.obj (r.obj g) ⟶ tgt.obj (r.obj g) := eS.hom.app g ≫ r'.map ψ ≫ eT.inv.app g
  have hφ : a.inv.app (r.obj g) ≫ s.map ξ ≫ b.hom.app (r.obj g) = r.map φ := by
    have hn := eτ.hom.naturality ψ
    dsimp at hn
    have hn' : s.map (r'.map ψ) =
        eτ.hom.app (χ.obj g) ≫ r.map (sB.map ψ) ≫ eτ.inv.app (t.obj g) := by
      simp [← reassoc_of% hn]
    simp [ξ, φ, hn', inv_app_eq_eqToHom ha', hb', hS', inv_app_eq_eqToHom hT', hτ₁,
      inv_app_eq_eqToHom hτ₂, inv_app_eq_eqToHom hχ', ht', eqToHom_map]
  have h₁ : φ = 𝟙 g := hθ (by
    have hξ : ξ ≫ tgt.map θ = src.map θ ≫ κ := by
      simp [ξ, hψ]
    have hna := a.inv.naturality θ
    have hnb := b.hom.naturality θ
    dsimp at hna hnb ⊢
    rw [← hφ, r.map_id, Category.id_comp]
    simp only [Category.assoc]
    rw [← hnb, ← s.map_comp_assoc, hξ, s.map_comp_assoc, ← reassoc_of% hna, hκ, Category.comp_id])
  exact ⟨ξ, by rw [hφ, h₁, r.map_id]⟩

end SatakeTheory
