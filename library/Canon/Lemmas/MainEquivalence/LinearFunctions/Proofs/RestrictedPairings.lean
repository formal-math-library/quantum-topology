import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedSheaves
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal

/-!
# Restriction of pairings of pulled back sheaves

Two maps to `B` pull back pairs of sheaves of representations, and where they agree, a pairing of
two representations is a function.  These functions restrict to each other along maps.

## Main results

* `MainEquivalence.map_pairing_comp`: pairings under monoidal functors.
* `MainEquivalence.restrictFunctions_pairValue`: restriction of the pairings.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

section Formal

variable {𝒱 ℬ 𝒯 𝒯' 𝒮 𝒮' : Type*} [Category* 𝒱] [Category* ℬ] [Category* 𝒯] [Category* 𝒯']
  [Category* 𝒮] [Category* 𝒮'] [MonoidalCategory 𝒱] [MonoidalCategory ℬ] [MonoidalCategory 𝒯]
  [MonoidalCategory 𝒯'] [MonoidalCategory 𝒮] [MonoidalCategory 𝒮'] {V : 𝒱 ⥤ ℬ} {P : 𝒯 ⥤ 𝒮}
  {M : 𝒮 ⥤ 𝒮'} {t : 𝒯 ⥤ 𝒯'} {P' : 𝒯' ⥤ 𝒮'} {s : ℬ ⥤ 𝒮} {s' : ℬ ⥤ 𝒮'} [V.Monoidal] [P.Monoidal]
  [M.Monoidal] [t.Monoidal] [P'.Monoidal] [s.Monoidal] [s'.Monoidal]

/-- **Pairings of values** under monoidal functors. -/
theorem map_pairing_comp (w : P ⋙ M ⟶ t ⋙ P') [NatTrans.IsMonoidal w] (d : s ⋙ M ⟶ s')
    [NatTrans.IsMonoidal d] {U U' : 𝒱} (q : U ⊗ U' ⟶ 𝟙_ 𝒱) {A A' : 𝒯} {B B' : 𝒯'}
    {x : P.obj A ⟶ s.obj (V.obj U)} {x' : P.obj A' ⟶ s.obj (V.obj U')} {y : t.obj A ⟶ B}
    {y' : t.obj A' ⟶ B'} {z : P'.obj B ⟶ s'.obj (V.obj U)} {z' : P'.obj B' ⟶ s'.obj (V.obj U')}
    (h : M.map x ≫ d.app (V.obj U) = w.app A ≫ P'.map y ≫ z)
    (h' : M.map x' ≫ d.app (V.obj U') = w.app A' ≫ P'.map y' ≫ z') :
    M.map (δ P A A' ≫ (x ⊗ₘ x') ≫ μ (V ⋙ s) U U' ≫ (V ⋙ s).map q ≫ η _) ≫ η M =
      w.app (A ⊗ A') ≫ P'.map (δ t A A' ≫ (y ⊗ₘ y')) ≫ δ P' B B' ≫ (z ⊗ₘ z') ≫ μ (V ⋙ s') U U' ≫
        (V ⋙ s').map q ≫ η _ := by
  have h₁ : d.app _ ≫ η s' = M.map (η s) ≫ η M := NatTrans.IsMonoidal.app_unit_comp_η d
  have h₂ (N N' : ℬ) :
      M.map (μ s N N') ≫ d.app _ = δ M _ _ ≫ (d.app N ⊗ₘ d.app N') ≫ μ s' N N' := by
    have h₂ : (μ M _ _ ≫ M.map (μ s N N')) ≫ d.app _ = (d.app N ⊗ₘ d.app N') ≫ μ s' N N' :=
      NatTrans.IsMonoidal.tensor (τ := d) N N'
    rw [← h₂]
    simp
  have h₃ : w.app (A ⊗ A') ≫ P'.map (δ t A A') ≫ δ P' _ _ =
      (M.map (δ P A A') ≫ δ M _ _) ≫ (w.app A ⊗ₘ w.app A') :=
    NatTrans.IsMonoidal.app_tensor_comp_δ w A A'
  have h₄ {N N' : ℬ} (f : N ⟶ N') : M.map (s.map f) ≫ d.app _ = d.app _ ≫ s'.map f := d.naturality f
  simp only [Functor.map_comp, Category.assoc, comp_μ, comp_η, Functor.comp_map]
  rw [← h₁, reassoc_of% h₄, reassoc_of% h₄, reassoc_of% h₄, reassoc_of% h₂, ← δ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, h, h', ← tensorHom_comp_tensorHom_assoc,
    ← tensorHom_comp_tensorHom_assoc, ← δ_natural_assoc, reassoc_of% h₃]

end Formal

variable {k : Type u} [Field k] [CharZero k] {B S T S' T' : Prestack k} {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal]

/-- **Restriction of pairings** of pulled back sheaves, along a square. -/
theorem restrictFunctions_pairValue {τ τ' : T ⟶ B} {g : S ⟶ T} {σ : S ⟶ B} (h : g ≫ τ = σ)
    (h' : g ≫ τ' = σ) {m : S' ⟶ S} {g' : S' ⟶ T'} {t : T' ⟶ T} (w : m ≫ g = g' ≫ t)
    {ρ ρ' : T' ⟶ B} (hρ : t ≫ τ = ρ) (hρ' : t ≫ τ' = ρ') {σ' : S' ⟶ B} (hσ : m ≫ σ = σ') {U U' : 𝒱}
    (q : U ⊗ U' ⟶ 𝟙_ 𝒱) : restrictFunctions w (pairValue V h h' q) =
      (colourPullback g').map (δ (colourPullback t) _ _ ≫
        (eqToHom (colourPullback_obj_of_comp hρ (V.obj U)).symm ⊗ₘ
          eqToHom (colourPullback_obj_of_comp hρ' (V.obj U')).symm)) ≫
        pairValue V (σ := σ') (by rw [← hρ, ← hσ, ← h, ← Category.assoc, ← w, Category.assoc])
          (by rw [← hρ', ← hσ, ← h', ← Category.assoc, ← w, Category.assoc]) q := by
  subst hσ
  obtain ⟨e, _, he⟩ := exists_colourPullback_square w
  obtain ⟨d, _, hd⟩ := exists_colourPullback_comp m σ
  have he' (N) : eqToHom (colourPullback_obj_eq w N).symm = e.inv.app N := by
    rw [← cancel_epi (e.hom.app N), e.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
  rw [restrictFunctions, he']
  refine (Iso.inv_comp_eq (e.app _)).2 (map_pairing_comp e.hom d.hom q ?_ ?_)
  · obtain ⟨p, hp⟩ := hd (V.obj U)
    simp [hp, he, eqToHom_map]
  · obtain ⟨p, hp⟩ := hd (V.obj U')
    simp [hp, he, eqToHom_map]

end MainEquivalence

end
