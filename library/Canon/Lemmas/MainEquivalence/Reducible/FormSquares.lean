import Canon.Lemmas.CategoryTheory.EqToHomIdentification
import Canon.Lemmas.MainEquivalence.Reducible.ExteriorSquares
import Canon.Lemmas.MainEquivalence.Reducible.ImageForms

/-!
# Forms on exterior products, for two inverse images in a row

Let `H` be the composite of two inverse images `I` and `S`.  A form on an exterior product has a
value under `H`.  If a map `f` has the restriction `ψ ⊗ ξ` under `H` for such a value `ξ`, then so
it has under `I` and `S`, in terms of the form on the product of the values.

## Main results

* `MainEquivalence.comp_compositeIso_of_eqToHom`: comparisons that identify objects.
* `MainEquivalence.map_comp_eq_unitMap_of_forms`: the restriction of a map.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

/-- Inverses of comparisons that identify objects. -/
theorem exists_eqToHom_inv_app {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} {i : F ≅ G}
    (hi : ∀ N, ∃ p, i.hom.app N = eqToHom p) (N : C) : ∃ p, i.inv.app N = eqToHom p :=
  exists_eqToHom_inv (i := i.app N) (hi N)

variable {A B C D T W D' T' K : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* B] [MonoidalCategory B] [BraidedCategory B] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Category* D] [Category* T] [Category* W] [MonoidalCategory W]
  [BraidedCategory W] [Category* D'] [Category* T'] [Category* K] [MonoidalCategory K]
  [BraidedCategory K]
  {E : A ⥤ C} [E.Braided] {I : C ⥤ K} [I.Braided] {S : K ⥤ W} [S.Braided] {H : C ⥤ W} [H.Braided]
  {J₀ : A ⥤ B} [J₀.Braided] {V : B ⥤ W} [V.Braided] (κ : H ≅ I ⋙ S) [NatTrans.IsMonoidal κ.hom]
  (e : J₀ ⋙ V ≅ E ⋙ H) [NatTrans.IsMonoidal e.hom] {F : D ⥤ C} {G : T ⥤ C} {F' : D' ⥤ A}
  {G' : T' ⥤ A} {d : D' ⥤ D} {t : T' ⥤ T} (ω : F' ⋙ E ≅ d ⋙ F) (θ : G' ⋙ E ≅ t ⋙ G) {q : D ⥤ W}
  {r : T ⥤ W} (ω' : F ⋙ I ⋙ S ≅ q) (θ' : G ⋙ I ⋙ S ≅ r) {q₀ : D' ⥤ B} {r₀ : T' ⥤ B}
  (ω₀ : F' ⋙ J₀ ≅ q₀) (θ₀ : G' ⋙ J₀ ≅ r₀) (ω₁ : q₀ ⋙ V ≅ d ⋙ q) (θ₁ : r₀ ⋙ V ≅ t ⋙ r)

omit [MonoidalCategory A] [BraidedCategory A] [MonoidalCategory B] [BraidedCategory B]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory W] [BraidedCategory W]
  [MonoidalCategory K] [BraidedCategory K] [E.Braided] [I.Braided] [S.Braided] [H.Braided]
  [J₀.Braided] [V.Braided] [NatTrans.IsMonoidal κ.hom] [NatTrans.IsMonoidal e.hom] in
variable {κ e ω ω₁} in
/-- Comparisons of values for two inverse images in a row, if they identify objects. -/
theorem comp_compositeIso_of_eqToHom (hκ : ∀ N, ∃ p, κ.hom.app N = eqToHom p)
    (he : ∀ N, ∃ p, e.hom.app N = eqToHom p) (hω : ∀ N, ∃ p, ω.hom.app N = eqToHom p)
    (hω₁ : ∀ N, ∃ p, ω₁.hom.app N = eqToHom p) {κ₀ : q₀ ≅ F' ⋙ J₀}
    (hκ₀ : ∀ N, ∃ p, κ₀.hom.app N = eqToHom p) {q₁ : D ⥤ K} {κ₁ : q₁ ≅ F ⋙ I}
    (hκ₁ : ∀ N, ∃ p, κ₁.hom.app N = eqToHom p) {κ₂ : q ≅ q₁ ⋙ S}
    (hκ₂ : ∀ N, ∃ p, κ₂.hom.app N = eqToHom p) (X : D') :
    κ.inv.app _ ≫ e.inv.app (F'.obj X) ≫ V.map (κ₀.symm.hom.app X) ≫ ω₁.hom.app X =
      S.map (I.map (ω.hom.app X)) ≫ (compositeIso κ₁.symm κ₂.symm).hom.app (d.obj X) := by
  have h : (compositeIso κ₁.symm κ₂.symm).hom.app (d.obj X) =
      S.map (κ₁.inv.app _) ≫ κ₂.inv.app _ := by
    simp [compositeIso]
  rw [h]
  exact eq_of_exists_eqToHom (exists_eqToHom_comp (exists_eqToHom_inv_app hκ _)
    (exists_eqToHom_comp (exists_eqToHom_inv_app he _) (exists_eqToHom_comp
      (exists_eqToHom_map V (exists_eqToHom_inv_app hκ₀ X)) (hω₁ X))))
    (exists_eqToHom_comp (exists_eqToHom_map S (exists_eqToHom_map I (hω X)))
      (exists_eqToHom_comp (exists_eqToHom_map S (exists_eqToHom_inv_app hκ₁ _))
        (exists_eqToHom_inv_app hκ₂ _)))

/-- Values of forms on exterior products, for two inverse images in a row. -/
theorem map_comp_eq_unitMap_of_forms {L : T'} {X : D'}
    (hω : κ.inv.app _ ≫ e.inv.app (F'.obj X) ≫ V.map (ω₀.hom.app X) ≫ ω₁.hom.app X =
      S.map (I.map (ω.hom.app X)) ≫ ω'.hom.app (d.obj X))
    (hθ : κ.inv.app _ ≫ e.inv.app (G'.obj L) ≫ V.map (θ₀.hom.app L) ≫ θ₁.hom.app L =
      S.map (I.map (θ.hom.app L)) ≫ θ'.hom.app (t.obj L)) {M R : C} {γ : I.obj R ⟶ 𝟙_ K}
    {ψ : H.obj M ⟶ 𝟙_ W} {f : M ⊗ E.obj (G'.obj L ⊗ F'.obj X) ⟶ R}
    {φ : J₀.obj (G'.obj L ⊗ F'.obj X) ⟶ 𝟙_ B} {ξ : H.obj (E.obj (G'.obj L ⊗ F'.obj X)) ⟶ 𝟙_ W}
    (hξ : ξ = e.inv.app _ ≫ imageForm (.refl _) φ)
    (hf : H.map f ≫ imageForm κ γ = δ H _ _ ≫ (ψ ⊗ₘ ξ) ≫ (λ_ _).hom) :
    S.map (I.map f ≫ γ) ≫ η S = unitMap (I ⋙ S) (κ.inv.app M ≫ ψ) _ ≫
      (I ⋙ S).map (exteriorIso ω θ L X).hom ≫ (boxIso θ' ω' _ _).hom ≫
        (exteriorIso ω₁ θ₁ L X).inv ≫ V.map ((boxIso θ₀ ω₀ L X).inv ≫ φ) ≫ η V := by
  let σ : E ⋙ I ⋙ S ≅ J₀ ⋙ V := Functor.isoWhiskerLeft E κ.symm ≪≫ e.symm
  have : NatTrans.IsMonoidal σ.hom := by
    simp only [σ, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom]
    infer_instance
  have h₁ := boxIso_comp_exteriorIso σ ω θ ω' θ' ω₀ θ₀ ω₁ θ₁ (K := L) (X := X)
    (by simpa [σ] using hω) (by simpa [σ] using hθ)
  have h₂ : (I ⋙ S).map (exteriorIso ω θ L X).hom ≫ (boxIso θ' ω' _ _).hom ≫
      (exteriorIso ω₁ θ₁ L X).inv ≫ V.map ((boxIso θ₀ ω₀ L X).inv ≫ φ) ≫ η V =
        κ.inv.app _ ≫ e.inv.app _ ≫ imageForm (.refl _) φ := by
    have h := congr($h₁ ≫ (exteriorIso ω₁ θ₁ L X).inv ≫ V.map ((boxIso θ₀ ω₀ L X).inv ≫ φ) ≫ η V)
    simp only [Category.assoc] at h
    rw [← h, Iso.hom_inv_id_assoc, ← V.map_comp_assoc, Iso.hom_inv_id_assoc]
    simp [σ, imageForm]
  have h₃ := κ.inv.naturality f
  have : NatTrans.IsMonoidal κ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal κ.inv)
  have h₄ := inv_app_comp_δ κ.symm M (E.obj (G'.obj L ⊗ F'.obj X))
  have h₅ : κ.inv.app _ ≫ δ H M (E.obj (G'.obj L ⊗ F'.obj X)) =
      δ (I ⋙ S) _ _ ≫ (κ.inv.app M ⊗ₘ κ.inv.app _) := by
    rw [← cancel_epi (κ.hom.app _), Iso.hom_inv_id_app_assoc, comp_δ, Category.assoc]
    simpa using congr($h₄.symm ≫ (κ.inv.app M ⊗ₘ κ.inv.app _))
  have h₆ : S.map (I.map f ≫ γ) ≫ η S = κ.inv.app _ ≫ H.map f ≫ imageForm κ γ := by
    dsimp only [Functor.comp_map] at h₃
    rw [imageForm, ← reassoc_of% h₃]
    simp
  rw [h₂, h₆, hf, hξ, reassoc_of% h₅, unitMap, tensorHom_comp_tensorHom_assoc, tensorHom_def]
  simp only [Category.assoc, leftUnitor_naturality]
  rfl

end MainEquivalence
