import Canon.Lemmas.MainEquivalence.Reducible.ExteriorForms

/-!
# Values of arrows to products, along squares of functors

Arrows to a product `J ⊗ (Z ⊗ K)` and their images under monoidal functors, up to isomorphisms of
their targets and along squares of functors.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_map_comp_δ`: products with a value, along a square of
  monoidal functors.
* `SatakeTheory.MainEquivalence.map_comp_map_of_square`: values along two squares.
* `SatakeTheory.MainEquivalence.bijective_of_map_comp`: maps that are bijective on images of arrows.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Monoidal

variable {𝒜 ℬ 𝒟 𝒮 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜] [Category* ℬ]
  [MonoidalCategory ℬ] [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒮] [MonoidalCategory 𝒮]

/-- **Products with a value**, along a square of monoidal functors. -/
theorem exists_iso_map_comp_δ [BraidedCategory 𝒮] {P : 𝒜 ⥤ 𝒮} [P.Braided] {T : ℬ ⥤ 𝒜} [T.Monoidal]
    {U : ℬ ⥤ 𝒟} [U.Monoidal] {Y : 𝒟 ⥤ 𝒮} [Y.Monoidal] (e : U ⋙ Y ≅ T ⋙ P)
    [NatTrans.IsMonoidal e.hom] {B r : ℬ} {E : 𝒜} {J Q D : 𝒟} (i : T.obj B ≅ E) (j : U.obj B ≅ J)
    (ψ : U.obj r ⟶ Q) (q : J ⊗ Q ≅ D) :
    ∃ (m : T.obj (B ⊗ r) ≅ T.obj r ⊗ E) (n : Y.obj D ≅ Y.obj Q ⊗ P.obj E),
      ∀ {N : 𝒜} (g : N ⟶ T.obj (B ⊗ r)),
        P.map (g ≫ m.hom) ≫ δ P _ _ ≫ (e.inv.app r ≫ Y.map ψ) ▷ P.obj E =
          P.map g ≫ (e.inv.app (B ⊗ r) ≫ Y.map (δ U B r ≫ (j.hom ⊗ₘ ψ) ≫ q.hom)) ≫ n.hom := by
  refine ⟨(Functor.Monoidal.μIso T B r).symm ≪≫ (i ⊗ᵢ Iso.refl _) ≪≫ β_ _ _,
    (Y.mapIso q).symm ≪≫ (Functor.Monoidal.μIso Y J Q).symm ≪≫
      ((Y.mapIso j.symm ≪≫ e.app B ≪≫ P.mapIso i) ⊗ᵢ Iso.refl _) ≪≫ β_ _ _, fun {N} g => ?_⟩
  have h₂ := _root_.MainEquivalence.inv_app_comp_δ e B r
  rw [comp_δ] at h₂
  trans P.map g ≫ P.map (δ T B r) ≫ δ P _ _ ≫ (P.map i.hom ⊗ₘ e.inv.app r ≫ Y.map ψ) ≫ (β_ _ _).hom
  · have h₃ : P.map (β_ E (T.obj r)).hom ≫ δ P (T.obj r) E = δ P _ _ ≫ (β_ _ _).hom := by
      rw [Functor.map_braiding]
      simp
    have h₄ : P.map (i.hom ▷ T.obj r) ≫ δ P _ _ = δ P _ _ ≫ P.map i.hom ▷ P.obj (T.obj r) :=
      (δ_natural_left P i.hom (T.obj r)).symm
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc,
      Functor.Monoidal.μIso_inv, tensorIso_hom, Iso.refl_hom, tensorHom_id]
    rw [reassoc_of% h₃, reassoc_of% h₄, ← BraidedCategory.braiding_naturality_right,
      MonoidalCategory.tensorHom_def, Category.assoc]
  · have h₄ : Y.map (j.hom ⊗ₘ ψ) ≫ δ Y J Q = δ Y _ _ ≫ (Y.map j.hom ⊗ₘ Y.map ψ) :=
      (δ_natural Y j.hom ψ).symm
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc, Functor.mapIso_inv,
      Functor.Monoidal.μIso_inv, tensorIso_hom, Iso.refl_hom, tensorHom_id, Functor.mapIso_hom,
      Iso.app_hom, Iso.map_hom_inv_id_assoc]
    rw [reassoc_of% h₄, reassoc_of% h₂, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, Iso.map_hom_inv_id_assoc, Iso.inv_hom_id_app_assoc,
      Category.comp_id]

omit [BraidedCategory 𝒜] in
/-- Arrows between the middle factors of a product. -/
theorem tensorHom_comp_associator_inv_comp {X Y J Z K N D D' Q : 𝒜} (θ : X ⟶ J) (φ : Y ⟶ Z ⊗ K)
    (x : Z ⟶ N) (q : J ⊗ N ⟶ D) (r : D ⟶ D') (m : D' ⊗ K ⟶ Q) :
    ((θ ⊗ₘ φ) ≫ (α_ J Z K).inv) ≫ ((J ◁ x ≫ q) ≫ r) ▷ K ≫ m =
      (θ ⊗ₘ (φ ≫ x ▷ K)) ≫ (α_ J N K).inv ≫ (q ≫ r) ▷ K ≫ m := by
  simp [MonoidalCategory.tensorHom_def]

/-- Images of arrows to a product, changed in the first factor. -/
theorem comp_whiskerRight_of_comp (Y : 𝒟 ⥤ 𝒮) [Y.Monoidal] {R Z K N : 𝒟} (φ : R ⟶ Z ⊗ K)
    (z : Z ⟶ N) {Q : 𝒮} (i : Q ⟶ Y.obj R) {Z' K' N' : 𝒮} {a : Y.obj Z ⟶ Z'} (b : Y.obj K ≅ K')
    {v : Z' ⟶ N'} (c : Y.obj N ≅ N') (h : a ≫ v = Y.map z ≫ c.hom) :
    (i ≫ Y.map φ ≫ δ Y Z K ≫ (a ⊗ₘ b.hom)) ≫ v ▷ K' =
      (i ≫ Y.map (φ ≫ z ▷ K)) ≫ ((Functor.Monoidal.μIso Y N K).symm ≪≫ (c ⊗ᵢ b)).hom := by
  have h₁ : Y.map (z ▷ K) ≫ δ Y N K = δ Y Z K ≫ Y.map z ▷ Y.obj K := (δ_natural_left Y z K).symm
  simp only [Functor.map_comp, Category.assoc, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_inv, tensorIso_hom]
  rw [reassoc_of% h₁, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, h]

end Monoidal

variable {𝒬 𝒜 ℬ 𝒟 𝒮 : Type*} [Category* 𝒬] [Category* 𝒜] [Category* ℬ] [Category* 𝒟] [Category* 𝒮]

/-- **Values along two squares** of functors. -/
theorem map_comp_map_of_square {F : 𝒬 ⥤ 𝒜} {P : 𝒜 ⥤ 𝒮} {F' : 𝒬 ⥤ 𝒮} (h : F ⋙ P = F') {T : ℬ ⥤ 𝒜}
    {U : ℬ ⥤ 𝒟} {Y : 𝒟 ⥤ 𝒮} (e : U ⋙ Y ≅ T ⋙ P) {m R : ℬ} (α : m ⟶ R)
    {hm : P.obj (T.obj m) = Y.obj (U.obj m)} (he : e.inv.app m = eqToHom hm) {N M : 𝒬} (g : N ⟶ M)
    {D : 𝒟} (Ψ : U.obj R ⟶ D) {m' : 𝒟} {h₁ : F.obj M = T.obj m} {h₂ : F'.obj M = Y.obj m'}
    {h₃ : m' = U.obj m} {h₄ : P.obj (F.obj N) = F'.obj N} :
    eqToHom h₄ ≫ F'.map g ≫ eqToHom h₂ ≫ Y.map ((eqToHom h₃ ≫ U.map α) ≫ Ψ) =
      P.map (F.map g ≫ eqToHom h₁ ≫ T.map α) ≫ e.inv.app R ≫ Y.map Ψ := by
  subst h h₃
  have := e.inv.naturality α
  simp only [Functor.comp_map] at this
  simp [reassoc_of% this, he, eqToHom_map]

/-- Images of arrows along a composite. -/
theorem eqToHom_comp_map_of_comp {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒟} {H : 𝒜 ⥤ 𝒟} (e : F ⋙ G = H) {x y : 𝒜}
    (a : x ⟶ y) {m : 𝒟} {m' : ℬ} (h₁ : m = H.obj x) (h₂ : m = G.obj m') (h₃ : m' = F.obj x)
    (h₄ : G.obj (F.obj y) = H.obj y) :
    eqToHom h₁ ≫ H.map a = (eqToHom h₂ ≫ G.map (eqToHom h₃ ≫ F.map a)) ≫ eqToHom h₄ := by
  subst e h₃ h₂
  simp

/-- Images of arrows along a square. -/
theorem exists_eqToHom_comp_map_of_square {a : 𝒜 ⥤ 𝒟} {Y : 𝒟 ⥤ 𝒮} {Z : 𝒜 ⥤ ℬ} {T : ℬ ⥤ 𝒮}
    (e : a ⋙ Y = Z ⋙ T) {c r : 𝒜} (x : c ⟶ r) {n : ℬ} (hn : Z.obj r = n) {d : 𝒟} (hd : a.obj r = d)
    (h : Y.obj (a.obj c) = T.obj (Z.obj c)) : ∃ h', eqToHom h ≫ T.map (Z.map x ≫ eqToHom hn) =
      Y.map (a.map x ≫ eqToHom hd) ≫ eqToHom h' := by
  subst hn hd
  have h' := Functor.congr_hom e x
  simp only [Functor.comp_map] at h'
  exact ⟨Functor.congr_obj e r, by simp [h']⟩

/-- **Maps that are bijective on images of arrows.** -/
theorem bijective_of_map_comp {F : 𝒬 ⥤ 𝒜} {P : 𝒜 ⥤ 𝒮} {o M : 𝒬} {o' X X' : 𝒜} {D D' Z : 𝒮}
    (i : o' ≅ F.obj o) {β : F.obj M ⟶ X} (hβ : Function.Bijective fun g : o ⟶ M => F.map g ≫ β)
    (m : X ≅ X') {ζ : P.obj X ⟶ D} (n : D ≅ D') (l : D' ≅ Z)
    (hζ : Function.Bijective fun g : o ⟶ M => P.map (F.map g ≫ β) ≫ ζ)
    {Φ : (o' ⟶ X') → (P.obj o' ⟶ Z)}
    (hΦ : ∀ g : o' ⟶ X, Φ (g ≫ m.hom) = (P.map g ≫ ζ ≫ n.hom) ≫ l.hom) : Function.Bijective Φ := by
  refine (Function.Bijective.of_comp_iff Φ (m.homToEquiv.bijective.comp
    (i.symm.homFromEquiv.bijective.comp hβ))).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((n ≪≫ l).homToEquiv.bijective.comp ((P.mapIso i.symm).homFromEquiv.bijective.comp hζ))
  simpa using (hΦ (i.hom ≫ F.map g ≫ β)).symm

end SatakeTheory.MainEquivalence

end
