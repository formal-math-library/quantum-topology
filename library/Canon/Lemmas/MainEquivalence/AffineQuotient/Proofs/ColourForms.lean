import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.CouniversalValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections

/-!
# Linear functions on sheaves as arrows of colours

Let `m : T ⟶ B` be a map of prestacks.  A map from the pullback of a sheaf on `B` to the structure
sheaf of `T` is a function that is linear in the sheaf.  In the monoidal homotopy categories it is
an arrow to the unit.  Its composite with a section is a function, also after pullback.

## Main definition

* `MainEquivalence.sectionForm`: linear functions as arrows to the unit.

## Main results

* `MainEquivalence.sectionVector_comp_sectionForm`: composites with sections.
* `MainEquivalence.map_sectionForm`: pullbacks.
* `MainEquivalence.map_sectionVector_comp_sectionForm`: composites with sections along a square.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

section Squares

variable {B D H H' C C' : Type*} [Category* B] [Category* D] [Category* H] [Category* H']
  [Category* C] [MonoidalCategory C] [Category* C'] [MonoidalCategory C'] {t : H ⥤ C}
  {t' : H' ⥤ C'} {h : H ⥤ H'} {c : C ⥤ C'} [c.Monoidal] {θ : h ⋙ t' ≅ t ⋙ c} {O : H} {O' : H'}
  {e : O' ≅ h.obj O} {u : t.obj O ≅ 𝟙_ C} {u' : t'.obj O' ≅ 𝟙_ C'}

/-- Arrows to the unit and pullbacks. -/
theorem map_form_comp (hu : t'.map e.hom ≫ θ.hom.app O ≫ c.map u.hom ≫ η c = u'.hom) {s : B ⥤ D}
    {g : B ⥤ H} {g' : B ⥤ H'} {m : D ⥤ C} {m' : D ⥤ C'} {ψ : g ⋙ t ≅ s ⋙ m}
    {ψ' : g' ⋙ t' ≅ s ⋙ m'} {α : g ⋙ h ≅ g'} {β : m ⋙ c ≅ m'} {K : B}
    (hK : t'.map (α.hom.app K) ≫ ψ'.hom.app K =
      θ.hom.app (g.obj K) ≫ c.map (ψ.hom.app K) ≫ β.hom.app (s.obj K)) {L : D} (i : s.obj K ≅ L)
    (a : g.obj K ⟶ O) :
    c.map (m.map i.inv ≫ ψ.inv.app K ≫ t.map a ≫ u.hom) ≫ η c = β.hom.app L ≫ m'.map i.inv ≫
      ψ'.inv.app K ≫ t'.map (α.inv.app K ≫ h.map a ≫ e.inv) ≫ u'.hom := by
  have h₁ := β.hom.naturality i.inv
  have h₂ := θ.hom.naturality a
  dsimp only [Functor.comp_map] at h₁ h₂
  have h₃ : β.hom.app (s.obj K) ≫ ψ'.inv.app K =
      c.map (ψ.inv.app K) ≫ θ.inv.app (g.obj K) ≫ t'.map (α.hom.app K) := by
    rw [← cancel_mono (ψ'.hom.app K)]
    simp only [Category.assoc, hK, Iso.inv_hom_id_app_assoc]
    rw [← c.map_comp_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    exact (Category.comp_id _).trans
      ((congrArg (· ≫ _) (c.map_id _)).trans (Category.id_comp _)).symm
  rw [← reassoc_of% h₁, reassoc_of% h₃, ← t'.map_comp_assoc, Iso.hom_inv_id_app_assoc, ← hu]
  simp only [Functor.map_comp, Category.assoc]
  rw [← t'.map_comp_assoc e.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% h₂, Iso.inv_hom_id_app_assoc]

end Squares

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T T' B : Prestack k}
  {K : StableHomotopy (isStableCategory_qcoh B)} {O : ColoursQCoh hm B}
  (i : (toColours hm B).obj K ≅ O)

/-- **Linear functions on a sheaf** as arrows to the unit. -/
def sectionForm (m : T ⟶ B) (a : (hoPull m).obj K ⟶ CoarseFunctor.unitObject T) :
    (pullbackColourMap hm m).obj O ⟶ 𝟙_ (ColoursQCoh hm T) :=
  (pullbackColourMap hm m).map i.inv ≫ (toColoursPull hm m).inv.app K ≫ (toColours hm T).map a ≫
    (unitColour hm T).hom

/-- Linear functions take values on sections. -/
theorem sectionVector_comp_sectionForm (m : T ⟶ B)
    (v : CoarseFunctor.unitObject T ⟶ (hoPull m).obj K)
    (a : (hoPull m).obj K ⟶ CoarseFunctor.unitObject T) :
    sectionVector hm i m v ≫ sectionForm i m a = colourFunction hm T (v ≫ a) := by
  have h : colourFunction hm T (v ≫ a) =
    (unitColour hm T).inv ≫ (toColours hm T).map (v ≫ a) ≫ (unitColour hm T).hom := rfl
  rw [sectionVector_apply, sectionForm, h, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (pullbackColourMap hm m), Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]

/-- Pullbacks of linear functions. -/
theorem map_sectionForm {q : T' ⟶ T} {m : T ⟶ B} {m' : T' ⟶ B} (w : q ≫ m = m')
    (a : (hoPull m).obj K ⟶ CoarseFunctor.unitObject T) :
    (pullbackColourMap hm q).map (sectionForm i m a) ≫ η (pullbackColourMap hm q) =
      ((colourPullbacks hm).comp w).hom.app O ≫ sectionForm i m' ((hoPullComp w).inv.app K ≫
        (hoPull q).map a ≫ (eqToIso (hoPull_obj_unitObject q).symm).inv) :=
  map_form_comp (e := eqToIso (hoPull_obj_unitObject q).symm) (map_unitColour hm q)
    (map_hoPullComp_comp hm w K) i a

/-- Identifications of objects along two composites. -/
theorem eqToHom_comp_app_eq {C D : Type*} [Category* C] [Category* D] {F G L : C ⥤ D} {X : C}
    {x : F ⟶ L} {y : G ⟶ L} (hx : ∃ e, x.app X = eqToHom e) (hy : ∃ e, y.app X = eqToHom e)
    (e : F.obj X = G.obj X) : eqToHom e ≫ y.app X = x.app X := by
  obtain ⟨_, h₁⟩ := hx
  obtain ⟨_, h₂⟩ := hy
  rw [h₁, h₂, eqToHom_trans]

/-- Composites along two factorisations. -/
theorem comp_eq_comp_of_factorisation {C : Type*} [Category* C] {A₀ A₁ A₂ A₃ A₄ A₅ : C}
    {x : A₀ ⟶ A₁} {y : A₁ ⟶ A₂} {z : A₂ ⟶ A₃} {f : A₃ ⟶ A₅} {p : A₃ ⟶ A₄} {f' : A₄ ⟶ A₅}
    (hf : f = p ≫ f') {q : A₂ ⟶ A₄} (hq : z ≫ p = q) {v : A₀ ⟶ A₄} (hv : v = x ≫ y ≫ q) :
    x ≫ y ≫ z ≫ f = v ≫ f' := by
  subst hf hq hv
  simp only [Category.assoc]

/-- Identifications of objects compose. -/
theorem comp_eqToHom_comp_comp {C : Type*} [Category* C] {A₀ A₁ A₂ A₃ A₄ A₅ : C} (x : A₀ ⟶ A₁)
    (e₁ : A₁ = A₂) (e₂ : A₂ = A₃) (e : A₁ = A₃) (y : A₃ ⟶ A₄) (z : A₄ ⟶ A₅) :
    (x ≫ eqToHom e₁) ≫ eqToHom e₂ ≫ y ≫ z = ((x ≫ eqToHom e) ≫ y) ≫ z := by
  simp

variable {R R' : Prestack k} {m : R' ⟶ R} {r : R ⟶ B} {g : R' ⟶ T} {s : T ⟶ B}
  (w : m ≫ r = g ≫ s) (α : (hoPull r).obj K ⟶ CoarseFunctor.unitObject R)
  (φ : CoarseFunctor.unitObject T ⟶ (hoPull s).obj K)

omit [Quasicategory (DGAlgebra k)] in
/-- Images of sections are composites with their restrictions. -/
theorem restrictSection_comp_inv_app :
    restrictSection (Eq.refl (g ≫ s)) φ ≫ (hoPullComp w).inv.app K ≫ (hoPull m).map α ≫
        (eqToIso (hoPull_obj_unitObject m).symm).inv =
      sectionImage α w φ ≫ eqToHom (hoPull_obj_unitObject m) := by
  obtain ⟨_, h₁⟩ := exists_hoPullComp_app (Eq.refl (g ≫ s)) K
  obtain ⟨_, h₂⟩ := exists_inv_app_eq (exists_hoPullComp_app w K)
  rw [restrictSection, sectionImage, eqToIso.inv, h₁, h₂]
  exact comp_eqToHom_comp_comp _ _ _ _ _ _

/-- **Composites of sections and linear functions along a square.** -/
theorem map_sectionVector_comp_sectionForm
    (e : (pullbackColourMap hm g).obj ((pullbackColourMap hm s).obj O) =
      (pullbackColourMap hm m).obj ((pullbackColourMap hm r).obj O)) :
    ε (pullbackColourMap hm g) ≫ (pullbackColourMap hm g).map (sectionVector hm i s φ) ≫
      eqToHom e ≫ (pullbackColourMap hm m).map (sectionForm i r α) ≫ η (pullbackColourMap hm m) =
    colourFunction hm R' (sectionImage α w φ ≫ eqToHom (hoPull_obj_unitObject m)) := by
  refine (comp_eq_comp_of_factorisation (map_sectionForm i w α) (eqToHom_comp_app_eq
    (isStrict_colourPullbacks hm (Eq.refl (g ≫ s)) O) (isStrict_colourPullbacks hm w O) e)
    (sectionVector_restrictSection hm i (Eq.refl (g ≫ s)) φ)).trans ?_
  exact (sectionVector_comp_sectionForm i _ _ _).trans
    (congrArg (colourFunction hm R') (restrictSection_comp_inv_app w α φ))

end MainEquivalence

end
