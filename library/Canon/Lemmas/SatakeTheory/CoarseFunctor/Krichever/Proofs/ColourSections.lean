import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormPairing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RestrictedSections

/-!
# Sections of sheaves as vectors of colours

Sections of a sheaf are maps from the structure sheaf.  In the monoidal homotopy category of sheaves
they are maps from the unit, and functions are endomorphisms of the unit.  Both are compatible with
pullbacks.

## Main definitions

* `SatakeTheory.CoarseFunctor.colourFunction`: functions as endomorphisms of the unit.
* `SatakeTheory.CoarseFunctor.sectionVector`: sections as maps from the unit.

## Main results

* `SatakeTheory.CoarseFunctor.colourFunction_pullFunction`,
  `SatakeTheory.CoarseFunctor.sectionVector_restrictSection`: pullbacks.
* `SatakeTheory.CoarseFunctor.sectionVector_restrictSection_pointVector`: vectors at a point of the
  base are constant sections.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral.RankOne Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Squares

variable {H H' C C' : Type*} [Category* H] [Category* H'] [Category* C] [MonoidalCategory C]
  [Category* C'] [MonoidalCategory C'] {t : H ⥤ C} {t' : H' ⥤ C'} {h : H ⥤ H'} {c : C ⥤ C'}
  [c.Monoidal] {θ : h ⋙ t' ≅ t ⋙ c} {O : H} {O' : H'} {e : O' ≅ h.obj O} {u : t.obj O ≅ 𝟙_ C}
  {u' : t'.obj O' ≅ 𝟙_ C'}
  (hu : t'.map e.hom ≫ θ.hom.app O ≫ c.map u.hom ≫ η c = u'.hom)

include hu

theorem inv_comp_map_app : u'.inv ≫ t'.map e.hom ≫ θ.hom.app O = ε c ≫ c.map u.inv := by
  rw [Iso.inv_comp_eq, ← hu]
  simp only [Category.assoc, Functor.Monoidal.η_ε_assoc]
  rw [← c.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- Endomorphisms and pullbacks. -/
theorem conj_map_comp (a : O ⟶ O) : u'.conj (t'.map ((e.hom ≫ h.map a) ≫ e.inv)) =
    ε c ≫ c.map (u.conj (t.map a)) ≫ η c := by
  have h₁ := inv_comp_map_app hu
  have h₂ := θ.hom.naturality a
  dsimp only [Functor.comp_map] at h₂
  rw [Iso.conj_apply, Iso.conj_apply, ← hu]
  simp only [Functor.map_comp, Category.assoc]
  rw [← t'.map_comp_assoc e.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% h₂, reassoc_of% h₁]

/-- Sections and pullbacks. -/
theorem inv_comp_map_comp {B D : Type*} [Category* B] [Category* D] {s : B ⥤ D} {g : B ⥤ H}
    {g' : B ⥤ H'} {m : D ⥤ C} {m' : D ⥤ C'} {ψ : g ⋙ t ≅ s ⋙ m} {ψ' : g' ⋙ t' ≅ s ⋙ m'}
    {α : g ⋙ h ≅ g'} {β : m ⋙ c ≅ m'} {K : B} (hK : t'.map (α.hom.app K) ≫ ψ'.hom.app K =
      θ.hom.app (g.obj K) ≫ c.map (ψ.hom.app K) ≫ β.hom.app (s.obj K)) {L : D} (i : s.obj K ⟶ L)
    (a : O ⟶ g.obj K) :
    u'.inv ≫ t'.map ((e.hom ≫ h.map a) ≫ α.hom.app K) ≫ ψ'.hom.app K ≫ m'.map i =
      ε c ≫ c.map (u.inv ≫ t.map a ≫ ψ.hom.app K ≫ m.map i) ≫ β.hom.app L := by
  have h₁ := inv_comp_map_app hu
  have h₂ := θ.hom.naturality a
  have h₃ := β.hom.naturality i
  dsimp only [Functor.comp_map] at h₂ h₃
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hK, reassoc_of% h₂, reassoc_of% h₁, h₃]

end Squares

/-- Units and composites of monoidal functors. -/
theorem comp_map_unit {P D H H' C C' : Type*} [Category* P] [Category* D] [MonoidalCategory D]
    [Category* H] [Category* H'] [Category* C] [MonoidalCategory C] [Category* C']
    [MonoidalCategory C'] {s : P ⥤ D} {t : H ⥤ C} {t' : H' ⥤ C'} {h : H ⥤ H'} {c : C ⥤ C'}
    [c.Monoidal] {m : D ⥤ C} [m.Monoidal] {m' : D ⥤ C'} [m'.Monoidal] {g : P ⥤ H} {g' : P ⥤ H'}
    {θ : h ⋙ t' ≅ t ⋙ c} {ψ : g ⋙ t ≅ s ⋙ m} {ψ' : g' ⋙ t' ≅ s ⋙ m'} {β : m ⋙ c ≅ m'}
    [NatTrans.IsMonoidal β.hom] {E : P} {O : H} {O' : H'} (hθ : ∃ e, θ.hom.app O = eqToHom e)
    (hψ : ∃ e, ψ.hom.app E = eqToHom e) (hψ' : ∃ e, ψ'.hom.app E = eqToHom e)
    (hβ : ∃ e, β.hom.app (s.obj E) = eqToHom e) (e : O' = h.obj O) (e₁ : O = g.obj E)
    (e₂ : O' = g'.obj E) (u : s.obj E ⟶ 𝟙_ D) :
    t'.map (eqToHom e) ≫ θ.hom.app O ≫
        c.map (t.map (eqToHom e₁) ≫ ψ.hom.app E ≫ m.map u ≫ η m) ≫ η c =
      t'.map (eqToHom e₂) ≫ ψ'.hom.app E ≫ m'.map u ≫ η m' := by
  have h := app_map_form β.hom u
  obtain ⟨a₁, hθ⟩ := hθ
  obtain ⟨a₂, hψ⟩ := hψ
  obtain ⟨a₃, hψ'⟩ := hψ'
  obtain ⟨a₄, hβ⟩ := hβ
  rw [hβ, comp_η, Functor.comp_map] at h
  rw [hθ, hψ, hψ']
  simp only [Functor.map_comp, Category.assoc, ← h, eqToHom_map, eqToHom_trans_assoc]

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The structure sheaf is the unit of the monoidal homotopy category: the pullback of the point. -/
def unitColour (T : Prestack k) : (toColours hm T).obj (unitObject T) ≅ 𝟙_ (ColoursQCoh hm T) :=
  (toColours hm T).mapIso (eqToIso (hoPull_obj_unitObject (toPoint T)).symm) ≪≫
    (toColoursPull hm (toPoint T)).app (unitObject (point k)) ≪≫
      (pullbackColourMap hm (toPoint T)).mapIso (nonempty_toColours_unitObject_iso hm _).some ≪≫
        (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint T))).symm

theorem unitColour_hom (T : Prestack k) : (unitColour hm T).hom =
    (toColours hm T).map (eqToHom (hoPull_obj_unitObject (toPoint T)).symm) ≫
      (toColoursPull hm (toPoint T)).hom.app (unitObject (point k)) ≫
        (pullbackColourMap hm (toPoint T)).map (nonempty_toColours_unitObject_iso hm _).some.hom ≫
          η (pullbackColourMap hm (toPoint T)) :=
  rfl

variable {T T' B : Prestack k}

/-- Pullbacks of sheaves and of colours along composites agree. -/
theorem map_hoPullComp_comp {q : T' ⟶ T} {m : T ⟶ B} {m' : T' ⟶ B} (w : q ≫ m = m') (K) :
    (toColours hm T').map ((hoPullComp w).hom.app K) ≫ (toColoursPull hm m').hom.app K =
      (toColoursPull hm q).hom.app ((hoPull m).obj K) ≫
        (pullbackColourMap hm q).map ((toColoursPull hm m).hom.app K) ≫
          ((colourPullbacks hm).comp w).hom.app ((toColours hm B).obj K) :=
  app_comp_of_eqToHom (hoPullComp w) ((colourPullbacks hm).comp w) (toColoursPull hm m)
    (toColoursPull hm q) (toColoursPull hm m') K (exists_hoPullComp_app w K)
    (isStrict_colourPullbacks hm w _) (exists_toColoursPull_app hm m K)
    (exists_toColoursPull_app hm q _) (exists_toColoursPull_app hm m' K)

/-- Pullbacks keep the identification of the unit. -/
theorem map_unitColour (q : T' ⟶ T) :
    (toColours hm T').map (eqToHom (hoPull_obj_unitObject q).symm) ≫
        (toColoursPull hm q).hom.app (unitObject T) ≫
          (pullbackColourMap hm q).map (unitColour hm T).hom ≫ η (pullbackColourMap hm q) =
      (unitColour hm T').hom := by
  have w : q ≫ toPoint T = toPoint T' := comp_toPoint q
  rw [unitColour_hom, unitColour_hom]
  exact comp_map_unit (β := (colourPullbacks hm).comp w) (exists_toColoursPull_app hm q _)
    (exists_toColoursPull_app hm _ _) (exists_toColoursPull_app hm _ _)
    (isStrict_colourPullbacks hm w _) _ _ _ _

attribute [local instance] preadditiveColours

/-- **Functions** as endomorphisms of the unit. -/
def colourFunction (T : Prestack k) : End (unitObject T) ≃+* End (𝟙_ (ColoursQCoh hm T)) where
  __ := ((Functor.FullyFaithful.ofFullyFaithful (toColours hm T)).mulEquivEnd _).trans
    (unitColour hm T).conj
  map_add' a b := (congrArg (unitColour hm T).conj ((toColours hm T).map_add (f := a))).trans (by
    rw [Iso.conj_apply, Preadditive.add_comp, Preadditive.comp_add]
    rfl)

/-- Functions are compatible with pullbacks. -/
theorem colourFunction_pullFunction (q : T' ⟶ T) (κ : End (unitObject T)) :
    colourFunction hm T' (pullFunction q κ) =
      ε (pullbackColourMap hm q) ≫ (pullbackColourMap hm q).map (colourFunction hm T κ) ≫
        η (pullbackColourMap hm q) :=
  conj_map_comp (e := eqToIso (hoPull_obj_unitObject q).symm) (map_unitColour hm q) κ

variable {m : T ⟶ B} {K : StableHomotopy (isStableCategory_qcoh B)} {O : ColoursQCoh hm B}
  (i : (toColours hm B).obj K ≅ O)

/-- **Sections of a pullback** as maps from the unit. -/
def sectionVector (m : T ⟶ B) :
    (unitObject T ⟶ (hoPull m).obj K) ≃+ (𝟙_ _ ⟶ (pullbackColourMap hm m).obj O) where
  __ := (Functor.FullyFaithful.ofFullyFaithful (toColours hm T)).homEquiv.trans
    ((unitColour hm T).homCongr ((toColoursPull hm m).app K ≪≫ (pullbackColourMap hm m).mapIso i))
  map_add' a b := by
    change (unitColour hm T).homCongr _ ((toColours hm T).map (a + b)) =
      (unitColour hm T).homCongr _ ((toColours hm T).map a) +
        (unitColour hm T).homCongr _ ((toColours hm T).map b)
    simp only [Iso.homCongr_apply, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

theorem sectionVector_apply (u : unitObject T ⟶ (hoPull m).obj K) :
    sectionVector hm i m u = (unitColour hm T).inv ≫ (toColours hm T).map u ≫
      (toColoursPull hm m).hom.app K ≫ (pullbackColourMap hm m).map i.hom :=
  rfl

theorem sectionVector_comp (κ : End (unitObject T)) (u : unitObject T ⟶ (hoPull m).obj K) :
    sectionVector hm i m (κ ≫ u) = colourFunction hm T κ ≫ sectionVector hm i m u := by
  have h : colourFunction hm T κ =
    (unitColour hm T).inv ≫ (toColours hm T).map κ ≫ (unitColour hm T).hom := rfl
  rw [sectionVector_apply, sectionVector_apply, h, Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Sections are compatible with pullbacks. -/
theorem sectionVector_restrictSection {q : T' ⟶ T} {m' : T' ⟶ B} (w : q ≫ m = m')
    (u : unitObject T ⟶ (hoPull m).obj K) : sectionVector hm i m' (restrictSection w u) =
      restrictVector (colourPullbacks hm) w (sectionVector hm i m u) :=
  inv_comp_map_comp (e := eqToIso (hoPull_obj_unitObject q).symm) (map_unitColour hm q)
    (map_hoPullComp_comp hm w K) i.hom u

/-- Vectors at a point of the base are constant sections. -/
theorem sectionVector_restrictSection_pointVector {z : point k ⟶ B} {m' : T ⟶ B}
    (w : toPoint T ≫ z = m') (c : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj O) :
    sectionVector hm i m' (restrictSection w (pointVector hm i c)) =
      restrictVector (colourPullbacks hm) w c := by
  let e := (nonempty_toColours_unitObject_iso hm (point k)).some
  have h : e.inv ≫ (toColours hm (point k)).map (pointVector hm i c) ≫
      (toColoursPull hm z).hom.app K ≫ (pullbackColourMap hm z).map i.hom = c := by
    have h₁ : (toColours hm (point k)).map (pointVector hm i c) = e.hom ≫ c ≫
        (pullbackColourMap hm z).map i.inv ≫ (toColoursPull hm z).inv.app K :=
      Functor.map_preimage _ _
    rw [h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  refine (inv_comp_map_comp (e := eqToIso (hoPull_obj_unitObject (toPoint T)).symm) (u := e)
    (unitColour_hom hm T).symm (map_hoPullComp_comp hm w K) i.hom (pointVector hm i c)).trans ?_
  rw [h]
  rfl

end SatakeTheory.CoarseFunctor

end
