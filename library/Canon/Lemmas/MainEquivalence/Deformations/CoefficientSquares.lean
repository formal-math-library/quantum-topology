import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients

/-!
# Maps with coefficients along squares of functors

The map with coefficients of a map `θ : M ⟶ N ⊗ t` and a map `W t ⟶ L` is compatible with
composites of monoidal functors and with squares of monoidal functors.

## Main results

* `SatakeTheory.MainEquivalence.withCoefficients_comp`: composites.
* `SatakeTheory.MainEquivalence.withCoefficients_square`: two squares side by side.
* `SatakeTheory.MainEquivalence.coefficients_comp`: maps of coefficients along composite squares.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {K K' C C' : Type*} [Category* K] [Category* K'] [Category* C] [Category* C']
  [MonoidalCategory K] [MonoidalCategory K'] [MonoidalCategory C] [MonoidalCategory C']

/-- Maps with coefficients of a composite of functors. -/
theorem withCoefficients_comp (W : K ⥤ K') [W.Monoidal] (G : K' ⥤ C) [G.Monoidal] {V M E : K}
    {t : K'} {L : C} (h : V ⟶ M ⊗ E) (τ : W.obj E ⟶ t) (κ : G.obj t ⟶ L) :
    withCoefficients G (withCoefficients W h τ) κ =
      withCoefficients (W ⋙ G) h (G.map τ ≫ κ) := by
  simp only [withCoefficients, Functor.map_comp, assoc, Functor.comp_map, comp_δ,
    Functor.comp_obj, MonoidalCategory.whiskerLeft_comp, δ_natural_right_assoc]

/-- Maps with coefficients along a square of functors. -/
theorem withCoefficients_baseChange {W : K ⥤ C} [W.Monoidal] {W' : K' ⥤ C'} [W'.Monoidal]
    {U : K ⥤ K'} [U.Monoidal] {G : C ⥤ C'} [G.Monoidal] (e : U ⋙ W' ≅ W ⋙ G)
    [NatTrans.IsMonoidal e.hom] {M N t : K} {L : C} {L' : C'} (θ : M ⟶ N ⊗ t) (κ : W.obj t ⟶ L)
    (l : G.obj L ⟶ L') :
    withCoefficients W' (U.map θ ≫ δ U N t) (e.hom.app t ≫ G.map κ ≫ l) =
      e.hom.app M ≫ G.map (withCoefficients W θ κ) ≫ δ G _ _ ≫ (e.inv.app N ⊗ₘ l) := by
  have h₁ : δ (U ⋙ W') N t ≫ (e.hom.app N ⊗ₘ e.hom.app t) =
      e.hom.app (N ⊗ t) ≫ δ (W ⋙ G) N t := by
    have h := NatTrans.IsMonoidal.tensor (τ := e.hom) N t
    rw [← cancel_epi (μ (U ⋙ W') N t), Functor.Monoidal.μ_δ_assoc, reassoc_of% h,
      Functor.Monoidal.μ_δ]
    exact (comp_id _).symm
  have h₂ := e.hom.naturality θ
  have h₃ : W'.obj (U.obj N) ◁ (e.hom.app t ≫ G.map κ ≫ l) =
      (e.hom.app N ⊗ₘ e.hom.app t) ≫ (e.inv.app N ⊗ₘ (G.map κ ≫ l)) := by
    rw [tensorHom_comp_tensorHom, Iso.hom_inv_id_app, ← id_tensorHom]
    rfl
  have h₄ : (e.inv.app N ⊗ₘ (G.map κ ≫ l)) =
      G.obj (W.obj N) ◁ G.map κ ≫ (e.inv.app N ⊗ₘ l) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, id_comp]
  rw [withCoefficients, h₃, h₄]
  simp only [comp_δ, Functor.comp_map, assoc] at h₁ h₂
  rw [Functor.map_comp, assoc, reassoc_of% h₁, reassoc_of% h₂]
  simp only [withCoefficients, Functor.map_comp, assoc, ← δ_natural_right_assoc]

variable {D D' : Type*} [Category* D] [Category* D'] [MonoidalCategory D] [MonoidalCategory D']
  {I : D ⥤ C} [I.Monoidal] {J : K ⥤ D} [J.Monoidal] {I' : D' ⥤ C'} [I'.Monoidal] {J' : K' ⥤ D'}
  [J'.Monoidal] {U : K ⥤ K'} [U.Monoidal] {F : D ⥤ D'} [F.Monoidal] {G : C ⥤ C'} [G.Monoidal]

/-- **Maps with coefficients along two squares** side by side. -/
theorem withCoefficients_square (b : U ⋙ J' ≅ J ⋙ F) [NatTrans.IsMonoidal b.hom]
    (c : F ⋙ I' ≅ I ⋙ G) [NatTrans.IsMonoidal c.hom] {M N t : K} {L : C} {L' : C'} (θ : M ⟶ N ⊗ t)
    (κ : (J ⋙ I).obj t ⟶ L) (l : G.obj L ⟶ L') :
    withCoefficients (J' ⋙ I') (U.map θ ≫ δ U N t)
        (I'.map (b.hom.app t) ≫ c.hom.app (J.obj t) ≫ G.map κ ≫ l) =
      I'.map (b.hom.app M) ≫ (c.hom.app (J.obj M) ≫ G.map (withCoefficients (J ⋙ I) θ κ) ≫
        δ G _ _ ≫ (c.inv.app (J.obj N) ⊗ₘ l)) ≫ I'.map (b.inv.app N) ▷ L' := by
  let e : U ⋙ J' ⋙ I' ≅ (J ⋙ I) ⋙ G := (Functor.associator U J' I').symm ≪≫
    Functor.isoWhiskerRight b I' ≪≫ Functor.associator J F I' ≪≫ Functor.isoWhiskerLeft J c ≪≫
      (Functor.associator J I G).symm
  have : NatTrans.IsMonoidal e.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator U J' I').inv ≫
      Functor.whiskerRight b.hom I' ≫ (Functor.associator J F I').hom ≫
        Functor.whiskerLeft J c.hom ≫ (Functor.associator J I G).inv))
  have h₁ : I'.map (b.hom.app t) ≫ c.hom.app (J.obj t) ≫ G.map κ ≫ l =
      e.hom.app t ≫ G.map κ ≫ l := by
    simp [e]
  have h₂ : (e.inv.app N ⊗ₘ l) = (c.inv.app (J.obj N) ⊗ₘ l) ≫ I'.map (b.inv.app N) ▷ L' := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, comp_id]
    simp [e]
  rw [h₁, withCoefficients_baseChange e, h₂]
  simp [e]

omit [MonoidalCategory K] [MonoidalCategory K'] [MonoidalCategory C] [MonoidalCategory C']
  [MonoidalCategory D] [MonoidalCategory D'] [I.Monoidal] [J.Monoidal] [I'.Monoidal] [J'.Monoidal]
  [U.Monoidal] [F.Monoidal] [G.Monoidal]

/-- Maps of coefficients along squares are natural. -/
theorem map_comp_coefficients (b : U ⋙ J' ≅ J ⋙ F) (c : F ⋙ I' ≅ I ⋙ G) {t t' : K} (r : t ⟶ t')
    {L : C} (κ : (J ⋙ I).obj t' ⟶ L) {L' : C'} (l : G.obj L ⟶ L') :
    (J' ⋙ I').map (U.map r) ≫ I'.map (b.hom.app t') ≫ c.hom.app (J.obj t') ≫ G.map κ ≫ l =
      I'.map (b.hom.app t) ≫ c.hom.app (J.obj t) ≫ G.map ((J ⋙ I).map r ≫ κ) ≫ l := by
  have h₁ := b.hom.naturality r
  have h₂ := c.hom.naturality (J.map r)
  simp only [Functor.comp_map] at h₁ h₂ ⊢
  rw [← I'.map_comp_assoc, h₁, I'.map_comp, assoc, reassoc_of% h₂, G.map_comp, assoc]

/-- Maps of coefficients along two squares, each the identification of equal functors, are those
along their composite. -/
theorem coefficients_comp {K'' D'' C'' : Type*} [Category* K''] [Category* D''] [Category* C'']
    {I'' : D'' ⥤ C''} {J'' : K'' ⥤ D''} {U' : K' ⥤ K''} {F' : D' ⥤ D''} {G' : C' ⥤ C''}
    {U'' : K ⥤ K''} {F'' : D ⥤ D''} {G'' : C ⥤ C''} (b : U ⋙ J' ≅ J ⋙ F)
    (b'' : U'' ⋙ J'' ≅ J ⋙ F'') (b' : U' ⋙ J'' ≅ J' ⋙ F') (c : F ⋙ I' ≅ I ⋙ G)
    (c'' : F'' ⋙ I'' ≅ I ⋙ G'') (c' : F' ⋙ I'' ≅ I' ⋙ G') (i : U'' ≅ U ⋙ U') (j : G'' ≅ G ⋙ G')
    (hb : ∀ M, ∃ h, b.hom.app M = eqToHom h) (hb'' : ∀ M, ∃ h, b''.hom.app M = eqToHom h)
    (hb' : ∀ M, ∃ h, b'.hom.app M = eqToHom h) (hc : ∀ M, ∃ h, c.hom.app M = eqToHom h)
    (hc'' : ∀ M, ∃ h, c''.hom.app M = eqToHom h) (hc' : ∀ M, ∃ h, c'.hom.app M = eqToHom h)
    (hi : ∀ M, ∃ h, i.hom.app M = eqToHom h) (hj : ∀ M, ∃ h, j.hom.app M = eqToHom h) {t : K}
    {L : C} (κ : (J ⋙ I).obj t ⟶ L) {L' : C'} (l : G.obj L ≅ L') {L'' : C''}
    (l'' : G''.obj L ≅ L'') :
    I''.map (J''.map (i.hom.app t)) ≫ I''.map (b'.hom.app (U.obj t)) ≫ c'.hom.app _ ≫
        G'.map (I'.map (b.hom.app t) ≫ c.hom.app (J.obj t) ≫ G.map κ ≫ l.hom) ≫
          G'.map l.inv ≫ j.inv.app L ≫ l''.hom =
      I''.map (b''.hom.app t) ≫ c''.hom.app (J.obj t) ≫ G''.map κ ≫ l''.hom := by
  obtain ⟨_, hb⟩ := hb t
  obtain ⟨_, hb''⟩ := hb'' t
  obtain ⟨_, hb'⟩ := hb' (U.obj t)
  obtain ⟨_, hc⟩ := hc (J.obj t)
  obtain ⟨_, hc''⟩ := hc'' (J.obj t)
  obtain ⟨_, hc'⟩ := hc' (J'.obj (U.obj t))
  obtain ⟨_, hi⟩ := hi t
  obtain ⟨h, hj⟩ := hj (I.obj (J.obj t))
  have hκ : G'.map (G.map κ) ≫ j.inv.app L = j.inv.app _ ≫ G''.map κ := j.inv.naturality κ
  have hj' : j.inv.app (I.obj (J.obj t)) = eqToHom h.symm := by
    rw [← cancel_epi (j.hom.app _), Iso.hom_inv_id_app, hj, eqToHom_trans, eqToHom_refl]
  have hl {Z : C''} (z : G'.obj (G.obj L) ⟶ Z) : G'.map l.hom ≫ G'.map l.inv ≫ z = z := by
    rw [← G'.map_comp_assoc, Iso.hom_inv_id, G'.map_id, id_comp]
  simp only [Functor.map_comp, assoc, hl]
  rw [reassoc_of% hκ, hj', hb, hb'', hb', hc, hc'', hc', hi]
  simp only [eqToHom_map, eqToHom_trans_assoc]

end SatakeTheory.MainEquivalence
