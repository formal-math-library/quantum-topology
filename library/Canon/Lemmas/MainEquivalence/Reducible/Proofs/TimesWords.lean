import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductsOfIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.UnitFactors

/-!
# Restrictions of arrows from products

Let `L` and `Y` be prestacks.  An arrow from the product of a sheaf on `L × Y` with a sheaf on `Y`
to a sheaf on `L` restricts along maps `Y' ⟶ Y`.

## Main definitions

* `SatakeTheory.MainEquivalence.pullTimes`: the restriction of an arrow from a product.

## Main results

* `SatakeTheory.MainEquivalence.pullTimes_pullTimes`: restriction in two steps.
* `SatakeTheory.MainEquivalence.δ_comp_arrowMul_eqToHom`: values at products, along a composite.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.MainEquivalence SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {L Y Y' Y'' : Prestack k}

/-- Pullback from the second factor, along a map. -/
theorem exists_pullSnd (f : Y' ⟶ Y) :
    ∃ j : colourPullback f ⋙ colourPullback (prod.snd L Y') ⟶
        colourPullback (prod.snd L Y) ⋙ colourPullback (prod.map (𝟙 L) f),
      NatTrans.IsMonoidal j ∧ ∀ P, ∃ h, j.app P = eqToHom h := by
  have w : prod.snd L Y' ≫ f = prod.map (𝟙 L) f ≫ prod.snd L Y := (prod.map_snd _ _).symm
  obtain ⟨j, hj', hj⟩ := exists_colourPullback_square w
  exact ⟨j.hom, hj', fun P => ⟨_, hj P⟩⟩

/-- Pullback from the first factor, along a map. -/
theorem exists_pullFst (f : Y' ⟶ Y) :
    ∃ κ : colourPullback (prod.fst L Y) ⋙ colourPullback (prod.map (𝟙 L) f) ⟶
        colourPullback (prod.fst L Y'),
      NatTrans.IsMonoidal κ ∧ ∀ M, ∃ h, κ.app M = eqToHom h := by
  have w : prod.map (𝟙 L) f ≫ prod.fst L Y = prod.fst L Y' :=
    (prod.map_fst _ _).trans (Category.comp_id _)
  obtain ⟨m, hm', hm⟩ := exists_colourPullback_triangle w
  exact ⟨m.hom, hm', hm⟩

variable (L) in
/-- Pullback from the second factor, along a map. -/
def pullSnd (f : Y' ⟶ Y) : colourPullback f ⋙ colourPullback (prod.snd L Y') ⟶
    colourPullback (prod.snd L Y) ⋙ colourPullback (prod.map (𝟙 L) f) :=
  (exists_pullSnd f).choose

variable (L) in
/-- Pullback from the first factor, along a map. -/
def pullFst (f : Y' ⟶ Y) : colourPullback (prod.fst L Y) ⋙ colourPullback (prod.map (𝟙 L) f) ⟶
    colourPullback (prod.fst L Y') :=
  (exists_pullFst f).choose

instance isMonoidal_pullSnd (f : Y' ⟶ Y) : NatTrans.IsMonoidal (pullSnd L f) :=
  (exists_pullSnd f).choose_spec.1

instance isMonoidal_pullFst (f : Y' ⟶ Y) : NatTrans.IsMonoidal (pullFst L f) :=
  (exists_pullFst f).choose_spec.1

theorem pullSnd_app (f : Y' ⟶ Y) (P : sheafColours Y) (h) :
    (pullSnd L f).app P = eqToHom h :=
  ((exists_pullSnd f).choose_spec.2 P).choose_spec

theorem pullFst_app (f : Y' ⟶ Y) (M : sheafColours L) (h) :
    (pullFst L f).app M = eqToHom h :=
  ((exists_pullFst f).choose_spec.2 M).choose_spec

/-- Restrictions of arrows from products. -/
theorem restrictTimes_eq_restrictPairing (f : Y' ⟶ Y) {A : sheafColours (prod L Y)}
    {P : sheafColours Y} {M : sheafColours L}
    (β : A ⊗ (colourPullback (prod.snd L Y)).obj P ⟶ (colourPullback (prod.fst L Y)).obj M)
    {A' : sheafColours (prod L Y')} {P' : sheafColours Y'}
    (φ : A' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj A) (ψ : P' ⟶ (colourPullback f).obj P)
    (h h') : restrictTimes (pullSnd L f) (pullFst L f) φ ψ β =
      (φ ⊗ₘ (colourPullback (prod.snd L Y')).map ψ) ≫
        restrictPairing (prod.map (𝟙 L) f) β rfl h h' := by
  rw [restrictTimes_eq, pullSnd_app f P h, pullFst_app f M h', restrictPairing,
    tensorHom_comp_tensorHom_assoc, eqToHom_refl, Category.comp_id]

theorem prodSnd_pullback_obj (p : Y' ⟶ Y) (P : sheafColours Y) :
    (colourPullback (prod.snd L Y')).obj ((colourPullback p).obj P) =
      (colourPullback (prod.map (𝟙 L) p)).obj ((colourPullback (prod.snd L Y)).obj P) :=
  colourPullback_obj_eq (prod.map_snd _ _).symm P

theorem prodMap_pullback_fst_obj (p : Y' ⟶ Y) (M : sheafColours L) :
    (colourPullback (prod.map (𝟙 L) p)).obj ((colourPullback (prod.fst L Y)).obj M) =
      (colourPullback (prod.fst L Y')).obj M :=
  (colourPullback_obj_of_comp ((prod.map_fst _ _).trans (Category.comp_id _)) M).symm

/-- The restriction of an arrow from a product along a map. -/
abbrev pullTimes (p : Y' ⟶ Y) {A : sheafColours (prod L Y)} {P : sheafColours Y}
    {M : sheafColours L}
    (g : A ⊗ (colourPullback (prod.snd L Y)).obj P ⟶ (colourPullback (prod.fst L Y)).obj M)
    {A' : sheafColours (prod L Y')} (hA : A' = (colourPullback (prod.map (𝟙 L) p)).obj A)
    {P' : sheafColours Y'} (hP : P' = (colourPullback p).obj P) :
    A' ⊗ (colourPullback (prod.snd L Y')).obj P' ⟶ (colourPullback (prod.fst L Y')).obj M :=
  restrictTimes (pullSnd L p) (pullFst L p) (eqToHom hA) (eqToHom hP) g

theorem pullTimes_eq (p : Y' ⟶ Y) {A : sheafColours (prod L Y)} {P : sheafColours Y}
    {M : sheafColours L}
    (g : A ⊗ (colourPullback (prod.snd L Y)).obj P ⟶ (colourPullback (prod.fst L Y)).obj M)
    {A' : sheafColours (prod L Y')} (hA : A' = (colourPullback (prod.map (𝟙 L) p)).obj A)
    {P' : sheafColours Y'} (hP : P' = (colourPullback p).obj P) (h h') :
    pullTimes p g hA hP = restrictPairing (prod.map (𝟙 L) p) g hA h h' := by
  subst hA hP
  rw [pullTimes, restrictTimes_eq_restrictPairing p g _ _ h h', eqToHom_refl, eqToHom_refl,
    CategoryTheory.Functor.map_id, id_tensorHom_id, Category.id_comp]

/-- Restrictions along a map, as arrows from a pullback. -/
theorem exists_iso_comp_eq_pullTimes {p : Y' ⟶ Y} {z : prod L Y' ⟶ prod L Y}
    (hz : prod.map (𝟙 L) p = z) {A : sheafColours (prod L Y)} {P : sheafColours Y}
    {M : sheafColours L}
    (g : A ⊗ (colourPullback (prod.snd L Y)).obj P ⟶ (colourPullback (prod.fst L Y)).obj M)
    {A' : sheafColours (prod L Y')} (hA : A' = (colourPullback (prod.map (𝟙 L) p)).obj A)
    {P' : sheafColours Y'} (hP : P' = (colourPullback p).obj P) (h) :
    ∃ i : A' ⊗ (colourPullback (prod.snd L Y')).obj P' ≅ (colourPullback z).obj
        (A ⊗ (colourPullback (prod.snd L Y)).obj P),
      i.hom ≫ (colourPullback z).map g ≫ eqToHom h = pullTimes p g hA hP := by
  subst hz
  have h₁ := (congrArg (colourPullback (prod.snd L Y')).obj hP).trans (prodSnd_pullback_obj p P)
  refine ⟨(eqToIso hA ⊗ᵢ eqToIso h₁) ≪≫ Functor.Monoidal.μIso (colourPullback _) _ _, ?_⟩
  rw [pullTimes_eq p g hA hP h₁ h, restrictPairing, Iso.trans_hom, Category.assoc]
  rfl

/-- **Restriction in two steps.** -/
theorem pullTimes_pullTimes {f : Y'' ⟶ Y'} {p : Y' ⟶ Y} {p' : Y'' ⟶ Y} (w : f ≫ p = p')
    {A : sheafColours (prod L Y)} {P : sheafColours Y} {M : sheafColours L}
    (g : A ⊗ (colourPullback (prod.snd L Y)).obj P ⟶ (colourPullback (prod.fst L Y)).obj M)
    {A' : sheafColours (prod L Y')} (hA : A' = (colourPullback (prod.map (𝟙 L) p)).obj A)
    {P' : sheafColours Y'} (hP : P' = (colourPullback p).obj P) {A'' : sheafColours (prod L Y'')}
    (hA' : A'' = (colourPullback (prod.map (𝟙 L) f)).obj A') {P'' : sheafColours Y''}
    (hP' : P'' = (colourPullback f).obj P') (h h') :
    pullTimes f (pullTimes p g hA hP) hA' hP' = pullTimes p' g h h' := by
  have w' : prod.map (𝟙 L) f ≫ prod.map (𝟙 L) p = prod.map (𝟙 L) p' := by
    rw [prod.map_map, Category.id_comp, w]
  rw [pullTimes_eq p g hA hP ((congrArg _ hP).trans (prodSnd_pullback_obj p P))
    (prodMap_pullback_fst_obj p M), pullTimes_eq f _ hA' hP' ((congrArg _ hP').trans
      (prodSnd_pullback_obj f P')) (prodMap_pullback_fst_obj f M),
    restrictPairing_restrictPairing w', pullTimes_eq p' g h h']

theorem eqToHom_comp_map_comp_pullFst {f : Y' ⟶ Y} {A : sheafColours (prod L Y)}
    {M : sheafColours L} {A' : sheafColours (prod L Y')}
    (h : A' = (colourPullback (prod.map (𝟙 L) f)).obj A)
    (h' : A = (colourPullback (prod.fst L Y)).obj M)
    (h'' : A' = (colourPullback (prod.fst L Y')).obj M) :
    eqToHom h ≫ (colourPullback (prod.map (𝟙 L) f)).map (eqToHom h') ≫ (pullFst L f).app M =
      eqToHom h'' := by
  rw [pullFst_app f M (prodMap_pullback_fst_obj f M), eqToHom_map, eqToHom_trans, eqToHom_trans]

theorem eqToHom_comp_map_comp_pullFst_eq {f : Y' ⟶ Y} {A : sheafColours (prod L Y)}
    {M : sheafColours L} (u : A ⟶ (colourPullback (prod.fst L Y)).obj M)
    {A' : sheafColours (prod L Y')} (h : A' = (colourPullback (prod.map (𝟙 L) f)).obj A) :
    eqToHom h ≫ (colourPullback (prod.map (𝟙 L) f)).map u ≫ (pullFst L f).app M =
      restrictHom (prod.map (𝟙 L) f) u h (prodMap_pullback_fst_obj f M) := by
  rw [pullFst_app f M (prodMap_pullback_fst_obj f M), restrictHom]

/-- Values at products, along a composite. -/
theorem δ_comp_arrowMul_eqToHom {T Z Z' : Prestack k} {r : T ⟶ Z'} {q : Z' ⟶ Z} {p : T ⟶ Z}
    (w : r ≫ q = p) {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒱 ⥤ sheafColours Z)
    [V.Monoidal] (K K' : 𝒱) :
    δ (V ⋙ colourPullback p) K K' ≫ arrowMul (colourPullback r)
        (eqToHom (colourPullback_obj_of_comp w (V.obj K)))
        (eqToHom (colourPullback_obj_of_comp w (V.obj K'))) =
      eqToHom (colourPullback_obj_of_comp w (V.obj (K ⊗ K'))) ≫
        (colourPullback r).map (δ (V ⋙ colourPullback q) K K') := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_triangle w
  have he' (A) : e.inv.app A = eqToHom (colourPullback_obj_of_comp w A) := by
    rw [← cancel_epi (e.hom.app A), Iso.hom_inv_id_app, (he A).choose_spec, eqToHom_trans,
      eqToHom_refl]
  have h := δ_comp_arrowMul_app (F := colourPullback q) e.inv (V.obj K) (V.obj K')
  have h' := e.inv.naturality (δ V K K')
  rw [he', he', he'] at h
  rw [he', he', Functor.comp_map] at h'
  rw [comp_δ, comp_δ, Category.assoc, h, Functor.map_comp, reassoc_of% h']

/-- Values at products of labels, along a composite. -/
theorem δ_comp_comp_arrowMul_eqToHom {T Z Z' : Prestack k} {r : T ⟶ Z'} {q : Z' ⟶ Z} {p : T ⟶ Z}
    (w : r ≫ q = p) {𝒱 𝒲 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒲]
    [MonoidalCategory 𝒲] (V : 𝒱 ⥤ sheafColours Z) [V.Monoidal] (E : 𝒲 ⥤ 𝒱) [E.Monoidal]
    (K K' : 𝒲) :
    δ (E ⋙ V ⋙ colourPullback p) K K' ≫ arrowMul (colourPullback r)
        (eqToHom (colourPullback_obj_of_comp w (V.obj (E.obj K))))
        (eqToHom (colourPullback_obj_of_comp w (V.obj (E.obj K')))) =
      eqToHom (colourPullback_obj_of_comp w (V.obj (E.obj (K ⊗ K')))) ≫
        (colourPullback r).map (δ (E ⋙ V ⋙ colourPullback q) K K') := by
  have h := δ_comp_arrowMul_eqToHom w (E ⋙ V) K K'
  have h' {Y : Prestack k} (f : Y ⟶ Z) : δ ((E ⋙ V) ⋙ colourPullback f) K K' =
      δ (E ⋙ V ⋙ colourPullback f) K K' := by
    rw [comp_δ, comp_δ, comp_δ, comp_δ, Functor.map_comp, Category.assoc, Functor.comp_map]
    rfl
  rw [h', h'] at h
  exact h

/-- Values at products, along a composite, with a map of the second factor. -/
theorem δ_comp_arrowMul_eqToHom_comp {T Z Z' : Prestack k} {r : T ⟶ Z'} {q : Z' ⟶ Z} {p : T ⟶ Z}
    (w : r ≫ q = p) {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒱 ⥤ sheafColours Z)
    [V.Monoidal] (K K' : 𝒱) {N : sheafColours Z'} (ι : (V ⋙ colourPullback q).obj K' ⟶ N) :
    δ (V ⋙ colourPullback p) K K' ≫ arrowMul (colourPullback r)
        (eqToHom (colourPullback_obj_of_comp w (V.obj K)))
        (eqToHom (colourPullback_obj_of_comp w (V.obj K')) ≫ (colourPullback r).map ι) =
      eqToHom (colourPullback_obj_of_comp w (V.obj (K ⊗ K'))) ≫
        (colourPullback r).map (δ (V ⋙ colourPullback q) K K' ≫ _ ◁ ι) := by
  have h := arrowMul_comp_map (F := colourPullback r)
    (a := eqToHom (colourPullback_obj_of_comp w (V.obj K)))
    (b := eqToHom (colourPullback_obj_of_comp w (V.obj K'))) (𝟙 _) ι
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  rw [h, ← Category.assoc, δ_comp_arrowMul_eqToHom w, Category.assoc, ← Functor.map_comp,
    id_tensorHom]
  rfl

end SatakeTheory.MainEquivalence

end
