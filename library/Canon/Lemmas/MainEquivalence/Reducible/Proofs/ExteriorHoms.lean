import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordValues

/-!
# Maps from exterior products on the product

Maps from an exterior product along the identity of the first factor are maps of sheaves on the
product.  Restriction along a map of the second factor is restriction of these maps.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ExteriorHom.ofHom`: maps of sheaves on the product.
* `SatakeTheory.MainEquivalence.ExteriorHom.along_ofHom`: their restrictions.
-/

noncomputable section

universe u

open CategoryTheory Function MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section General

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]

/-- Restriction of an arrow to a value of a functor that is the identity. -/
theorem comp_squareArrow_of_id {I : 𝒜 ⥤ 𝒜} {F : 𝒜 ⥤ ℬ} {J : ℬ ⥤ ℬ} (w : I ⋙ F = F ⋙ J) {a M' : 𝒜}
    {b M : ℬ} (r : a ⟶ M') (c : b ⟶ F.obj a) (m : F.obj M' ⟶ M) (h : M' = I.obj M')
    (h' : M = J.obj M) (h'' : F.obj M' = J.obj (F.obj M'))
    (hm : m ≫ eqToHom h' = eqToHom h'' ≫ J.map m) :
    c ≫ squareArrow w (r ≫ eqToHom h) ≫ J.map m = (c ≫ F.map r ≫ m) ≫ eqToHom h' := by
  simp only [squareArrow, Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, hm]

end General

variable {k : Type u} [Field k] [CharZero k] {G T T' : Prestack k}

namespace ExteriorHom

variable {E : sheafColours G} {P : sheafColours T} {P' : sheafColours T'}
  {M : sheafColours (prod G T)} {M' : sheafColours (prod G T')}

/-- Maps from the exterior product on `G × T`. -/
def ofHom : ((colourPullback (prod.fst G T)).obj E ⊗ (colourPullback (prod.snd G T)).obj P ⟶ M) ≃
    ExteriorHom (𝟙 G) E P M :=
  (eqToIso (colourPullback_obj_of_id (prodMap_eq_id rfl) M).symm).homToEquiv

/-- Maps of the sources, on `G × T`. -/
theorem comp_ofHom {E' : sheafColours G} {P₀ : sheafColours T}
    (q : (colourPullback (prod.fst G T)).obj E' ⊗ (colourPullback (prod.snd G T)).obj P₀ ⟶
      (colourPullback (prod.fst G T)).obj E ⊗ (colourPullback (prod.snd G T)).obj P)
    (r : (colourPullback (prod.fst G T)).obj E ⊗ (colourPullback (prod.snd G T)).obj P ⟶ M) :
    ofHom (q ≫ r) = q ≫ ofHom r :=
  Category.assoc q r _

/-- Restriction along a map of the second factor, on `G × T`. -/
theorem along_ofHom (f : T ⟶ T') (p : P ⟶ (colourPullback f).obj P')
    (m : (colourPullback (prod.map (𝟙 G) f)).obj M' ⟶ M)
    (r : (colourPullback (prod.fst G T')).obj E ⊗ (colourPullback (prod.snd G T')).obj P' ⟶ M') :
    along f p m (ofHom r) =
      ofHom (coverArrow E p ((prod.map_fst _ _).trans (Category.comp_id _))
        (prod.map_snd (𝟙 G) f).symm ≫ (colourPullback (prod.map (𝟙 G) f)).map r ≫ m) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_iso_id (prodMap_eq_id (Y := G) (f := 𝟙 T) rfl)
  have h : m ≫ e.hom.app M = e.hom.app _ ≫ (colourPullback (prod.map (𝟙 G) (𝟙 T))).map m :=
    e.hom.naturality m
  rw [he, he] at h
  exact comp_squareArrow_of_id _ r _ m (colourPullback_obj_of_id (prodMap_eq_id rfl) M').symm _ _ h

/-- Maps of the targets, on `G × T`. -/
theorem ofHom_comp {N : sheafColours (prod G T)}
    (r : (colourPullback (prod.fst G T)).obj E ⊗ (colourPullback (prod.snd G T)).obj P ⟶ M)
    (φ : M ⟶ N) : ofHom (r ≫ φ) = ofHom r ≫ (colourPullback (prod.map (𝟙 G) (𝟙 T))).map φ := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_iso_id (prodMap_eq_id (Y := G) (f := 𝟙 T) rfl)
  have h : φ ≫ e.hom.app N = e.hom.app M ≫ (colourPullback (prod.map (𝟙 G) (𝟙 T))).map φ :=
    e.hom.naturality φ
  rw [he, he] at h
  exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- Restriction along the identity. -/
theorem along_id {N : sheafColours (prod G T)}
    (r : (colourPullback (prod.fst G T)).obj E ⊗ (colourPullback (prod.snd G T)).obj P ⟶ M)
    (m : M ⟶ N) : along (𝟙 T) (eqToHom (colourPullback_obj_of_id rfl P).symm)
      (eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) M) ≫ m) (ofHom r) =
        ofHom (r ≫ m) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_id (prodMap_eq_id (Y := G) (f := 𝟙 T) rfl)
  refine (along_ofHom _ _ _ _).trans (congrArg ofHom ?_)
  have h : r ≫ e.hom.app M = e.hom.app _ ≫ (colourPullback (prod.map (𝟙 G) (𝟙 T))).map r :=
    e.hom.naturality r
  have h₁ := NatTrans.IsMonoidal.tensor (τ := e.hom) ((colourPullback (prod.fst G T)).obj E)
    ((colourPullback (prod.snd G T)).obj P)
  rw [Functor.LaxMonoidal.id_μ, Category.id_comp, he ((colourPullback (prod.fst G T)).obj E),
    he ((colourPullback (prod.snd G T)).obj P)] at h₁
  have h₂ : coverArrow E (eqToHom (colourPullback_obj_of_id (f := 𝟙 T) rfl P).symm)
      ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd (𝟙 G) (𝟙 T)).symm =
        e.hom.app _ := by
    refine Eq.trans ?_ h₁.symm
    rw [coverArrow, squareArrow, eqToHom_map, eqToHom_trans]
  rw [h₂, ← reassoc_of% h, he, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end ExteriorHom

end SatakeTheory.MainEquivalence

end
