import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductPoints

/-!
# Images of points of prestacks

A point of a prestack in groupoids that maps to the images of two other points gives a map between
these images, for each suitable map of algebras.  The same holds for points of products.

## Main results

* `SatakeTheory.Transforms.exists_hom_of_imageMap_eq`: maps between images of points.
* `SatakeTheory.Transforms.IsProduct.exists_hom_obj`: maps between points of a product.
* `SatakeTheory.Transforms.IsProduct.exists_point`: points of a product.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [CommRing k] {D E W X Y : ClassicalPrestack k}

/-- The map of algebras of a map to the image under a composite. -/
theorem imageMap_comp_eq (g : D.toBasedCategory ⥤ᵇ E.toBasedCategory)
    (f : E.toBasedCategory ⥤ᵇ X.toBasedCategory) {b : X.obj} {d : D.obj}
    (m : b ⟶ f.obj (g.obj d)) :
    imageMap (g.comp f) (w := d) m = imageMap f (w := g.obj d) m ≫ eqToHom (g.w_obj d) :=
  ((Category.assoc _ _ _).trans (congrArg (X.p.map m ≫ ·) (eqToHom_trans _ _))).symm

/-- **Maps between images of points** that receive maps from one point. -/
theorem exists_hom_of_imageMap_eq (q : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (F : D.toBasedCategory ⥤ᵇ X.toBasedCategory) {w : W.obj} {d : D.obj} {b : X.obj}
    (l : b ⟶ q.obj w) (n : b ⟶ F.obj d) {ω : W.p.obj w ⟶ D.p.obj d}
    (h : imageMap F n = imageMap q l ≫ ω) :
    ∃ m : q.obj w ⟶ F.obj d, l ≫ m = n ∧ imageMap F m = eqToHom (q.w_obj w) ≫ ω := by
  obtain ⟨m, hm, hlm⟩ := X.exists_factor l n
    (eqToHom (q.w_obj w) ≫ ω ≫ eqToHom (F.w_obj d).symm) (by
      rw [← cancel_mono (eqToHom (F.w_obj d))]
      refine h.trans ?_
      simp [imageMap])
  refine ⟨m, hlm, ?_⟩
  rw [imageMap, hm]
  simp

/-- Maps between images of points that receive maps from images of points with a map from one
point. -/
theorem exists_hom_of_map_eq (q : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (F : D.toBasedCategory ⥤ᵇ X.toBasedCategory) {w₀ w : W.obj} (f : w₀ ⟶ w) {d₀ d : D.obj}
    (g : d₀ ⟶ d) {b : X.obj} (l : b ⟶ q.obj w₀) (n : b ⟶ F.obj d₀) {ω : W.p.obj w ⟶ D.p.obj d}
    (h : imageMap q l ≫ W.p.map f ≫ ω = imageMap F n ≫ D.p.map g) :
    ∃ m : q.obj w ⟶ F.obj d, l ≫ q.map f ≫ m = n ≫ F.map g ∧
      imageMap F m = eqToHom (q.w_obj w) ≫ ω := by
  obtain ⟨m, hm, hm'⟩ := exists_hom_of_imageMap_eq q F (l ≫ q.map f) (n ≫ F.map g) (ω := ω) (by
    refine (imageMap_map F n g).trans (h.symm.trans ?_)
    rw [← Category.assoc, ← imageMap_map])
  exact ⟨m, (Category.assoc _ _ _).symm.trans hm, hm'⟩

/-- **Maps between points of a product** that are images. -/
theorem IsProduct.exists_hom_obj {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory} (h : IsProduct s t)
    (F : W.toBasedCategory ⥤ᵇ E.toBasedCategory) (H : D.toBasedCategory ⥤ᵇ E.toBasedCategory)
    {w : W.obj} {d : D.obj} {ω : W.p.obj w ⟶ D.p.obj d} (f : s.obj (F.obj w) ⟶ s.obj (H.obj d))
    (g : t.obj (F.obj w) ⟶ t.obj (H.obj d))
    (hf : imageMap (H.comp s) (w := d) f = eqToHom ((F.comp s).w_obj w) ≫ ω)
    (hg : imageMap (H.comp t) (w := d) g = eqToHom ((F.comp t).w_obj w) ≫ ω) :
    ∃ m : F.obj w ⟶ H.obj d, s.map m = f ∧ t.map m = g ∧
      imageMap H m = eqToHom (F.w_obj w) ≫ ω := by
  have key {V : ClassicalPrestack k} (r : E.toBasedCategory ⥤ᵇ V.toBasedCategory)
      (f : r.obj (F.obj w) ⟶ r.obj (H.obj d))
      (hf : imageMap (H.comp r) (w := d) f = eqToHom ((F.comp r).w_obj w) ≫ ω) :
      eqToHom (r.w_obj (F.obj w)).symm ≫ imageMap r f =
        eqToHom (F.w_obj w) ≫ ω ≫ eqToHom (H.w_obj d).symm := by
    have h1 := (imageMap_comp_eq H r f).symm.trans hf
    have h2 : eqToHom ((F.comp r).w_obj w) ≫ ω =
      eqToHom (r.w_obj (F.obj w)) ≫ eqToHom (F.w_obj w) ≫ ω :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ω) (eqToHom_trans _ _))).symm
    rw [← cancel_mono (eqToHom (H.w_obj d)), Category.assoc, h1.trans h2]
    simp
  obtain ⟨m, rfl, rfl⟩ := h.exists_hom (e := F.obj w) (e' := H.obj d) f g
    ((key s f hf).trans (key t g hg).symm)
  refine ⟨m, rfl, rfl, ?_⟩
  have h1 := key s _ hf
  rw [imageMap, map_map_eq] at h1
  rw [imageMap, ← cancel_mono (eqToHom (H.w_obj d).symm)]
  simpa using h1

/-- **Points of a product** from a point of one factor and a map from a point of the other one. -/
theorem IsProduct.exists_point {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory} (h : IsProduct s t) (x : X.obj) {y : Y.obj}
    (f : Y.p.obj y ⟶ X.p.obj x) : ∃ (e : E.obj) (m : x ⟶ s.obj e) (n : y ⟶ t.obj e),
      IsIso (imageMap s m) ∧ imageMap t n = f ≫ imageMap s m := by
  obtain ⟨T, rfl, n, hn⟩ := exists_prod_lift (Y := Y) x f
  obtain ⟨H, h₁, -⟩ := h.exists_inverse
  obtain ⟨e, rfl⟩ : ∃ e, (prodLift s t).obj e = T :=
    ⟨H.obj T, Functor.congr_obj (congrArg BasedFunctor.toFunctor h₁) T⟩
  have h₂ : imageMap s (𝟙 (s.obj e)) = (eqToIso (s.w_obj e)).hom :=
    (congrArg (· ≫ eqToHom _) (X.p.map_id _)).trans (Category.id_comp _)
  have h₃ : imageMap t n = f ≫ (eqToIso (s.w_obj e)).hom :=
    ((Category.assoc _ _ _).trans (congrArg (Y.p.map n ≫ ·) (eqToHom_trans _ _))).symm.trans
      ((congrArg (· ≫ eqToHom (s.w_obj e)) hn).trans
        (congrArg (· ≫ eqToHom (s.w_obj e)) (Category.comp_id f)))
  have h₄ : IsIso (imageMap s (𝟙 (s.obj e))) := by
    rw [h₂]
    infer_instance
  exact ⟨e, 𝟙 (s.obj e), n, h₄, h₃.trans (congrArg (f ≫ ·) h₂.symm)⟩

end SatakeTheory.Transforms

end
