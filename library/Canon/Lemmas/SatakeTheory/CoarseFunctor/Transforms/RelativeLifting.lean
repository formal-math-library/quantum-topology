import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting

/-!
# Lifting along thickenings relative to another prestack

A point `a` of a prestack in groupoids may be smooth over another prestack and a point `y` of it:
morphisms out of `a` lift along thickenings of square zero if their images do so compatibly with
morphisms out of `y`.  This passes to modifications.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.IsFormallySmooth`: maps that lift along thickenings.
* `DerivedGeometry.ClassicalPrestack.IsDetermined`: images determined by other images.
* `DerivedGeometry.ClassicalPrestack.HasLiftingOver`: relative lifting for points.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasLiftingOver.of_isDetermined`: modifications.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A surjective map of algebras with kernel of square zero. -/
def IsThickening {R S : CommAlgCat.{u} k} (f : R ⟶ S) : Prop :=
  Function.Surjective f.hom ∧ ∀ a b, f.hom a = 0 → f.hom b = 0 → a * b = 0

theorem isThickening_iso_comp_iff {R R' S : CommAlgCat.{u} k} (e : R ≅ R') (f : R' ⟶ S) :
    IsThickening (e.hom ≫ f) ↔ IsThickening f := by
  have he := (CommAlgCat.algEquivOfIso e).bijective
  refine and_congr (he.2.of_comp_iff _) ⟨fun h a b ha hb => ?_, fun h a b ha hb => ?_⟩
  · obtain ⟨a, rfl⟩ := he.2 a
    obtain ⟨b, rfl⟩ := he.2 b
    rw [← map_mul, h a b ha hb, map_zero]
  · refine he.1 ?_
    rw [map_mul, map_zero]
    exact h _ _ ha hb

theorem isThickening_comp_iso_iff {R S S' : CommAlgCat.{u} k} (f : R ⟶ S) (e : S ≅ S') :
    IsThickening (f ≫ e.hom) ↔ IsThickening f := by
  have he := (CommAlgCat.algEquivOfIso e).bijective
  have h0 (a : R) : (f ≫ e.hom).hom a = 0 ↔ f.hom a = 0 :=
    (map_eq_zero_iff (CommAlgCat.algEquivOfIso e) he.1 :)
  refine and_congr (EquivLike.comp_surjective f.hom (CommAlgCat.algEquivOfIso e)) ?_
  simp only [h0]

namespace ClassicalPrestack

variable {W X Y E B : ClassicalPrestack k}

/-- A map of prestacks in groupoids that lifts along thickenings. -/
def IsFormallySmooth (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory) : Prop :=
  ∀ ⦃w₀ : W.obj⦄ ⦃x : X.obj⦄ (p : x ⟶ F.obj w₀), IsThickening (X.p.map p) →
    ∃ (w : W.obj) (f : w ⟶ w₀) (j : F.obj w ≅ x), j.hom ≫ p = F.map f

/-- Infinitesimally the image under `q` is determined by the image under `r`. -/
def IsDetermined (q : W.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (r : W.toBasedCategory ⥤ᵇ E.toBasedCategory) : Prop :=
  ∀ ⦃w₀ w₁ w₂ : W.obj⦄ (f₁ : w₁ ⟶ w₀) (f₂ : w₂ ⟶ w₀) (i : r.obj w₁ ≅ r.obj w₂),
    i.hom ≫ r.map f₂ = r.map f₁ → IsThickening (W.p.map f₁) →
      ∃ j : (prodLift q r).obj w₁ ≅ (prodLift q r).obj w₂, j.hom.snd = i.hom ∧
        j.hom ≫ (prodLift q r).map f₂ = (prodLift q r).map f₁

/-- Morphisms out of a point lift along thickenings if their images do so compatibly with morphisms
out of a point that maps to the image. -/
def HasLiftingOver (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {y : Y.obj} {a : X.obj}
    (m : y ⟶ F.obj a) : Prop :=
  ∀ ⦃t t₀ : X.obj⦄ (p : t ⟶ t₀), IsThickening (X.p.map p) →
    ∀ (f : a ⟶ t₀) (n : y ⟶ F.obj t), n ≫ F.map p = m ≫ F.map f →
      ∃ g : a ⟶ t, g ≫ p = f ∧ m ≫ F.map g = n

/-- A morphism of points over an isomorphism of algebras is an isomorphism. -/
theorem isIso_of_isIso_map {a b : X.obj} (φ : a ⟶ b) [IsIso (X.p.map φ)] : IsIso φ :=
  have := X.isStronglyCocartesian φ
  Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map φ) φ

/-- The map of algebras of the image of a morphism of points. -/
theorem map_map_eq (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory) {w w' : W.obj} (f : w ⟶ w') :
    X.p.map (F.map f) = (eqToIso (F.w_obj w)).hom ≫ W.p.map f ≫
      (eqToIso (F.w_obj w').symm).hom := by
  exact Functor.congr_hom F.w f

theorem isThickening_map_iff (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory) {w w' : W.obj}
    (f : w ⟶ w') : IsThickening (X.p.map (F.map f)) ↔ IsThickening (W.p.map f) := by
  rw [map_map_eq, isThickening_iso_comp_iff, isThickening_comp_iso_iff]

/-- The map of algebras of a point that maps to the image of another one. -/
abbrev imageMap (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj}
    {w : X.obj} (m : b ⟶ f.obj w) : Y.p.obj b ⟶ X.p.obj w :=
  Y.p.map m ≫ eqToHom (f.w_obj w)

theorem imageMap_map (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {b : Y.obj} {w w' : X.obj} (m : b ⟶ f.obj w) (n : w ⟶ w') :
    imageMap f (m ≫ f.map n) = imageMap f m ≫ X.p.map n := by
  simp [imageMap, map_map_eq]

theorem imageMap_comp {Z : ClassicalPrestack k} (g : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj} {w : X.obj} {z : Z.obj}
    (m : b ⟶ f.obj w) (n : w ⟶ g.obj z) :
    imageMap (g.comp f) (m ≫ f.map n : b ⟶ f.obj (g.obj z)) = imageMap f m ≫ imageMap g n := by
  have h : imageMap (g.comp f) (m ≫ f.map n : b ⟶ f.obj (g.obj z)) =
      imageMap f (m ≫ f.map n) ≫ eqToHom (g.w_obj z) :=
    ((Category.assoc _ _ _).trans (congrArg (Y.p.map (m ≫ f.map n) ≫ ·)
      (eqToHom_trans (f.w_obj (g.obj z)) (g.w_obj z)))).symm
  rw [h, imageMap_map, Category.assoc]

/-- A point pushed forward along the map of algebras of a morphism out of its image. -/
theorem exists_lift_of_hom (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory) (w : W.obj) {x : X.obj}
    (f : F.obj w ⟶ x) : ∃ (w₀ : W.obj) (φ : w ⟶ w₀) (i : x ≅ F.obj w₀), f ≫ i.hom = F.map φ := by
  obtain ⟨w₀, φ, e, hφ⟩ := W.exists_lift_iso w (eqToHom (F.w_obj w).symm ≫ X.p.map f)
  obtain ⟨χ, hχ, hf⟩ := X.exists_factor f (F.map φ) (e.hom ≫ eqToHom (F.w_obj w₀).symm) (by
    rw [map_map_eq, hφ]
    simp)
  have : IsIso (X.p.map χ) := by rw [hχ]; infer_instance
  have := isIso_of_isIso_map χ
  exact ⟨w₀, φ, asIso χ, hf⟩

/-- Formally smooth maps send points that lift along thickenings to such points. -/
theorem IsFormallySmooth.hasInfinitesimalLifting {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hF : IsFormallySmooth F) {w : X.obj} (hw : X.HasInfinitesimalLifting w) :
    Y.HasInfinitesimalLifting (F.obj w) := by
  intro t t₀ p hp hp' f
  obtain ⟨w₀, φ, i, hφ⟩ := exists_lift_of_hom F w f
  have hpi : IsThickening (Y.p.map (p ≫ i.hom)) := by
    rw [Functor.map_comp]
    exact (isThickening_comp_iso_iff _ (Y.p.mapIso i)).2 ⟨hp, hp'⟩
  obtain ⟨v, φ', j, hj⟩ := hF (p ≫ i.hom) hpi
  have hφ' : IsThickening (X.p.map φ') := by
    rw [← isThickening_map_iff F, ← hj, Functor.map_comp]
    exact (isThickening_iso_comp_iff (Y.p.mapIso j) _).2 hpi
  obtain ⟨g, rfl⟩ := hw φ' hφ'.1 hφ'.2 φ
  refine ⟨F.map g ≫ j.hom, ?_⟩
  rw [← cancel_mono i.hom, hφ, Category.assoc, Category.assoc, hj, Functor.map_comp]

/-- Factorisations of images of morphisms of points lift. -/
theorem exists_factor_of_map (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory) {w w₁ w₀ : W.obj}
    (φ₁ : w ⟶ w₁) (φ : w ⟶ w₀) (χ : F.obj w₁ ⟶ F.obj w₀) (h : F.map φ₁ ≫ χ = F.map φ) :
    ∃ ψ : w₁ ⟶ w₀, φ₁ ≫ ψ = φ ∧ F.map ψ = χ := by
  obtain ⟨ψ, hψ, hψ'⟩ := W.exists_factor φ₁ φ
    (eqToHom (F.w_obj w₁).symm ≫ X.p.map χ ≫ eqToHom (F.w_obj w₀)) (by
      have h1 := (congrArg X.p.map h).symm
      rw [Functor.map_comp, map_map_eq, map_map_eq] at h1
      have h2 := congrArg (fun f => eqToHom (F.w_obj w).symm ≫ f ≫ eqToHom (F.w_obj w₀)) h1
      simpa using h2)
  refine ⟨ψ, hψ', X.hom_ext_of_factor (F.map φ₁) ?_ ?_⟩
  · rw [map_map_eq, hψ]
    simp
  · rw [← Functor.map_comp, hψ', h]

/-- A square of identifications, extended by another one. -/
theorem eqToHom_square {C : Type*} [Category* C] {b₁ b₂ e₁ e₂ y₁ y₂ : C} {f : b₁ ⟶ b₂}
    {g : e₁ ⟶ e₂} {g' : y₁ ⟶ y₂} (p₁ : b₁ = e₁) (p₂ : b₂ = e₂) (q₁ : y₁ = e₁) (q₂ : e₂ = y₂)
    (h : f ≫ eqToHom p₂ = eqToHom p₁ ≫ g) (h' : g' = eqToHom q₁ ≫ g ≫ eqToHom q₂) :
    f ≫ eqToHom (p₂.trans q₂) = eqToHom (p₁.trans q₁.symm) ≫ g' := by
  subst p₁ p₂ q₁ q₂
  simpa using h.trans (h'.trans (by simp)).symm

/-- A composite with a section. -/
theorem comp_eq_of_comp_eq {C : Type*} [Category* C] {a b c d e : C} {m : a ⟶ b} {u : b ⟶ c}
    {v : c ⟶ d} {g : b ⟶ d} {x : d ⟶ e} {n : a ⟶ e} {y : e ⟶ d} (h : u ≫ v = g)
    (h' : m ≫ g = n ≫ y) (h'' : y ≫ x = 𝟙 e) : m ≫ u ≫ v ≫ x = n := by
  rw [reassoc_of% h, reassoc_of% h', h'', Category.comp_id]

section Modification

variable {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory} {r : W.toBasedCategory ⥤ᵇ E.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- Images that are determined are so together with a third image. -/
theorem IsDetermined.exists_iso (hd : IsDetermined q r) {w₀ w₁ w₂ : W.obj} (f₁ : w₁ ⟶ w₀)
    (f₂ : w₂ ⟶ w₀) (i : r.obj w₁ ≅ r.obj w₂) (hi : i.hom ≫ r.map f₂ = r.map f₁)
    (h : IsThickening (W.p.map f₁)) :
    ∃ j : (prodLift q (r.comp t)).obj w₁ ⟶ (prodLift q (r.comp t)).obj w₂,
      j.snd = t.map i.hom ∧
        j ≫ (prodLift q (r.comp t)).map f₂ = (prodLift q (r.comp t)).map f₁ := by
  obtain ⟨j, hj, hj'⟩ := hd f₁ f₂ i hi h
  refine ⟨⟨j.hom.fst, t.map i.hom, ?_⟩, rfl, ?_⟩
  · have h1 := j.hom.w
    rw [hj] at h1
    exact eqToHom_square ((q.w_obj w₁).trans (r.w_obj w₁).symm)
      ((q.w_obj w₂).trans (r.w_obj w₂).symm) (t.w_obj _) (t.w_obj _).symm h1
      (map_map_eq t i.hom)
  · refine FiberProductPoint.Hom.ext (congrArg FiberProductPoint.Hom.fst hj' :) ?_
    exact (t.map_comp _ _).symm.trans (congrArg t.map hi)

/-- **Relative lifting passes to modifications**. -/
theorem HasLiftingOver.of_isDetermined (hs : IsFormallySmooth (prodLift q (r.comp t)))
    (hd : IsDetermined q r) {w : W.obj} {y : Y.obj} {m : y ⟶ t.obj (r.obj w)}
    (h : HasLiftingOver t m) :
    HasLiftingOver (fiberProductSnd B.toFinal Y.toFinal)
      (a := (prodLift q (r.comp t)).obj w) m := by
  intro a a₀ p hp f n hn
  let F := prodLift q (r.comp t)
  obtain ⟨w₀, φ, i₀, hφ⟩ := exists_lift_of_hom F w f
  obtain ⟨v, φ', j, hj⟩ := hs (p ≫ i₀.hom) (by
    rw [Functor.map_comp]
    exact (isThickening_comp_iso_iff _ ((B.prod Y).p.mapIso i₀)).2 hp)
  have hφ' : IsThickening (W.p.map φ') := by
    rw [← isThickening_map_iff F, ← hj, Functor.map_comp, Functor.map_comp]
    exact (isThickening_iso_comp_iff ((B.prod Y).p.mapIso j) _).2
      ((isThickening_comp_iso_iff _ ((B.prod Y).p.mapIso i₀)).2 hp)
  have hj' : j.inv ≫ F.map φ' = p ≫ i₀.hom := (Iso.inv_comp_eq j).2 hj.symm
  obtain ⟨g₁, hg₁, hg₁'⟩ := h (r.map φ') ((isThickening_map_iff r φ').2 hφ') (r.map φ)
    (n ≫ j.inv.snd) (by
      refine (Category.assoc _ _ _).trans ((congrArg (n ≫ ·)
        (congrArg FiberProductPoint.Hom.snd hj' :)).trans ?_)
      refine ((Category.assoc n p.snd i₀.hom.snd).symm.trans ((congrArg (· ≫ _) hn).trans ?_))
      exact (Category.assoc _ _ _).trans (congrArg (m ≫ ·)
        (congrArg FiberProductPoint.Hom.snd hφ :)))
  obtain ⟨w₁, φ₁, i₁, hφ₁⟩ := exists_lift_of_hom r w g₁
  obtain ⟨ψ, hψ, hψ'⟩ := exists_factor_of_map r φ₁ φ (i₁.inv ≫ r.map φ') (by
    rw [← hφ₁, Category.assoc, Iso.hom_inv_id_assoc, hg₁])
  obtain ⟨l, hl, hl'⟩ := hd.exists_iso (t := t) ψ φ' i₁.symm hψ'.symm (by
    rw [← isThickening_map_iff r, hψ', Functor.map_comp]
    exact (isThickening_iso_comp_iff (E.p.mapIso i₁.symm) _).2 ((isThickening_map_iff r φ').2 hφ'))
  refine ⟨F.map φ₁ ≫ l ≫ j.hom, ?_, ?_⟩
  · rw [← cancel_mono i₀.hom, hφ, Category.assoc, Category.assoc, Category.assoc, hj]
    refine (congrArg (F.map φ₁ ≫ ·) hl').trans ?_
    rw [← Functor.map_comp, hψ]
  · change m ≫ t.map (r.map φ₁) ≫ l.snd ≫ j.hom.snd = n
    rw [hl]
    refine comp_eq_of_comp_eq ?_ hg₁' (congrArg FiberProductPoint.Hom.snd j.inv_hom_id :)
    exact (t.map_comp _ _).symm.trans (congrArg t.map ((Iso.comp_inv_eq i₁).2 hφ₁.symm))

end Modification

end ClassicalPrestack

end DerivedGeometry

end
