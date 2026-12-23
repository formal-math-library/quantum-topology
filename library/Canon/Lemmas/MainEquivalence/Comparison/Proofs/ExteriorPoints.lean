import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointMaps
import Canon.Lemmas.MainEquivalence.Kunneth.PointProducts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ValueProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PerfectImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.DetectedCouniversal
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointTransform

/-!
# Exterior products of sheaves of points

Let the sheaves on `Y` be those on a product of `Y₁` and `Y₂`.  The exterior product of the sheaves
of the components of a point of `Y` is the sheaf of the point.  A map to it from the inverse image
of a sheaf on one factor is the exterior product of a section with a map of sheaves.

## Main results

* `MainEquivalence.isPointProduct`: the arrows to the unit are couniversal.
* `MainEquivalence.exists_exteriorFunctor_iso`: the sheaf of the point, and maps to it.
* `MainEquivalence.nonempty_exteriorFunctor_unit_iso`: exterior products with a structure sheaf.
-/

noncomputable section

universe u

open CategoryTheory Function Opposite MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.Tori SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Exterior products of sheaves of points** are the sheaves of the pairs. -/
theorem isPointProduct {Y Y₁ Y₂ : Prestack k} (hY₁ : IsPerfectArtinStack Y₁) {q₁ : Y ⟶ Y₁}
    {q₂ : Y ⟶ Y₂} (hq : IsEquivalence (underlyingPullback (prod.lift q₁ q₂))) {p : point k ⟶ Y}
    {N₁ : StableHomotopy (isStableCategory_qcoh Y₁)}
    {a₁ : (hoPull (p ≫ q₁)).obj N₁ ⟶ unitObject (point k)}
    (h₁ : ∀ V, Bijective fun g : V ⟶ N₁ => (hoPull (p ≫ q₁)).map g ≫ a₁)
    {N₂ : StableHomotopy (isStableCategory_qcoh Y₂)}
    {a₂ : (hoPull (p ≫ q₂)).obj N₂ ⟶ unitObject (point k)}
    (h₂ : ∀ V, Bijective fun g : V ⟶ N₂ => (hoPull (p ≫ q₂)).map g ≫ a₂) :
    IsPointProduct (pullbackColourMap hm p) (hoPull q₁ ⋙ toColours hm Y)
      (hoPull q₂ ⋙ toColours hm Y) N₁ N₂ := by
  let p₁ := p ≫ q₁
  let p₂ := p ≫ q₂
  let j := prod.lift (toPoint Y₂ ≫ p₁) (𝟙 Y₂)
  let κ := prod.lift q₁ q₂
  have hj : j ≫ prod.fst Y₁ Y₂ = toPoint Y₂ ≫ p₁ := prod.lift_fst _ _
  have hj' : j ≫ prod.snd Y₁ Y₂ = 𝟙 Y₂ := prod.lift_snd _ _
  have w : p ≫ κ = p₂ ≫ j := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc p₂,
        toPoint_ext (p₂ ≫ toPoint Y₂) (𝟙 _), Category.id_comp]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, Category.comp_id]
  have hx := (isEquivalence_toAnimated k).isStronglyInitial_app
    (isStronglyInitial_groundSemifree k)
  have hp₁ : HasPerfectFibres p₁ :=
    hasPerfectFibres_of_isStronglyInitial (S := point k) hY₁.1.2.1 hx p₁
  have hl := leftFibrations_points_prodFst Y₁ Y₂
  have hsq := isPullback_lift_toPoint (D := Y₂) p₁
  have hjf : HasPerfectFibres j := hasPerfectFibres_of_isPullback hp₁ hl hsq
  have ht : hoPull (prod.fst Y₁ Y₂) ⋙ hoPull j = hoPull p₁ ⋙ hoPull (toPoint Y₂) :=
    (hoPull_comp hj).trans (hoPull_comp rfl).symm
  have h : ∀ Z, Bijective fun g : Z ⟶ (hoPull (prod.fst Y₁ Y₂)).obj N₁ => (hoPull j).map g ≫
      eqToHom (Functor.congr_obj ht N₁) ≫ (hoPull (toPoint Y₂)).map a₁ :=
    couniversal_of_isPullback hp₁ hl hsq hj rfl rfl ht.symm a₁ h₁
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm Y₂
  obtain ⟨u₀⟩ := nonempty_toColours_unitObject_iso hm (point k)
  obtain ⟨e, he, -⟩ := LanglandsSpectral.exists_colourPullback_square w
  have hκ : (hoPull κ).IsEquivalence := StableHomotopy.isEquivalence_map hq
  have : (pullbackColourMap hm κ).IsEquivalence := by
    have : (toColours hm _ ⋙ pullbackColourMap hm κ).IsEquivalence :=
      Functor.isEquivalence_of_iso (toColoursPull hm κ)
    exact Functor.isEquivalence_of_comp_left (toColours hm _) _
  let P := prod Y₁ Y₂
  let θ {Y₀ : Prestack k} (r : P ⟶ Y₀) {q : Y ⟶ Y₀} (h : κ ≫ r = q) :
      hoPull q ⋙ toColours hm Y ≅ (hoPull r ⋙ toColours hm P) ⋙ pullbackColourMap hm κ :=
    Functor.isoWhiskerRight (eqToIso (hoPull_comp h).symm) _ ≪≫
      Functor.isoWhiskerLeft (hoPull r) (toColoursPull hm κ)
  refine IsPointProduct.of_equivalence (J' := pullbackColourMap hm j ⋙ pullbackColourMap hm p₂)
    (show pullbackColourMap hm κ ⋙ pullbackColourMap hm p ≅ _ from e) (θ _ (prod.lift_fst _ _))
    (θ _ (prod.lift_snd _ _)) ?_
  exact IsPointProduct.of_equivalences (toColoursPull hm j) (toColoursPull hm p₂) ht
    (eqToIso ((hoPull_comp hj').trans (sheafPullback_id _)))
    (eqToIso ((hoPull_comp (toPoint_ext _ (𝟙 _))).trans (sheafPullback_id _)))
    ((toColours hm Y₂).mapIso (eqToIso (hoPull_obj_unitObject _)) ≪≫ u) u₀ h₁ h
    (fun hc A => bijective_functionsMap hjf hc A) h₂

/-- Exterior products with a structure sheaf are inverse images. -/
theorem nonempty_exteriorFunctor_unit_iso {Y Y₁ Y₂ : Prestack k} (q₁ : Y ⟶ Y₁) (q₂ : Y ⟶ Y₂)
    (W : StableHomotopy (isStableCategory_qcoh Y₂)) : Nonempty (((exteriorFunctor hm (hoPull q₁)
      (hoPull q₂)).obj (unitObject Y₁)).obj W ≅ (hoPull q₂).obj W) := by
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm Y
  exact ⟨(toColours hm Y).inv.mapIso (whiskerRightIso ((toColours hm Y).mapIso
    (eqToIso (hoPull_obj_unitObject q₁)) ≪≫ u) _ ≪≫ λ_ _) ≪≫
      ((toColours hm Y).asEquivalence.unitIso.app _).symm⟩

/-- Exterior products with a structure sheaf are inverse images. -/
theorem nonempty_exteriorFunctor_iso_unit {Y Y₁ Y₂ : Prestack k} (q₁ : Y ⟶ Y₁) (q₂ : Y ⟶ Y₂)
    (W : StableHomotopy (isStableCategory_qcoh Y₁)) : Nonempty (((exteriorFunctor hm (hoPull q₁)
      (hoPull q₂)).obj W).obj (unitObject Y₂) ≅ (hoPull q₁).obj W) := by
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm Y
  exact ⟨(toColours hm Y).inv.mapIso (whiskerLeftIso _ ((toColours hm Y).mapIso
    (eqToIso (hoPull_obj_unitObject q₂)) ≪≫ u) ≪≫ ρ_ _) ≪≫
      ((toColours hm Y).asEquivalence.unitIso.app _).symm⟩

/-- **The exterior product of the sheaves of the components of a point** is the sheaf of the point.
Maps to it from inverse images are exterior products. -/
theorem exists_exteriorFunctor_iso {Y Y₁ Y₂ : Prestack k} (hY₁ : IsPerfectArtinStack Y₁)
    {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂} (hq : IsEquivalence (underlyingPullback (prod.lift q₁ q₂)))
    {y : Y.points _⦋0⦌} (hy : IsStronglyInitial (Y.proj.app _ y))
    {N : StableHomotopy (isStableCategory_qcoh Y)} (hN : IsPointSheaf Y y N)
    {N₁ : StableHomotopy (isStableCategory_qcoh Y₁)}
    (h₁ : IsPointSheaf Y₁ ((Hom.points q₁).app _ y) N₁)
    {N₂ : StableHomotopy (isStableCategory_qcoh Y₂)}
    (h₂ : IsPointSheaf Y₂ ((Hom.points q₂).app _ y) N₂) :
    let X := exteriorFunctor hm (hoPull q₁) (hoPull q₂)
    ∃ i : (X.obj N₁).obj N₂ ≅ N,
      (∃ v : unitObject Y₁ ⟶ N₁, ∀ {V : StableHomotopy (isStableCategory_qcoh Y₂)}
        (t : (X.obj (unitObject Y₁)).obj V ⟶ N), ∃ g : V ⟶ N₂,
          ((X.map v).app V ≫ (X.obj N₁).map g) ≫ i.hom = t) ∧
      ∃ v : unitObject Y₂ ⟶ N₂, ∀ {V : StableHomotopy (isStableCategory_qcoh Y₁)}
        (t : (X.obj V).obj (unitObject Y₂) ⟶ N), ∃ g : V ⟶ N₁,
          ((X.map g).app _ ≫ (X.obj N₁).map v) ≫ i.hom = t := by
  intro X
  obtain ⟨p, z, hz, rfl⟩ := exists_point_hom hy
  obtain ⟨a, ha⟩ := hN.exists_forall_bijective hz
  obtain ⟨a₁, ha₁⟩ := IsPointSheaf.exists_forall_bijective (p := p ≫ q₁) h₁ hz
  obtain ⟨a₂, ha₂⟩ := IsPointSheaf.exists_forall_bijective (p := p ≫ q₂) h₂ hz
  have h := isPointProduct hm hY₁ hq ha₁ ha₂
  have u {Z : Prestack k} (q : Y ⟶ Z) : Nonempty ((pullbackColourMap hm p).obj
      ((hoPull q ⋙ toColours hm Y).obj (unitObject Z)) ≅ 𝟙_ _) := by
    obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm Y
    exact ⟨(pullbackColourMap hm p).mapIso ((toColours hm Y).mapIso
      (eqToIso (hoPull_obj_unitObject q)) ≪≫ u) ≪≫ (Functor.Monoidal.εIso _).symm⟩
  obtain ⟨u₁⟩ := u q₁
  obtain ⟨u₂⟩ := u q₂
  obtain ⟨u₀⟩ := nonempty_toColours_unitObject_iso hm (point k)
  obtain ⟨i⟩ := h.nonempty_iso (couniversal_comp_iso
    ((couniversal_iff_of_equivalences (toColoursPull hm p).symm a).2 ha) u₀)
  let j : (X.obj N₁).obj N₂ ≅ N :=
    (toColours hm Y).inv.mapIso i ≪≫ ((toColours hm Y).asEquivalence.unitIso.app N).symm
  exact ⟨j, h.exists_right (L := (toColours hm Y).inv) j u₁,
    h.exists_left (L := (toColours hm Y).inv) j u₂⟩

end MainEquivalence

end
