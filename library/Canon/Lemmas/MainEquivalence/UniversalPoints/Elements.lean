import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.MainEquivalence.UniversalPoints.Retractions
import Canon.MainEquivalence.SmoothElements
import Canon.MainEquivalence.UniversalPoints
import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Universal points are universal elements

A morphism of prestacks in groupoids with universal points is the projection of a prestack of
elements, for a functor with smooth elements.

## Main results

* `DerivedGeometry.ClassicalPrestack.existsUnique_lift_map`, `exists_lift_map`: a morphism of
  prestacks has unique lifts of maps.
* `SatakeTheory.MainEquivalence.exists_elements_of_hasUniversalPoints`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {V E : ClassicalPrestack k}
  {q : E.toBasedCategory ⥤ᵇ V.toBasedCategory}

namespace DerivedGeometry.ClassicalPrestack

variable (q)

/-- The maps of algebras of the images under a morphism of prestacks in groupoids. -/
theorem p_map_map {x y : E.obj} (f : x ⟶ y) : V.p.map (q.map f) =
    eqToHom (q.w_obj x) ≫ E.p.map f ≫ eqToHom (q.w_obj y).symm :=
  Functor.congr_hom q.w f

/-- All maps of the source are cocartesian for a morphism of prestacks in groupoids. -/
theorem existsUnique_lift_map {a a' c : E.obj} (h : a ⟶ a') (g : a ⟶ c)
    (m : q.obj a' ⟶ q.obj c) (w : q.map h ≫ m = q.map g) :
    ∃! χ : a' ⟶ c, h ≫ χ = g ∧ q.map χ = m := by
  have hm {χ : a' ⟶ c} : V.p.map (q.map χ) = V.p.map m ↔
      E.p.map χ = eqToHom (q.w_obj a').symm ≫ V.p.map m ≫ eqToHom (q.w_obj c) := by
    rw [p_map_map, ← cancel_epi (eqToHom (q.w_obj a').symm), ← cancel_mono (eqToHom (q.w_obj c))]
    simp
  obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := E.existsUnique_factor h g
    (eqToHom (q.w_obj a').symm ≫ V.p.map m ≫ eqToHom (q.w_obj c)) (by
      have := congrArg V.p.map w
      rw [V.p.map_comp, p_map_map, p_map_map] at this
      rw [← cancel_epi (eqToHom (q.w_obj a)), ← cancel_mono (eqToHom (q.w_obj c).symm)]
      simpa using this)
  refine ⟨χ, ⟨h₂, (V.existsUnique_factor (q.map h) (q.map g) (V.p.map m)
    ((V.p.map_comp _ _).symm.trans (congrArg _ w))).unique
      ⟨hm.2 h₁, (q.map_comp _ _).symm.trans (congrArg _ h₂)⟩ ⟨rfl, w⟩⟩,
    fun χ' ⟨h', h''⟩ => hu χ' ⟨hm.1 (congrArg _ h''), h'⟩⟩

/-- Maps of the target lift to the source, up to isomorphism. -/
theorem exists_lift_map (a : E.obj) {x : V.obj} (α : q.obj a ⟶ x) :
    ∃ (a' : E.obj) (h : a ⟶ a') (θ : q.obj a' ≅ x), q.map h ≫ θ.hom = α := by
  obtain ⟨b, φ, hφ⟩ := E.exists_lift a (eqToHom (q.w_obj a).symm ≫ V.p.map α)
  have e : E.p.obj b = V.p.obj x :=
    IsHomLift.codomain_eq E.p (eqToHom (q.w_obj a).symm ≫ V.p.map α) φ
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := V.existsUnique_factor (q.map φ) α (eqToHom ((q.w_obj b).trans e)) (by
    have := IsHomLift.fac' E.p (eqToHom (q.w_obj a).symm ≫ V.p.map α) φ
    rw [p_map_map, this]
    simp)
  have : IsIso (V.p.map χ) := h₁ ▸ inferInstance
  have := V.isStronglyCocartesian χ
  have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso V.p (V.p.map χ) χ
  exact ⟨b, φ, asIso χ, h₂⟩

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

/-- **Universal points are universal elements.** -/
theorem exists_elements_of_hasUniversalPoints (hq : HasUniversalPoints q) :
    ∃ (F : V.obj ⥤ Type u) (u : E.toBasedCategory ⥤ᵇ (elementsPrestack V F).toBasedCategory),
      HasSmoothElements F ∧ (u.comp (elementsProj V F)).toFunctor = q.toFunctor ∧
        u.toFunctor.IsEquivalence := by
  have (v : V.obj) : Limits.HasInitial (StructuredArrow v q.toFunctor) := by
    obtain ⟨b, ⟨hb⟩, -⟩ := hq v
    exact hb.hasInitial
  let L := leftAdjointOfStructuredArrowInitials q.toFunctor
  let adj : L ⊣ q.toFunctor := adjunctionOfStructuredArrowInitials q.toFunctor
  let F := adj.retractions (existsUnique_lift_map q) (exists_lift_map q)
  let u : E.toBasedCategory ⥤ᵇ (elementsPrestack V F).toBasedCategory :=
    ⟨adj.toRetractions (existsUnique_lift_map q) (exists_lift_map q), q.w⟩
  refine ⟨F, u, fun v => ?_, rfl, adj.isEquivalence_toRetractions _ _⟩
  refine ⟨q.obj (L.obj v), adj.unit.app v, (u.obj (L.obj v)).2, ?_,
    adj.existsUnique_retractions_map_eq _ _ v⟩
  obtain ⟨b, ⟨hb⟩, hs⟩ := hq v
  let i := hb.uniqueUpToIso (mkInitialOfLeftAdjoint q.toFunctor adj v)
  let f := eqToHom (q.w_obj b.right).symm ≫ V.p.map (q.map i.hom.right)
  have : IsIso i.hom.right := inferInstanceAs (IsIso ((StructuredArrow.proj v _).map i.hom))
  have : IsIso f := inferInstance
  have e : algebraMapOver b ≫ f = V.p.map (adj.unit.app v) :=
    (by simp [algebraMapOver, f] :
      algebraMapOver b ≫ f = V.p.map b.hom ≫ V.p.map (q.map i.hom.right)).trans
        ((V.p.map_comp _ _).symm.trans (congrArg V.p.map (StructuredArrow.w i.hom)))
  exact e ▸ RingHom.Smooth.comp hs (.of_bijective (ConcreteCategory.bijective_of_isIso f))

end SatakeTheory.MainEquivalence

end
