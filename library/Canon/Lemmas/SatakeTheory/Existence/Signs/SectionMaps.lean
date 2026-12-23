import Canon.Lemmas.SatakeTheory.Existence.Signs.DoubleCover

/-!
# The double cover of a section

Let `κ` be a section, up to an isomorphism, of a morphism `π` of prestacks in groupoids, and let an
involution of the points above be the identity below, as the change of sign of a square root is.
Where the section reaches the points smooth locally and the automorphisms over the identity are
signs on clopen parts of the spectrum, the maps from the section to the points are a double cover,
and its prestack of elements is the target of `π`.

## Main definitions and results

* `SatakeTheory.SectionMap η y`: the maps to `y` from the section, with their images
  `SectionMap.map`, and the functor `SatakeTheory.sectionMaps η`.
* `SatakeTheory.isDoubleCover_sectionMaps`.
* `SatakeTheory.sectionToElements η`: the section as a map to the elements, with
  `SatakeTheory.bijective_map_sectionToElements` and `SatakeTheory.exists_sectionToElements`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {Q C : ClassicalPrestack k}
  {π : Q.toBasedCategory ⥤ᵇ C.toBasedCategory} {κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  (η : κ.comp π ⟶ BasedFunctor.id C.toBasedCategory)

/-- The maps to a point from the point of the section below it. -/
def SectionMap (y : Q.obj) : Type u :=
  {s : κ.obj (π.obj y) ⟶ y // π.map s = η.toNatTrans.app (π.obj y)}

variable {η}

namespace SectionMap

/-- They are over the identity of the algebra. -/
theorem isHomLift {y : Q.obj} (s : SectionMap η y) :
    Q.p.IsHomLift (𝟙 (C.p.obj (π.obj y))) s.1 := by
  rw [← π.isHomLift_iff, s.2]
  exact η.isHomLift rfl

/-- They are isomorphisms. -/
theorem isIso {y : Q.obj} (s : SectionMap η y) : IsIso s.1 := by
  have := s.isHomLift
  have := Q.isStronglyCocartesian_of_isHomLift (𝟙 (C.p.obj (π.obj y))) s.1
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso Q.p (𝟙 (C.p.obj (π.obj y))) s.1

/-- They have images along maps of points. -/
theorem existsUnique_map {y z : Q.obj} (s : SectionMap η y) (φ : y ⟶ z) :
    ∃! t : SectionMap η z, κ.map (π.map φ) ≫ t.1 = s.1 ≫ φ := by
  let f := C.p.map (π.map φ)
  have := s.isHomLift
  have : Q.p.IsHomLift f φ := π.isHomLift_map f φ
  have := Q.isStronglyCocartesian_of_isHomLift f (κ.map (π.map φ))
  have := C.isStronglyCocartesian_of_isHomLift f (π.map (κ.map (π.map φ)))
  let t := Functor.IsStronglyCocartesian.map Q.p f (κ.map (π.map φ)) (Category.comp_id f).symm
    (s.1 ≫ φ)
  have ht : κ.map (π.map φ) ≫ t = s.1 ≫ φ := Functor.IsStronglyCocartesian.fac ..
  refine ⟨⟨t, ?_⟩, ht, fun t' h => Subtype.ext ?_⟩
  · let e : π.obj (κ.obj (π.obj z)) ⟶ π.obj z := η.toNatTrans.app (π.obj z)
    have : C.p.IsHomLift (𝟙 (C.p.obj (π.obj z))) e := η.isHomLift rfl
    refine Functor.IsStronglyCocartesian.ext C.p f (π.map (κ.map (π.map φ))) (𝟙 _) (ψ' := e) ?_
    rw [← π.map_comp, ht, π.map_comp, s.2]
    exact (η.toNatTrans.naturality (π.map φ)).symm
  · have := t'.isHomLift
    exact Functor.IsStronglyCocartesian.ext Q.p f (κ.map (π.map φ)) (𝟙 _) (h.trans ht.symm)

/-- The image along a map of points. -/
def map {y z : Q.obj} (s : SectionMap η y) (φ : y ⟶ z) : SectionMap η z :=
  (s.existsUnique_map φ).choose

theorem comp_map {y z : Q.obj} (s : SectionMap η y) (φ : y ⟶ z) :
    κ.map (π.map φ) ≫ (s.map φ).1 = s.1 ≫ φ :=
  (s.existsUnique_map φ).choose_spec.1

theorem eq_map {y z : Q.obj} (s : SectionMap η y) (φ : y ⟶ z) {t : SectionMap η z}
    (h : κ.map (π.map φ) ≫ t.1 = s.1 ≫ φ) : t = s.map φ :=
  (s.existsUnique_map φ).choose_spec.2 t h

@[simp]
theorem map_id {y : Q.obj} (s : SectionMap η y) : s.map (𝟙 y) = s :=
  (s.eq_map (𝟙 y) (by simp)).symm

theorem map_comp {x y z : Q.obj} (s : SectionMap η x) (φ : x ⟶ y) (ψ : y ⟶ z) :
    s.map (φ ≫ ψ) = (s.map φ).map ψ :=
  (s.eq_map (φ ≫ ψ) (by
    rw [π.map_comp, κ.map_comp, Category.assoc, comp_map, ← Category.assoc, comp_map,
      Category.assoc])).symm

end SectionMap

variable (η)

/-- The maps from the section, as a functor of sets on the points. -/
def sectionMaps : Q.obj ⥤ Type u where
  obj y := SectionMap η y
  map φ := TypeCat.ofHom fun s => s.map φ
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => s.map_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun s => s.map_comp φ ψ

/-- The isomorphism of the composite with the identity consists of isomorphisms. -/
theorem isIso_app_of_based (c : C.obj) : IsIso (η.toNatTrans.app c) := by
  have : C.p.IsHomLift (𝟙 (C.p.obj c)) (η.toNatTrans.app c) := η.isHomLift rfl
  have := C.isStronglyCocartesian_of_isHomLift (𝟙 (C.p.obj c)) (η.toNatTrans.app c)
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso C.p (𝟙 (C.p.obj c)) _

/-- The map from the section to a point of the section. -/
def sectionMapAt (c : C.obj) : SectionMap η (κ.obj c) :=
  ⟨κ.map (η.toNatTrans.app c), by
    have := isIso_app_of_based η c
    exact (cancel_mono (η.toNatTrans.app c)).1 (η.toNatTrans.naturality (η.toNatTrans.app c))⟩

/-- Over the identity of a point, on two complementary parts of the spectrum, an endomorphism is the
identity and the involution. -/
def IsSignOnParts (β : Q.baseCenter) {y : Q.obj} (a : y ⟶ y) : Prop :=
  ∃ e : Q.p.obj y, IsIdempotentElem e ∧ ∀ {z : Q.obj} (φ : y ⟶ z),
    ((Q.p.map φ).hom e = 1 → a ≫ φ = φ) ∧ ((Q.p.map φ).hom e = 0 → a ≫ φ = φ ≫ β.1.app z)

/-- **The maps from a section are a double cover.** -/
theorem isDoubleCover_sectionMaps {β : Q.baseCenter}
    (hπ : ∀ y, π.map (β.1.app y) = 𝟙 (π.obj y))
    (hne : ∀ y, Nontrivial (Q.p.obj y) → β.1.app y ≠ 𝟙 y)
    (haut : ∀ y, IsReduced (Q.p.obj y) → ∀ a : y ⟶ y, π.map a = 𝟙 (π.obj y) → IsSignOnParts β a)
    (hloc : ∀ y : Q.obj, IsReduced (Q.p.obj y) → ∀ p : PrimeSpectrum (Q.p.obj y),
      ∃ (c : C.obj) (z : Q.obj) (m : y ⟶ z), Nonempty (κ.obj c ⟶ z) ∧
        (Q.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Q.p.map m).hom.toRingHom)) :
    IsDoubleCover β (sectionMaps η) where
  map_ne y s hy h := hne y hy <| by
    have := s.isIso
    have h₁ := s.comp_map (β.1.app y)
    rw [hπ, κ.map_id, Category.id_comp, show s.map (β.1.app y) = s from h] at h₁
    exact (cancel_epi s.1).1 (h₁.symm.trans (Category.comp_id _).symm)
  exists_idempotent y s t hy := by
    have := s.isIso
    obtain ⟨e, he, ha⟩ := haut y hy (inv s.1 ≫ t.1) (by
      rw [π.map_comp, show π.map t.1 = π.map s.1 from t.2.trans s.2.symm, ← π.map_comp,
        IsIso.inv_hom_id, π.map_id])
    have key {z : Q.obj} {φ φ' : y ⟶ z} (hπ' : π.map φ = π.map φ')
        (h : (inv s.1 ≫ t.1) ≫ φ = φ') : t.map φ = s.map φ' :=
      s.eq_map φ' (hπ' ▸ (t.comp_map φ).trans (by rw [← h, Category.assoc, IsIso.hom_inv_id_assoc]))
    exact ⟨e, he, fun φ => ⟨fun h => key rfl ((ha φ).1 h),
      fun h => key (by rw [π.map_comp, hπ, Category.comp_id]) ((ha φ).2 h)⟩⟩
  exists_smooth y p hy := by
    obtain ⟨c, z, m, ⟨t⟩, hm⟩ := hloc y hy p
    exact ⟨z, m, ⟨(sectionMapAt η c).map t⟩, hm⟩

/-- The section, with the maps from the section. -/
def sectionToElements :
    C.toBasedCategory ⥤ᵇ (elementsPrestack Q (sectionMaps η)).toBasedCategory where
  toFunctor :=
    { obj c := ⟨κ.obj c, sectionMapAt η c⟩
      map {a b} f := CategoryOfElements.homMk _ _ (κ.map f) ((sectionMapAt η a).eq_map (κ.map f)
        (t := sectionMapAt η b) ((κ.map_comp _ _).symm.trans
          ((congrArg κ.map (η.toNatTrans.naturality f)).trans (κ.map_comp _ _)))).symm
      map_id c := CategoryOfElements.ext _ _ _ (κ.map_id c)
      map_comp f g := CategoryOfElements.ext _ _ _ (κ.map_comp f g) }
  w := κ.w

/-- Every element is reached by the section. -/
theorem exists_sectionToElements (b : (elementsPrestack Q (sectionMaps η)).obj) :
    ∃ c, Nonempty ((sectionToElements η).obj c ⟶ b) :=
  ⟨π.obj b.1, ⟨CategoryOfElements.homMk _ _ b.2.1 ((sectionMapAt η (π.obj b.1)).eq_map b.2.1
    (congrArg (κ.map · ≫ b.2.1) b.2.2)).symm⟩⟩

/-- **Maps of elements are maps below.** -/
theorem bijective_map_sectionToElements (a b : C.obj) : Function.Bijective
    ((sectionToElements η).map : (a ⟶ b) → ((sectionToElements η).obj a ⟶
      (sectionToElements η).obj b)) := by
  have := isIso_app_of_based η a
  let e : π.obj (κ.obj a) ⟶ a := η.toNatTrans.app a
  let e' : π.obj (κ.obj b) ⟶ b := η.toNatTrans.app b
  have : IsIso e := this
  refine ⟨fun f g hfg => ?_, fun m => ⟨inv e ≫ π.map m.1 ≫ e', CategoryOfElements.ext _ _ _ ?_⟩⟩
  · have h : κ.map f = κ.map g := congrArg Subtype.val hfg
    exact (cancel_epi (η.toNatTrans.app a)).1 ((η.toNatTrans.naturality f).symm.trans
      ((congrArg (π.map · ≫ η.toNatTrans.app b) h).trans (η.toNatTrans.naturality g)))
  · let m' : κ.obj a ⟶ κ.obj b := m.1
    have h : κ.map (π.map m') ≫ (sectionMapAt η b).1 = (sectionMapAt η a).1 ≫ m' :=
      (congrArg (fun t : SectionMap η (κ.obj b) => κ.map (π.map m') ≫ t.1) m.2.symm).trans
        ((sectionMapAt η a).comp_map m')
    change κ.map (inv e ≫ π.map m' ≫ e') = m'
    rw [← cancel_epi (κ.map e), ← κ.map_comp, IsIso.hom_inv_id_assoc, κ.map_comp]
    exact h

end SatakeTheory

end
