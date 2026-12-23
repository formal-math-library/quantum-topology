import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Sheaves of points of a product

Let `J` be a monoidal functor, the inverse image along a point, and let `Q₁` and `Q₂` be the inverse
images along the projections of a product.  The sheaves `N₁` and `N₂` of the components of the point
have couniversal arrows to the unit.  If the product of these arrows is couniversal, the exterior
product of `N₁` and `N₂` is the sheaf of the point.  Then the maps to it from the inverse image of a
sheaf on one factor are inverse images of maps.

## Main definitions and results

* `MainEquivalence.IsPointProduct`: couniversal arrows with a couniversal product.
* `MainEquivalence.IsPointProduct.exists_left`, `MainEquivalence.IsPointProduct.exists_right`: maps
  from inverse images.
* `MainEquivalence.IsPointProduct.of_equivalences`: equivalent categories.
-/

open CategoryTheory Function MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal

namespace MainEquivalence

variable {C P A₁ A₂ : Type*} [Category* C] [Category* P] [Category* A₁] [Category* A₂]
  [MonoidalCategory C] [MonoidalCategory P]

/-- The product of two arrows to the unit. -/
def unitProduct (J : C ⥤ P) [J.Monoidal] {M N : C} (w₁ : J.obj M ⟶ 𝟙_ P) (w₂ : J.obj N ⟶ 𝟙_ P) :
    J.obj (M ⊗ N) ⟶ 𝟙_ P :=
  δ J M N ≫ (w₁ ⊗ₘ w₂) ≫ (λ_ _).hom

/-- **The sheaves of the components of a point**: they have couniversal arrows to the unit, and the
product of these is couniversal. -/
def IsPointProduct (J : C ⥤ P) [J.Monoidal] (Q₁ : A₁ ⥤ C) (Q₂ : A₂ ⥤ C) (N₁ : A₁) (N₂ : A₂) :
    Prop :=
  ∃ (w₁ : J.obj (Q₁.obj N₁) ⟶ 𝟙_ P) (w₂ : J.obj (Q₂.obj N₂) ⟶ 𝟙_ P),
    (∀ Z, Bijective fun g : Z ⟶ N₁ => J.map (Q₁.map g) ≫ w₁) ∧
    (∀ Z, Bijective fun g : Z ⟶ N₂ => J.map (Q₂.map g) ≫ w₂) ∧
    ∀ Z, Bijective fun g : Z ⟶ Q₁.obj N₁ ⊗ Q₂.obj N₂ => J.map g ≫ unitProduct J w₁ w₂

section

variable {J : C ⥤ P} [J.Monoidal]

theorem map_comp_unitProduct {M M' N N' : C} (f : M ⟶ M') (g : N ⟶ N') (w₁ : J.obj M' ⟶ 𝟙_ P)
    (w₂ : J.obj N' ⟶ 𝟙_ P) :
    J.map (f ⊗ₘ g) ≫ unitProduct J w₁ w₂ = unitProduct J (J.map f ≫ w₁) (J.map g ≫ w₂) := by
  simp [unitProduct, ← δ_natural_assoc]

theorem unitProduct_left {M N : C} (u : J.obj M ≅ 𝟙_ P) (w : J.obj (M ⊗ N) ⟶ 𝟙_ P) :
    unitProduct J u.hom ((λ_ _).inv ≫ u.inv ▷ _ ≫ μ J M N ≫ w) = w := by
  rw [unitProduct, tensorHom_def, Category.assoc, leftUnitor_naturality, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, Functor.Monoidal.δ_μ_assoc]

theorem unitProduct_right {M N : C} (u : J.obj N ≅ 𝟙_ P) (w : J.obj (M ⊗ N) ⟶ 𝟙_ P) :
    unitProduct J ((ρ_ _).inv ≫ _ ◁ u.inv ≫ μ J M N ≫ w) u.hom = w := by
  rw [unitProduct, tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Functor.Monoidal.δ_μ_assoc]

end

namespace IsPointProduct

variable {J : C ⥤ P} [J.Monoidal] {Q₁ : A₁ ⥤ C} {Q₂ : A₂ ⥤ C} {N₁ : A₁} {N₂ : A₂}

/-- The exterior product of `N₁` and `N₂` is the sheaf of the point. -/
theorem nonempty_iso (h : IsPointProduct J Q₁ Q₂ N₁ N₂) {M : C} {a : J.obj M ⟶ 𝟙_ P}
    (ha : ∀ Z, Bijective fun g : Z ⟶ M => J.map g ≫ a) :
    Nonempty (Q₁.obj N₁ ⊗ Q₂.obj N₂ ≅ M) := by
  obtain ⟨w₁, w₂, -, -, h⟩ := h
  obtain ⟨f, hf⟩ := (ha _).2 (unitProduct J w₁ w₂)
  obtain ⟨g, hg⟩ := (h M).2 a
  dsimp only at hf hg
  exact ⟨⟨f, g, (h _).1 (by simp [hf, hg]), (ha M).1 (by simp [hf, hg])⟩⟩

section Maps

variable (h : IsPointProduct J Q₁ Q₂ N₁ N₂) {S : Type*} [Category* S] {L : C ⥤ S} [L.Full] {N : S}
  (i : L.obj (Q₁.obj N₁ ⊗ Q₂.obj N₂) ≅ N)

include h

/-- **Maps from the inverse image of a sheaf on the second factor** are inverse images. -/
theorem exists_right {O₁ : A₁} (u : J.obj (Q₁.obj O₁) ≅ 𝟙_ P) :
    ∃ v : O₁ ⟶ N₁, ∀ {V : A₂} (t : L.obj (Q₁.obj O₁ ⊗ Q₂.obj V) ⟶ N), ∃ g : V ⟶ N₂,
      (L.map (Q₁.map v ▷ _) ≫ L.map (_ ◁ Q₂.map g)) ≫ i.hom = t := by
  obtain ⟨w₁, w₂, h₁, h₂, h⟩ := h
  obtain ⟨v, hv⟩ := (h₁ O₁).2 u.hom
  refine ⟨v, fun {V} t => ?_⟩
  obtain ⟨t', ht⟩ := L.map_surjective (t ≫ i.inv)
  obtain ⟨g, hg⟩ := (h₂ V).2 ((λ_ _).inv ≫ u.inv ▷ _ ≫ μ J _ _ ≫ J.map t' ≫ unitProduct J w₁ w₂)
  refine ⟨g, (Iso.eq_comp_inv i).1 (ht ▸ (L.map_comp _ _).symm.trans (congrArg _ ?_))⟩
  rw [← tensorHom_def]
  refine (h _).1 ((map_comp_unitProduct _ _ _ _).trans ?_)
  exact (congrArg₂ (unitProduct J) hv hg).trans (unitProduct_left u _)

/-- **Maps from the inverse image of a sheaf on the first factor** are inverse images. -/
theorem exists_left {O₂ : A₂} (u : J.obj (Q₂.obj O₂) ≅ 𝟙_ P) :
    ∃ v : O₂ ⟶ N₂, ∀ {V : A₁} (t : L.obj (Q₁.obj V ⊗ Q₂.obj O₂) ⟶ N), ∃ g : V ⟶ N₁,
      (L.map (Q₁.map g ▷ _) ≫ L.map (_ ◁ Q₂.map v)) ≫ i.hom = t := by
  obtain ⟨w₁, w₂, h₁, h₂, h⟩ := h
  obtain ⟨v, hv⟩ := (h₂ O₂).2 u.hom
  refine ⟨v, fun {V} t => ?_⟩
  obtain ⟨t', ht⟩ := L.map_surjective (t ≫ i.inv)
  obtain ⟨g, hg⟩ := (h₁ V).2 ((ρ_ _).inv ≫ _ ◁ u.inv ≫ μ J _ _ ≫ J.map t' ≫ unitProduct J w₁ w₂)
  refine ⟨g, (Iso.eq_comp_inv i).1 (ht ▸ (L.map_comp _ _).symm.trans (congrArg _ ?_))⟩
  rw [← tensorHom_def]
  refine (h _).1 ((map_comp_unitProduct _ _ _ _).trans ?_)
  exact (congrArg₂ (unitProduct J) hg hv).trans (unitProduct_right u _)

end Maps

section Sections

variable {B D : Type*} [Category* B] [Category* D] [MonoidalCategory D] {J : C ⥤ D} [J.Monoidal]
  {R : D ⥤ P} [R.Monoidal] {G : A₁ ⥤ B} {T : B ⥤ D} [(T ⋙ R).Full] [(T ⋙ R).Faithful]

/-- **Sheaves of points from a section.**  Let `J` be the inverse image along a section over the
second factor.  If the inverse image of `N₁` is constant, and multiples of `N₁` are direct images
along the section, then the exterior product of `N₁` and `N₂` is the sheaf of a point. -/
theorem of_section (θ₁ : Q₁ ⋙ J ≅ G ⋙ T) {U : B} (u : T.obj U ≅ 𝟙_ D) {a : G.obj N₁ ⟶ U}
    (ha : ∀ Z, Bijective fun g : Z ⟶ N₁ => G.map g ≫ a)
    (ha' : ∀ B Z, Bijective fun g : Z ⟶ Q₁.obj N₁ ⊗ B =>
      J.map g ≫ δ J _ _ ≫ (θ₁.hom.app N₁ ≫ T.map a ≫ u.hom) ▷ _ ≫ (λ_ _).hom)
    {E : A₂ ⥤ D} [E.Full] [E.Faithful] (θ₂ : Q₂ ⋙ J ≅ E) {b : R.obj (E.obj N₂) ⟶ 𝟙_ P}
    (hb : ∀ Z, Bijective fun g : Z ⟶ E.obj N₂ => R.map g ≫ b) :
    IsPointProduct (J ⋙ R) Q₁ Q₂ N₁ N₂ := by
  refine ⟨R.map (θ₁.hom.app N₁ ≫ T.map a ≫ u.hom) ≫ η R, R.map (θ₂.hom.app N₂) ≫ b, fun Z => ?_,
    fun Z => ?_, fun Z => ?_⟩
  · refine Eq.mp (congrArg Bijective (funext fun g => ?_))
      ((R.mapIso (θ₁.app Z)).symm.homFromEquiv.bijective.comp
        ((R.mapIso u ≪≫ (Functor.Monoidal.εIso R).symm).homToEquiv.bijective.comp
          ((Functor.FullyFaithful.ofFullyFaithful (T ⋙ R)).homEquiv.bijective.comp (ha Z))))
    have h := θ₁.hom.naturality_assoc g (T.map a ≫ u.hom)
    dsimp only [Functor.comp_map] at h ⊢
    rw [← R.map_comp_assoc, h]
    simp [Functor.FullyFaithful.homEquiv]
  · refine Eq.mp (congrArg Bijective (funext fun g => ?_))
      ((R.mapIso (θ₂.app Z)).symm.homFromEquiv.bijective.comp ((hb (E.obj Z)).comp
        (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective))
    have h := θ₂.hom.naturality g
    dsimp only [Functor.comp_map] at h ⊢
    rw [← R.map_comp_assoc, h]
    simp [Functor.FullyFaithful.homEquiv]
  · generalize θ₁.hom.app N₁ ≫ T.map a ≫ u.hom = c at ha'
    refine Eq.mp (congrArg Bijective (funext fun g => ?_))
      ((hb _).comp ((θ₂.app N₂).homToEquiv.bijective.comp (ha' (Q₂.obj N₂) Z)))
    rw [unitProduct, tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc,
      leftUnitor_naturality, comp_δ, Category.assoc]
    dsimp only [Functor.comp_obj, Functor.comp_map, Function.comp_apply]
    rw [δ_natural_left_assoc, Functor.OplaxMonoidal.left_unitality_hom_assoc]
    simp

/-- The same if the categories `C`, `D` and `P` are equivalent to others. -/
theorem of_equivalences {S S₀ : Type*} [Category* S] [Category* S₀] {L : S ⥤ C} [L.IsEquivalence]
    {L₂ : A₂ ⥤ D} [L₂.IsEquivalence] {L₀ : S₀ ⥤ P} [L₀.Full] [L₀.Faithful] {j : S ⥤ A₂}
    (κ : j ⋙ L₂ ≅ L ⋙ J) {r : A₂ ⥤ S₀} (κ' : r ⋙ L₀ ≅ L₂ ⋙ R) {F₁ : A₁ ⥤ S} {F₂ : A₂ ⥤ S}
    {G : A₁ ⥤ S₀} {T : S₀ ⥤ A₂} (e : F₁ ⋙ j = G ⋙ T) (i₂ : F₂ ⋙ j ≅ 𝟭 A₂) (i : T ⋙ r ≅ 𝟭 S₀)
    {U : S₀} (u : L₂.obj (T.obj U) ≅ 𝟙_ D) (u₀ : L₀.obj U ≅ 𝟙_ P) {a₁ : G.obj N₁ ⟶ U}
    (h₁ : ∀ Z, Bijective fun g : Z ⟶ N₁ => G.map g ≫ a₁)
    (h : ∀ Z, Bijective fun g : Z ⟶ F₁.obj N₁ =>
      j.map g ≫ eqToHom (Functor.congr_obj e N₁) ≫ T.map a₁)
    (hJ : ∀ {M} {c : J.obj M ⟶ 𝟙_ D} (_ : ∀ Z, Bijective fun g : Z ⟶ M => J.map g ≫ c) B Z,
      Bijective fun g : Z ⟶ M ⊗ B => J.map g ≫ δ J M B ≫ c ▷ _ ≫ (λ_ _).hom)
    {a₂ : r.obj N₂ ⟶ U} (h₂ : ∀ Z, Bijective fun g : Z ⟶ N₂ => r.map g ≫ a₂) :
    IsPointProduct (J ⋙ R) (F₁ ⋙ L) (F₂ ⋙ L) N₁ N₂ := by
  let θ₁ : (F₁ ⋙ L) ⋙ J ≅ G ⋙ T ⋙ L₂ :=
    Functor.isoWhiskerLeft F₁ κ.symm ≪≫ Functor.isoWhiskerRight (eqToIso e) L₂
  let θ₂ : (F₂ ⋙ L) ⋙ J ≅ L₂ :=
    Functor.isoWhiskerLeft F₂ κ.symm ≪≫ Functor.isoWhiskerRight i₂ L₂ ≪≫ L₂.leftUnitor
  let θ : L₀ ≅ (T ⋙ L₂) ⋙ R := L₀.leftUnitor.symm ≪≫ Functor.isoWhiskerRight i.symm L₀ ≪≫
    Functor.isoWhiskerLeft T κ'
  have := Functor.Full.of_iso θ
  have := Functor.Faithful.of_iso θ
  refine of_section θ₁ u h₁ (hJ fun Z => ?_) θ₂ (b := κ'.inv.app N₂ ≫ L₀.map a₂ ≫ u₀.hom)
    fun Z => ?_
  · refine Eq.mp (congrArg Bijective (funext fun g => ?_)) (u.homToEquiv.bijective.comp
      ((SatakeTheory.CoarseFunctor.couniversal_iff_of_equivalences (L := L₂) κ.symm _).2 h Z))
    simp [θ₁, eqToHom_app]
  · refine Eq.mp (congrArg Bijective (funext fun g => ?_)) (u₀.homToEquiv.bijective.comp
      ((SatakeTheory.CoarseFunctor.couniversal_iff_of_equivalences κ'.symm a₂).2 h₂ Z))
    simp

end Sections

section Equivalence

variable {C' : Type*} [Category* C'] {K : C' ⥤ C} {J' : C' ⥤ P} (ψ : K ⋙ J ≅ J')

omit [MonoidalCategory C] [J.Monoidal] in
/-- Couniversal arrows of isomorphic functors. -/
theorem _root_.MainEquivalence.bijective_of_iso {Q₁' : A₁ ⥤ C'} (θ : Q₁ ≅ Q₁' ⋙ K)
    {w : J'.obj (Q₁'.obj N₁) ⟶ 𝟙_ P} (h : ∀ Z, Bijective fun g : Z ⟶ N₁ => J'.map (Q₁'.map g) ≫ w)
    (Z : A₁) : Bijective fun g : Z ⟶ N₁ =>
      J.map (Q₁.map g) ≫ J.map (θ.hom.app N₁) ≫ ψ.hom.app _ ≫ w := by
  refine Eq.mp (congrArg Bijective (funext fun g => ?_))
    ((J.mapIso (θ.app Z) ≪≫ ψ.app _).symm.homFromEquiv.bijective.comp (h Z))
  have h₁ := θ.hom.naturality g
  have h₂ := ψ.hom.naturality_assoc (Q₁'.map g) w
  dsimp only [Functor.comp_map] at h₁ h₂
  rw [← J.map_comp_assoc, h₁, J.map_comp_assoc, h₂]
  simp

variable [MonoidalCategory C'] [K.Monoidal] [K.IsEquivalence] [J'.Monoidal]
  [NatTrans.IsMonoidal ψ.hom]

omit [K.IsEquivalence] in
theorem _root_.MainEquivalence.unitProduct_of_iso {X Y : C'} (w₁ : J'.obj X ⟶ 𝟙_ P)
    (w₂ : J'.obj Y ⟶ 𝟙_ P) : J.map (μ K X Y) ≫ ψ.hom.app _ ≫ unitProduct J' w₁ w₂ =
      unitProduct J (ψ.hom.app X ≫ w₁) (ψ.hom.app Y ≫ w₂) := by
  have h := NatTrans.IsMonoidal.tensor_assoc (τ := ψ.hom) X Y (unitProduct J' w₁ w₂)
  rw [comp_μ, Category.assoc, unitProduct, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom_assoc] at h
  rw [unitProduct, unitProduct, ← h, Functor.Monoidal.δ_μ_assoc]

include ψ in
/-- The same for an equivalent category. -/
theorem of_equivalence {Q₁' : A₁ ⥤ C'} (θ₁ : Q₁ ≅ Q₁' ⋙ K) {Q₂' : A₂ ⥤ C'} (θ₂ : Q₂ ≅ Q₂' ⋙ K)
    (h : IsPointProduct J' Q₁' Q₂' N₁ N₂) : IsPointProduct J Q₁ Q₂ N₁ N₂ := by
  obtain ⟨w₁, w₂, h₁, h₂, h⟩ := h
  refine ⟨_, _, bijective_of_iso ψ θ₁ h₁, bijective_of_iso ψ θ₂ h₂, fun Z => ?_⟩
  let e : Q₁.obj N₁ ⊗ Q₂.obj N₂ ≅ K.obj (Q₁'.obj N₁ ⊗ Q₂'.obj N₂) :=
    (θ₁.app N₁ ⊗ᵢ θ₂.app N₂) ≪≫ Functor.Monoidal.μIso K _ _
  have key := (SatakeTheory.CoarseFunctor.couniversal_iff_of_equivalences (L := 𝟭 P)
    (ψ ≪≫ J'.rightUnitor.symm) _).2 h Z
  refine Eq.mp (congrArg Bijective (funext fun g => ?_)) (key.comp e.homToEquiv.bijective)
  rw [← map_comp_unitProduct, ← unitProduct_of_iso]
  simp [e]

end Equivalence

end IsPointProduct

end MainEquivalence
