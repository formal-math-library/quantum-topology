import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Three

/-!
# Cells shifted behind the image of a pseudofunctor

A 1-morphism between two identities, mapped by a pseudofunctor and shifted along a cell, is the
shifted 1-morphism between two identities; so is a composite of three with a shift in the middle.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The image of a 1-morphism between two identities, split into three images. -/
theorem map₂_unit_shift (F : Pseudofunctor B B) {p q : B} (f : p ⟶ q) :
    F.map₂ ((λ_ f).inv ≫ 𝟙 p ◁ (ρ_ f).inv) ≫ (map₃Iso F (𝟙 p) f (𝟙 q)).inv =
      (λ_ (F.map f)).inv ≫ (F.mapId p).inv ▷ F.map f ≫
        F.map (𝟙 p) ◁ ((ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId q).inv) := by
  have h := congrArg Iso.inv (map₃Iso_id F f)
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv,
    map₃Iso] at h ⊢
  rw [show (λ_ f).inv ≫ 𝟙 p ◁ (ρ_ f).inv = (ρ_ f).inv ≫ (λ_ _).inv by bicategory, h]
  calc
    _ = 𝟙 _ ⊗≫ (F.map f ◁ (F.mapId q).inv) ⊗≫ (F.mapId p).inv ▷ (F.map f ≫ F.map (𝟙 q)) := by
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (F.obj p) ◁ (F.map f ◁ (F.mapId q).inv) ≫
          (F.mapId p).inv ▷ (F.map f ≫ F.map (𝟙 q))) := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A shift between two units is the shift followed by the units. -/
theorem unit_shift {x y z : B} {I : x ⟶ x} {J : y ⟶ y} {C₁ : x ⟶ y} {K : x ⟶ z} {L : z ⟶ y}
    (Sh : C₁ ≅ K ≫ L) (i : I ≅ 𝟙 x) (j : J ≅ 𝟙 y) :
    (λ_ C₁).inv ≫ i.inv ▷ C₁ ≫ I ◁ ((ρ_ C₁).inv ≫ C₁ ◁ j.inv) ≫ I ◁ Sh.hom ▷ J ≫
        I ◁ (α_ K L J).hom =
      Sh.hom ≫ K ◁ ((ρ_ L).inv ≫ L ◁ j.inv) ≫ (λ_ _).inv ≫ i.inv ▷ (K ≫ L ≫ J) := by
  calc
    _ = 𝟙 _ ⊗≫ i.inv ▷ C₁ ⊗≫ I ◁ (C₁ ◁ j.inv ≫ Sh.hom ▷ J) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ i.inv ▷ C₁ ⊗≫ I ◁ (Sh.hom ▷ 𝟙 y ≫ (K ≫ L) ◁ j.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (i.inv ▷ C₁ ≫ I ◁ Sh.hom) ⊗≫ (I ≫ K ≫ L) ◁ j.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 x) ◁ Sh.hom ≫ i.inv ▷ (K ≫ L)) ⊗≫ (I ≫ K ≫ L) ◁ j.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Sh.hom ⊗≫ (i.inv ▷ ((K ≫ L) ≫ 𝟙 y) ≫ I ◁ ((K ≫ L) ◁ j.inv)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ Sh.hom ⊗≫ ((𝟙 x) ◁ ((K ≫ L) ◁ j.inv) ≫ i.inv ▷ ((K ≫ L) ≫ J)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by bicategory

/-- A shift behind the image of a composite of three, reached through a cell. -/
theorem map₂_shift (F : Pseudofunctor B B) {r r' s : B} {m n : B} {g : r ⟶ s} {Q pre : r ⟶ r'}
    {h : r' ⟶ s} {post : s ⟶ s} {S₁ : F.obj r' ⟶ m} {S₂ : m ⟶ n} {V : n ⟶ F.obj s}
    (e₀ : g ⟶ Q ≫ h) (k : Q ⟶ pre) (ι : 𝟙 s ⟶ post) (Sl : F.map h ⟶ S₁ ≫ S₂ ≫ V) :
    F.map₂ (e₀ ≫ k ▷ h ≫ pre ◁ ((ρ_ h).inv ≫ h ◁ ι)) ≫ (map₃Iso F pre h post).inv ≫
        F.map pre ◁ Sl ▷ F.map post ⊗≫ 𝟙 ((F.map pre ≫ S₁ ≫ S₂) ≫ V ≫ F.map post) =
      (F.map₂ e₀ ≫ (F.mapComp Q h).hom ≫ F.map Q ◁ (Sl ≫ (α_ S₁ S₂ V).inv) ≫ (α_ _ _ _).inv) ≫
        (F.map₂ k ▷ (S₁ ≫ S₂)) ▷ V ≫
        (F.map pre ≫ S₁ ≫ S₂) ◁ ((ρ_ V).inv ≫ V ◁ ((F.mapId s).inv ≫ F.map₂ ι)) := by
  have hr : F.map₂ (ρ_ h).inv = (ρ_ _).inv ≫ F.map h ◁ (F.mapId s).inv ≫
      (F.mapComp h (𝟙 s)).inv := by
    rw [← cancel_mono (F.map₂ (ρ_ h).hom), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id, F.map₂_right_unitor]
    simp
  simp only [map₃Iso, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂_comp,
    F.map₂_whisker_left, F.map₂_whisker_right, hr]
  simp
  calc
    _ = 𝟙 _ ⊗≫ F.map₂ e₀ ⊗≫ (F.mapComp Q h).hom ⊗≫ (F.map₂ k ▷ F.map h ≫ F.map pre ◁ Sl) ▷ 𝟙 _ ⊗≫
        (F.map pre ≫ S₁ ≫ S₂ ≫ V) ◁ ((F.mapId s).inv ≫ F.map₂ ι) ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ F.map₂ e₀ ⊗≫ (F.mapComp Q h).hom ⊗≫ F.map₂ k ▷ F.map h ⊗≫
            F.map pre ◁ (F.map h ◁ ((F.mapId s).inv ≫ F.map₂ ι) ≫ Sl ▷ F.map post) ⊗≫ 𝟙 _ := by
          bicategory
        _ = _ := by rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

/-- A shift between two units, regrouped with its last factor alone. -/
theorem unit_shift_ev {x y z : B} {I : x ⟶ x} {J : y ⟶ y} {C₁ : x ⟶ y} {K : x ⟶ z}
    {m : B} {L : z ⟶ m} {V : m ⟶ y} (Sh : C₁ ≅ K ≫ L ≫ V) (i : I ≅ 𝟙 x) (j : J ≅ 𝟙 y) :
    (λ_ C₁).inv ≫ i.inv ▷ C₁ ≫ I ◁ ((ρ_ C₁).inv ≫ C₁ ◁ j.inv) ≫ I ◁ Sh.hom ▷ J ≫
        I ◁ (α_ K (L ≫ V) J).hom ≫ I ◁ K ◁ (α_ L V J).hom ≫
        I ◁ (α_ K L (V ≫ J)).inv ≫ (α_ I (K ≫ L) (V ≫ J)).inv =
      (Sh.hom ≫ (α_ K L V).inv) ≫ ((λ_ (K ≫ L)).inv ≫ i.inv ▷ (K ≫ L)) ▷ V ≫
        (I ≫ K ≫ L) ◁ ((ρ_ V).inv ≫ V ◁ j.inv) := by
  calc
    _ = ((λ_ C₁).inv ≫ i.inv ▷ C₁ ≫ I ◁ ((ρ_ C₁).inv ≫ C₁ ◁ j.inv) ≫ I ◁ Sh.hom ▷ J ≫
        I ◁ (α_ K (L ≫ V) J).hom) ⊗≫ 𝟙 ((I ≫ K ≫ L) ≫ V ≫ J) := by bicategory
    _ = Sh.hom ⊗≫ (𝟙 x ◁ ((K ≫ L ≫ V) ◁ j.inv) ≫ i.inv ▷ ((K ≫ L ≫ V) ≫ J)) ⊗≫ 𝟙 _ := by
      rw [unit_shift]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A shift between two units whose first factor is composed of three, regrouped. -/
theorem unit_shift_ev₃ {x y z z₁ z₂ : B} {I : x ⟶ x} {J : y ⟶ y} {C₁ : x ⟶ y} {K₁ : x ⟶ z₁}
    {K₂ : z₁ ⟶ z₂} {K₃ : z₂ ⟶ z} {m : B} {L : z ⟶ m} {V : m ⟶ y}
    (Sh : C₁ ≅ (K₁ ≫ K₂ ≫ K₃) ≫ L ≫ V) (i : I ≅ 𝟙 x) (j : J ≅ 𝟙 y) :
    (λ_ C₁).inv ≫ i.inv ▷ C₁ ≫ I ◁ ((ρ_ C₁).inv ≫ C₁ ◁ j.inv) ≫ I ◁ Sh.hom ▷ J ≫
        I ◁ ((α_ (K₁ ≫ K₂ ≫ K₃) (L ≫ V) J).hom ≫ (α_ K₁ (K₂ ≫ K₃) ((L ≫ V) ≫ J)).hom ≫
          (K₁ ◁ ((α_ K₂ K₃ ((L ≫ V) ≫ J)).hom ≫ K₂ ◁ K₃ ◁ (α_ L V J).hom ≫
              (α_ K₂ K₃ (L ≫ V ≫ J)).inv) ≫ (α_ K₁ (K₂ ≫ K₃) (L ≫ V ≫ J)).inv) ≫
          (α_ (K₁ ≫ K₂ ≫ K₃) L (V ≫ J)).inv) ≫ (α_ I ((K₁ ≫ K₂ ≫ K₃) ≫ L) (V ≫ J)).inv =
      (Sh.hom ≫ (α_ (K₁ ≫ K₂ ≫ K₃) L V).inv) ≫
        ((λ_ ((K₁ ≫ K₂ ≫ K₃) ≫ L)).inv ≫ i.inv ▷ ((K₁ ≫ K₂ ≫ K₃) ≫ L)) ▷ V ≫
        (I ≫ (K₁ ≫ K₂ ≫ K₃) ≫ L) ◁ ((ρ_ V).inv ≫ V ◁ j.inv) := by
  rw [← unit_shift_ev Sh i j]
  bicategory

/-- A shift behind the image of a composite of three, as invertible cells. -/
theorem map₂Iso_shift (F : Pseudofunctor B B) {r r' s : B} {m z₁ z₂ z : B} {g : r ⟶ s}
    {Q pre : r ⟶ r'} {h : r' ⟶ s} {post : s ⟶ s} {K₁ : F.obj r' ⟶ z₁} {K₂ : z₁ ⟶ z₂}
    {K₃ : z₂ ⟶ z} {L : z ⟶ m} {V : m ⟶ F.obj s} (E₀ : Q ≫ h ≅ g) (k₀ : pre ≅ Q)
    (ι₀ : post ≅ 𝟙 s) (slide : (K₁ ≫ K₂ ≫ K₃) ≫ L ≫ V ≅ F.map h) (T : g ≅ pre ≫ h ≫ post)
    (hT : T.hom = E₀.inv ≫ k₀.inv ▷ h ≫ pre ◁ ((ρ_ h).inv ≫ h ◁ ι₀.inv)) :
    F.map₂Iso T ≪≫ ((map₃Iso F pre h post).symm ≪⊗≫
        whiskerLeftIso (F.map pre) (whiskerRightIso slide.symm (F.map post)) ≪⊗≫
        Iso.refl ((F.map pre ≫ (K₁ ≫ K₂ ≫ K₃) ≫ L) ≫ V ≫ F.map post)) =
      (α_ (F.map Q) ((K₁ ≫ K₂ ≫ K₃) ≫ L) V ≪≫
          whiskerLeftIso (F.map Q) (α_ _ L V ≪≫ slide) ≪≫ (F.mapComp Q h).symm ≪≫
          F.map₂Iso E₀).symm ≪≫
        whiskerRightIso (whiskerRightIso (F.map₂Iso k₀).symm ((K₁ ≫ K₂ ≫ K₃) ≫ L)) V ≪≫
        whiskerLeftIso (F.map pre ≫ (K₁ ≫ K₂ ≫ K₃) ≫ L)
          ((ρ_ V).symm ≪≫ whiskerLeftIso V (F.map₂Iso ι₀ ≪≫ F.mapId s).symm) := by
  ext
  have h' := map₂_shift F E₀.inv k₀.inv ι₀.inv slide.inv
  simp only [bicategoricalIsoComp, Iso.refl_hom, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, hT, Category.assoc] at h' ⊢
  refine Eq.trans ?_ h'
  simp

/-- The image of a contraction of three 1-morphisms with an empty composite behind. -/
theorem map₃Iso_lift (F : Pseudofunctor B B) {p q r : B} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ p)
    (cusp : f ≫ g ≫ h ≅ 𝟙 p) :
    ((whiskerLeftIso (F.map f) (whiskerLeftIso (F.map g)
          (whiskerLeftIso (F.map h) (F.mapId p).symm ≪≫ (F.mapComp h (𝟙 p)).symm) ≪≫
        (F.mapComp g _).symm) ≪≫ (F.mapComp f _).symm) ≪≫
      F.map₂Iso (whiskerLeftIso f (whiskerLeftIso g (ρ_ h)) ≪≫ cusp) ≪≫ (F.mapId p).symm.symm).hom =
      𝟙 _ ⊗≫ ((map₃Iso F f g h).hom ≫ F.map₂ cusp.hom ≫ (F.mapId p).hom) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, map₃Iso,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_right_unitor]
  simp [bicategoricalComp]
  rw [← whiskerLeft_comp_assoc (F.map f), ← Bicategory.whiskerLeft_comp (F.map g),
    ← Bicategory.whiskerLeft_comp (F.map h), Iso.inv_hom_id]
  simp

end Canon
