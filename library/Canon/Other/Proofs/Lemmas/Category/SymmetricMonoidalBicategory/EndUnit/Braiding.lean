import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Squares
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of endomorphisms of the unit object

In a symmetric monoidal bicategory the endomorphisms of the unit object, with composition as
tensor product, form a symmetric monoidal category. The braiding is the interchange of the two
factors of `1 ⊗ 1`, read back along the unitor; its symmetry comes from the braiding of `1 ⊗ 1`.
-/

namespace Canon.SymmetricMonoidalBicategory

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData BicatSquare

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A square over an invertible 1-morphism gives an invertible 2-cell above it. -/
noncomputable def liftCell {a a' b : B} {v₀ : b ⟶ a'} {v : a' ⟶ b} (i : WeakInverse v v₀)
    {f f₁ : a ⟶ a'} (p : f ≫ v ≅ f₁ ≫ v) : f ≅ f₁ :=
  haveI := HomFunctor.isEquivalence_postcomp a i
  (postcomp a v).preimageIso p

omit [SymmetricMonoidalBicategory B] in
/-- The 2-cell above restricts to the given one. -/
theorem liftCell_whiskerRight {a a' b : B} {v₀ : b ⟶ a'} {v : a' ⟶ b} (i : WeakInverse v v₀)
    {f f₁ : a ⟶ a'} (p : f ≫ v ≅ f₁ ≫ v) : (liftCell i p).hom ▷ v = p.hom := by
  have := HomFunctor.isEquivalence_postcomp a i
  exact (postcomp a v).map_preimage p.hom

omit [SymmetricMonoidalBicategory B] in
/-- The 2-cell above the composite of two squares and a 2-cell below is natural along them. -/
theorem isNatural_liftCell {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {v₀ : b' ⟶ a'}
    (i : WeakInverse v v₀) {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} (s : BicatSquare u v f g)
    (t : BicatSquare u v f₁ g₁) (q : g ≅ g₁) :
    IsNatural s t (liftCell i (s ≪≫ whiskerLeftIso u q ≪≫ t.symm)).hom q.hom := by
  simp [IsNatural, liftCell_whiskerRight]

/-- The inverse of the unitor of `1 ⊗ 1`. -/
abbrev unitInverse : WeakInverse (rightUnitor (unit : B)).hom (rightUnitor (unit : B)).inv :=
  WeakInverse.ofEquivalence (rightUnitor (unit : B))

/-- The braiding of two endomorphisms of the unit object. -/
noncomputable def endUnitBraiding (u v : (unit : B) ⟶ unit) : u ≫ v ≅ v ≫ u :=
  liftCell unitInverse (BicatSquare.comp (rightUnitorNat u) (unitSquareSnd v) ≪≫
    whiskerLeftIso _ (interchange u v) ≪≫
      (BicatSquare.comp (unitSquareSnd v) (rightUnitorNat u)).symm)

/-- The braiding lies over the interchange of the two factors. -/
theorem isNatural_endUnitBraiding (u v : (unit : B) ⟶ unit) :
    IsNatural (BicatSquare.comp (rightUnitorNat u) (unitSquareSnd v))
      (BicatSquare.comp (unitSquareSnd v) (rightUnitorNat u)) (endUnitBraiding u v).hom
      (interchange u v).hom :=
  isNatural_liftCell _ _ _ _

/-- The braiding is natural in the first variable. -/
theorem endUnitBraiding_naturality_left {u u' : (unit : B) ⟶ unit} (η : u ⟶ u')
    (v : (unit : B) ⟶ unit) :
    η ▷ v ≫ (endUnitBraiding u' v).hom = (endUnitBraiding u v).hom ≫ v ◁ η := by
  have e := isNatural_interchange η v
  have h₁ := ((isNatural_rightUnitorNat η).comp (isNatural_refl (unitSquareSnd v))).trans
    (isNatural_endUnitBraiding u' v)
  have h₂ := (isNatural_endUnitBraiding u v).trans
    ((isNatural_refl (unitSquareSnd v)).comp (isNatural_rightUnitorNat η))
  simp only [IsNatural] at e
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    e] at h₁ h₂
  exact h₁.unique unitInverse h₂

/-- The braiding is natural in the second variable. -/
theorem endUnitBraiding_naturality_right (u : (unit : B) ⟶ unit) {v v' : (unit : B) ⟶ unit}
    (η : v ⟶ v') :
    u ◁ η ≫ (endUnitBraiding u v').hom = (endUnitBraiding u v).hom ≫ η ▷ u := by
  have e := HomFunctor.interchange_natural u η
  have h₁ := ((isNatural_refl (rightUnitorNat u)).comp (isNatural_unitSquareSnd η)).trans
    (isNatural_endUnitBraiding u v')
  have h₂ := (isNatural_endUnitBraiding u v).trans
    ((isNatural_unitSquareSnd η).comp (isNatural_refl (rightUnitorNat u)))
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    e] at h₁ h₂
  exact h₁.unique unitInverse h₂

/-- The braiding with a composite in the first variable. -/
theorem endUnitBraiding_comp_left (u u' v : (unit : B) ⟶ unit) :
    (endUnitBraiding (u ≫ u') v).hom =
      (α_ u u' v).hom ≫ u ◁ (endUnitBraiding u' v).hom ≫ (α_ u v u').inv ≫
        (endUnitBraiding u v).hom ▷ u' ≫ (α_ v u u').hom := by
  have hN := isNatural_rightUnitorNat_comp (B := B) u u'
  have a₁ := isNatural_comp_assoc (rightUnitorNat u) (rightUnitorNat u') (unitSquareSnd v)
  have a₂ := isNatural_comp_assoc (rightUnitorNat u) (unitSquareSnd v) (rightUnitorNat u')
  have a₃ := isNatural_comp_assoc (unitSquareSnd v) (rightUnitorNat u) (rightUnitorNat u')
  have b₁ := (isNatural_refl (rightUnitorNat u)).comp (isNatural_endUnitBraiding u' v)
  have b₂ := (isNatural_endUnitBraiding u v).comp (isNatural_refl (rightUnitorNat u'))
  have h₁ := a₁.trans (b₁.trans ((IsNatural.inv_cells (p := α_ u v u') (q := α_ _ _ _) a₂).trans
    (b₂.trans a₃)))
  have c₁ := hN.comp (isNatural_refl (unitSquareSnd v))
  have c₂ := (isNatural_refl (unitSquareSnd v)).comp hN
  have e : (compTensorRight u u' (unit : B)).hom ▷ tensorHom (𝟙 unit) v ≫
      (interchange (u ≫ u') v).hom = _ := isNatural_interchange_comp u u' v
  have h₂ := c₁.trans (isNatural_endUnitBraiding (u ≫ u') v)
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    e] at h₂
  have h₃ := h₁.trans c₂
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp] at h₃
  refine h₂.unique unitInverse ?_
  simpa [BicatSquare.comp] using h₃

/-! ### Symmetry -/

/-- The braiding of the two factors of `1 ⊗ 1` exchanges the interchanges. -/
theorem isNatural_braidingNat_interchange (u v : (unit : B) ⟶ unit) :
    IsNatural (BicatSquare.comp (braidingNat (𝟙 unit) u) (braidingNat v (𝟙 unit)))
      (BicatSquare.comp (braidingNat v (𝟙 unit)) (braidingNat (𝟙 unit) u)) (interchange v u).inv
      (interchange u v).hom := by
  have c₁ := isNatural_changeSides
    (BicatSquare.comp (braidingNat (𝟙 unit) u) (braidingNat v (𝟙 unit)))
    (tensorComp (𝟙 (unit : B)) u v (𝟙 unit)) (tensorComp u (𝟙 (unit : B)) (𝟙 unit) v)
  have c₂ := isNatural_changeSides
    (BicatSquare.comp (braidingNat v (𝟙 unit)) (braidingNat (𝟙 unit) u))
    (tensorComp v (𝟙 (unit : B)) (𝟙 unit) u) (tensorComp (𝟙 (unit : B)) v u (𝟙 unit))
  rw [← isTransformation.braidingNat_comp'] at c₁ c₂
  have n : IsNatural (braidingNat (𝟙 (unit : B) ≫ v) (u ≫ 𝟙 unit))
      (braidingNat (v ≫ 𝟙 (unit : B)) (𝟙 unit ≫ u))
      (tensorHom₂ (BicatSquare.id v).inv (idSides u).inv)
      (tensorHom₂ (BicatSquare.id u).hom (idSides v).hom) :=
    isTransformation.braidingNat_natural _ _
  have h := c₁.trans (n.trans c₂.inv_cells)
  simpa only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc] using h

/-- The braiding of the unit with itself leaves the unitor of `1 ⊗ 1` fixed. -/
abbrev unitorBraidingIso :
    (rightUnitor (unit : B)).hom ≫ braiding unit unit ≅ (rightUnitor (unit : B)).hom :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (SymmetricMonoidalBicategoryData.leftUnitor unit).unit ≪⊗≫
    whiskerRightIso (braidingUnitIso unit)
        (SymmetricMonoidalBicategoryData.leftUnitor unit).inv ≪≫ λ_ _ ≪≫
      rightUnitorUnitIso.symm

/-- The first factor, reached from the second by the braiding. -/
abbrev unitSquareFstBraided (u : (unit : B) ⟶ unit) :
    BicatSquare (rightUnitor (unit : B)).hom (rightUnitor (unit : B)).hom u
      (tensorHom u (𝟙 (unit : B))) :=
  changeEnds unitorBraidingIso unitorBraidingIso
    (BicatSquare.paste (unitSquareSnd u) (braidingNat (𝟙 unit) u))

/-- The second factor, reached from the first by the braiding. -/
abbrev unitSquareSndBraided (v : (unit : B) ⟶ unit) :
    BicatSquare (rightUnitor (unit : B)).hom (rightUnitor (unit : B)).hom v
      (tensorHom (𝟙 (unit : B)) v) :=
  changeEnds unitorBraidingIso unitorBraidingIso
    (BicatSquare.paste (rightUnitorNat v) (braidingNat v (𝟙 unit)))

/-- The inverse braiding lies over the interchange, along the squares turned by the braiding. -/
theorem isNatural_endUnitBraiding_inv (u v : (unit : B) ⟶ unit) :
    IsNatural (BicatSquare.comp (unitSquareFstBraided u) (unitSquareSndBraided v))
      (BicatSquare.comp (unitSquareSndBraided v) (unitSquareFstBraided u)) (endUnitBraiding v u).inv
      (interchange u v).hom := by
  have h := (IsNatural.inv_cells (p := endUnitBraiding v u) (q := interchange v u)
    (isNatural_endUnitBraiding v u)).paste (isNatural_braidingNat_interchange u v)
  rw [comp_paste, comp_paste] at h
  exact h.congr ((isCompatible_changeEnds _ _ _).comp (isCompatible_changeEnds _ _ _))
    ((isCompatible_changeEnds _ _ _).comp (isCompatible_changeEnds _ _ _))

/-- The braiding is symmetric. -/
theorem endUnitBraiding_symmetry (u v : (unit : B) ⟶ unit) :
    endUnitBraiding u v = (endUnitBraiding v u).symm := by
  let φ := liftCell unitInverse (rightUnitorNat u ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫
    (unitSquareFstBraided u).symm)
  let ψ := liftCell unitInverse (unitSquareSnd v ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫
    (unitSquareSndBraided v).symm)
  have hφ : IsNatural (rightUnitorNat u) (unitSquareFstBraided u) φ.hom (𝟙 _) :=
    isNatural_liftCell _ _ _ (Iso.refl _)
  have hψ : IsNatural (unitSquareSnd v) (unitSquareSndBraided v) ψ.hom (𝟙 _) :=
    isNatural_liftCell _ _ _ (Iso.refl _)
  have hφ' := IsNatural.inv_cells (p := φ) (q := Iso.refl _) hφ
  have hψ' := IsNatural.inv_cells (p := ψ) (q := Iso.refl _) hψ
  have h := ((hφ.comp hψ).trans (isNatural_endUnitBraiding_inv u v)).trans (hψ'.comp hφ')
  simp only [Iso.refl_inv, Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp] at h
  have key : (φ.hom ▷ v ≫ u ◁ ψ.hom) ≫ (endUnitBraiding v u).inv =
      (endUnitBraiding v u).inv ≫ ψ.hom ▷ u ≫ v ◁ φ.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc,
      endUnitBraiding_naturality_right v φ.hom,
      reassoc_of% (endUnitBraiding_naturality_left ψ.hom u), Iso.inv_hom_id_assoc,
      whisker_exchange]
  apply Iso.ext
  refine ((isNatural_endUnitBraiding u v).unique unitInverse h).trans ?_
  simp only [Iso.symm_hom, Category.assoc] at key ⊢
  rw [reassoc_of% key, whisker_exchange_assoc]
  simp

/-- The endomorphisms of the unit object form a symmetric monoidal category under composition. -/
noncomputable instance : SymmetricCategory ((unit : B) ⟶ unit) where
  braiding := endUnitBraiding
  braiding_naturality_right u _ _ η := endUnitBraiding_naturality_right u η
  braiding_naturality_left η v := endUnitBraiding_naturality_left η v
  hexagon_forward u v w := by
    change (α_ u v w).hom ≫ (endUnitBraiding u (v ≫ w)).hom ≫ (α_ v w u).hom = _
    rw [endUnitBraiding_symmetry u (v ≫ w), Iso.symm_hom, ← cancel_epi (α_ u v w).inv,
      Iso.inv_hom_id_assoc, Iso.inv_comp_eq, endUnitBraiding_comp_left]
    change _ = _ ≫ _ ≫ (endUnitBraiding u v).hom ▷ w ≫ (α_ v u w).hom ≫
      v ◁ (endUnitBraiding u w).hom
    rw [endUnitBraiding_symmetry u v, endUnitBraiding_symmetry u w]
    simp
  hexagon_reverse u v w := by
    change (α_ u v w).inv ≫ (endUnitBraiding (u ≫ v) w).hom ≫ (α_ w u v).inv =
      u ◁ (endUnitBraiding v w).hom ≫ (α_ u w v).inv ≫ (endUnitBraiding u w).hom ▷ v
    simp [endUnitBraiding_comp_left]
  symmetry u v := by
    change (endUnitBraiding u v).hom ≫ (endUnitBraiding v u).hom = 𝟙 _
    rw [endUnitBraiding_symmetry u v, Iso.symm_hom, Iso.inv_hom_id]

end Canon.SymmetricMonoidalBicategory
