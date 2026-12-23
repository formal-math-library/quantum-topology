import Canon.Models.TangleStacking.TangleCategory

open CategoryTheory

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Isotopy of tangles with given ends is an equivalence relation. -/
theorem isotopic_subtype_equivalence (x y : TangObj Lab) :
    Equivalence fun T T' : {T : RibbonTangle Lab // T.source = x ∧ T.target = y} =>
      T.1.Isotopic T'.1 :=
  ⟨fun T => isotopic_refl T.1, fun h => isotopic_symm h, fun h h' => isotopic_trans h h'⟩

/-- Two tangles from `x` to `y` have the same class exactly when they are isotopic. -/
theorem TangHom.mk_eq_mk_iff {x y : TangObj Lab}
    (T T' : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) :
    TangHom.mk T = TangHom.mk T' ↔ T.1.Isotopic T'.1 :=
  ⟨fun h => (isotopic_subtype_equivalence x y).eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Every morphism of the tangle category is the class of a tangle. -/
theorem TangHom.exists_mk {x y : TangObj Lab} (f : x ⟶ y) :
    ∃ T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}, TangHom.mk T = f :=
  Quot.exists_rep f

/-- The identity of `x` is the class of the vertical tangle on `x`. -/
theorem TangHom.id_eq (x : TangObj Lab) : 𝟙 x = TangHom.mk (verticalAt x) :=
  rfl

/-- The composite of two classes is the class of their chosen stacked tangle. -/
theorem TangHom.mk_comp_mk {x y z : TangObj Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}) :
    CategoryStruct.comp (obj := TangObj Lab) (TangHom.mk T₁) (TangHom.mk T₂) =
      TangHom.mk (stackOn T₁ T₂) :=
  rfl

/-- The class of any stacking of two tangles is the composite of their classes: stackings are
unique up to isotopy. -/
theorem TangHom.mk_comp {x y z : TangObj Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z})
    (S : {T : RibbonTangle Lab // T.source = x ∧ T.target = z}) (h : T₁.1.IsStacking T₂.1 S.1) :
    CategoryStruct.comp (obj := TangObj Lab) (TangHom.mk T₁) (TangHom.mk T₂) = TangHom.mk S :=
  Quot.sound (isotopic_of_isStacking (isStacking_stackOn T₁ T₂) h (T₁.2.1.trans S.2.1.symm)
    (T₂.2.2.trans S.2.2.symm))

/-- `eqToHom` along an equality of words is the class of the vertical tangle, read with the new
word as its top. -/
theorem TangHom.eqToHom_eq {x y : TangObj Lab} (h : x = y) :
    eqToHom h = TangHom.mk ⟨verticalOn x, rfl, h⟩ := by
  subst h
  rfl

/-- Transport of a class along equalities of words: composing with `eqToHom` on both sides
leaves the tangle as it is and only re-records its ends. -/
theorem TangHom.eqToHom_comp_mk_comp_eqToHom {x x' y y' : TangObj Lab} (hx : x' = x)
    (hy : y = y') (T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) :
    eqToHom hx ≫ (TangHom.mk T : x ⟶ y) ≫ eqToHom hy =
      TangHom.mk ⟨T.1, T.2.1.trans hx.symm, T.2.2.trans hy⟩ := by
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport of a class along an equality of bottom words. -/
theorem TangHom.eqToHom_comp_mk {x x' y : TangObj Lab} (hx : x' = x)
    (T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) :
    eqToHom hx ≫ (TangHom.mk T : x ⟶ y) = TangHom.mk ⟨T.1, T.2.1.trans hx.symm, T.2.2⟩ := by
  subst hx
  rw [eqToHom_refl, Category.id_comp]

/-- The morphism of a tangle: its class, from its bottom word to its top word. -/
def toTangHom (T : RibbonTangle Lab) : @Quiver.Hom (TangObj Lab) _ T.source T.target :=
  TangHom.mk ⟨T, rfl, rfl⟩

/-- Every morphism is, read through `eqToHom` along the ends, the morphism of a tangle. -/
theorem toTangHom_exists {x y : TangObj Lab} (f : x ⟶ y) :
    ∃ (T : RibbonTangle Lab) (hx : T.source = x) (hy : T.target = y),
      toTangHom T = eqToHom (C := TangObj Lab) hx ≫ f ≫ eqToHom (C := TangObj Lab) hy.symm := by
  obtain ⟨T, rfl⟩ := TangHom.exists_mk f
  exact ⟨T.1, T.2.1, T.2.2, (TangHom.eqToHom_comp_mk_comp_eqToHom T.2.1 T.2.2.symm T).symm⟩

/-- Two tangles with the same ends have the same morphism, read through `eqToHom`, exactly when
they are isotopic. -/
theorem toTangHom_eq_iff (T T' : RibbonTangle Lab) (hx : T.source = T'.source)
    (hy : T.target = T'.target) :
    toTangHom T = eqToHom (C := TangObj Lab) hx ≫ toTangHom T' ≫
      eqToHom (C := TangObj Lab) hy.symm ↔ T.Isotopic T' := by
  have e : eqToHom (C := TangObj Lab) hx ≫ toTangHom T' ≫ eqToHom (C := TangObj Lab) hy.symm =
      TangHom.mk ⟨T', hx.symm, hy.symm⟩ :=
    TangHom.eqToHom_comp_mk_comp_eqToHom hx hy.symm ⟨T', rfl, rfl⟩
  rw [e]
  exact TangHom.mk_eq_mk_iff _ _

/-- The morphism of a stacking is the composite of the morphisms of its two factors, read through
`eqToHom` along the equalities of their ends. -/
theorem toTangHom_stacking (T₁ T₂ T : RibbonTangle Lab) (h₁ : T.source = T₁.source)
    (h₂ : T₁.target = T₂.source) (h₃ : T₂.target = T.target) (h : T₁.IsStacking T₂ T) :
    toTangHom T = eqToHom (C := TangObj Lab) h₁ ≫ toTangHom T₁ ≫
      eqToHom (C := TangObj Lab) h₂ ≫ toTangHom T₂ ≫ eqToHom (C := TangObj Lab) h₃ := by
  have e₂ : eqToHom (C := TangObj Lab) h₂ ≫ toTangHom T₂ ≫ eqToHom (C := TangObj Lab) h₃ =
      TangHom.mk ⟨T₂, h₂.symm, h₃⟩ :=
    TangHom.eqToHom_comp_mk_comp_eqToHom h₂ h₃ ⟨T₂, rfl, rfl⟩
  rw [e₂]
  exact ((congrArg (eqToHom (C := TangObj Lab) h₁ ≫ ·)
    (TangHom.mk_comp ⟨T₁, rfl, rfl⟩ ⟨T₂, h₂.symm, h₃⟩ ⟨T, h₁, rfl⟩ h)).trans
    (TangHom.eqToHom_comp_mk h₁ ⟨T, h₁, rfl⟩)).symm

end TangleStacking

end
