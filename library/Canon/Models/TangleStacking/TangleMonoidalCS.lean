import Canon.Models.TangleStacking.TangleCategoryCS
import Canon.Models.TangleStacking.JuxtapositionRespectsIsotopy
import Canon.Models.TangleStacking.CompactSupportJuxtaposition

open CategoryTheory MonoidalCategory

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The tensor product of two objects: the concatenation of the two words. -/
def tensorObjCS (x y : TangObjCS Lab) : TangObjCS Lab :=
  List.append x y

/-- Concatenation of words is associative. -/
theorem tensorObjCS_assoc (x y z : TangObjCS Lab) :
    tensorObjCS (tensorObjCS x y) z = tensorObjCS x (tensorObjCS y z) :=
  List.append_assoc x y z

/-- The empty word is a unit on the left. -/
theorem tensorObjCS_nil_left (x : TangObjCS Lab) : tensorObjCS ([] : List (Lab × Bool)) x = x :=
  List.nil_append x

/-- The empty word is a unit on the right. -/
theorem tensorObjCS_nil_right (x : TangObjCS Lab) : tensorObjCS x ([] : List (Lab × Bool)) = x :=
  List.append_nil x

/-- The juxtaposition `juxt` of two tangles with given ends, as a tangle between the
concatenated words. -/
def juxtOnCS {x y x' y' : TangObjCS Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = x' ∧ T.target = y'}) :
    {T : RibbonTangle Lab // T.source = tensorObjCS x x' ∧ T.target = tensorObjCS y y'} :=
  ⟨juxt T₁.1 T₂.1, congrArg₂ List.append T₁.2.1 T₂.2.1, congrArg₂ List.append T₁.2.2 T₂.2.2⟩

/-- The tensor product of two classes: the class of the juxtaposition of any two
representatives; well defined because juxtaposition respects isotopy with compact support. -/
def tensorHomCS {x y x' y' : TangObjCS Lab} :
    TangHomCS x y → TangHomCS x' y' → TangHomCS (tensorObjCS x x') (tensorObjCS y y') :=
  Quot.lift₂ (fun T₁ T₂ => TangHomCS.mk (juxtOnCS T₁ T₂))
    (fun _ _ _ h => Quot.sound (IsJuxtaposition.isotopicCS_of_isotopicCS (isotopicCS_refl _) h
      rfl rfl rfl rfl (isJuxtaposition_juxt _ _) (isJuxtaposition_juxt _ _)))
    (fun _ _ _ h => Quot.sound (IsJuxtaposition.isotopicCS_of_isotopicCS h (isotopicCS_refl _)
      rfl rfl rfl rfl (isJuxtaposition_juxt _ _) (isJuxtaposition_juxt _ _)))

/-- The tensor product of two classes of tangles is the class of their juxtaposition `juxt`. -/
theorem tensorHomCS_mk {x y x' y' : TangObjCS Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = x' ∧ T.target = y'}) :
    tensorHomCS (TangHomCS.mk T₁) (TangHomCS.mk T₂) = TangHomCS.mk (juxtOnCS T₁ T₂) :=
  rfl

/-- The tensor product of two classes is the class of *any* juxtaposition of two
representatives: juxtaposition is unique up to isotopy with compact support. -/
theorem tensorHomCS_mk_of_isJuxtaposition {x y x' y' : TangObjCS Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = x' ∧ T.target = y'})
    (S : {T : RibbonTangle Lab // T.source = tensorObjCS x x' ∧ T.target = tensorObjCS y y'})
    (h : T₁.1.IsJuxtaposition T₂.1 S.1) :
    tensorHomCS (TangHomCS.mk T₁) (TangHomCS.mk T₂) = TangHomCS.mk S :=
  Quot.sound (IsJuxtaposition.isotopicCS rfl rfl
    (S.2.1.trans (congrArg₂ List.append T₁.2.1 T₂.2.1).symm)
    (S.2.2.trans (congrArg₂ List.append T₁.2.2 T₂.2.2).symm) (isJuxtaposition_juxt _ _) h)

/-- The tensor product of two identities is the identity: a juxtaposition of the vertical
tangles on `x` and on `y` is isotopic, with compact support, to the vertical tangle on
`x ++ y`. -/
theorem tensorHomCS_id_id (x y : TangObjCS Lab) :
    tensorHomCS (𝟙 x) (𝟙 y) = 𝟙 (tensorObjCS x y) :=
  Quot.sound (IsJuxtaposition.isotopic_verticalOnCS rfl rfl (isJuxtaposition_juxt _ _))

/-- Composing a class with `eqToHom` on the right re-records its top word. -/
theorem TangHomCS.mk_comp_eqToHom {x y y' : TangObjCS Lab} (hy : y = y')
    (T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) :
    (TangHomCS.mk T : x ⟶ y) ≫ eqToHom hy = TangHomCS.mk ⟨T.1, T.2.1, T.2.2.trans hy⟩ := by
  subst hy
  rw [eqToHom_refl, Category.comp_id]

/-- Composing a class with `eqToHom` on the left re-records its bottom word. -/
theorem TangHomCS.eqToHom_comp_mk {x' x y : TangObjCS Lab} (hx : x' = x)
    (T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) :
    eqToHom hx ≫ (TangHomCS.mk T : x ⟶ y) = TangHomCS.mk ⟨T.1, T.2.1.trans hx.symm, T.2.2⟩ := by
  subst hx
  rw [eqToHom_refl, Category.id_comp]

/-- The tensor product on the category of tangles up to isotopy with compact support: words are
concatenated, classes juxtaposed; the whiskerings are tensor products with an identity; the unit
is the empty word; the associator and the unitors are `eqToIso` along the equalities of words. -/
instance instMonoidalCategoryStructTangObjCS : MonoidalCategoryStruct (TangObjCS Lab) where
  tensorObj := tensorObjCS
  whiskerLeft x _ _ f := tensorHomCS (𝟙 x) f
  whiskerRight f y := tensorHomCS f (𝟙 y)
  tensorHom := tensorHomCS
  tensorUnit := ([] : List (Lab × Bool))
  associator x y z := eqToIso (tensorObjCS_assoc x y z)
  leftUnitor x := eqToIso (tensorObjCS_nil_left x)
  rightUnitor x := eqToIso (tensorObjCS_nil_right x)

/-- The associator is `eqToHom` along the associativity of concatenation. -/
theorem associator_hom_CS (x y z : TangObjCS Lab) :
    (α_ x y z).hom = eqToHom (tensorObjCS_assoc x y z) :=
  rfl

/-- The left unitor is `eqToHom` along `[] ++ x = x`. -/
theorem leftUnitor_hom_CS (x : TangObjCS Lab) : (λ_ x).hom = eqToHom (tensorObjCS_nil_left x) :=
  rfl

/-- The right unitor is `eqToHom` along `x ++ [] = x`. -/
theorem rightUnitor_hom_CS (x : TangObjCS Lab) :
    (ρ_ x).hom = eqToHom (tensorObjCS_nil_right x) :=
  rfl

/-- `𝟙 ⊗ 𝟙 = 𝟙` in the tangle category up to isotopy with compact support. -/
theorem id_tensorHom_id_CS (x y : TangObjCS Lab) : 𝟙 x ⊗ₘ 𝟙 y = 𝟙 (x ⊗ y) :=
  tensorHomCS_id_id x y

/-- The tensor product of an `eqToHom` with an identity is an `eqToHom`. -/
theorem eqToHom_tensorHom_id_CS {x x' : TangObjCS Lab} (h : x = x') (y : TangObjCS Lab) :
    eqToHom h ⊗ₘ 𝟙 y = eqToHom (congrArg (· ⊗ y) h) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl]
  exact id_tensorHom_id_CS x y

/-- The tensor product of an identity with an `eqToHom` is an `eqToHom`. -/
theorem id_tensorHom_eqToHom_CS (x : TangObjCS Lab) {y y' : TangObjCS Lab} (h : y = y') :
    𝟙 x ⊗ₘ eqToHom h = eqToHom (congrArg (x ⊗ ·) h) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl]
  exact id_tensorHom_id_CS x y

/-- Naturality of the associator: `(T₁ ⊗ T₂) ⊗ T₃` and `T₁ ⊗ (T₂ ⊗ T₃)` are isotopic with compact
support (associativity of juxtaposition). -/
theorem associator_naturality_CS {x₁ x₂ x₃ y₁ y₂ y₃ : TangObjCS Lab} (f₁ : x₁ ⟶ y₁)
    (f₂ : x₂ ⟶ y₂) (f₃ : x₃ ⟶ y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ y₁ y₂ y₃).hom = (α_ x₁ x₂ x₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  induction f₁ using Quot.ind with
  | mk T₁ =>
  induction f₂ using Quot.ind with
  | mk T₂ =>
  induction f₃ using Quot.ind with
  | mk T₃ =>
    show TangHomCS.mk (juxtOnCS (juxtOnCS T₁ T₂) T₃) ≫ eqToHom (tensorObjCS_assoc y₁ y₂ y₃) =
      eqToHom (tensorObjCS_assoc x₁ x₂ x₃) ≫ TangHomCS.mk (juxtOnCS T₁ (juxtOnCS T₂ T₃))
    rw [TangHomCS.mk_comp_eqToHom, TangHomCS.eqToHom_comp_mk]
    exact Quot.sound (IsJuxtaposition.assocCS (T₁ := T₁.1) (T₂ := T₂.1) (T₃ := T₃.1)
      (T₁₂ := juxt T₁.1 T₂.1) (T₂₃ := juxt T₂.1 T₃.1) (L := juxt (juxt T₁.1 T₂.1) T₃.1)
      (R := juxt T₁.1 (juxt T₂.1 T₃.1)) rfl rfl rfl rfl rfl rfl
      (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (isJuxtaposition_juxt _ _) (isJuxtaposition_juxt _ _) (isJuxtaposition_juxt _ _)
      (isJuxtaposition_juxt _ _))

/-- Naturality of the left unitor: the vertical tangle on the empty word, placed to the left, is
a unit for juxtaposition up to isotopy with compact support. -/
theorem leftUnitor_naturality_CS {x y : TangObjCS Lab} (f : x ⟶ y) :
    (𝟙 (𝟙_ (TangObjCS Lab)) ⊗ₘ f) ≫ (λ_ y).hom = (λ_ x).hom ≫ f := by
  induction f using Quot.ind with
  | mk T =>
    show TangHomCS.mk (juxtOnCS (verticalAtCS ([] : List (Lab × Bool))) T) ≫
        eqToHom (tensorObjCS_nil_left y) = eqToHom (tensorObjCS_nil_left x) ≫ TangHomCS.mk T
    rw [TangHomCS.mk_comp_eqToHom, TangHomCS.eqToHom_comp_mk]
    exact Quot.sound (IsJuxtaposition.isotopic_empty_leftCS (E := verticalOn []) rfl rfl rfl rfl
      rfl rfl (isJuxtaposition_juxt _ _))

/-- Naturality of the right unitor: the vertical tangle on the empty word, placed to the right,
is a unit for juxtaposition up to isotopy with compact support. -/
theorem rightUnitor_naturality_CS {x y : TangObjCS Lab} (f : x ⟶ y) :
    (f ⊗ₘ 𝟙 (𝟙_ (TangObjCS Lab))) ≫ (ρ_ y).hom = (ρ_ x).hom ≫ f := by
  induction f using Quot.ind with
  | mk T =>
    show TangHomCS.mk (juxtOnCS T (verticalAtCS ([] : List (Lab × Bool)))) ≫
        eqToHom (tensorObjCS_nil_right y) = eqToHom (tensorObjCS_nil_right x) ≫ TangHomCS.mk T
    rw [TangHomCS.mk_comp_eqToHom, TangHomCS.eqToHom_comp_mk]
    exact Quot.sound (IsJuxtaposition.isotopic_empty_rightCS (E := verticalOn []) rfl rfl rfl rfl
      (List.append_nil _) (List.append_nil _) (isJuxtaposition_juxt _ _))

/-- The pentagon: every arrow in it is an `eqToHom` between concatenated words. -/
theorem pentagon_CS (w x y z : TangObjCS Lab) :
    ((α_ w x y).hom ⊗ₘ 𝟙 z) ≫ (α_ w (x ⊗ y) z).hom ≫ (𝟙 w ⊗ₘ (α_ x y z).hom) =
      (α_ (w ⊗ x) y z).hom ≫ (α_ w x (y ⊗ z)).hom := by
  simp only [associator_hom_CS, eqToHom_tensorHom_id_CS, id_tensorHom_eqToHom_CS, eqToHom_trans]

/-- The triangle: every arrow in it is an `eqToHom` between concatenated words. -/
theorem triangle_CS (x y : TangObjCS Lab) :
    (α_ x (𝟙_ (TangObjCS Lab)) y).hom ≫ (𝟙 x ⊗ₘ (λ_ y).hom) = (ρ_ x).hom ⊗ₘ 𝟙 y := by
  simp only [associator_hom_CS, leftUnitor_hom_CS, rightUnitor_hom_CS, eqToHom_tensorHom_id_CS,
    id_tensorHom_eqToHom_CS, eqToHom_trans]

end TangleStacking

end
