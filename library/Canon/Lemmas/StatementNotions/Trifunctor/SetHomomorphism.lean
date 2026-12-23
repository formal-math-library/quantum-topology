/-
Constraint cells of monoidal homomorphisms out of a set.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.StatementNotions.Tricategory.DiscretePseudofunctor
import Canon.Lemmas.StatementNotions.Tricategory.Indiscrete

/-!
# Constraint cells of monoidal homomorphisms out of a set

All families of constraint cells `ω`, `γ` and `δ` of a pseudofunctor out of a set are natural.

* `StatementNotions.comparisonSquare`: the naturality squares of `χ`.
* `StatementNotions.assocCellNatural`, `StatementNotions.leftUnitCellNatural`,
  `StatementNotions.rightUnitCellNatural`: the cells are natural.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

open HasOnlyIdentities

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

section Squares

variable {x y x' y' z : B}

theorem pasteNat_unitSquare' {p : x ⟶ x} {q : y ⟶ y} {r : z ⟶ z} (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 y)
    (e'' : r ≅ 𝟙 z) (a : x ⟶ y) (b : y ⟶ z) :
    pasteNat (unitSquare e e' a) (unitSquare e' e'' b) = unitSquare e e'' (a ≫ b) :=
  pasteNat_unitSquare e e' e'' a b

theorem idNat_eq_unitSquare' {p : x ⟶ x} (e : p ≅ 𝟙 x) : idNat p = unitSquare e e (𝟙 x) :=
  idNat_eq_unitSquare e

theorem tensorNat_unitSquare {p : x ⟶ x} {q : y ⟶ y} {p' : x' ⟶ x'} {q' : y' ⟶ y'}
    (e₁ : p ≅ 𝟙 x) (e₂ : q ≅ 𝟙 y) (e₁' : p' ≅ 𝟙 x') (e₂' : q' ≅ 𝟙 y') (a : x ⟶ y) (b : x' ⟶ y') :
    M.tensorNat (unitSquare e₁ e₂ a) (unitSquare e₁' e₂' b) =
      unitSquare (M.tensorHomIso e₁ e₁' ≪≫ M.tensorIdIso x x')
        (M.tensorHomIso e₂ e₂' ≪≫ M.tensorIdIso y y') (M.tensorHom a b) :=
  compNat_unitSquare (𝒯 := indiscreteTricategory PUnit.{1} M) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩)
    e₁ e₂ e₁' e₂' a b

theorem tensor_assocNat_eq_unitSquare {p : x ⟶ x} {q : y ⟶ y} {r : z ⟶ z} (e₁ : p ≅ 𝟙 x)
    (e₂ : q ≅ 𝟙 y) (e₃ : r ≅ 𝟙 z) : M.assocNat p q r =
      unitSquare (M.tensorHomIso (M.tensorHomIso e₁ e₂ ≪≫ M.tensorIdIso x y) e₃ ≪≫
          M.tensorIdIso (M.tensorObj x y) z)
        (M.tensorHomIso e₁ (M.tensorHomIso e₂ e₃ ≪≫ M.tensorIdIso y z) ≪≫
          M.tensorIdIso x (M.tensorObj y z)) (M.assocApp x y z) :=
  assocNat_eq_unitSquare (𝒯 := indiscreteTricategory PUnit.{1} M) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩)
    (d := ⟨⟩) e₁ e₂ e₃

theorem tensor_lNat_eq_unitSquare {p : x ⟶ x} (e : p ≅ 𝟙 x) : M.tensorUnit.lNat p =
    unitSquare (M.tensorHomIso (Iso.refl _) e ≪≫ M.tensorIdIso M.tensorUnit.unit x) e
      (M.tensorUnit.lApp x) :=
  (naturality_eq_unitSquare e M.tensorUnit.leftUnitor.hom).trans
    (congrArg₂ (fun s t => unitSquare s t _) (Iso.ext (congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) (M.tensor.map₂_id _)).trans (Category.id_comp _))))
        (Iso.ext (Category.comp_id _)))

theorem tensor_rNat_eq_unitSquare {p : x ⟶ x} (e : p ≅ 𝟙 x) : M.tensorUnit.rNat p =
    unitSquare (M.tensorHomIso e (Iso.refl _) ≪≫ M.tensorIdIso x M.tensorUnit.unit) e
      (M.tensorUnit.rApp x) :=
  (naturality_eq_unitSquare e M.tensorUnit.rightUnitor.hom).trans
    (congrArg₂ (fun s t => unitSquare s t _) (Iso.ext (congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) (M.tensor.map₂_id _)).trans (Category.id_comp _))))
        (Iso.ext (Category.comp_id _)))

/-- The naturality square of `χ` at identities. -/
def comparisonSquare {p : x ⟶ x} {q : y ⟶ y} {r : z ⟶ z} (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 y)
    (e'' : r ≅ 𝟙 z) (χ : M.tensorObj x y ⟶ z) : M.tensorHom p q ≫ χ ≅ χ ≫ r :=
  unitSquare (M.tensorHomIso e e' ≪≫ M.tensorIdIso x y) e'' χ

theorem assocCell_comparisonSquare {x₁ x₂ x₃ x₁₂ x₂₃ x₁₂₃ y₁₂₃ : B} {p₁ : x₁ ⟶ x₁} {p₂ : x₂ ⟶ x₂}
    {p₃ : x₃ ⟶ x₃} {p₁₂ : x₁₂ ⟶ x₁₂} {p₂₃ : x₂₃ ⟶ x₂₃} {p₁₂₃ : x₁₂₃ ⟶ x₁₂₃} {q₁₂₃ : y₁₂₃ ⟶ y₁₂₃}
    (e₁ : p₁ ≅ 𝟙 x₁) (e₂ : p₂ ≅ 𝟙 x₂) (e₃ : p₃ ≅ 𝟙 x₃) (e₁₂ : p₁₂ ≅ 𝟙 x₁₂) (e₂₃ : p₂₃ ≅ 𝟙 x₂₃)
    (e₁₂₃ : p₁₂₃ ≅ 𝟙 x₁₂₃) (e₁₂₃' : q₁₂₃ ≅ 𝟙 y₁₂₃) {χ₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂}
    {χ₂₃ : M.tensorObj x₂ x₃ ⟶ x₂₃} {χ₁₂₃ : M.tensorObj x₁₂ x₃ ⟶ x₁₂₃}
    {χ₁₂₃' : M.tensorObj x₁ x₂₃ ⟶ y₁₂₃} {a : x₁₂₃ ⟶ y₁₂₃} (ω : M.tensorHom χ₁₂ (𝟙 x₃) ≫ χ₁₂₃ ≫ a ≅
      M.assocApp x₁ x₂ x₃ ≫ M.tensorHom (𝟙 x₁) χ₂₃ ≫ χ₁₂₃') :
    M.tensorHom (M.tensorHom p₁ p₂) p₃ ◁ ω.hom ≫ (pasteNat (M.assocNat p₁ p₂ p₃)
        (pasteNat (M.tensorNat (idNat p₁) (comparisonSquare e₂ e₃ e₂₃ χ₂₃))
          (comparisonSquare e₁ e₂₃ e₁₂₃' χ₁₂₃'))).hom =
      (pasteNat (M.tensorNat (comparisonSquare e₁ e₂ e₁₂ χ₁₂) (idNat p₃))
        (pasteNat (comparisonSquare e₁₂ e₃ e₁₂₃ χ₁₂₃) (unitSquare e₁₂₃ e₁₂₃' a))).hom ≫
          ω.hom ▷ q₁₂₃ := by
  simp only [comparisonSquare]
  rw [idNat_eq_unitSquare' e₁, idNat_eq_unitSquare' e₃, tensorNat_unitSquare, tensorNat_unitSquare,
    tensor_assocNat_eq_unitSquare e₁ e₂ e₃, pasteNat_unitSquare', pasteNat_unitSquare',
    pasteNat_unitSquare', pasteNat_unitSquare', whiskerLeft_unitSquare]

theorem leftUnitCell_comparisonSquare {i : B} {p : x ⟶ x} {q : i ⟶ i} {r : y ⟶ y}
    (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 i) (e'' : r ≅ 𝟙 y) {ι : M.tensorUnit.unit ⟶ i}
    {χ : M.tensorObj i x ⟶ y} {l : y ⟶ x}
    (γ : M.tensorUnit.lApp x ≅ M.tensorHom ι (𝟙 x) ≫ χ ≫ l) :
    M.tensorHom (𝟙 M.tensorUnit.unit) p ◁ γ.hom ≫
        (pasteNat (M.tensorNat (unitSquare (Iso.refl _) e' ι) (idNat p))
          (pasteNat (comparisonSquare e' e e'' χ) (unitSquare e'' e l))).hom =
      (M.tensorUnit.lNat p).hom ≫ γ.hom ▷ p := by
  simp only [comparisonSquare]
  rw [idNat_eq_unitSquare' e, tensorNat_unitSquare, tensor_lNat_eq_unitSquare e,
    pasteNat_unitSquare', pasteNat_unitSquare', whiskerLeft_unitSquare]

theorem rightUnitCell_comparisonSquare {i : B} {p : x ⟶ x} {q : i ⟶ i} {r : y ⟶ y}
    (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 i) (e'' : r ≅ 𝟙 y) {ι : M.tensorUnit.unit ⟶ i}
    {χ : M.tensorObj x i ⟶ y} {l : y ⟶ x}
    (δ : M.tensorHom (𝟙 x) ι ≫ χ ≫ l ≅ M.tensorUnit.rApp x) :
    M.tensorHom p (𝟙 M.tensorUnit.unit) ◁ δ.hom ≫ (M.tensorUnit.rNat p).hom =
      (pasteNat (M.tensorNat (idNat p) (unitSquare (Iso.refl _) e' ι))
        (pasteNat (comparisonSquare e e' e'' χ) (unitSquare e'' e l))).hom ≫ δ.hom ▷ p := by
  simp only [comparisonSquare]
  rw [idNat_eq_unitSquare' e, tensorNat_unitSquare, tensor_rNat_eq_unitSquare e,
    pasteNat_unitSquare', pasteNat_unitSquare', whiskerLeft_unitSquare]

end Squares

section Naturality

variable {A : Type u'} [Bicategory.{w', v'} A] [HasOnlyIdentities A] {S : TensorAssociator A}
  (F : A ⥤ᵖ B) {x y z : A}

/-- The value of a 1-morphism of a set is an identity. -/
def mapIdIso (p : x ⟶ x) : F.map p ≅ 𝟙 (F.obj x) :=
  F.map₂Iso (eqToIso (hom_eq p (𝟙 x))) ≪≫ F.mapId x

theorem mapSquare_eq_unitSquare {a : x ⟶ y} {p : x ⟶ x} {q : y ⟶ y} (n : p ≫ a ≅ a ≫ q) :
    F.mapSquare n = unitSquare (mapIdIso F p) (mapIdIso F q) (F.map a) := by
  obtain rfl : n = unitSquare (eqToIso (hom_eq p (𝟙 x))) (eqToIso (hom_eq q (𝟙 y))) a :=
    Iso.ext (hom₂_eq _ _)
  exact map_unitSquare _ _ F a

variable {F} (χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F)

theorem tensorComparisonNat_eq_unitSquare (p : x ⟶ x) (q : y ⟶ y) :
    tensorComparisonNat χ p q = comparisonSquare (mapIdIso F p) (mapIdIso F q)
      (mapIdIso F (S.tensorHom p q)) (χ.app (x, y)) := by
  let e : (p ×ₘ q) ≅ 𝟙 (x, y) := Iso.prod (eqToIso (hom_eq p (𝟙 x))) (eqToIso (hom_eq q (𝟙 y)))
  refine (naturality_eq_unitSquare e χ).trans
    (congrArg₂ (fun s t => unitSquare s t _) (Iso.ext ?_) (Iso.ext ?_))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (M.tensor.map₂_comp _ _).symm)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((F.map₂_comp _ _).symm.trans
      (congrArg F.map₂ (hom₂_eq _ _))))

theorem assocCellNatural (ω : ∀ x y z, TensorComparison.AssocCell χ x y z) :
    TensorComparison.AssocCellNatural χ ω := by
  intro x y z x' y' z' f g h
  obtain rfl := eq_of_hom f
  obtain rfl := eq_of_hom g
  obtain rfl := eq_of_hom h
  rw [tensorComparisonNat_eq_unitSquare, tensorComparisonNat_eq_unitSquare,
    tensorComparisonNat_eq_unitSquare, tensorComparisonNat_eq_unitSquare, mapSquare_eq_unitSquare]
  exact assocCell_comparisonSquare _ _ _ _ _ _ _ (ω x y z)

variable {U : TensorUnit S} (ι : M.tensorUnit.unit ⟶ F.obj U.unit)

theorem unitComparison_eq_unitSquare :
    λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm =
      unitSquare (Iso.refl _) (mapIdIso F (𝟙 U.unit)) ι := by
  have h : mapIdIso F (𝟙 U.unit) = F.mapId U.unit :=
    Iso.ext ((congrArg (· ≫ _) (F.map₂_id _)).trans (Category.id_comp _))
  rw [h]
  ext
  simp [unitSquare_hom]

theorem leftUnitCellNatural (γ : ∀ x, TensorComparison.LeftUnitCell (U' := M.tensorUnit) χ ι x) :
    TensorComparison.LeftUnitCellNatural χ ι γ := by
  intro x x' f
  obtain rfl := eq_of_hom f
  rw [tensorComparisonNat_eq_unitSquare, mapSquare_eq_unitSquare, unitComparison_eq_unitSquare]
  exact leftUnitCell_comparisonSquare _ _ _ (γ x)

theorem rightUnitCellNatural (δ : ∀ x, TensorComparison.RightUnitCell (U' := M.tensorUnit) χ ι x) :
    TensorComparison.RightUnitCellNatural χ ι δ := by
  intro x x' f
  obtain rfl := eq_of_hom f
  rw [tensorComparisonNat_eq_unitSquare, mapSquare_eq_unitSquare, unitComparison_eq_unitSquare]
  exact rightUnitCell_comparisonSquare _ _ _ (δ x)

end Naturality

end StatementNotions
