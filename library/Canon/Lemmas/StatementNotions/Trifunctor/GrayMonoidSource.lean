/-
The axiom (HTA1) of a trifunctor, for a Gray monoid as its source.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.Lemmas.StatementNotions.Tricategory.DiscretePseudofunctor
import Canon.Lemmas.StatementNotions.Trifunctor.AlgebraicSource
import Canon.Lemmas.StatementNotions.Trifunctor.GraySource

/-!
# The axiom (HTA1) of a trifunctor, for a Gray monoid as its source

A Gray monoid is a Gray category with one object. A monoidal homomorphism from a Gray monoid to a
monoidal bicategory `M` is a trifunctor from this Gray category to `M`, with one object. The
associators and the pentagonator of a Gray monoid are identities.

* `StatementNotions.GrayMonoidSource.deloop`: a Gray monoid as a Gray category.
* `StatementNotions.GrayMonoidSource.hta1_iff`: the axiom (HTA1) of a monoidal homomorphism is that of
  the trifunctor.
-/

universe w₁ v₁ u₁ w v u u₀ u₂

open CategoryTheory Bicategory TensorComparison Supplements.CompositeCells
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.GrayMonoidSource

open AlgebraicSource

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]

section Cells

variable (M : MonoidalBicategory B) {x₁ x₂ x₃ x₄ x₁₂ x₂₃ x₃₄ x₁₂₃ x₂₃₄ x₁₂₃₄ : B}
  {χ₀₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂} {χ₀₁₃ : M.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  {χ₀₁₄ : M.tensorObj x₁ x₂₃₄ ⟶ x₁₂₃₄} {χ₀₂₃ : M.tensorObj x₁₂ x₃ ⟶ x₁₂₃}
  {χ₀₂₄ : M.tensorObj x₁₂ x₃₄ ⟶ x₁₂₃₄} {χ₀₃₄ : M.tensorObj x₁₂₃ x₄ ⟶ x₁₂₃₄}
  {χ₁₂₃ : M.tensorObj x₂ x₃ ⟶ x₂₃} {χ₁₂₄ : M.tensorObj x₂ x₃₄ ⟶ x₂₃₄}
  {χ₁₃₄ : M.tensorObj x₂₃ x₄ ⟶ x₂₃₄} {χ₂₃₄ : M.tensorObj x₃ x₄ ⟶ x₃₄}
  (ω₀₁₂₃ : M.assocApp x₁ x₂ x₃ ≫ M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃)
  (ω₀₁₂₄ : M.assocApp x₁ x₂ x₃₄ ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃₄) ≫ χ₀₂₄)
  (ω₀₁₃₄ : M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₃ (𝟙 x₄) ≫ χ₀₃₄)
  (ω₀₂₃₄ : M.assocApp x₁₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≅
    M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄)
  (ω₁₂₃₄ : M.assocApp x₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄ ≅
    M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄)

/-- The comparison of the two ways to tensor with an identity. -/
def idSquare {x y z : B} (χ : M.tensorObj x y ⟶ z) :
    M.tensorHom (𝟙 x) (𝟙 y) ≫ χ ≅ χ ≫ 𝟙 z :=
  whiskerRightIso (M.tensorIdIso x y) χ ≪≫ λ_ χ ≪≫ (ρ_ χ).symm

/-- The equation of the axiom (HTA1) does not change if identities are put in. -/
theorem strict_iff :
    assocLeft M (ω₀₁₂₃ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₃)).symm)
        (face₀₁₃₄ M (idSquare M χ₀₁₄) (ω₀₁₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm))
        (ω₁₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₁₃₄)).symm) =
      assocRight M (ω₀₁₂₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₄)).symm)
        (face₀₂₃₄ M (idSquare M χ₀₃₄) (λ_ (𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄))
          (ω₀₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm)) ↔
      assocLeft M ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = assocRight M ω₀₁₂₄ ω₀₂₃₄ := by
  refine Iff.trans ?_ (assocImageLeft_eq_iff M ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄)
  have h {x y z : B} (χ : M.tensorObj x y ⟶ z) : (idSquare M χ).inv =
      (ρ_ χ).hom ≫ (λ_ χ).inv ≫ (M.tensorIdIso x y).inv ▷ χ := Category.assoc _ _ _
  have hl := left_eq M (idSquare M χ₀₃₄) (idSquare M χ₀₁₄)
    (ω₀₁₂₃ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₃)).symm) (ω₀₁₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm)
    (ω₁₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₁₃₄)).symm)
  have hr := right_eq M (idSquare M χ₀₃₄) (λ_ (𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄))
    (ω₀₁₂₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₄)).symm) (ω₀₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm)
  rw [h, h] at hl
  refine Iff.trans ?_ (Eq.congr hl hr).symm
  rw [Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right]
  exact ⟨congrArg Iso.inv, fun h => Iso.ext_inv h⟩

end Cells

section Transport

variable (M : MonoidalBicategory B)
  {x₁ x₂ x₃ x₄ x₁₂ x₂₃ x₃₄ x₁₂₃ x₂₃₄ x₁₂₃₄ y₁₂₃ y₂₃₄ z₀ z₁ z₂ z₄ : B}
  {χ₀₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂} {χ₀₁₃ : M.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  {χ₀₁₄ : M.tensorObj x₁ x₂₃₄ ⟶ x₁₂₃₄} {ξ₀₁₄ : M.tensorObj x₁ y₂₃₄ ⟶ z₂}
  {χ₀₂₃ : M.tensorObj x₁₂ x₃ ⟶ y₁₂₃} {χ₀₂₄ : M.tensorObj x₁₂ x₃₄ ⟶ z₄}
  {χ₀₃₄ : M.tensorObj x₁₂₃ x₄ ⟶ z₁} {ξ₀₃₄ : M.tensorObj y₁₂₃ x₄ ⟶ z₀}
  {χ₁₂₃ : M.tensorObj x₂ x₃ ⟶ x₂₃} {χ₁₂₄ : M.tensorObj x₂ x₃₄ ⟶ x₂₃₄}
  {χ₁₃₄ : M.tensorObj x₂₃ x₄ ⟶ y₂₃₄} {χ₂₃₄ : M.tensorObj x₃ x₄ ⟶ x₃₄}
  {σ₁₂₃ : y₁₂₃ ⟶ x₁₂₃} {σ₂₃₄ : y₂₃₄ ⟶ x₂₃₄} {τ₁ : z₀ ⟶ z₁} {τ₂ : z₁ ⟶ z₂} {τ₃ : z₂ ⟶ x₁₂₃₄}
  {τ₄ : z₀ ⟶ z₄} {τ₅ : z₄ ⟶ x₁₂₃₄}
  (e₁ : M.tensorHom σ₁₂₃ (𝟙 x₄) ≫ χ₀₃₄ ≅ ξ₀₃₄ ≫ τ₁)
  (e₂ : M.tensorHom (𝟙 x₁) σ₂₃₄ ≫ χ₀₁₄ ≅ ξ₀₁₄ ≫ τ₃) (e₃ : τ₁ ≫ τ₂ ≫ τ₃ ≅ τ₄ ≫ τ₅)
  (μ₀₁₂₃ : M.assocApp x₁ x₂ x₃ ≫ M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃ ≫ σ₁₂₃)
  (μ₀₁₂₄ : M.assocApp x₁ x₂ x₃₄ ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃₄) ≫ χ₀₂₄ ≫ τ₅)
  (μ₀₁₃₄ : M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ ξ₀₁₄ ≅
    M.tensorHom χ₀₁₃ (𝟙 x₄) ≫ χ₀₃₄ ≫ τ₂)
  (μ₀₂₃₄ : M.assocApp x₁₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≅
    M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ ξ₀₃₄ ≫ τ₄)
  (μ₁₂₃₄ : M.assocApp x₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄ ≅
    M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄ ≫ σ₂₃₄)
  {ψ₀₂₃ : M.tensorObj x₁₂ x₃ ⟶ x₁₂₃} {ψ₀₂₄ : M.tensorObj x₁₂ x₃₄ ⟶ x₁₂₃₄}
  {ψ₀₃₄ : M.tensorObj x₁₂₃ x₄ ⟶ x₁₂₃₄} {ψ₁₃₄ : M.tensorObj x₂₃ x₄ ⟶ x₂₃₄}
  (ω₀₁₂₃ : M.assocApp x₁ x₂ x₃ ≫ M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ ψ₀₂₃)
  (ω₀₁₂₄ : M.assocApp x₁ x₂ x₃₄ ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃₄) ≫ ψ₀₂₄)
  (ω₀₁₃₄ : M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) ψ₁₃₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₃ (𝟙 x₄) ≫ ψ₀₃₄)
  (ω₀₂₃₄ : M.assocApp x₁₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ ψ₀₂₄ ≅
    M.tensorHom ψ₀₂₃ (𝟙 x₄) ≫ ψ₀₃₄)
  (ω₁₂₃₄ : M.assocApp x₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄ ≅
    M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ ψ₁₃₄)

theorem strict_iff_of_heq (h₁ : y₁₂₃ = x₁₂₃) (h₂ : y₂₃₄ = x₂₃₄) (k₀ : z₀ = x₁₂₃₄)
    (k₁ : z₁ = x₁₂₃₄) (k₂ : z₂ = x₁₂₃₄) (k₄ : z₄ = x₁₂₃₄) (c₀₂₃ : χ₀₂₃ ≍ ψ₀₂₃)
    (c₀₂₄ : χ₀₂₄ ≍ ψ₀₂₄) (c₀₃₄ : χ₀₃₄ ≍ ψ₀₃₄) (c₁₃₄ : χ₁₃₄ ≍ ψ₁₃₄) (d₀₃₄ : ξ₀₃₄ ≍ ψ₀₃₄)
    (d₀₁₄ : ξ₀₁₄ ≍ χ₀₁₄) (s₁ : σ₁₂₃ ≍ 𝟙 x₁₂₃) (s₂ : σ₂₃₄ ≍ 𝟙 x₂₃₄) (t₁ : τ₁ ≍ 𝟙 x₁₂₃₄)
    (t₂ : τ₂ ≍ 𝟙 x₁₂₃₄) (t₃ : τ₃ ≍ 𝟙 x₁₂₃₄) (t₄ : τ₄ ≍ 𝟙 x₁₂₃₄) (t₅ : τ₅ ≍ 𝟙 x₁₂₃₄)
    (he₁ : e₁ ≍ idSquare M ψ₀₃₄) (he₂ : e₂ ≍ idSquare M χ₀₁₄)
    (he₃ : e₃ ≍ λ_ (𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄))
    (m₀₁₂₃ : μ₀₁₂₃ ≍ ω₀₁₂₃ ≪≫ (whiskerLeftIso _ (ρ_ ψ₀₂₃)).symm)
    (m₀₁₂₄ : μ₀₁₂₄ ≍ ω₀₁₂₄ ≪≫ (whiskerLeftIso _ (ρ_ ψ₀₂₄)).symm)
    (m₀₁₃₄ : μ₀₁₃₄ ≍ ω₀₁₃₄ ≪≫ (whiskerLeftIso _ (ρ_ ψ₀₃₄)).symm)
    (m₀₂₃₄ : μ₀₂₃₄ ≍ ω₀₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ ψ₀₃₄)).symm)
    (m₁₂₃₄ : μ₁₂₃₄ ≍ ω₁₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ ψ₁₃₄)).symm) :
    assocLeft M μ₀₁₂₃ (face₀₁₃₄ M e₂ μ₀₁₃₄) μ₁₂₃₄ =
        assocRight M μ₀₁₂₄ (face₀₂₃₄ M e₁ e₃ μ₀₂₃₄) ↔
      assocLeft M ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = assocRight M ω₀₁₂₄ ω₀₂₃₄ := by
  subst h₁ h₂ k₀ k₁ k₂ k₄
  obtain rfl := eq_of_heq c₀₂₃
  obtain rfl := eq_of_heq c₀₂₄
  obtain rfl := eq_of_heq c₀₃₄
  obtain rfl := eq_of_heq c₁₃₄
  obtain rfl := eq_of_heq d₀₃₄
  obtain rfl := eq_of_heq d₀₁₄
  obtain rfl := eq_of_heq s₁
  obtain rfl := eq_of_heq s₂
  obtain rfl := eq_of_heq t₁
  obtain rfl := eq_of_heq t₂
  obtain rfl := eq_of_heq t₃
  obtain rfl := eq_of_heq t₄
  obtain rfl := eq_of_heq t₅
  obtain rfl := eq_of_heq he₁
  obtain rfl := eq_of_heq he₂
  obtain rfl := eq_of_heq he₃
  obtain rfl := eq_of_heq m₀₁₂₃
  obtain rfl := eq_of_heq m₀₁₂₄
  obtain rfl := eq_of_heq m₀₁₃₄
  obtain rfl := eq_of_heq m₀₂₃₄
  obtain rfl := eq_of_heq m₁₂₃₄
  exact strict_iff M ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄

end Transport

section Identities

variable (M : MonoidalBicategory B)

theorem naturality_heq {x y z : B} (χ : M.tensorObj x y ⟶ z) {m₁ : x ⟶ x} {m₂ : y ⟶ y} {n : z ⟶ z}
    (e₁ : m₁ = 𝟙 x) (e₂ : m₂ = 𝟙 y) (e₃ : n = 𝟙 z) (N : M.tensorHom m₁ m₂ ≫ χ ≅ χ ≫ n)
    (hN : N.hom ≫ χ ◁ eqToHom e₃ = (M.tensor.map₂ (eqToHom e₁ ×ₘ eqToHom e₂) ≫
      (M.tensorIdIso x y).hom) ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv) : N ≍ idSquare M χ := by
  subst e₁ e₂ e₃
  refine heq_of_eq (Iso.ext ?_)
  have h : M.tensor.map₂ (eqToHom (rfl : 𝟙 x = 𝟙 x) ×ₘ eqToHom (rfl : 𝟙 y = 𝟙 y)) =
      𝟙 (M.tensorHom (𝟙 x) (𝟙 y)) := M.tensor.map₂_id _
  rw [h] at hN
  simpa [idSquare] using hN

variable [Bicategory.Strict A] {S : MonoidalBicategory A} {M}
  (hS : IsGrayMonoid S.toTensorAssociator S.pentagonator S.twoUnitors) {F : A ⥤ᵖ B}
  (hF : ∀ x, ∃ e : F.map (𝟙 x) = 𝟙 (F.obj x), F.mapId x = eqToIso e)
  (χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F)

omit [Bicategory.Strict A] in
include hF in
theorem map_heq {P Q R : A} (h : P = Q) {u : P ⟶ Q} (hu : u = eqToHom h) (k : Q = R) :
    F.map u ≍ 𝟙 (F.obj R) := by
  subst h hu k
  exact heq_of_eq (hF P).1

include hS in
theorem tensorHom_eqToHom_left {P Q : A} (h : P = Q) (W : A) :
    S.tensorHom (eqToHom h) (𝟙 W) = eqToHom (congrArg (S.tensorObj · W) h) := by
  subst h
  exact (hS.isCubical.1 (P, W)).1

include hS in
theorem tensorHom_eqToHom_right {P Q : A} (h : P = Q) (W : A) :
    S.tensorHom (𝟙 W) (eqToHom h) = eqToHom (congrArg (S.tensorObj W) h) := by
  subst h
  exact (hS.isCubical.1 (W, P)).1

include hS hF in
theorem χNat_heq (P W : A) : χNat χ (𝟙 P) (𝟙 W) ≍ idSquare M (χApp χ P W) := by
  obtain ⟨e₁, h₁⟩ := hF P
  obtain ⟨e₂, h₂⟩ := hF W
  obtain ⟨e₃, h₃⟩ := hF (S.tensorObj P W)
  obtain ⟨e₄, h₄⟩ := hS.isCubical.1 (P, W)
  refine naturality_heq M (χApp χ P W) e₁ e₂ ((congrArg F.map e₄).trans e₃) _ ?_
  have h := χ.naturality_id (P, W)
  have h₅ : ((S.tensor.comp F).mapId (P, W)).hom = eqToHom ((congrArg F.map e₄).trans e₃) := by
    change F.map₂ (S.tensor.mapId (P, W)).hom ≫ (F.mapId (S.tensorObj P W)).hom = _
    rw [h₃, h₄]
    exact (congrArg (· ≫ eqToHom e₃) (eqToHom_map (F.mapFunctor _ _) e₄)).trans (eqToHom_trans _ _)
  have h₆ : (((F.prod F).comp M.tensor).mapId (P, W)).hom =
      M.tensor.map₂ (eqToHom e₁ ×ₘ eqToHom e₂) ≫ (M.tensorIdIso (F.obj P) (F.obj W)).hom := by
    have h₇ : ((F.prod F).mapId (P, W)).hom = (eqToHom e₁ ×ₘ eqToHom e₂) :=
      Prod.ext (congrArg Iso.hom h₁) (congrArg Iso.hom h₂)
    exact congrArg (fun t => M.tensor.map₂ t ≫ (M.tensorIdIso (F.obj P) (F.obj W)).hom) h₇
  rw [h₅, h₆] at h
  exact h

omit [Bicategory.Strict A] in
theorem whiskerRight_tensorHomIso_heq {x y z : B} {m₁ : x ⟶ x} {m₂ : y ⟶ y} (e₁ : m₁ = 𝟙 x)
    (e₂ : m₂ = 𝟙 y) {χ t : M.tensorObj x y ⟶ z} (N : M.tensorHom m₁ m₂ ≫ χ ≅ t) :
    whiskerRightIso (M.tensorHomIso (Iso.refl m₁) (eqToIso e₂).symm) χ ≪≫ N ≍ N ∧
      whiskerRightIso (M.tensorHomIso (eqToIso e₁).symm (Iso.refl m₂)) χ ≪≫ N ≍ N := by
  subst e₁ e₂
  have h : M.tensorHomIso (Iso.refl (𝟙 x)) (Iso.refl (𝟙 y)) = Iso.refl _ :=
    Iso.ext (M.tensor.map₂_id _)
  have h' : whiskerRightIso (M.tensorHomIso (Iso.refl (𝟙 x)) (Iso.refl (𝟙 y))) χ ≪≫ N = N := by
    rw [h]
    ext
    simp
  exact ⟨heq_of_eq h', heq_of_eq h'⟩

include hS hF in
theorem natTensorId_heq {P Q W R : A} (h : P = Q) {u : P ⟶ Q} (hu : u = eqToHom h)
    (k : S.tensorObj Q W = R) {ψ : M.tensorObj (F.obj Q) (F.obj W) ⟶ F.obj R}
    (hψ : χApp χ Q W ≍ ψ) : natTensorId χ u W ≍ idSquare M ψ := by
  subst h hu k
  obtain rfl := eq_of_heq hψ
  obtain ⟨e₁, h₁⟩ := hF P
  obtain ⟨e₂, h₂⟩ := hF W
  refine HEq.trans ?_ (χNat_heq hS hF χ P W)
  unfold natTensorId
  rw [h₂]
  exact (whiskerRight_tensorHomIso_heq e₁ e₂ (χNat χ (𝟙 P) (𝟙 W))).1

include hS hF in
theorem natIdTensor_heq {P Q W R : A} (h : P = Q) {u : P ⟶ Q} (hu : u = eqToHom h)
    (k : S.tensorObj W Q = R) {ψ : M.tensorObj (F.obj W) (F.obj Q) ⟶ F.obj R}
    (hψ : χApp χ W Q ≍ ψ) : natIdTensor χ W u ≍ idSquare M ψ := by
  subst h hu k
  obtain rfl := eq_of_heq hψ
  obtain ⟨e₁, h₁⟩ := hF P
  obtain ⟨e₂, h₂⟩ := hF W
  refine HEq.trans ?_ (χNat_heq hS hF χ W P)
  unfold natIdTensor
  rw [h₂]
  exact (whiskerRight_tensorHomIso_heq e₂ e₁ (χNat χ (𝟙 W) (𝟙 P))).2

omit [Bicategory.Strict A] in
theorem unitor_heq {x : B} {m : x ⟶ x} (e : m = 𝟙 x) (N : m ≫ m ≫ m ≅ m ≫ m)
    (hN : N.hom = eqToHom e ▷ (m ≫ m) ≫ (λ_ (m ≫ m)).hom) : N ≍ λ_ (𝟙 x ≫ 𝟙 x) := by
  subst e
  exact heq_of_eq (Iso.ext (by simpa using hN))

include hF in
theorem pentagon_heq {P₀ P₁ P₂ P₃ P₄ R : A} {u₁ : P₀ ⟶ P₁} {u₂ : P₁ ⟶ P₂} {u₃ : P₂ ⟶ P₃}
    {u₄ : P₀ ⟶ P₄} {u₅ : P₄ ⟶ P₃} (h₁ : P₀ = P₁) (h₂ : P₁ = P₂) (h₃ : P₂ = P₃) (h₄ : P₀ = P₄)
    (h₅ : P₄ = P₃) (hu₁ : u₁ = eqToHom h₁) (hu₂ : u₂ = eqToHom h₂) (hu₃ : u₃ = eqToHom h₃)
    (hu₄ : u₄ = eqToHom h₄) (hu₅ : u₅ = eqToHom h₅) (π : u₁ ≫ u₂ ≫ u₃ ≅ u₄ ≫ u₅)
    (hπ : ∃ e, π = eqToIso e) (k : P₃ = R) :
    (F.mapComp₃ u₁ u₂ u₃).symm ≪≫ F.map₂Iso π ≪≫ F.mapComp u₄ u₅ ≍
      λ_ (𝟙 (F.obj R) ≫ 𝟙 (F.obj R)) := by
  subst h₁ h₂ h₃ h₄ k
  obtain rfl : u₁ = 𝟙 _ := hu₁
  obtain rfl : u₂ = 𝟙 _ := hu₂
  obtain rfl : u₃ = 𝟙 _ := hu₃
  obtain rfl : u₄ = 𝟙 _ := hu₄
  obtain rfl : u₅ = 𝟙 _ := hu₅
  obtain ⟨e, rfl⟩ := hπ
  obtain ⟨e₁, h₁⟩ := hF P₀
  refine unitor_heq e₁ _ ?_
  have hl : eqToIso e = λ_ (𝟙 P₀ ≫ 𝟙 P₀) := (Strict.leftUnitor_eqToIso _).symm
  have hm : eqToHom e₁ = (F.mapId P₀).hom := congrArg Iso.hom h₁.symm
  rw [hl, hm]
  have h₂ : (F.map₂Iso (λ_ (𝟙 P₀ ≫ 𝟙 P₀))).hom = (F.mapComp (𝟙 P₀) (𝟙 P₀ ≫ 𝟙 P₀)).hom ≫
      (F.mapId P₀).hom ▷ F.map (𝟙 P₀ ≫ 𝟙 P₀) ≫ (λ_ (F.map (𝟙 P₀ ≫ 𝟙 P₀))).hom :=
    F.map₂_left_unitor _
  simp only [Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_inv, h₂, Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc]
  simp

end Identities

section Deloop

variable [Bicategory.Strict A]

theorem eq_of_conj {C : Type*} [Category C] {X Y X' Y' : C} (p : X' = X) (q : Y = Y') {a b : X ⟶ Y}
    (h : eqToHom p ≫ a ≫ eqToHom q = eqToHom p ≫ b ≫ eqToHom q) : a = b := by
  subst p q
  simpa using h

/-- Pseudofunctors are equal if there is a transformation between them that consists of
identities. -/
theorem eq_of_eqToHom {F G : B ⥤ᵖ A} (θ : F ⟶ G) (h : ∀ x, F.obj x = G.obj x)
    (happ : ∀ x, θ.app x = eqToHom (h x))
    (hnat : ∀ {x y : B} (f : x ⟶ y), ∃ e, θ.naturality f = eqToIso e) : F = G := by
  obtain ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, FI, FC, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, GI, GC, _, _, _, _, _⟩ := G
  obtain ⟨app, nat, nn, nid, nc⟩ := θ
  obtain rfl : Fo = Go := funext h
  obtain rfl : app = fun x => 𝟙 _ := funext happ
  obtain rfl : @Fm = @Gm := by
    funext x y f
    obtain ⟨e, -⟩ := hnat f
    exact (Strict.comp_id _).symm.trans (e.trans (Strict.id_comp _))
  have hn {x y : B} (f : x ⟶ y) : (nat f).hom =
      eqToHom ((Strict.comp_id (Fm f)).trans (Strict.id_comp (Fm f)).symm) := by
    obtain ⟨e, he⟩ := hnat f
    exact congrArg Iso.hom he
  obtain rfl : @Fm₂ = @Gm₂ := by
    funext x y f g η
    have h₁ := nn η
    change Fm₂ η ▷ 𝟙 _ ≫ (nat g).hom = (nat f).hom ≫ 𝟙 _ ◁ Gm₂ η at h₁
    rw [hn, hn] at h₁
    simp only [whiskerRight_id, id_whiskerLeft, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc] at h₁
    exact eq_of_conj _ _ h₁
  obtain rfl : FI = GI := by
    funext x
    have h₁ := nid x
    change (nat (𝟙 x)).hom ≫ 𝟙 _ ◁ (GI x).hom =
      (FI x).hom ▷ 𝟙 _ ≫ (λ_ (𝟙 _)).hom ≫ (ρ_ (𝟙 _)).inv at h₁
    rw [hn] at h₁
    simp only [whiskerRight_id, id_whiskerLeft, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc] at h₁
    exact Iso.ext (eq_of_conj _ _ h₁.symm)
  obtain rfl : @FC = @GC := by
    funext x y z f g
    have h₁ := nc f g
    change (nat (f ≫ g)).hom ≫ 𝟙 _ ◁ (GC f g).hom = (FC f g).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
      Fm f ◁ (nat g).hom ≫ (α_ _ _ _).inv ≫ (nat f).hom ▷ Fm g ≫ (α_ _ _ _).hom at h₁
    rw [hn, hn, hn] at h₁
    simp only [whiskerRight_id, id_whiskerLeft, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc, whiskerLeft_eqToHom,
      eqToHom_whiskerRight] at h₁
    exact Iso.ext (eq_of_conj _ _ h₁.symm)
  rfl

variable (S : MonoidalBicategory A)
  (hS : IsGrayMonoid S.toTensorAssociator S.pentagonator S.twoUnitors)

/-- A Gray monoid as a Gray category with one object. -/
@[simps]
def deloop : GrayCategory.{w₁, v₁, u₁, u₀} where
  Obj := PUnit
  Hom _ _ := A
  id _ := S.tensorUnit.unit
  comp _ _ _ := S.tensor
  comp_isCubical _ _ _ := hS.isCubical
  id_comp _ _ := eq_of_eqToHom S.tensorUnit.leftUnitor.hom hS.tensorObj_unit_left hS.lApp hS.lNat
  comp_id _ _ := eq_of_eqToHom S.tensorUnit.rightUnitor.hom hS.tensorObj_unit_right hS.rApp hS.rNat
  assoc _ _ _ _ := eq_of_eqToHom S.associator.hom (fun x => hS.tensorObj_assoc x.1.1 x.1.2 x.2)
    (fun x => hS.assocApp x.1.1 x.1.2 x.2) fun f => hS.assocNat f.1.1 f.1.2 f.2

end Deloop

section Homomorphism

/-- Composition with an identity. -/
def strictIso {x y t : B} (h : y = x) {σ : y ⟶ x} (hσ : σ ≍ 𝟙 x) {c : t ⟶ y} {ψ : t ⟶ x}
    (hψ : c ≍ ψ) : c ≫ σ ≅ ψ := by
  subst h
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hψ
  exact ρ_ c

theorem heq_strictIso {x y t r : B} (h : y = x) {σ : y ⟶ x} (hσ : σ ≍ 𝟙 x) {c : t ⟶ y} {ψ : t ⟶ x}
    (hψ : c ≍ ψ) {a : r ⟶ t} {l : r ⟶ x} (μ : l ≅ a ≫ c ≫ σ) :
    μ ≍ (μ ≪≫ whiskerLeftIso a (strictIso h hσ hψ)) ≪≫ (whiskerLeftIso a (ρ_ ψ)).symm := by
  subst h
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hψ
  refine heq_of_eq ?_
  rw [Iso.trans_assoc]
  exact ((congrArg (μ ≪≫ ·) (Iso.self_symm_id _)).trans (Iso.trans_refl μ)).symm

variable [Bicategory.Strict A] {S : MonoidalBicategory A} {M : MonoidalBicategory B}
  (hS : IsGrayMonoid S.toTensorAssociator S.pentagonator S.twoUnitors) {F : A ⥤ᵖ B}
  (hF : ∀ x, ∃ e : F.map (𝟙 x) = 𝟙 (F.obj x), F.mapId x = eqToIso e) {ι : Type u₂}
  (p : (indiscreteTricategory ι M).Obj)
  (χ : Bicategory.Equivalence ((F.prod F).comp M.tensor) (S.tensor.comp F))
  (i : Bicategory.Equivalence M.tensorUnit.unit (F.obj S.tensorUnit.unit))

/-- The data of a trifunctor that are given by those of a monoidal homomorphism. -/
def data : GrayTrifunctorData (deloop.{w₁, v₁, u₁, u₀} S hS) (indiscreteTricategory ι M) where
  obj _ := p
  map _ _ := F
  χ _ _ _ := χ
  ι _ := equivalenceOfSet fun _ => i

variable (ω : ∀ X Y Z, TensorComparison.AssocCell χ.hom X Y Z)

variable {χ} in
/-- The component of `χ` at two objects with the tensor product `q`. -/
def strictApp (θ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F) {f g q : A}
    (e : S.tensorObj f g = q) : M.tensorObj (F.obj f) (F.obj g) ⟶ F.obj q :=
  e ▸ χApp θ f g

omit [Bicategory.Strict A] in
theorem strictApp_heq (θ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F) {f g q : A}
    (e : S.tensorObj f g = q) : χApp θ f g ≍ strictApp θ e := by
  subst e
  rfl

/-- The cell `ω` of a monoidal homomorphism as one of a trifunctor. -/
def cell {f g h fg gh q : A} (e₁ : S.tensorObj f g = fg) (e₂ : S.tensorObj fg h = q)
    (e₃ : S.tensorObj g h = gh) (e₄ : S.tensorObj f gh = q) :
    M.assocApp (F.obj f) (F.obj g) (F.obj h) ≫
        M.tensorHom (𝟙 (F.obj f)) (strictApp χ.hom e₃) ≫ strictApp χ.hom e₄ ≅
      M.tensorHom (strictApp χ.hom e₁) (𝟙 (F.obj h)) ≫ strictApp χ.hom e₂ := by
  subst e₁ e₃ e₄
  exact ωFig χ.hom ω f g h ≪≫ whiskerLeftIso _ (strictIso (congrArg F.obj e₂)
    (map_heq hF e₂ (hS.assocApp f g h) rfl) (strictApp_heq χ.hom e₂))

theorem cell_heq {f g h fg gh q : A} (e₁ : S.tensorObj f g = fg) (e₂ : S.tensorObj fg h = q)
    (e₃ : S.tensorObj g h = gh) (e₄ : S.tensorObj f gh = q) :
    ωFig χ.hom ω f g h ≍ cell hS hF χ ω e₁ e₂ e₃ e₄ ≪≫ (whiskerLeftIso _ (ρ_ _)).symm := by
  subst e₁ e₃ e₄
  exact heq_strictIso _ _ _ _

variable (γ : ∀ X, LeftUnitCell χ.hom i.hom X) (δ : ∀ X, RightUnitCell χ.hom i.hom X)

/-- The cell `γ` of a monoidal homomorphism as one of a trifunctor. -/
def leftCell {f : A} (e : S.tensorObj S.tensorUnit.unit f = f) :
    M.tensorHom i.hom (𝟙 (F.obj f)) ≫ strictApp χ.hom e ≅ M.tensorUnit.lApp (F.obj f) :=
  (whiskerLeftIso _ (strictIso (congrArg F.obj e) (map_heq hF e (hS.lApp f) rfl)
    (strictApp_heq χ.hom e))).symm ≪≫ (γ f).symm

/-- The cell `δ` of a monoidal homomorphism as one of a trifunctor. -/
def rightCell {f : A} (e : S.tensorObj f S.tensorUnit.unit = f) :
    M.tensorHom (𝟙 (F.obj f)) i.hom ≫ strictApp χ.hom e ≅ M.tensorUnit.rApp (F.obj f) :=
  (whiskerLeftIso _ (strictIso (congrArg F.obj e) (map_heq hF e (hS.rApp f) rfl)
    (strictApp_heq χ.hom e))).symm ≪≫ δ f

/-- The cells of a trifunctor that are given by those of a monoidal homomorphism. -/
def cells : GrayTrifunctorCells (data.{w₁, v₁, u₁, w, v, u, u₀} hS p χ i) where
  ω e₁ e₂ e₃ e₄ := cell hS hF χ ω e₁ e₂ e₃ e₄
  γ e₁ e₂ := by
    subst e₁
    exact leftCell hS hF χ i γ e₂
  δ e₁ e₂ := by
    subst e₁
    exact rightCell hS hF χ i δ e₂

/-- The equation of the axiom (HTA1) at four objects of the Gray monoid, with and without the images
of the associators. -/
theorem equation_iff (X Y Z W : A) (e₄ : S.tensorObj (S.tensorObj X Y) Z =
      S.tensorObj X (S.tensorObj Y Z))
    (e₆ : S.tensorObj (S.tensorObj Y Z) W = S.tensorObj Y (S.tensorObj Z W))
    (e₈ : S.tensorObj (S.tensorObj X (S.tensorObj Y Z)) W =
      S.tensorObj X (S.tensorObj Y (S.tensorObj Z W)))
    (e₉ : S.tensorObj (S.tensorObj X Y) (S.tensorObj Z W) =
      S.tensorObj X (S.tensorObj Y (S.tensorObj Z W))) :
    assocLeft M (ωFig χ.hom ω X Y Z)
        (face₀₁₃₄ M (natIdTensor χ.hom X (S.assocApp Y Z W)) (ωFig χ.hom ω X (S.tensorObj Y Z) W))
        (ωFig χ.hom ω Y Z W) =
      assocRight M (ωFig χ.hom ω X Y (S.tensorObj Z W))
        (face₀₂₃₄ M (natTensorId χ.hom (S.assocApp X Y Z) W)
          ((F.mapComp₃ _ _ _).symm ≪≫ F.map₂Iso (S.pentagonator.app X Y Z W) ≪≫ F.mapComp _ _)
          (ωFig χ.hom ω (S.tensorObj X Y) Z W)) ↔
      assocLeft M (cell hS hF χ ω rfl e₄ rfl rfl) (cell hS hF χ ω rfl e₈ e₆ rfl)
          (cell hS hF χ ω rfl e₆ rfl rfl) =
        assocRight M (cell hS hF χ ω rfl e₉ rfl rfl) (cell hS hF χ ω e₄ e₈ rfl e₉) := by
  have hχ {Q Q' : A} (h : Q = Q') : χApp χ.hom Q W ≍ χApp χ.hom Q' W := by
    subst h
    rfl
  have hχ' {Q Q' : A} (h : Q = Q') : χApp χ.hom X Q ≍ χApp χ.hom X Q' := by
    subst h
    rfl
  have a₁ : S.tensorHom (S.assocApp X Y Z) (𝟙 W) =
      eqToHom (congrArg (S.tensorObj · W) (hS.tensorObj_assoc X Y Z)) := by
    rw [hS.assocApp]
    exact tensorHom_eqToHom_left hS _ W
  have a₂ : S.tensorHom (𝟙 X) (S.assocApp Y Z W) =
      eqToHom (congrArg (S.tensorObj X) (hS.tensorObj_assoc Y Z W)) := by
    rw [hS.assocApp]
    exact tensorHom_eqToHom_right hS _ X
  exact strict_iff_of_heq M _ _ _ _ _ _ _ _ _ _ _ _ _ (congrArg F.obj e₄) (congrArg F.obj e₆)
    (congrArg F.obj ((congrArg (S.tensorObj · W) e₄).trans e₈)) (congrArg F.obj e₈)
    (congrArg (fun Q => F.obj (S.tensorObj X Q)) e₆) (congrArg F.obj e₉)
    (strictApp_heq χ.hom e₄) (strictApp_heq χ.hom e₉) (strictApp_heq χ.hom e₈)
    (strictApp_heq χ.hom e₆) ((hχ e₄).trans (strictApp_heq χ.hom e₈)) (hχ' e₆)
    (map_heq hF e₄ (hS.assocApp X Y Z) rfl) (map_heq hF e₆ (hS.assocApp Y Z W) rfl)
    (map_heq hF _ a₁ e₈) (map_heq hF _ (hS.assocApp X (S.tensorObj Y Z) W)
      (congrArg (S.tensorObj X) e₆)) (map_heq hF _ a₂ rfl)
    (map_heq hF _ (hS.assocApp (S.tensorObj X Y) Z W) e₉)
    (map_heq hF _ (hS.assocApp X Y (S.tensorObj Z W)) rfl)
    (natTensorId_heq hS hF χ.hom e₄ (hS.assocApp X Y Z) e₈ (strictApp_heq χ.hom e₈))
    (natIdTensor_heq hS hF χ.hom e₆ (hS.assocApp Y Z W) rfl HEq.rfl)
    (pentagon_heq hF _ _ _ _ _ a₁ (hS.assocApp X (S.tensorObj Y Z) W) a₂
      (hS.assocApp (S.tensorObj X Y) Z W) (hS.assocApp X Y (S.tensorObj Z W)) _
      (hS.pentagonator X Y Z W) rfl)
    (cell_heq hS hF χ ω rfl e₄ rfl rfl) (cell_heq hS hF χ ω rfl e₉ rfl rfl)
    (cell_heq hS hF χ ω rfl e₈ e₆ rfl) (cell_heq hS hF χ ω e₄ e₈ rfl e₉)
    (cell_heq hS hF χ ω rfl e₆ rfl rfl)

/-- The axiom (HTA1) of a monoidal homomorphism, for the cells of the trifunctor. -/
theorem hta1_cells_iff : TensorComparison.HTA1 χ.hom ω S.pentagonator M.pentagonator ↔
    (cells.{w₁, v₁, u₁, w, v, u, u₀} hS hF p χ i ω γ δ).HTA1 := by
  refine (AlgebraicSource.hta1_iff χ.hom ω p).trans ⟨?_, ?_⟩
  · intro H a b c d e f g h k fg gh hk fgh ghk q e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
    subst e₁ e₂ e₃ e₅ e₇ e₁₀
    refine Eq.trans ?_ (congrArg (Trifunctor.hta1Right _ _) (Trifunctor.mapAut_refl F _)).symm
    refine (StatementNotions.hta1_iff M p _ _ _ _ _).2 ?_
    exact (equation_iff hS hF χ ω f g h k e₄ e₆ e₈ e₉).1
      ((StatementNotions.hta1_iff M p _ _ _ _ _).1 (H f g h k))
  · intro H X Y Z W
    refine (StatementNotions.hta1_iff M p _ _ _ _ _).2 ?_
    have e₄ := hS.tensorObj_assoc X Y Z
    have e₆ := hS.tensorObj_assoc Y Z W
    have e₉ := hS.tensorObj_assoc X Y (S.tensorObj Z W)
    have e₈ := (hS.tensorObj_assoc X (S.tensorObj Y Z) W).trans (congrArg (S.tensorObj X) e₆)
    refine (equation_iff hS hF χ ω X Y Z W e₄ e₆ e₈ e₉).2 ?_
    refine (StatementNotions.hta1_iff M p _ _ _ _ _).1 ?_
    refine Eq.trans ?_ (congrArg (Trifunctor.hta1Right _ _) (Trifunctor.mapAut_refl F _))
    exact @H PUnit.unit PUnit.unit PUnit.unit PUnit.unit PUnit.unit X Y Z W _ _ _ _ _ _
      rfl rfl rfl e₄ rfl e₆ rfl e₈ e₉ rfl

/-- **The axiom (HTA1) of a monoidal homomorphism is that of a trifunctor**, for a Gray monoid as
its source: it is the axiom for the trifunctor on the Gray category with one object. -/
theorem hta1_iff : TensorComparison.HTA1 χ.hom ω S.pentagonator M.pentagonator ↔
    Trifunctor.HTA1 GrayNerve.isSegal_diagram (data.{w₁, v₁, u₁, w, v, u, u₀} hS p χ i).segalHom
      (data hS p χ i).segalχ (cells hS hF p χ i ω γ δ).segalω :=
  (hta1_cells_iff hS hF p χ i ω γ δ).trans (cells hS hF p χ i ω γ δ).hta1_iff.symm

end Homomorphism

end StatementNotions.GrayMonoidSource
