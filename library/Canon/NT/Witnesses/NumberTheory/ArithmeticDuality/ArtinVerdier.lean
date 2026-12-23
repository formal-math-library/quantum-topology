import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

universe w' v u

open CategoryTheory AlgebraicGeometry Abelian

noncomputable section

namespace NT.Witnesses.NumberTheory.ArithmeticDuality.ArtinVerdier

/-- The abelian sheaf `G_m : V ↦ Γ(V, O_V)^×` on the big fppf site over `Spec ℤ`. -/
def gmSheaf : Sheaf (Scheme.fppfTopology.over (Spec (.of ℤ))) AddCommGrpCat.{0} :=
  ⟨yonedaAdditiveObj (GroupScheme.mu (Spec (.of ℤ)) 0),
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{0}) <|
      (isSheaf_iff_isSheaf_of_type _ _).2 <|
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (yoneda.obj (GroupScheme.mu (Spec (.of ℤ)) 0).X)⟩

/-- `G_m` on the big fppf site over `Spec ℤ`, with values in `AddCommGrpCat.{1}`. -/
def gmSheafULift : Sheaf (Scheme.fppfTopology.over (Spec (.of ℤ))) AddCommGrpCat.{1} :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{1}).obj gmSheaf

/-- Abelian sheaves on the big fppf site over `Spec ℤ` with values in `AddCommGrpCat.{1}` have
sheafification. -/
theorem hasSheafify_fppf_specZ :
    HasSheafify (Scheme.fppfTopology.over (Spec (.of ℤ))) AddCommGrpCat.{1} :=
  inferInstance

attribute [local instance] HasExt.standard in
/-- These sheaves have `Ext` groups in `Type 2`. -/
theorem hasExt_fppf_specZ :
    HasExt.{2} (Sheaf (Scheme.fppfTopology.over (Spec (.of ℤ))) AddCommGrpCat.{1}) :=
  inferInstance

/-- The presheaf of units `V ↦ Γ(V, O_V)^×` on the small étale site of `Spec ℤ`, additively. -/
def unitsPresheafEtale : (Spec (.of ℤ)).Etaleᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (Scheme.Etale.forget (Spec (.of ℤ)) ⋙ Over.forget _).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

/-- Its sections over `V` are the units of `Γ(V, O_V)`. -/
theorem unitsPresheafEtale_obj (V : (Spec (.of ℤ)).Etaleᵒᵖ) :
    unitsPresheafEtale.obj V = AddCommGrpCat.of (Additive (Γ(V.unop.left, ⊤))ˣ) :=
  rfl

/-- `G_m` on the small étale site of `Spec ℤ`: the sheafification of `V ↦ Γ(V, O_V)^×` (a sheaf
already, so this is `G_m` up to the unit of sheafification; that unit is not shown invertible). -/
def gmEtaleSheaf : Sheaf (Spec (.of ℤ)).smallEtaleTopology AddCommGrpCat.{0} :=
  (presheafToSheaf _ _).obj unitsPresheafEtale

/-- An injective resolution `G_m → I^•` on `(Spec ℤ)_et` (Grothendieck abelian, enough
injectives): the resolution Milne's `Hc^•(U, G_m)` is formed from. -/
def gmEtaleInjectiveResolution : InjectiveResolution gmEtaleSheaf :=
  injectiveResolution gmEtaleSheaf

/-- Abelian sheaves on `(Spec ℤ)_et` have `Ext` groups in `Type` (the carrier of the action). -/
theorem hasExt_etale_specZ :
    HasExt.{0} (Sheaf (Spec (.of ℤ)).smallEtaleTopology AddCommGrpCat.{0}) :=
  inferInstance

section Yoneda

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

variable (J) in
/-- Sheaf cohomology as a family of functors: `H^s(X, -) = Ext^s(ℤ, -)` for `s ≥ 0`, `0` for
`s < 0` (Milne's `H^s_c(X, -)` when `X = Spec 𝒪_K`, `K` totally imaginary). -/
def cohomologyFamily : ℤ → Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{w'}
  | Int.ofNat n =>
    extFunctorObj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))) n
  | Int.negSucc _ => (Functor.const _).obj (AddCommGrpCat.of PUnit)

/-- The Yoneda action `Ext^r(F, G_m) × H^s(X, F) → H^3(X, G_m)`, `(x, y) ↦ y ∘ x`. -/
def yonedaAction (Gm F : Sheaf J AddCommGrpCat.{v}) (r : ℕ) :
    (s : ℤ) → s + r = 3 →
      Ext F Gm r →+ (cohomologyFamily J s).obj F →+ (cohomologyFamily J 3).obj Gm
  | Int.ofNat n, h =>
    (Ext.bilinearComp _ F Gm n r 3 (by simp only [Int.ofNat_eq_natCast] at h; omega)).flip
  | Int.negSucc _, _ => 0

/-- In degree `0` the action of `f : F ⟶ G_m` is `H^3(f)`. -/
theorem yonedaAction_mk₀ (Gm F : Sheaf J AddCommGrpCat.{v}) (f : F ⟶ Gm)
    (y : (cohomologyFamily J 3).obj F) :
    yonedaAction Gm F 0 3 (by simp only [Nat.cast_zero, add_zero]) (Ext.mk₀ f) y =
      ((cohomologyFamily J 3).map f).hom y :=
  rfl

/-- The action is natural in `F`: `(x ∘ f) · y = x · H^s(f)(y)`. -/
theorem yonedaAction_comp_mk₀ (Gm : Sheaf J AddCommGrpCat.{v}) {F F' : Sheaf J AddCommGrpCat.{v}}
    (f : F' ⟶ F) (r : ℕ) (s : ℤ) (h : s + r = 3) (x : Ext F Gm r)
    (y : (cohomologyFamily J s).obj F') :
    yonedaAction Gm F' r s h ((Ext.mk₀ f).comp x (zero_add r)) y =
      yonedaAction Gm F r s h x (((cohomologyFamily J s).map f).hom y) := by
  cases s with
  | ofNat n => exact (Ext.comp_assoc (a := 3) _ _ _ (add_zero n) (zero_add r)
      (by simp only [Int.ofNat_eq_natCast] at h; omega)).symm
  | negSucc n => rfl

end Yoneda

/-- The Gaussian integers `ℤ[i] = 𝒪_{ℚ(i)}`, the ring of integers of a totally imaginary field. -/
abbrev gaussianRing : CommRingCat.{0} := .of GaussianInt

/-- The presheaf of units `V ↦ Γ(V, O_V)^×` on the small étale site of `Spec ℤ[i]`, additively. -/
def unitsPresheafEtaleGaussian : (Spec gaussianRing).Etaleᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (Scheme.Etale.forget (Spec gaussianRing) ⋙ Over.forget _).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

/-- `G_m` on the small étale site of `Spec ℤ[i]` (sheafification of the units presheaf). -/
def gmEtaleSheafGaussian : Sheaf (Spec gaussianRing).smallEtaleTopology AddCommGrpCat.{0} :=
  (presheafToSheaf _ _).obj unitsPresheafEtaleGaussian

/-- `H^s_c(X, -) = H^s(X_et, -)` for `X = Spec ℤ[i]`. -/
abbrev hcGaussian : ℤ → Sheaf (Spec gaussianRing).smallEtaleTopology AddCommGrpCat.{0} ⥤
    AddCommGrpCat.{0} :=
  cohomologyFamily.{0} _

/-- The Yoneda action `Ext^r(F, G_m) × H^s(X_et, F) → H^3(X_et, G_m)` on `X = Spec ℤ[i]` (its
two laws are `yonedaAction_mk₀`, `yonedaAction_comp_mk₀`). -/
def yonedaActionGaussian (F : Sheaf (Spec gaussianRing).smallEtaleTopology AddCommGrpCat.{0})
    (r : ℕ) (s : ℤ) (h : s + r = 3) :
    Ext F gmEtaleSheafGaussian r →+ (hcGaussian s).obj F →+
      (hcGaussian 3).obj gmEtaleSheafGaussian :=
  yonedaAction gmEtaleSheafGaussian F r s h

end NT.Witnesses.NumberTheory.ArithmeticDuality.ArtinVerdier
