import Canon.ClassicalLanglands.DeRhamFourier
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.GluedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleModules

/-!
# Line bundles under the D-modules of operators with poles

The operators with poles of order at most `n` along the zeros of a function `s` are induced from the
line bundle of the functions with such poles: its sections are pairs of functions on two affine
opens, the second being the first times `s ^ n` on the overlap.

## Main results

-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals
open Scheme.Modules (IsGenerator)

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

end ClassicalLanglands

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W₀ W₁ : X.left.Opens} [Smooth X.hom] [X.left.IsSeparated] (h₀ : IsAffineOpen W₀)
  (h₁ : IsAffineOpen W₁)

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
/-- Restriction of operators to the same open. -/
theorem bijective_resOperators {U V : X.left.Opens} (h : U ≤ V) (h' : V ≤ U) :
    Function.Bijective (resOperators (X := X) h) :=
  Function.bijective_iff_has_inverse.2 ⟨resOperators h',
    fun P => (ringRes_ringRes h h' P).trans (ringRes_self P),
    fun P => (ringRes_ringRes h' h P).trans (ringRes_self P)⟩

/-- A D-module that is on an affine open the one of operators has a generator there. -/
theorem exists_bijective_smul {W : X.left.Opens} (hW : IsAffineOpen W) {M : DModule X}
    (f : M ⟶ extendOperators hW) (hf : IsIso ((operatorSections W).map f)) :
    ∃ g : M.obj.val.obj (op W), f.hom.val.app (op W) g = (1 : OperatorsOn (W ⊓ W)) ∧
      Function.Bijective fun P : OperatorsOn W => P • g := by
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 hf
  obtain ⟨g, hg⟩ := hb.2 (1 : OperatorsOn (W ⊓ W))
  refine ⟨g, hg, (Function.Bijective.of_comp_iff' hb _).1 ?_⟩
  have e : (operatorSections W).map f ∘ (fun P : OperatorsOn W => P • g) =
      resOperators (inf_le_right : W ⊓ W ≤ W) := funext fun P => by
    refine (map_smul ((operatorSections W).map f).hom P g).trans ?_
    refine (congrArg (P • ·) hg).trans ?_
    exact mul_one (M := OperatorsOn (W ⊓ W)) _
  exact (congrArg Function.Bijective e).mpr
    (bijective_resOperators inf_le_right (le_inf le_rfl le_rfl))

/-- The generators of a glued module over the two opens differ by `σ` on the overlap. -/
theorem resHom_eq_smul_resHom {σ : OperatorsOn (W₀ ⊓ W₁)} (hσ : IsUnit σ)
    {g₀ : (glued h₀ h₁ σ).obj.val.obj (op W₀)} {g₁ : (glued h₀ h₁ σ).obj.val.obj (op W₁)}
    (hg₀ : (gluedFst h₀ h₁ σ).hom.val.app (op W₀) g₀ = (1 : OperatorsOn (W₀ ⊓ W₀)))
    (hg₁ : (gluedSnd h₀ h₁ σ).hom.val.app (op W₁) g₁ = (1 : OperatorsOn (W₁ ⊓ W₁))) :
    resHom (glued h₀ h₁ σ).obj (inf_le_left : W₀ ⊓ W₁ ≤ W₀) g₀ =
      σ • resHom (glued h₀ h₁ σ).obj inf_le_right g₁ := by
  let V := W₀ ⊓ W₁
  let x := resHom (glued h₀ h₁ σ).obj (inf_le_left : V ≤ W₀) g₀
  let y := resHom (glued h₀ h₁ σ).obj (inf_le_right : V ≤ W₁) g₁
  have hx : (gluedFst h₀ h₁ σ).hom.val.app (op V) x = (1 : OperatorsOn (W₀ ⊓ V)) :=
    (resHom_app _ _ g₀).trans ((congrArg (resHom (extendOperators h₀).obj _) hg₀).trans
      (map_one (resOperators (inf_le_inf_left W₀ inf_le_left))))
  have hy : (gluedSnd h₀ h₁ σ).hom.val.app (op V) y = (1 : OperatorsOn (W₁ ⊓ V)) :=
    (resHom_app _ _ g₁).trans ((congrArg (resHom (extendOperators h₁).obj _) hg₁).trans
      (map_one (resOperators (inf_le_inf_left W₁ inf_le_right))))
  let r₀ := resOperators (X := X) (inf_le_inf_right V inf_le_left : V ⊓ V ≤ W₀ ⊓ V)
  let r₁ := resOperators (X := X) (inf_le_inf_right V inf_le_right : V ⊓ V ≤ W₁ ⊓ V)
  let a : OperatorsOn (W₁ ⊓ V) := (gluedSnd h₀ h₁ σ).hom.val.app (op V) x
  have hw : r₀ 1 * resOperators inf_le_left σ = r₁ a * resOperators inf_le_left 1 :=
    (congrArg (r₀ · * resOperators inf_le_left σ) hx.symm).trans
      congr($((isPullback_glued h₀ h₁ σ).w).hom.val.app (op V) x)
  rw [map_one, one_mul, map_one, mul_one] at hw
  have hσy : (gluedSnd h₀ h₁ σ).hom.val.app (op V) (σ • y) =
      resOperators (inf_le_right : W₁ ⊓ V ≤ V) σ :=
    (map_smul ((gluedSnd h₀ h₁ σ).hom.val.app (op V)).hom σ y).trans
      ((congrArg (σ • ·) hy).trans (mul_one (M := OperatorsOn (W₁ ⊓ V)) _))
  refine ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_operatorSections_gluedSnd_of_le h₀ h₁
    (h₀.inf h₁) inf_le_right hσ)).1 ?_
  refine (bijective_resOperators (X := X) (inf_le_inf_right V inf_le_right)
    (le_inf inf_le_right inf_le_right)).1 ?_
  exact hw.symm.trans ((ringRes_ringRes _ _ σ).symm.trans (congrArg r₁ hσy.symm))

end SatakeTheory.CoarseFunctor
