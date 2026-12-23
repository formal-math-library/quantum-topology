import Canon.Lemmas.MainEquivalence.Covectors.Basic
import Canon.Lemmas.MainEquivalence.Covectors.DeformationClasses
import Canon.Lemmas.MainEquivalence.Reduction.SmoothBundle

/-!
# Covectors of the stack of bundles are linear forms on vertical derivations

Over two charts of the curve a covector of the stack of bundles is given by a linear form on the
vertical derivations over the overlap: its value on a tangent vector of a family is the value on the
Kodaira–Spencer class.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.Restriction.exists_adjointForm`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry RightComodule TrivSqZeroExt
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry (tangentVectors)
open DerivedGeometry.ClassicalPrestack (Covector)

namespace SatakeTheory.CoarseFunctor.Presentation.Restriction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {μ : H →ₗ[k] k}
  {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- The values of a covector on the tangent vectors with one class agree. -/
theorem exists_toFun_eq (hμ : IsNormalizedIntegral μ) (B : Restriction C b)
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) b)
    (κ : B.family.P.vertical) :
    ∃ c, ∀ ⦃w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))⦄ (W : Restriction C w)
      (g : w ⟶ b) (D : tangentVectors g.map.hom), IsLiftDifference (W.hom B g) D.1 κ →
        ξ.toFun g D = c := by
  obtain ⟨E, q, hq⟩ := exists_deformation κ
  obtain ⟨t, T, rfl⟩ := exists_restriction_family_eq C E
  obtain ⟨p, rfl⟩ := T.exists_hom_eq B (f := CommAlgCat.ofHom (fstHom k _ _)) q
  let t' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k (DualNumber b.algebra), t⟩
  let p' : t' ⟶ b := ⟨CommAlgCat.ofHom (fstHom k _ _), p⟩
  let D' : tangentVectors p'.map.hom := ⟨_, hq.leibniz⟩
  refine ⟨ξ.toFun p' D', fun w W g D hD ↦ ?_⟩
  obtain ⟨x, φ, hx, hφ⟩ := hq.exists_hom hμ hD
  obtain ⟨m, rfl⟩ := W.exists_hom_eq T (f := CommAlgCat.ofHom x) φ
  let m' : w ⟶ t' := ⟨CommAlgCat.ofHom x, m⟩
  obtain rfl : m' ≫ p' = g := W.eq_of_maps_eq B
    (CommAlgCat.hom_ext (AlgHom.ext fun a ↦ (congrArg TrivSqZeroExt.fst (hx a)).trans (by simp)))
    ((congrArg Hom.maps (W.hom_comp T B m' p')).trans hφ)
  refine Eq.trans ?_ (ξ.map_comp m' p' D')
  refine congrArg (ξ.toFun (m' ≫ p')) (Subtype.ext (LinearMap.ext fun a ↦ ?_))
  exact ((congrArg TrivSqZeroExt.snd (hx a)).trans (by simp)).symm

/-- **Covectors of the stack of bundles** are given by linear forms on the vertical derivations over
the overlap of the charts. -/
theorem exists_adjointForm (hμ : IsNormalizedIntegral μ) (B : Restriction C b)
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) b) :
    ∃ l : B.family.AdjointForm, ∀ ⦃w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))⦄
      (W : Restriction C w) (g : w ⟶ b) (D : tangentVectors g.map.hom) (κ : B.family.P.vertical),
      IsLiftDifference (W.hom B g) D.1 κ → ξ.toFun g D = l.toFun κ := by
  choose l hl using fun κ ↦ B.exists_toFun_eq hμ ξ κ
  obtain ⟨l', hl'⟩ := TwoChartTorsor.exists_adjointForm hμ (l := l) fun R _ _ f E h ↦ by
    obtain ⟨t, T, rfl⟩ := exists_restriction_family_eq C E
    obtain ⟨p, rfl⟩ := T.exists_hom_eq B (f := CommAlgCat.ofHom f) h
    let t' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k R, t⟩
    let p' : t' ⟶ b := ⟨CommAlgCat.ofHom f, p⟩
    exact ⟨ξ.toFun p', fun D κ hκ ↦ (hl κ T p' D hκ).symm⟩
  exact ⟨l', fun w W g D κ hκ ↦ (hl κ W g D hκ).trans (hl' κ).symm⟩

end SatakeTheory.CoarseFunctor.Presentation.Restriction
