import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiWhisker
import Canon.Lemmas.FurtherProofs.BundleQuotient.StackFrames
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Ideals on a family of curves that are not zero on the fibres

A closed subscheme of a family of smooth projective curves that contains no fibre is finite over the
base.

## Main result

* `MainEquivalence.isFinite_subschemeι_snd`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands ClassicalLanglands.Picard

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {J : (Limits.pullback X.hom S.hom).IdealSheafData}

/-- **The zeros are finite over the base** if there are finitely many in each fibre. -/
theorem isFinite_subschemeι_snd (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        J.comap (X ◁ y).left ≠ ⊥) : IsFinite (J.subschemeι ≫ (snd X S).left) := by
  have : IsProper (snd X S).left := inferInstanceAs (IsProper (Limits.pullback.snd X.hom S.hom))
  have : LocallyQuasiFinite (J.subschemeι ≫ (snd X S).left) := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro t
    obtain ⟨K, _, _, b, y, hy⟩ := S.exists_geometricPoint t
    obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = b := ⟨_, Spec.map_preimage b⟩
    let := φ.hom.toAlgebra
    obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
    have := C.isSmoothProjectiveCurve_snd K
    have := this.connectedSpace
    have := CurveBridge.isIntegral_of_connected (snd X (specOver k K)).left
    have : IsReduced (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
      inferInstanceAs (IsReduced (X ⊗ specOver k K).left)
    have hI := CurveBridge.finite_compl_of_nonempty (snd X (specOver k K)).left
      (J.comap (X ◁ y).left).support.compl <| Set.nonempty_compl.2 fun h' ↦ h K y <|
        Scheme.IdealSheafData.support_eq_top_iff.1 (SetLike.coe_injective h')
    refine ((hI.image (X ◁ y).left).preimage J.subschemeι.isClosedEmbedding.injective.injOn).subset
      fun z hz ↦ ?_
    obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_whiskerLeft_left X y)
      (J.subschemeι z) (IsLocalRing.closedPoint K) (hz.trans hy.symm)
    refine ⟨p, ⟨trivial, fun h' ↦ h' ?_⟩, hp⟩
    rw [Scheme.IdealSheafData.support_comap]
    exact (congrArg (· ∈ J.support) hp).mpr (J.range_subschemeι.le ⟨z, rfl⟩)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end MainEquivalence
