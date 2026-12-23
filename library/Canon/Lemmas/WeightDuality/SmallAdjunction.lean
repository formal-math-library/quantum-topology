import Canon.Lemmas.WeightDuality.ChartSite
import Canon.Lemmas.WeightDuality.SmallExtension
import Canon.Lemmas.WeightDuality.SmallRestriction

/-!
# The restriction of Weil sheaves to small étale sites is exact

The restriction of Weil sheaves on a quotient stack to the small étale site of a scheme over the
stack is exact, and it has an exact left adjoint.

## Main definitions

* `WeightDuality.fromSmall p m R`: the left adjoint.
-/

open CategoryTheory Limits AlgebraicGeometry WebsterWilliamson QuotientStack

noncomputable section

namespace WeightDuality

/-- The left adjoint of the restriction along a flat functor to the objects over `c` and a functor
`v` is exact, if `v` has a left adjoint on the objects over `c`. -/
theorem preservesFiniteLimits_sheafPullback_comp {C D E : Type 1} [Category.{0} C] [Category.{0} D]
    [Category.{0} E] [EssentiallySmall.{0} C] [EssentiallySmall.{0} E] {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} {L : GrothendieckTopology E} {c : D} (u : C ⥤ Over c) (v : D ⥤ E)
    [RepresentablyFlat u] [(Over.post (X := c) v).IsRightAdjoint] [v.IsContinuous K L]
    [((u ⋙ Over.forget c) ⋙ v).IsContinuous J L] (hu : CoverPreserving J (K.over c) u) {R : Type}
    [CommRing R] {P : ObjectProperty (GrothendieckTopology.Point.{0} L)}
    (hP : P.IsConservativeFamilyOfPoints) :
    PreservesFiniteLimits (((u ⋙ Over.forget c) ⋙ v).sheafPullback (ModuleCat.{0} R) J L) :=
  have : ((u ⋙ Over.post v) ⋙ Over.forget (v.obj c)).IsContinuous J L :=
    inferInstanceAs (((u ⋙ Over.forget c) ⋙ v).IsContinuous J L)
  preservesFiniteLimits_sheafPullback (u ⋙ Over.post v)
    (hu.comp _ _ ((CoverPreserving.of_isContinuous v K L).overPost c)) hP

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (p : LisseEtale S F) (m : ℕ) (R : Type) [CommRing R]

instance : (toSmall p m R).Additive :=
  inferInstanceAs (siteRestriction _ _ (smallCharts p m) R ⋙
    (Scheme.AffineEtale.sheafEquiv p.spectrum _).functor).Additive

instance : (toSmall p m R).IsLeftAdjoint :=
  inferInstanceAs (siteRestriction _ _ (smallCharts p m) R ⋙
    (Scheme.AffineEtale.sheafEquiv p.spectrum _).functor).IsLeftAdjoint

instance : PreservesFiniteColimits (toSmall p m R) :=
  have := (Adjunction.ofIsLeftAdjoint (toSmall p m R)).leftAdjoint_preservesColimits
  inferInstance

/-- The extension by zero of sheaves on the small étale site of a scheme over the stack. -/
def fromSmall : EtaleDuality.EtaleSheaf R p.spectrum ⥤ Charts.WeilSheaf S F R :=
  (Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).inverse ⋙
    (smallCharts p m).sheafPullback _ _ _

/-- Extension by zero is left adjoint to the restriction. -/
def fromSmallAdjunction : fromSmall p m R ⊣ toSmall p m R :=
  (Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).symm.toAdjunction.comp
    ((smallCharts p m).sheafAdjunctionContinuous _ _ _)

instance : PreservesFiniteLimits (toSmall p m R) :=
  have := (fromSmallAdjunction p m R).rightAdjoint_preservesLimits
  inferInstance

instance : PreservesFiniteColimits (fromSmall p m R) :=
  have := (fromSmallAdjunction p m R).leftAdjoint_preservesColimits
  inferInstance

variable [IsAlgClosure k F]

/-- Extension by zero is exact. -/
instance : PreservesFiniteLimits (fromSmall p m R) :=
  have : PreservesFiniteLimits ((smallCharts p m).sheafPullback (ModuleCat.{0} R)
      (Scheme.AffineEtale.topology p.spectrum) (etaleTopology S F)) := by
    obtain ⟨P, hP⟩ := exists_isConservativeFamilyOfPoints S F
    exact preservesFiniteLimits_sheafPullback_comp (ofSmall p) (LisseEtale.charts S F m)
      coverPreserving_ofSmall hP
  comp_preservesFiniteLimits _ _

end WeightDuality
