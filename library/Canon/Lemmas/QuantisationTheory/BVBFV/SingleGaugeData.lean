/-
The forms of a space of residual fields, and the two models.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.TotalDifferential
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleUnimodular

/-!
# The gauge-fixing data of a space of residual fields

The forms of a space of residual fields satisfy what Stokes' theorem and the boundary faces use,
closed or not, so the Feynman integrals converge and the boundary faces are smooth for every
interaction.  Both BF-like models are unimodular and satisfy the classical master equation.

## Main results

* `QuantisationTheory.BVBFV.isStokesGaugeData`
* `QuantisationTheory.BVBFV.isBoundaryAdapted`
* `QuantisationTheory.BVBFV.feynmanStateConverges`
* `QuantisationTheory.BVBFV.boundaryFacesAreSmooth`
* `QuantisationTheory.BVBFV.isUnimodular_of_isBFOrSplitChernSimons`,
  `QuantisationTheory.BVBFV.satisfiesCME_of_isBFOrSplitChernSimons`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- The forms of a space of residual fields are data for Stokes' theorem. -/
theorem isStokesGaugeData (W : ResidualSpace P) :
    IsStokesGaugeData P W.gaugeData where
  incl_eq := rfl
  isClopen_aPart := P.isClopen_aPart
  smooth_eta := W.smooth_propagator
  smooth_chi r := (W.chi r).2.1
  smooth_chiDual r := (W.chiDual r).2.1
  deg_le := W.deg_le
  extDeriv_eta := W.extDeriv_propagator

/-- They vanish on their parts of the boundary. -/
theorem isBoundaryAdapted (W : ResidualSpace P) :
    IsBoundaryAdapted P W.gaugeData where
  eta_fst z hz x hx u w := W.propagator_aPart z hz x hx u w
  eta_snd z hz x hx u w := W.propagator_bPart z hz x hx u w
  chi_eq_zero r z hz v := DFunLike.congr_fun ((W.chi r).2.2 z hz) v
  chiDual_eq_zero r z hz v := DFunLike.congr_fun ((W.chiDual r).2.2 z hz) v

/-- The Feynman integrals of a space of residual fields converge absolutely. -/
theorem feynmanStateConverges (W : ResidualSpace P) (V : Interaction n P.M ι) :
    FeynmanStateConverges V W.gaugeData P.orientation P.boundaryOrientation :=
  (isStokesGaugeData W).feynmanStateConverges V

/-- The boundary faces of a space of residual fields are smooth. -/
theorem boundaryFacesAreSmooth (W : ResidualSpace P) (V : Interaction n P.M ι) :
    BoundaryFacesAreSmooth V W.gaugeData P.boundaryOrientation :=
  boundaryFacesAreSmooth_of_isSmoothOnTwoPoints V rfl W.smooth_propagator P.isClopen_aPart _

variable [hι : Fintype ι] [hι' : DecidableEq ι] {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

/-- The two models are unimodular. -/
theorem isUnimodular_of_isBFOrSplitChernSimons (h : IsBFOrSplitChernSimons V S Z)
    (P : PolarisedManifold n) :
    (V P).IsUnimodular := by
  cases h with
  | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    exact isUnimodular_bf (n := n) (M := P.M) b htr
  | @splitChernSimons _ i₁ i₂ 𝔤 _ _ B e hB he htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    obtain rfl := Subsingleton.elim i₂ hι'
    exact isUnimodular_splitChernSimons (M := P.M) B e hB he htr

/-- The two models satisfy the classical master equation. -/
theorem satisfiesCME_of_isBFOrSplitChernSimons (h : IsBFOrSplitChernSimons V S Z)
    (P : PolarisedManifold n) :
    (V P).SatisfiesCME := by
  cases h with
  | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    exact satisfiesCME_bf (n := n) (M := P.M) b
  | @splitChernSimons _ i₁ i₂ 𝔤 _ _ B e hB he htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    obtain rfl := Subsingleton.elim i₂ hι'
    exact satisfiesCME_splitChernSimons (M := P.M) B e (fun x y => (hB x y x).1)
      (fun x y z => (hB x y z).2) (fun i j => (he i j).1) (fun i j => (he i j).2.1)
      (fun i j => (he i j).2.2)

end QuantisationTheory.BVBFV
