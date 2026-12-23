/-
The hypotheses of the witness of gluing from forms with a width at the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.SeriesLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WidthFactor
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessEquivalence

/-!
# The witness from widths at the seam

Let the joined forms be, off the seam, limits of forms with a width on the complex of a space,
with seam families.  Then the joined state satisfies the master equation of the space, and along
every reduction to coordinates with zero differential the combined forms give the state of the
reduced space up to a constant and an exact term.  With one field `B` per monomial the constant
is one; with three fields per monomial at a seam surface it is any generalised limit of the
quotients of the vacuum series.

These are what the witness of gluing from joined forms asks of the joined forms and their
combinations.

## Main results

* `QuantisationTheory.BVBFV.feynmanMaster_joined_eq_zero_of_single_target` and
  `QuantisationTheory.BVBFV.feynmanMaster_joined_eq_zero_of_openGraphs`
* `QuantisationTheory.BVBFV.exists_primitive_reduced_of_single_target` and
  `QuantisationTheory.BVBFV.exists_primitive_reduced_of_openGraphs`
-/

open Set Filter
open scoped Manifold ContDiff Topology Classical
open Manifold FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV
open ClusterLimit SeamRegularisation

section Master

variable {m : ℕ} {P₁ P₂ P : PolarisedManifold (m + 1)} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂} {ι : Type} [Fintype ι] {V : Interaction (m + 1) P.M ι}
  {U : ResidualSpace P} {σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
  {hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r)}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 2)) x [⋀^Fin (m + 1 + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {η : P.PairForm (m + 1)}
  {chi0 : (r : U.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 2)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
  {chiDual0 : (r : U.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 2)) x [⋀^Fin (m + 1 + 1 - U.deg r)]→L[ℝ] ℝ}
  {N : ℕ} {A : AngularForm.Data (𝓡∂ (m + 2)) P.M N} {seam W : Set P.M} {t : P.M → ℝ}
  {es : P.M → ClusterLimit.Coord N} {ν : ClusterLimit.Coord N}

/-- **The joined state is killed** where the monomials have one field `B` each. -/
theorem feynmanMaster_joined_eq_zero_of_single_target (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hchi : ∀ r x (v : Fin (U.deg r) → EuclideanSpace ℝ (Fin (m + 2))),
      chi0 r x v = chi (σ r) x (v ∘ Fin.cast (hσ r).symm))
    (hchiDual : ∀ r x (v : Fin (m + 1 + 1 - U.deg r) → EuclideanSpace ℝ (Fin (m + 2))),
      chiDual0 r x v = chiDual (σ r) x (v ∘ Fin.cast (by rw [hσ r])))
    (D : GaugeWidth (U.gaugeData.withForms η chi0 chiDual0)) (hlimit : D.IsLimit seam)
    (hfam : D.HasWidthFamilies seam W t es ν)
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HiddenFacesVanish V (U.gaugeData.withForms (D.eta h) (D.chi h) (D.chiDual h))) :
    feynmanMaster V U (comap (pairCoordinates G c₁ c₂ U σ hσ)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual η) P.orientation
        P.boundaryOrientation)) = 0 :=
  feynmanMaster_comap_pairCoordinates_eq_zero V hcme hV hchi hchiDual D hD
    fun _ _ _ _ hΓ d => tendsto_coeff_graphWeight_of_widthFamilies hW hfr heW rfl hlimit hfam
      (hD.mono fun _ hh => hh.1.isStokesGaugeData.feynmanStateConverges V)
      hΓ (fun v₀ β _ => hasLowLoops_of_single_target D hΓ hB v₀ β) d

/-- **The same with three fields per monomial** at a seam surface. -/
theorem feynmanMaster_joined_eq_zero_of_openGraphs (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hm : m = 1) (harity : ∀ t, V.arity t = 3)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hchi : ∀ r x (v : Fin (U.deg r) → EuclideanSpace ℝ (Fin (m + 2))),
      chi0 r x v = chi (σ r) x (v ∘ Fin.cast (hσ r).symm))
    (hchiDual : ∀ r x (v : Fin (m + 1 + 1 - U.deg r) → EuclideanSpace ℝ (Fin (m + 2))),
      chiDual0 r x v = chiDual (σ r) x (v ∘ Fin.cast (by rw [hσ r])))
    (D : GaugeWidth (U.gaugeData.withForms η chi0 chiDual0)) (hlimit : D.IsLimit seam)
    (hfam : D.HasWidthFamilies seam W t es ν)
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HiddenFacesVanish V (U.gaugeData.withForms (D.eta h) (D.chi h) (D.chiDual h)))
    (hint₀ : FeynmanStateConverges V (U.gaugeData.withForms η chi0 chiDual0) P.orientation
      P.boundaryOrientation) :
    feynmanMaster V U (comap (pairCoordinates G c₁ c₂ U σ hσ)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual η) P.orientation
        P.boundaryOrientation)) = 0 :=
  (congrArg (feynmanMaster V U) (comap_pairCoordinates_feynmanState hchi hchiDual).1).trans
    (feynmanMaster_feynmanState_eq_zero_of_widthFamilies V U hW hfr heW hm harity hcme hV D hlimit
      hfam hD (hD.mono fun _ hh => hh.1.isStokesGaugeData.feynmanStateConverges V) hint₀)

end Master

section Widths

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {gf : GaugeFixing P} {c : ResidualBases gf}
  {ι : Type} [Fintype ι] {V : Interaction (m + 1) P.M ι} {U : ResidualSpace P}
  {η : P.PairForm (m + 1)}
  {chi0 : (r : U.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
  {chiDual0 : (r : U.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - U.deg r)]→L[ℝ] ℝ}
  {M : Bool → (ResidualSpace.ofBases c).Res → U.Res → ℝ} {K : U.Res → U.Res → ℝ}
  (hM : IsResidualReduction U (ResidualSpace.ofBases c) M)
  (hK : IsReducedKernel U (ResidualSpace.ofBases c) M K)
  {μ : P.PairForm (m + 1)}
  {χ : (t : (ResidualSpace.ofBases c).Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin ((ResidualSpace.ofBases c).deg t)]→L[ℝ] ℝ}
  {χ' : (t : (ResidualSpace.ofBases c).Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - (ResidualSpace.ofBases c).deg t)]→L[ℝ] ℝ}

/-- **The combined forms of a limit of widths give the state of the reduced space** up to a
constant and an exact term, where the states at small widths are constants with values in one
window times functionals that tend: the constant is any generalised limit of their quotients. -/
theorem exists_primitive_reduced_of_widths (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ (ν : P.PairForm (m + 1)) χ₁ χ₂,
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν →
        HiddenFacesVanish V ((reducedSpace hM hK).gaugeData.withForms
          ((reducedSpace hM hK).propagator + ν) χ₁ χ₂))
    (D : GaugeWidth (U.gaugeData.withForms η chi0 chiDual0))
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HasClassesOf U (D.chi h) (D.chiDual h))
    (hint₀ : FeynmanStateConverges V (U.gaugeData.withForms η chi0 chiDual0) P.orientation
      P.boundaryOrientation)
    {C : ℝ → StateRing} {C₀ z : StateRing} {w₀ : ℕ → Finset ℤ}
    (hC : ∀ h k e, e ∉ w₀ k → seriesCoefficient k e (C h) = 0)
    (hz : IsQuotientLimit (𝓝[>] 0) C C₀ z)
    (X : ℝ → List (U.gaugeData.variables ι).Point → StateRing)
    (X₀ : List (U.gaugeData.variables ι).Point → StateRing)
    (hfac : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ l,
      feynmanState V (U.gaugeData.withForms (D.eta h) (D.chi h) (D.chiDual h)) P.orientation
        P.boundaryOrientation l = C h * X h l)
    (hfac₀ : ∀ l, feynmanState V (U.gaugeData.withForms η chi0 chiDual0) P.orientation
      P.boundaryOrientation l = C₀ * X₀ l)
    (hlim : ∀ l k e, Tendsto (fun h => seriesCoefficient k e (X h l)) (𝓝[>] 0)
      (𝓝 (seriesCoefficient k e (X₀ l))))
    (hμ : ∀ (p : P.M × P.M)
        (w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))),
      μ p w = ∑ s : NeighbourPair U, K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) *
        _root_.BVBFV.crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) w)
    (hχ : ∀ t x (v : Fin ((ResidualSpace.ofBases c).deg t) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ t x (v : Fin (m + 1 + 1 - (ResidualSpace.ofBases c).deg t) →
        EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ' t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0) :
    ∃ ξ ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing,
      IsWordSymmetric (ResidualSpace.ofBases c).gaugeData ξ ∧ HasDegree (-1) ξ ∧
      ∀ l : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point,
        masterOperator V { (ResidualSpace.ofBases c).gaugeData with eta := U.propagator }
            P.boundaryOrientation ξ l =
          feynmanState V ((ResidualSpace.ofBases c).gaugeData.withForms (η + μ) χ χ') P.orientation
              P.boundaryOrientation l -
            z * feynmanState V (reducedSpace hM hK).gaugeData P.orientation
              P.boundaryOrientation l := by
  obtain ⟨Λ, w, d, c₀, d₀, y, hΛ, hd, hy, hc, rfl, hq⟩ := hz
  obtain ⟨s, hs, hsP⟩ := (hD.and hfac).exists_mem
  have : (comap ((↑) : s → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    comap_coe_neBot_of_le_principal (le_principal_iff.2 hs)
  obtain ⟨Λ', hΛ', hres⟩ := hΛ.exists_restrict hs
  refine exists_primitive_sub_reducedSpace hM hK hcme hV hhidden (fun a : s => D.chi a)
    (fun a : s => D.chiDual a) (fun a : s => D.eta a) (fun a => (hsP a a.2).1.1)
    (fun a => (hsP a a.2).1.2) hΛ' w (d := fun a : s => d a) (fun a => hd a)
    (fun k e => (hy k e).trans (hres _).symm) hc hμ hχ hχ' hint₀ fun l k e => ?_
  have hwin : ∀ h k e, e ∉ mulWindow w₀ w k → seriesCoefficient k e (C h * d h) = 0 :=
    fun h k e => seriesCoefficient_mul_eq_zero (hC h) (hd h)
  have key := (tendsto_seriesCoefficient_mul (K := k) hwin (fun k e he =>
    seriesCoefficient_eq_zero_of_tendsto (hq k e) fun h => hwin h k e he) (fun k _ => hq k)
    (fun k _ => hlim l k) e).comp (tendsto_comap (f := ((↑) : s → ℝ)))
  rw [hfac₀, ← mul_assoc, mul_comm d₀]
  refine key.congr fun a => ?_
  rw [(hsP a a.2).2, ← mul_assoc, mul_comm (d a)]
  rfl

variable {N : ℕ} {A : AngularForm.Data (𝓡∂ (m + 2)) P.M N} {seam W : Set P.M} {t : P.M → ℝ}
  {es : P.M → ClusterLimit.Coord N} {ν : ClusterLimit.Coord N}

/-- **With one field `B` per monomial the constant is one.** -/
theorem exists_primitive_reduced_of_single_target (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ (ν : P.PairForm (m + 1)) χ₁ χ₂,
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν →
        HiddenFacesVanish V ((reducedSpace hM hK).gaugeData.withForms
          ((reducedSpace hM hK).propagator + ν) χ₁ χ₂))
    (D : GaugeWidth (U.gaugeData.withForms η chi0 chiDual0)) (hlimit : D.IsLimit seam)
    (hfam : D.HasWidthFamilies seam W t es ν)
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HasClassesOf U (D.chi h) (D.chiDual h))
    (hint₀ : FeynmanStateConverges V (U.gaugeData.withForms η chi0 chiDual0) P.orientation
      P.boundaryOrientation)
    (hμ : ∀ (p : P.M × P.M)
        (w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))),
      μ p w = ∑ s : NeighbourPair U, K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) *
        _root_.BVBFV.crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) w)
    (hχ : ∀ t x (v : Fin ((ResidualSpace.ofBases c).deg t) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ t x (v : Fin (m + 1 + 1 - (ResidualSpace.ofBases c).deg t) →
        EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ' t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0) :
    ∃ ξ ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing,
      IsWordSymmetric (ResidualSpace.ofBases c).gaugeData ξ ∧ HasDegree (-1) ξ ∧
      ∀ l : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point,
        masterOperator V { (ResidualSpace.ofBases c).gaugeData with eta := U.propagator }
            P.boundaryOrientation ξ l =
          feynmanState V ((ResidualSpace.ofBases c).gaugeData.withForms (η + μ) χ χ') P.orientation
              P.boundaryOrientation l -
            1 * feynmanState V (reducedSpace hM hK).gaugeData P.orientation
              P.boundaryOrientation l :=
  exists_primitive_reduced_of_widths hM hK hcme hV hhidden D hD hint₀
    (fun _ _ _ he => seriesCoefficient_one_eq_zero he) isQuotientLimit_one
    (fun h => feynmanState V (D.data h) P.orientation P.boundaryOrientation)
    (feynmanState V (U.gaugeData.withForms η chi0 chiDual0) P.orientation P.boundaryOrientation)
    (Eventually.of_forall fun _ _ => (one_mul _).symm) (fun _ => (one_mul _).symm)
    (tendsto_seriesCoefficient_feynmanState_of_single_target
      (G := U.gaugeData.withForms η chi0 chiDual0) hW hfr heW (D := D) rfl hlimit hfam
      (hD.mono fun _ hh => hh.1.isStokesGaugeData.feynmanStateConverges V)
      hB)
    hμ hχ hχ'

/-- **With three fields per monomial at a seam surface** the constant is any generalised limit of
the quotients of the vacuum series. -/
theorem exists_primitive_reduced_of_openGraphs (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hm : m = 1) (harity : ∀ t, V.arity t = 3)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ (ν : P.PairForm (m + 1)) χ₁ χ₂,
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν →
        HiddenFacesVanish V ((reducedSpace hM hK).gaugeData.withForms
          ((reducedSpace hM hK).propagator + ν) χ₁ χ₂))
    (D : GaugeWidth (U.gaugeData.withForms η chi0 chiDual0)) (hlimit : D.IsLimit seam)
    (hfam : D.HasWidthFamilies seam W t es ν)
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HasClassesOf U (D.chi h) (D.chiDual h))
    (hint₀ : FeynmanStateConverges V (U.gaugeData.withForms η chi0 chiDual0) P.orientation
      P.boundaryOrientation)
    {z : StateRing} (hz : IsQuotientLimit (𝓝[>] 0)
      (fun h => feynmanState V (D.data h) P.orientation P.boundaryOrientation [])
      (feynmanState V (U.gaugeData.withForms η chi0 chiDual0) P.orientation
        P.boundaryOrientation []) z)
    (hμ : ∀ (p : P.M × P.M)
        (w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))),
      μ p w = ∑ s : NeighbourPair U, K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) *
        _root_.BVBFV.crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) w)
    (hχ : ∀ t x (v : Fin ((ResidualSpace.ofBases c).deg t) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ t x (v : Fin (m + 1 + 1 - (ResidualSpace.ofBases c).deg t) →
        EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ' t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0) :
    ∃ ξ ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing,
      IsWordSymmetric (ResidualSpace.ofBases c).gaugeData ξ ∧ HasDegree (-1) ξ ∧
      ∀ l : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point,
        masterOperator V { (ResidualSpace.ofBases c).gaugeData with eta := U.propagator }
            P.boundaryOrientation ξ l =
          feynmanState V ((ResidualSpace.ofBases c).gaugeData.withForms (η + μ) χ χ') P.orientation
              P.boundaryOrientation l -
            z * feynmanState V (reducedSpace hM hK).gaugeData P.orientation
              P.boundaryOrientation l := by
  have hint := hD.mono fun _ hh => hh.1.isStokesGaugeData.feynmanStateConverges V
  exact exists_primitive_reduced_of_widths hM hK hcme hV hhidden D hD hint₀
    (w₀ := stateWindow V (U.gaugeData.withForms η chi0 chiDual0) [])
    (fun h _ _ he => seriesCoefficient_feynmanState_eq_zero (G := D.data h) he) hz
    (fun h => graphClassState V (D.data h)
      (IsOpenGraph (G := U.gaugeData.withForms η chi0 chiDual0)))
    (graphClassState V (U.gaugeData.withForms η chi0 chiDual0) IsOpenGraph)
    (hint.mono fun h hh l => congrFun (feynmanState_data_eq_smul_openGraphs U.deg_le D h hh) l)
    (fun l => feynmanState_eq_mul_openGraphs U.deg_le hint₀ l)
    (fun l k e => tendsto_seriesCoefficient_openGraphs (G := U.gaugeData.withForms η chi0 chiDual0)
      hW hfr heW rfl hlimit hfam hint hm harity l k e) hμ hχ hχ'

end Widths

end QuantisationTheory.BVBFV

end
