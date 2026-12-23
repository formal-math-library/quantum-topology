/-
The squashed leaves and the regularised propagators of small widths are forms on one complex,
whatever the representatives of the given gauge fixings are.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.RegularWidths
import Canon.Lemmas.StatementNotions.BVBFV.SquashedRepresentatives

/-!
# The small widths on the complex of one of them

The squashed leaves of a small width restrict to representatives of the pieces, in general others
than those given, and with the regularised propagator of that width they make a complex with a
propagator.  The squashed leaves and regularised propagators of all smaller widths are forms on it.

## Main results

* `StatementNotions.BVBFV.exists_isComplexForms_regularWidths`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV FieldTheoryResults.BV Manifold.LocalCohomology
open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm (n + 1)}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {V U : Set P.M}
  {B : G.S × ℝ → P.M} {p : P.M → G.S} {δ δ' : ℝ} {χ ψ : P.M × P.M → ℝ}
  {η R : P.PairForm (n + 1)}
  {Ψ : (z : (G.S × G.S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {T : P.PairForm (n + 2)}

/-- **The squashed leaves and the regularised propagators of all small widths are forms on the
complex of the sheared space of one of them, with its classes**; that complex restricts to some
representatives of the pieces. -/
theorem exists_isComplexForms_regularWidths (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) {k₁ : GaugeFixing P₁} {k₂ : GaugeFixing P₂}
    (hrep : HasSeamRepresentatives G (transportedBases c₁ k₁) (transportedBases c₂ k₂) p)
    (hA : ∀ R, IsLeafRegular G.seam V p t δ (chi R) fun y =>
      ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
        chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0)
    (hB : ∀ R, IsLeafRegular G.seam V p t δ (chiDual R) fun y =>
      ∑ K, if h : n + 2 - joinedDegree c₁ c₂ K = n + 2 - joinedDegree c₁ c₂ R + 1 then
        chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0)
    (h : IsRegularisation A es t ν G.seam V B p δ δ' χ ψ η U R Ψ
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) T) :
    ∃ ε₁ > 0, ∃ (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂)
      (χ₁ : ∀ R, relativeForms (𝓡∂ (n + 2)) P.M (𝓡 (n + 1)) P.incl P.aPart (joinedDegree c₁ c₂ R))
      (ψ₁ : ∀ R, relativeForms (𝓡∂ (n + 2)) P.M (𝓡 (n + 1)) P.incl P.bPart
        (n + 2 - joinedDegree c₁ c₂ R)),
      IsRestrictingFamilies G (transportedBases c₁ g₁) (transportedBases c₂ g₂) χ₁ ψ₁ ∧
      ∃ h₁ : IsPropagatedComplex χ₁ ψ₁ (chiDifferential G c₁ c₂)
          (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε₁),
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          IsComplexForms h₁.shearedSpace
              (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε)
              (fun r => pullback _ _ (seamSquash V B p t ε) (chi r))
              (fun r => pullback _ _ (seamSquash V B p t ε) (chiDual r)) ∧
            HasClassesOf h₁.shearedSpace
              (fun r => pullback _ _ (seamSquash V B p t ε) (chi r))
              (fun r => pullback _ _ (seamSquash V B p t ε) (chiDual r)) := by
  obtain ⟨e, he, -, hfam⟩ := exists_isRestrictingFamilies_squashed h.collar hrep hJ hval hA hB
  have hmin : 0 < min e (δ' / 32) := lt_min he (by linarith [h.height_mem.1])
  have hwid : ∀ ε ∈ Ioo 0 (min e (δ' / 32)), ∃ (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂)
      (χ₁ : ∀ R, relativeForms (𝓡∂ (n + 2)) P.M (𝓡 (n + 1)) P.incl P.aPart (joinedDegree c₁ c₂ R))
      (ψ₁ : ∀ R, relativeForms (𝓡∂ (n + 2)) P.M (𝓡 (n + 1)) P.incl P.bPart
        (n + 2 - joinedDegree c₁ c₂ R)),
      IsRestrictingFamilies G (transportedBases c₁ g₁) (transportedBases c₂ g₂) χ₁ ψ₁ ∧
      IsPropagatedComplex χ₁ ψ₁ (chiDifferential G c₁ c₂)
        (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε) ∧
      (∀ r, (χ₁ r).1 = pullback _ _ (seamSquash V B p t ε) (chi r)) ∧
      ∀ r, (ψ₁ r).1 = pullback _ _ (seamSquash V B p t ε) (chiDual r) := fun ε hε => by
    obtain ⟨g₁, g₂, χ₁, ψ₁, hF, hχ, hψ⟩ := hfam ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hs, hd, hsph, hpar⟩ := h.regularPropagator_properties
      ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ (joinedDegree_le c₁ c₂) rfl
    have hv := vanishesOnParts_iff.1 hpar
    have htan : ∀ z (u : TangentSpace (𝓡 (n + 1)) z),
        (show EuclideanSpace ℝ (Fin (n + 2)) from
          mfderiv (𝓡 (n + 1)) (𝓡∂ (n + 2)) P.incl z u) 0 = 0 := fun z u =>
      Manifold.mfderiv_apply_zero_eq_zero (P.smooth_incl.mdifferentiableAt (by simp))
        BoundarylessManifold.isInteriorPoint (isBoundaryPoint_incl P z) u
    have hc := hF.isPropagatedComplex hs
      (fun z hz y hy u w => hv.1 z hz y hy (mem_univ _) _ fun i => htan z (u i))
      (fun z hz x hx u w => hv.2 z hz x hx (mem_univ _) _ fun i => htan z (u i))
      (fun x hx w => by
        rw [hd x hx]
        refine (leafKernel_apply _ _ _ _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
        rw [← hχ r, ← hψ r]
        rfl) hsph
    rw [chiDifferential_transportedBases] at hc
    exact ⟨g₁, g₂, χ₁, ψ₁, hF, hc, hχ, hψ⟩
  set e₁ := min e (δ' / 32) with he₁
  have hε₁ : e₁ / 2 ∈ Ioo 0 e₁ := ⟨by linarith, by linarith⟩
  obtain ⟨g₁, g₂, χ₁, ψ₁, hF, h₁, hχ₁, hψ₁⟩ := hwid _ hε₁
  refine ⟨e₁ / 2, hε₁.1, g₁, g₂, χ₁, ψ₁, hF, h₁,
    eventually_of_mem (Ioo_mem_nhdsGT hmin) fun ε hε => ?_⟩
  obtain ⟨-, -, χ₂, ψ₂, -, h₂, hχ₂, hψ₂⟩ := hwid ε hε
  have hsmall : ∀ x ∈ Ioo 0 e₁, x ∈ Ioo 0 (δ / 8) ∧ x ∈ Ioo 0 (δ' / 32) := fun x hx =>
    ⟨⟨hx.1, by linarith [hx.2, min_le_right e (δ' / 32), h.height_mem.1, h.height_mem.2]⟩,
      hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hc := h₁.isComplexForms_of_isRegular_sub h₂ (h.isRegular_regularPropagator_sub
    (hsmall _ hε₁).2 (hsmall ε hε).2 (joinedDegree_le c₁ c₂) rfl)
  have hk := hasClassesOf_squashed h.collar hA hB (hsmall _ hε₁).1 (hsmall ε hε).1 hχ₁ hψ₁ hχ₂
    hψ₂ h₁
  rw [funext hχ₂, funext hψ₂] at hc hk
  exact ⟨hc, hk⟩

end StatementNotions.BVBFV

end
