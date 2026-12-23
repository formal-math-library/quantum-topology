/-
The official signs of monopole trajectories with signed systems of unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialTrajectories
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.HalfLines
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSign
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnStructure

/-!
# Official signs from signed systems

The linearised equations along a trajectory have an official sign. If a signed system of further
unknowns and equations makes them invertible, this sign is the relative sign of the system, up to a
sign for each of the two limits.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isSignOf_iff`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace WithLp
open SeibergWitten SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {v : D.Slice → Fin 3 → ℝ} {r δ a s₀ : ℝ} {φ₀ : ℝ → D.Slice → ℍ[ℝ]}
  {χ : ℝ → D.Slice → ℝ} {c F F' F₁ : FunctionBorder D.Slice} {ς : ℤ}
  {z : ℝ → MonopoleFloer.Field D.Slice}

section Sign

variable {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  {hG : IsComplexField D.pairs slicePairSymbol (structureOf G)} (hGv : D.IsTurnStructure G v)
  (hD : D.HasRegularLines) {d : D.OrientationData} {σ : D.Label → D.Label →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hσ : D.IsOfficialLine d σ) {τ : FieldLabel hG → FieldLabel hG →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hτ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : FieldLabel hG => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
    (range .inr) (fun _ _ => complexSigns (fieldJetsI hG) (fieldLpI hG)) τ)
  (hστ : ∀ x y : D.Monopole, IsMultiple 1 (D.lines (-1) (by norm_num) (D.limitTerm x.2.smooth)
    (D.limitTerm y.2.smooth)) (σ (.inl x) (.inl y)) (τ (.inl x) (.inl y)))
  (ha : 0 < a) (hs₀ : 0 ≤ s₀) (hF2 : Even F.m) (hF₁ : Even F₁.m) {K : ℝ}
  (hF : ∀ b ∈ ({translationBorder v χ, F, F', F₁, c} : Set (FunctionBorder D.Slice)),
    b.IsBounded D.frame univ K)
  (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ₀ p.1 p.2)
  {φ φ' : D.Slice → ℍ[ℝ]} (hφ : ∀ ε > 0, ∀ᶠ t in atBot, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε)
  (hφ' : ∀ ε > 0, ∀ᶠ t in atTop, ∀ p, |‖φ₀ t p‖ - ‖φ' p‖| ≤ ε) {x y : D.Monopole} {k : D.turns}
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 (k • y).1 z)
  (h1 : D.flow x.1 (k • y).1 = 1)

include hGv hD hσ hτ hστ ha hs₀ hF2 hF₁ hF hφ₀ hφ hφ' h1

/-- The sign of the equations with the velocity as a condition. -/
private theorem exists_sign_eq (g : D.turns) (h : HasSignedOperators hG v r δ a s₀ φ₀ χ c F F' F₁ ς
      fun t => gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t)) :
    let β (x : D.Monopole) := deformedTerm hG δ (D.limitTerm x.2.smooth)
    let half (x : D.Monopole) φ F := D.vortexLine r a (deformedPath hG δ
      (fun t => Real.smoothTransition (1 - t)) (.const ℝ (D.limitTerm x.2.smooth))) (fun _ => φ) F 0
    ∃ t, timeDeriv 1 z t ≠ 0 ∧ ∃ (hx : (D.line (.const ℝ (β x))).IsInvertible)
      (hy : (D.line (.const ℝ (β y))).IsInvertible),
      σ (.inl (k • y)) (.inl x) (D.velocityOperator hz.smooth t) =
        ς * τ (.inl x) (.inr ⟨β x, isLinearTerm_deformedTerm hG δ _, hx⟩) (half x φ F) *
          τ (.inl y) (.inr ⟨β y, isLinearTerm_deformedTerm hG δ _, hy⟩) (half y φ' F₁) := by
  intro β half
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  have hz' : IsFlowLine D.isLocalFrameOn D.field D.perturbation (g • x).1 (g • k • y).1 fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t) :=
    hz.gaugeField D.contMDiff_field D.field_ne_zero D.isTame x.2.smooth (k • y).2.smooth
      (coe_mem_gaugeGroup g)
  have h1' : D.flow (g • x).1 (g • k • y).1 = 1 :=
    (flow_gaugeField_gaugeField (coe_mem_gaugeGroup g) x.2.smooth (k • y).2.smooth).trans h1
  obtain ⟨B, -, hB, -⟩ := exists_operator_eq_line (hN (g • x)) (hN (g • k • y)) hz'
  obtain ⟨K', h2, h3, h4⟩ := h hz'.smooth B hB
  -- the velocity does not vanish at some time
  obtain ⟨t, ht⟩ : ∃ t, timeDeriv 1 (fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t)) t ≠ 0 := by
    by_contra! h0
    refine h4.ne' ((integral_congr_ae (.of_forall fun p => ?_)).trans (integral_zero _ _))
    simp only [h0]
    exact (congrArg (fun e => ⟪e p.2, _⟫) (map_zero extendedSection)).trans (inner_zero_left _)
  have ht' : timeDeriv 1 z t ≠ 0 := fun h0 => ht <| by
    rw [timeDeriv_gaugeField D.isLocalFrameOn _ hz.smooth, h0]
    exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  have h5 := exists_sign_velocityOperator_eq hG hGv hD hz' h1' hB hφ₀ hτ hφ hφ'
    (K := max K K') (χ := χ) (F := F) (F' := F') (F₁ := F₁) (c := c) (r := r) (δ := δ)
    (fun b hb => (hF b hb).mono subset_rfl (le_max_left _ _)) hF2 hF₁ hs₀ hστ ha ht h4
  have hK {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
      [NormedSpace ℝ H] {S : E →L[ℝ] H} (h : ∀ J, ‖J‖ ≤ K' * ‖S J‖) (J : E) :
      ‖J‖ ≤ max K K' * ‖S J‖ :=
    (h J).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨h6, h7, hx, hy, h8⟩ := h5 fun s s' hs hs' =>
    ⟨⟨(h2 s s' hs hs').1.1, hK (h2 s s' hs hs').1.2⟩, fun hss =>
      ⟨((h2 s s' hs hs').2 hss).1, hK ((h2 s s' hs hs').2 hss).2⟩⟩
  have h9 {x₁ x₀ : D.Monopole} {g : D.turns} (e : x₁ = g • x₀) (φ F)
      (h : (half x₁ φ F).IsInvertible) (hx : (D.line (.const ℝ (β x₁))).IsInvertible) :
      ∃ hx' : (D.line (.const ℝ (β x₀))).IsInvertible,
        τ (.inl x₁) (.inr ⟨β x₁, isLinearTerm_deformedTerm hG δ _, hx⟩) (half x₁ φ F) =
          τ (.inl x₀) (.inr ⟨β x₀, isLinearTerm_deformedTerm hG δ _, hx'⟩) (half x₀ φ F) := by
    subst e
    exact sign_half_smul hG hτ r δ a φ F x₀ g h hx
  obtain ⟨hx', h10⟩ := h9 rfl φ F h6 hx
  obtain ⟨hy', h11⟩ := h9 (smul_smul g k y) φ' F₁ h7 hy
  refine ⟨t, ht', hx', hy', ?_⟩
  rw [← sign_velocityOperator_gaugeField hσ.isNormalLine hD hz h1 g hz' h1' ht' ht, h8, ← h10,
    ← h11]
  exact congrArg (· * _ * _) h3

end Sign

/-- **The official sign** of a line is the sign of its systems, up to a sign for each limit. -/
theorem exists_isSignOf_iff (hD : D.HasRegularLines) (d : D.OrientationData)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (r δ : ℝ) (ha : 0 < a) :
    ∃ (G : _) (hG : IsComplexField D.pairs slicePairSymbol (structureOf G))
      (ε : D.Monopole → (D.Slice → ℍ[ℝ]) → FunctionBorder D.Slice → ℤˣ), D.IsTurnStructure G v ∧
      ∀ {s₀ K : ℝ} {χ : ℝ → D.Slice → ℝ} {c F F' F₁ : FunctionBorder D.Slice} {ς : ℤ}
        {φ₀ : ℝ → D.Slice → ℍ[ℝ]} {φ φ' : D.Slice → ℍ[ℝ]} {x y : D.Monopole} {k g : D.turns}
        {z : ℝ → MonopoleFloer.Field D.Slice}, 0 ≤ s₀ → Even F.m → Even F₁.m →
        (∀ b ∈ ({translationBorder v χ, F, F', F₁, c} : Set (FunctionBorder D.Slice)),
          b.IsBounded D.frame univ K) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × D.Slice => φ₀ p.1 p.2) →
        (∀ ε > 0, ∀ᶠ t in atBot, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε) →
        (∀ ε > 0, ∀ᶠ t in atTop, ∀ p, |‖φ₀ t p‖ - ‖φ' p‖| ≤ ε) →
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 (k • y).1 z →
        D.flow x.1 (k • y).1 = 1 →
        HasSignedOperators hG v r δ a s₀ φ₀ χ c F F' F₁ ς
          (fun t => gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t)) →
        ∀ s, d.IsSignOf (fun γ b => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ b ∧
            b.m = 0) x.toClass y.toClass (unparametrisedOrbit (e := D.frame) D.isLocalFrameOn
              D.field fun t => blowUp D.frame (z t)) s ↔ s = ς * ε x φ F * ε y φ' F₁ := by
  obtain ⟨G, hG, hGv⟩ := exists_isTurnStructure hv hv1
  obtain ⟨σ, hσ⟩ := exists_isOfficialLine hD d
  obtain ⟨τ, hτ, hστ⟩ := exists_isNormalLine_structureOf hG (by norm_num) hD hσ.isNormalLine
  let β (x : D.Monopole) := deformedTerm hG δ (D.limitTerm x.2.smooth)
  let half (x : D.Monopole) φ F := D.vortexLine r a (deformedPath hG δ
    (fun t => Real.smoothTransition (1 - t)) (.const ℝ (D.limitTerm x.2.smooth))) (fun _ => φ) F 0
  have h1 (x : D.Monopole) (φ : D.Slice → ℍ[ℝ]) (F : FunctionBorder D.Slice) : ∃ ε : ℤˣ,
      ∀ (hx : (D.line (.const ℝ (β x))).IsInvertible) (u : ℤˣ),
        (u : ℤ) = τ (.inl x) (.inr ⟨β x, isLinearTerm_deformedTerm hG δ _, hx⟩) (half x φ F) →
          ε = u := by
    by_cases h : ∃ (hx : (D.line (.const ℝ (β x))).IsInvertible) (u : ℤˣ),
      (u : ℤ) = τ (.inl x) (.inr ⟨β x, isLinearTerm_deformedTerm hG δ _, hx⟩) (half x φ F)
    · obtain ⟨hx, u, hu⟩ := h
      exact ⟨u, fun _ u' hu' => Units.ext (hu.trans hu'.symm)⟩
    · exact ⟨1, fun hx u hu => (h ⟨hx, u, hu⟩).elim⟩
  choose ε hε using h1
  refine ⟨G, hG, ε, hGv, ?_⟩
  intro s₀ K χ c F F' F₁ ς φ₀ φ φ' x y k g z hs₀ hF2 hF₁ hF hφ₀ hφ hφ' hz h1 h s
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  obtain ⟨t, ht, hx, hy, h2⟩ :=
    exists_sign_eq hGv hD hσ hτ hστ ha hs₀ hF2 hF₁ hF hφ₀ hφ hφ' hz h1 g h
  have h3 : IsUnit (σ (.inl (k • y)) (.inl x) (D.velocityOperator hz.smooth t)) :=
    .of_mul_eq_one _ ((hσ.isNormalLine.orients _ _).mul_self (operator_mem_lines (hN x)
      (hN (k • y)) hz) (isInvertible_velocityOperator hz hD x.2 (k • y).2 h1 ht))
  rw [h2] at h3
  obtain ⟨ν, hν⟩ := isUnit_of_mul_isUnit_right h3
  obtain ⟨μ, hμ⟩ := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h3)
  rw [← Monopole.toClass_smul k y, hσ.isSignOf_iff_velocityOperator hD hz h1 ht, h2,
    hε x φ F hx μ hμ, hε y φ' F₁ hy ν hν, hμ, hν]

end FurtherProofs.MonopoleKnot.SliceDatum
