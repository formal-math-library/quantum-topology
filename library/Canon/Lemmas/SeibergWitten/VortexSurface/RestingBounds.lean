/-
Bounds for the static operators of two curves at rest.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyLinearCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingEnds
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Bounds for two curves at rest

A wide curve at rest is exchanged with a partner. At the explicit pairs the coupled static operators
of both curves have bounded inverses, and they are nearly complex linear beside each other. One
number bounds all of this at all large scales.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.HasBoundedEnds`: the bounds at one scale.

## Main result

* `SeibergWitten.VortexSurface.exists_hasBoundedEnds`: **one number bounds them all.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open private holdsForStrips_disjoint from Canon.Lemmas.SeibergWitten.VortexSurface.CoupledLines
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe u v

variable {g : ℕ}

private theorem _root_.FurtherProofs.InstantonKnot.AreBoundedEnds.mono {H S H' S' : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [CompleteSpace S']
    {K K' κ : ℝ} {R : PathOperator H} {G : PathOperator S} {R' : PathOperator H'}
    {G' : PathOperator S'} {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'} {s : CoupledEnd H S}
    {s' : CoupledEnd H' S'} (h : AreBoundedEnds K R G R' G' J C κ s s') (hK : K ≤ K') :
    AreBoundedEnds K' R G R' G' J C κ s s' :=
  ⟨fun z f => (h.norm_le_fst z f).trans (by gcongr), fun z f =>
    (h.norm_le_snd z f).trans (by gcongr), fun z f => (h.norm_le_linearTerm z f).trans (by gcongr)⟩

/-- **The number `K` bounds the operators of two curves at rest**, at the scale `ρ`: the inverses of
the coupled static operators of the curve `X` at the pair `(A, φ)` and of its partner `Q`, also
while both copies become complex linear, and the couplings. -/
def WideCurve.HasBoundedEnds {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ)
    (w : ℝ → Y → Fin 3 → ℝ) (A φ : Y → ℍ[ℝ]) (Q : Partner Y g) (K ρ : ℝ) (X : WideCurve Y g) :
    Prop :=
  ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
    {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
    (∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
    X.IsStaticEnd he u Z f η ρ A φ ι R s → Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C →
    let κ := Z.M / Z.r
    κ ∈ Ioc 0 K ∧ κ * (‖s.n‖ + ‖s.n'‖) ≤ K ∧ κ * (‖s'.n‖ + ‖s'.n'‖) ≤ K ∧
      IsBoundedEnd K Z.green R (greenSum Z.green (adjoint R')) J C κ s (s'.path κ 1) ∧
      AreBoundedEnds K Z.green (adjoint R) Z.green (adjoint R') J C κ s s' ∧
      IsNearlyLinear K (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C
        (termSum (s.path κ 1) (s'.path κ 1)) ∧
      (greenOperator R' (.const ℝ s'.β₂)).IsInvertible

/-- **One number bounds the operators of two curves at rest** at all large scales. -/
theorem exists_hasBoundedEnds (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η _ _ => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = ∅ →
      X.HasLine he u Z f θ (m := 0) (n := 0) nofun (fun _ => nofun) A φ z →
      X.HasPartner he u w Z f θ (m := 0) nofun A φ Q →
      (Q.firstCopy he u w θ A φ X).HasMildChange → Q.toCurveCopy.HasMildChange →
      (greenOperator Z.green (.const ℝ (X.stripTerm Z 0))).IsInvertible →
      (greenOperator Z.green (.const ℝ (Q.curve.stripTerm Z 0))).IsInvertible →
      (∀ ρ t, A ρ t = A ρ 0 ∧ φ ρ t = φ ρ 0) →
        ∃ K₀, ∀ K ≥ K₀, ∀ᶠ ρ in atTop, X.HasBoundedEnds he u Z f η w (A ρ 0) (φ ρ 0) Q K ρ := by
  refine ((exists_areBoundedEnds.{v} B hf).and (holdsForStrips_disjoint B)).mono ?_
  intro Z η _ _ hη _ ⟨h1, hα, hβ, _⟩ Y _ _ _ _ _ _ _ e he u w θ A φ z X Q hX h hQ hP hP' hS hS' hA
  obtain ⟨K₁, hK₁, ε, hε, h1⟩ := h1 hX h hQ hS hS'
  obtain ⟨K₂, h2⟩ := hQ.exists_isNearlyLinear h hα hβ hη hP hP'
  obtain ⟨C₁, ρ₁, h3⟩ := h.isWide.exists_norm_le_of_isNearCoupling_const hf hη contDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [hX]; exact disjoint_empty _)
  obtain ⟨C₂, ρ₂, h4⟩ := hQ.exists_hasLine.isWide.exists_norm_le_of_isNearCoupling_const hf hη
    contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [hQ.eq_empty]; exact disjoint_empty _)
  have hκ0 : 0 < Z.M / Z.r := div_pos Z.M_pos Z.r_pos
  obtain ⟨M, hM⟩ : ∃ M, M = Z.M / Z.r * (2 * max C₁ C₂) := ⟨_, rfl⟩
  refine ⟨max (max (Z.M / Z.r) K₁) (max (K₂ + 3 * M) M), fun K hK => ?_⟩
  obtain ⟨⟨hK0, hK1⟩, hK2, hK3⟩ : (Z.M / Z.r ≤ K ∧ K₁ ≤ K) ∧ K₂ + 3 * M ≤ K ∧ M ≤ K := by
    simpa using hK
  filter_upwards [h1, h2, h.eventually_isInvertible, hQ.exists_hasLine.eventually_isInvertible,
    eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₂] with ρ h1 h2 h5 h6 hρ₁ hρ₂
  intro H H' _ _ _ _ _ _ ι R s ι' R' s' B J C hι hs hJ
  have hA' : A ρ = fun _ => A ρ 0 := funext fun t => (hA ρ t).1
  have hφ' : φ ρ = fun _ => φ ρ 0 := funext fun t => (hA ρ t).2
  have hQA : Q.form ρ = fun _ => Q.form ρ 0 := funext fun t => (hQ.form_eq ρ t).1
  have hQφ : Q.spinor ρ = fun _ => Q.spinor ρ 0 := funext fun t => (hQ.form_eq ρ t).2
  have hβ := hs.isPairOperator
  have hN := hs.isNearCoupling
  rw [← hA', ← hφ'] at hβ hN
  have hι' (V V') (hV : IsTestField univ V) (hV' : IsTestField univ V') := hJ.inner_eq hV hV'
  have hn {C} {a b : ℝ} (h : a ≤ C ∧ b ≤ C) (hC : C ≤ max C₁ C₂) : Z.M / Z.r * (a + b) ≤ M := by
    rw [hM]
    gcongr
    linarith [h.1, h.2]
  have n₁ := hn (h3 hρ₁ hι hs.isNearCoupling) (le_max_left _ _)
  have n₂ := hn (h4 hρ₂ hι' hJ.isStaticEnd.isNearCoupling) (le_max_right _ _)
  have h7 := (h1 hι hs.stripTerm_eq hβ (hN.mono hε.le) hJ).mono hK1
  have h8 := (h2 hι hs.stripTerm_eq hβ hJ (Z.M / Z.r) M hκ0.le n₁ n₂).mono hK2
  exact ⟨⟨hκ0, hK0⟩, n₁.trans hK3, n₂.trans hK3, ⟨by rw [← hs.stripTerm_eq 0]; exact hS, h5 hι hβ,
    n₁.trans hK3, h7.norm_le_fst, h8, h7.norm_le_linearTerm⟩, h7, h8,
    h6 hι' (by rw [hQA, hQφ]; exact hJ.isStaticEnd.isPairOperator)⟩

end SeibergWitten.VortexSurface
