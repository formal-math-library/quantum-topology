/-
Signs of exact and explicit pairs beside each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.JoinedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SummandChanges
import Canon.Lemmas.SeibergWitten.VortexSurface.NearExplicit
import Canon.Lemmas.SeibergWitten.VortexSurface.NearInverses
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbySegment
import Canon.Lemmas.SeibergWitten.VortexSurface.PairRanges
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

/-!
# From exact pairs to explicit ones

Two static curves are exchanged by a complex structure, and the coupled operators at explicit pairs
of both of them have bounded inverses.  Then the exact solutions near these pairs are partners, too.
If the exact solution of the second curve moves straight on to its explicit pair, then the sign
beside the first one does not change.

## Main results

* `SeibergWitten.VortexSurface.IsNearExplicit.eventually_isInvertible`: inverses at explicit pairs.
* `SeibergWitten.VortexSurface.IsNearExplicit.exists_eventually_eq`: **the signs** are the same.
-/

open AffineMap (lineMap)
open ContinuousLinearMap (adjoint)
open FloerAnalysis Filter Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion RealInnerProductSpace
open private IsSlowlySmall.smul from Canon.Lemmas.SeibergWitten.VortexSurface.NearbySegment
open private isInvertible_of_termSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SummandChanges
open private eq_of_compLpL_eq from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Inverses at explicit pairs**: if the linearised equations are invertible at the exact pairs
near them, they are so at the explicit pairs. -/
theorem IsNearExplicit.eventually_isInvertible {w : Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    {x : ℝ → MonopoleFloer.Field Y} (h : IsNearExplicit he u w A φ x) :
    ∀ᶠ ρ in atTop, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {β γ : H →L[ℝ] H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A ρ) (fun _ => φ ρ) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ ((x ρ).1 y)) (fun _ => (x ρ).2) →
      (greenOperator R (.const ℝ γ)).IsInvertible →
        (greenOperator R (.const ℝ β)).IsInvertible := by
  obtain ⟨K, τ₀, τ, -, hτ₀, hτ, h⟩ := h
  replace hτ : τ ≤ 1 / 64 := hτ.trans (by norm_num)
  obtain ⟨ρ₀, h1⟩ := exists_isInvertible_of_isSlowlySmall (he := he) (τ := 1 / 64) hu hu0
    (by norm_num) (by norm_num)
  filter_upwards [h, eventually_ge_atTop 1, eventually_ge_atTop ρ₀] with ρ h hρ1 hρ
  obtain ⟨v, m, V, hS, hV, hx⟩ := h
  intro H _ _ _ ι R β γ hι hβ hγ hi
  have hA : Continuous (A ρ) := hS.contMDiff_form.continuous.comp (.prodMk_right (0 : ℝ))
  have hφ : Continuous (φ ρ) := hS.contMDiff_spinor.continuous.comp (.prodMk_right (0 : ℝ))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hU := hS.isUniformlyOnto.mono (hτ₀.trans hτ) hρ1
  have hV' := hV.mono hτ hρ1
  have h2 := hx.contMDiff.comp (contMDiff_snd (M := ℝ) (I := 𝓘(ℝ, ℝ)))
  have h3 := IsSlowlySmall.smul hV' (contMDiff_direction he u hu hu0).continuous
    hS.contMDiff_unit.continuous hU.continuous_plane hU.continuous_cutoff h2.continuous (s := 0)
    ⟨le_rfl, zero_le_one⟩
  simp only [zero_smul] at h3
  refine h1 (V := fun _ => V) (V' := fun _ _ => 0) hρ hS.contMDiff_unit.continuous
    hS.dotProduct_unit hS.contMDiff_form hS.contMDiff_spinor ⟨max B B', fun _ y =>
      ⟨(hB y trivial).trans (le_max_left _ _), (hB' y trivial).trans (le_max_right _ _)⟩⟩ h2
    contMDiff_const hU hV' h3 hι ?_ ?_ hi
  · simpa only [hx.form_eq, hx.spinor_eq] using hγ
  · simpa using hβ

variable {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}

omit hu hu0 [T2Space Y] in
/-- The exact couplings of a static curve are the same for all static pairs. -/
private theorem WideCurve.IsStaticEnd.coupling_eq {X : WideCurve Y g} {ρ : ℝ} {A φ A' φ' : Y → ℍ[ℝ]}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {s t : CoupledEnd (IntervalFunctions g Z.α Z.β) H} (hs : X.IsStaticEnd he u Z f η ρ A φ ι R s)
    (ht : X.IsStaticEnd he u Z f η ρ A' φ' ι R t) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hη : ∀ j, Continuous (η j)) (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) :
    s.β₁ = t.β₁ ∧ s.n = t.n ∧ s.n' = t.n' := by
  obtain ⟨h1, h2⟩ := hs.isNearCoupling.unique (N₁ := t.n.compLpL 2 volume)
    (N₁' := t.n'.compLpL 2 volume) {
      norm_sub_le := ht.isNearCoupling.norm_sub_le
      abs_inner_sub_le := fun h1 h2 h3 h4 h5 h6 h7 =>
        (ht.isNearCoupling.abs_inner_sub_le h1 h2 h3 h4 h5 h6 h7).trans_eq (by simp)
      norm_le := ht.isNearCoupling.norm_le } hα hβ hη continuous_one
    (hs.isPairOperator.dense_testFields hι)
  exact ⟨(hs.stripTerm_eq 0).symm.trans (ht.stripTerm_eq 0), eq_of_compLpL_eq h1,
    eq_of_compLpL_eq h2⟩

/-- **Exact pairs and explicit ones have the same signs.**  The coupled operators at the explicit
ends `a₀` and `s'` have bounded inverses.  Beside the exact end `a` near `a₀`, the exact end `a'`
near `s'` has the same sign as this end after its last term has moved straight on to that of
`s'`. -/
theorem IsNearExplicit.exists_eventually_eq {X X' : WideCurve Y g} {w w' : Y → Fin 3 → ℝ}
    {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {x x' : ℝ → MonopoleFloer.Field Y} (h : IsNearExplicit he u w A φ x)
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u' : (y : Y) → TangentSpace (𝓡 3) y} (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0' : ∀ x, u' x ≠ 0) (h' : IsNearExplicit he' u' w' A' φ' x') (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hη : ∀ j, Continuous (η j)) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ ρ in atTop, ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'} {𝓛 𝓜 : Type*}
      {β : 𝓛 → WithLp 2 (IntervalFunctions g Z.α Z.β × H) →L[ℝ]
        WithLp 2 (IntervalFunctions g Z.α Z.β × H)}
      {β' : 𝓜 → WithLp 2 (IntervalFunctions g Z.α Z.β × H') →L[ℝ]
        WithLp 2 (IntervalFunctions g Z.α Z.β × H')} {τ₀ τ' J C τ E}
      {a : MovedEnd (IntervalFunctions g Z.α Z.β) H}
      {a₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
      {a' : MovedEnd (IntervalFunctions g Z.α Z.β) H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {l : 𝓛} {l' : 𝓜} {κ : ℝ},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι' V, ι' V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e'))) →
      ArePairSigns (one_mul (1 : ℝ)) (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R'))
        J C β β' τ₀ τ' τ E → ‖J‖ ≤ K →
      -- the ends of the first copy
      termSum a.β₁ (adjoint a.start) = β l →
      (∀ z, (greenOperator R (.const ℝ (a.terms z))).IsInvertible) →
      X.IsStaticEnd he u Z f η ρ (fun y => imQ ((x ρ).1 y)) (x ρ).2 ι R a.toCoupledEnd →
      X.IsStaticEnd he u Z f η ρ (A ρ) (φ ρ) ι R a₀ →
      -- the ends of the second copy
      termSum a'.β₁ (adjoint a'.start) = β' l' →
      (∀ z, (greenOperator R' (.const ℝ (a'.terms z))).IsInvertible) →
      X'.IsStaticEnd he' u' Z f η ρ (fun y => imQ ((x' ρ).1 y)) (x' ρ).2 ι' R' a'.toCoupledEnd →
      X'.IsStaticEnd he' u' Z f η ρ (A' ρ) (φ' ρ) ι' R' s' →
      -- the bounds at the explicit pairs
      0 ≤ κ → κ * (‖a₀.n‖ + ‖a₀.n'‖) ≤ K → κ * (‖s'.n‖ + ‖s'.n'‖) ≤ K →
      IsNearlyLinear K (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C
        (termSum (a₀.path κ 1) (s'.path κ 1)) →
      AreBoundedEnds K Z.green (adjoint R) Z.green (adjoint R') J C κ a₀ s' →
      (∀ z, (greenOperator R' (.const ℝ ((a'.joined s').terms z))).IsInvertible) ∧
      ArePartnerPaths (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) J C (a.path κ)
        (a'.path κ) ∧
      ArePartnerPaths (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) J C (a.path κ)
        ((a'.joined s').path κ) ∧
      ∀ {p : LimitPath β} {q q' : LimitPath β'}, p.1 = (l, ⇑(a.path κ)) →
        q.1 = (l', ⇑((a'.joined s').path κ)) → q'.1 = (l', ⇑(a'.path κ)) → E p q = E p q' := by
  obtain ⟨ε, hε, h1⟩ := ArePairSigns.exists_eq_of_joined.{0} hK
  filter_upwards [eventually_isSmallTerm.{0, 0} h hu hu0 hε,
    eventually_isSmallTerm.{0, 0} h' hu' hu0' hε, eventually_isInvertible.{0} hu hu0 h,
    eventually_isInvertible.{0} hu' hu0' h'] with ρ h2 h2' h3 h3'
  intro H H' _ _ _ _ _ _ ι R ι' R' 𝓛 𝓜 β β' τ₀ τ' J C τ E a a₀ a' s' l l' κ hι hι' hE hJ hl ha hx
    h₀ hl' ha' hx' h₀' hκ hn hn' hC hb
  obtain ⟨e1, e2, e3⟩ := hx.coupling_eq h₀ hα hβ hη hι
  obtain ⟨e1', e2', e3'⟩ := hx'.coupling_eq h₀' hα hβ hη hι'
  have i₁ := hE.isGreenLine_left.isInvertible l
  have i₁' := hE.isGreenLine_right.isInvertible l'
  rw [← hl, e1] at i₁
  rw [← hl', e1'] at i₁'
  have i₂ := ha 1
  have i₂' := ha' 1
  rw [Path.target] at i₂ i₂'
  obtain ⟨h4, h5, h6, h7⟩ := h1 hE hJ hκ (isInvertible_of_termSum i₁).1
    (h3 hι h₀.isPairOperator hx.isPairOperator i₂) (isInvertible_of_termSum i₁').1
    (h3' hι' h₀'.isPairOperator hx'.isPairOperator i₂') hn hn' hC hb e1 e2 e3 e1' e2' e3' ha ha'
    (h2 hι h₀.isPairOperator hx.isPairOperator) (h2' hι' h₀'.isPairOperator hx'.isPairOperator)
  exact ⟨h4, h5, h6, fun hp hq hq' => h7 _ _ _ (congrArg Prod.snd hp) hq hq'⟩

end SeibergWitten.VortexSurface
