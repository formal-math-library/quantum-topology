/-
Signs beside the explicit end of a partner.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.StraightLimits

/-!
# Signs beside the explicit end of a partner

A wide curve at rest is exchanged with a partner, and the coupled operators at the explicit pairs of
both curves have bounded inverses. We show that the path of limits of the partner may end at its
exact pair or at its explicit pair: the sign beside the exact pair of the curve is the same.

## Main results

* `SeibergWitten.VortexSurface.IsNearExplicit.eventually_exists_isStaticEnd`: the explicit end.
* `SeibergWitten.VortexSurface.IsNearExplicit.eventually_eq_of_isCopy`: **both signs** are the same.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum SeibergWitten.VortexLine
open Set UniformSpace
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {w₀ : Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {x : ℝ → MonopoleFloer.Field Y}
  (h : IsNearExplicit he u w₀ A φ x) {X : WideCurve Y g}
include h

/-- **The opposite operators of all data** are coupled to the strip at the explicit pairs. -/
theorem IsNearExplicit.eventually_exists_isStaticEnd [ConnectedSpace Y]
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.IsStatic Z.c)
    (hXZ : X.Z = ∅) (hS : ∀ t, X.stripTerm Z t = X.stripTerm Z 0) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) {v w : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c)
    (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) :
    ∀ᶠ ρ in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {b : V},
      let D := P.datum b
      AreOpposite e D.frame u D.field 0 0 → ∀ {β : D.ZeroTerm}, (D.line (.const ℝ β)).IsInvertible →
      let ι (V : ℝ → Y → SpinorPair) := D.oppositePath 1 (turnBack (fun _ => v) w 1 V)
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) ∧
      ∃ s : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)),
        X.IsStaticEnd he u Z f η ρ (A ρ) (φ ρ) ι (oppositeOperator (D.green β)) s := by
  obtain ⟨ρ₀, h1⟩ := hX.exists_isStaticEnd_oppositeOperator hs hXZ hS hf hη
  obtain ⟨_, _, _, -, -, -, h2⟩ := h
  filter_upwards [h2, eventually_ge_atTop ρ₀] with ρ ⟨_, _, _, h2, _⟩ hρ
  have h3 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have hA := h2.contMDiff_form.comp h3
  have hφ := h2.contMDiff_spinor.comp h3
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  intro V _ _ P b D ho β hβ ι
  have h4 : IsTurned D 1 0 (fun _ => v) w := ⟨⟨contMDiff_const, fun _ => norm_one⟩, contMDiff_const,
    hv.comp contMDiff_snd, hw, fun _ y => hc.trans_le (hvw y), fun h => absurd rfl h⟩
  exact ⟨fun U U' hU hU' => h4.inner_oppositePath he ho hU hU',
    h1 P b hρ hβ ho h4.1 hv hw hc hvw hA hφ⟩

/-- **The exact pair and the explicit pair of the partner have the same sign.** -/
theorem IsNearExplicit.eventually_eq_of_isCopy (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) {Q : Partner Y g} {w₁ : Y → Fin 3 → ℝ}
    (h' : IsNearExplicit Q.isFrame Q.field w₁ (Q.form · 0) (Q.spinor · 0) Q.monopole)
    (hQ : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, Q.field x⟩ : TangentBundle (𝓡 3) Y))) (hQ0 : ∀ x, Q.field x ≠ 0) (hα : Z.α ≤ 0)
    (hβ : 1 ≤ Z.β) (hη : ∀ j, Continuous (η j)) {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hB : ∀ᶠ ρ in atTop, X.HasBoundedEnds he u Z f η v (A ρ) (φ ρ) Q K ρ) :
    ∀ᶠ ρ in atTop, ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'} {𝓛 𝓜 : Type}
      {b : 𝓛 → WithLp 2 (IntervalFunctions g Z.α Z.β × H) →L[ℝ]
        WithLp 2 (IntervalFunctions g Z.α Z.β × H)}
      {b' : 𝓜 → WithLp 2 (IntervalFunctions g Z.α Z.β × H') →L[ℝ]
        WithLp 2 (IntervalFunctions g Z.α Z.β × H')} {τ₀ τ' J C τ E} {l : 𝓛} {l' : 𝓜}
      {a : MovedEnd (IntervalFunctions g Z.α Z.β) H}
      {a₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
      {a' : MovedEnd (IntervalFunctions g Z.α Z.β) H'}
      {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ArePairSigns (one_mul (1 : ℝ)) (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R'))
        J C b b' τ₀ τ' τ E →
      -- the ends of the curve
      termSum a.β₁ (adjoint a.start) = b l →
      (∀ z, (greenOperator R (.const ℝ (a.terms z))).IsInvertible) →
      X.IsStaticEnd he u Z f η ρ (fun y => imQ ((x ρ).1 y)) (x ρ).2 ι R a.toCoupledEnd →
      X.IsStaticEnd he u Z f η ρ (A ρ) (φ ρ) ι R a₀ →
      -- the ends of the partner
      termSum a'.β₁ (adjoint a'.start) = b' l' →
      (∀ z, (greenOperator R' (.const ℝ (a'.terms z))).IsInvertible) →
      Q.curve.IsStaticEnd Q.isFrame Q.field Z f η ρ (fun y => imQ ((Q.monopole ρ).1 y))
        (Q.monopole ρ).2 ι' R' a'.toCoupledEnd →
      Q.IsCopy v he u Z f η ρ ι R ι' R' s B J C →
      let κ := Z.M / Z.r
      (∀ z, (greenOperator R' (.const ℝ ((a'.joined s).terms z))).IsInvertible) ∧
      ArePartnerPaths (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) J C (a.path κ)
        (a'.path κ) ∧
      ArePartnerPaths (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) J C (a.path κ)
        ((a'.joined s).path κ) ∧
      ∀ {p : LimitPath b} {q q' : LimitPath b'}, p.1 = (l, ⇑(a.path κ)) →
        q.1 = (l', ⇑((a'.joined s).path κ)) → q'.1 = (l', ⇑(a'.path κ)) → E p q = E p q' := by
  filter_upwards [IsNearExplicit.exists_eventually_eq.{0, 0} (X := X) (X' := Q.curve) (f := f) hu
    hu0 h hQ hQ0 h' hα hβ hη hK, hB] with ρ h2 hB
  intro H H' _ _ _ _ _ _ ι R ι' R' 𝓛 𝓜 b b' τ₀ τ' J C τ E l l' a a₀ a' s B hι hE hl ha hx ha₀ hl'
    ha' hx' hJ κ
  obtain ⟨hκ, n₁, n₂, h5, h6, h7, -⟩ := hB hι ha₀ hJ
  refine h2 hι (fun U U' hU hU' => hJ.inner_eq hU hU') hE ?_ hl ha hx ha₀ hl' ha' hx' hJ.isStaticEnd
    hκ.1.le n₁ n₂ h7 h6
  exact (J.opNorm_le_bound zero_le_one fun x => by rw [hJ.norm_apply, one_mul]).trans hK

end SeibergWitten.VortexSurface
