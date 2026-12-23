/-
The limits of two curves at rest that can be exchanged are partners.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.NearExplicit
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingBounds

/-!
# Paths of static limits

The sign of a pair of static ends compares the operators of two curves at rest which can be
exchanged. For this the paths from the official limits of both ends to their coupled limits have to
be partners: beside each other they become complex linear, and all operators are invertible. This is
so for solutions of the Seiberg-Witten equations near explicit pairs.

## Main definitions

* `SeibergWitten.VortexSurface.WideCurve.IsMovedEnd`: the path of the limits of a curve at rest.
* `SeibergWitten.VortexSurface.StripSize.HasPartnerPaths`: such paths of two curves are partners.

## Main result

* `SeibergWitten.VortexSurface.exists_hasPartnerPaths`: **this is so for all wide strips.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe v

variable {g : ℕ}

section End

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The path of static limits `s`** of the curve `X` at the scale `ρ`, in the coordinates `ι`. It
ends at the pair `x`. The explicit pair `(A, φ)` has a term too, and all limits are invertible. -/
structure WideCurve.IsMovedEnd (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ)
    (ρ : ℝ) (A φ : Y → ℍ[ℝ]) (x : MonopoleFloer.Field Y) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : (ℝ → Y → SpinorPair) → SquarePaths H)
    (R : PathOperator H) (s : MovedEnd (IntervalFunctions g Z.α Z.β) H) (X : WideCurve Y g) :
    Prop where
  inner_eq {V V' : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V') :
    ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))
  isStaticEnd : X.IsStaticEnd he u Z f η ρ (fun y => imQ (x.1 y)) x.2 ι R s.toCoupledEnd
  exists_isPairOperator : ∃ β, IsPairOperator he u ι R (.const ℝ β) (fun _ => A) fun _ => φ
  isInvertible (z : unitInterval) : (greenOperator R (.const ℝ (s.terms z))).IsInvertible

/-- Static limits at another pair. -/
private theorem WideCurve.IsStaticEnd.of_isPairOperator
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
    {ρ : ℝ} {A φ A' φ' : Y → ℍ[ℝ]} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H} {X : WideCurve Y g}
    (h : X.IsStaticEnd he u Z f η ρ A φ ι R s) {β : H →L[ℝ] H}
    (hβ : IsPairOperator he u ι R (.const ℝ β) (fun _ => A') fun _ => φ') :
    X.IsStaticEnd he u Z f η ρ A' φ' ι R { s with β₂ := β } :=
  ⟨h.isStatic, h.stripTerm_eq, hβ, fun ha hx hy => (h.isNearCoupling.norm_sub_le ha hx hy).trans_eq
    (by rw [zero_mul]), fun hx hb hbc hV hχ hχI hχ1 =>
      (h.isNearCoupling.abs_inner_sub_le hx hb hbc hV hχ hχI hχ1).trans_eq
        (by simp only [zero_mul]), h.isNearCoupling.norm_le⟩

end End

/-- **Partners over the strip `Z`**, whose edges are cut off by `η`: the paths of static limits of
two curves at rest are partners if both curves can be exchanged. -/
def StripSize.HasPartnerPaths (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ) : Prop :=
  ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ}
    {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
    {Q : Partner Y g} {l l' : Y → Fin 3 → ℝ} {x x' : ℝ → MonopoleFloer.Field Y}, X.Z = ∅ →
    X.HasLine he u Z f θ (m := 0) (n := 0) nofun (fun _ => nofun) A φ z →
    X.HasPartner he u w Z f θ (m := 0) nofun A φ Q →
    (Q.firstCopy he u w θ A φ X).HasMildChange → Q.toCurveCopy.HasMildChange →
    (greenOperator Z.green (.const ℝ (X.stripTerm Z 0))).IsInvertible →
    (greenOperator Z.green (.const ℝ (Q.curve.stripTerm Z 0))).IsInvertible →
    (∀ ρ t, A ρ t = A ρ 0 ∧ φ ρ t = φ ρ 0) → IsNearExplicit he u l (A · 0) (φ · 0) x →
    IsNearExplicit Q.isFrame Q.field l' (Q.form · 0) (Q.spinor · 0) x' → ∀ᶠ ρ in atTop,
      ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
        {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
        {s : MovedEnd (IntervalFunctions g Z.α Z.β) H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'}
        {R' : PathOperator H'} {s' : MovedEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
        X.IsMovedEnd he u Z f η ρ (A ρ 0) (φ ρ 0) (x ρ) ι R s →
        Q.curve.IsMovedEnd Q.isFrame Q.field Z f η ρ (Q.form ρ 0) (Q.spinor ρ 0) (x' ρ) ι' R' s' →
        (∀ {s}, Q.curve.IsStaticEnd Q.isFrame Q.field Z f η ρ (Q.form ρ 0) (Q.spinor ρ 0) ι' R' s →
          Q.IsCopy w he u Z f η ρ ι R ι' R' s B J C) →
        ArePartnerPaths (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) J C
          (s.path (Z.M / Z.r)) (s'.path (Z.M / Z.r))

/-- **Solutions near explicit pairs are partners**: the limits of the operators of two curves at
rest. -/
theorem exists_hasPartnerPaths (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η _ _ => Z.HasPartnerPaths.{v} f η := by
  refine (exists_hasBoundedEnds.{v} B hf).mono ?_
  intro Z η _ _ _ _ h1 Y _ _ _ _ _ _ _ e he u w θ A φ z X Q l l' x x' hX h hQ hP hP' hS hS' hA hx
    hx'
  obtain ⟨K₀, h1⟩ := h1 hX h hQ hP hP' hS hS' hA
  obtain ⟨K, hK, hK0⟩ : ∃ K ≥ 1, K₀ ≤ K := ⟨max 1 K₀, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨ε, hε, h2⟩ := AreBoundedEnds.exists_of_isSmallTerm.{0} hK
  have hw := h.isWide.isCurveSetting
  have hw' := hQ.exists_hasLine.isWide.isCurveSetting
  filter_upwards [h1 K hK0, hx.eventually_isSmallTerm hw.contMDiff_field hw.field_ne_zero hε,
    hx'.eventually_isSmallTerm hw'.contMDiff_field hw'.field_ne_zero hε] with ρ h1 h3 h4
  intro H H' _ _ _ _ _ _ ι R s ι' R' s' B J C hs hs' hJ
  obtain ⟨β, hβ⟩ := hs.exists_isPairOperator
  obtain ⟨β', hβ'⟩ := hs'.exists_isPairOperator
  have h5 := hJ (hs'.isStaticEnd.of_isPairOperator hβ')
  obtain ⟨hκ, n₁, n₂, h6, h7, h8, h9⟩ := h1 (fun _ _ => hs.inner_eq)
    (hs.isStaticEnd.of_isPairOperator hβ) h5
  have hi : (greenOperator Z.green (.const ℝ s.β₁)).IsInvertible := by
    rwa [← hs.isStaticEnd.stripTerm_eq 0]
  have hi' : (greenOperator Z.green (.const ℝ s'.β₁)).IsInvertible := by
    rwa [← hs'.isStaticEnd.stripTerm_eq 0]
  have hJ1 : ‖J‖ ≤ K := J.opNorm_le_bound (by linarith) fun x => by
    rw [h5.norm_apply]
    exact le_mul_of_one_le_left (norm_nonneg _) hK
  have h10 := h2 h5.isComplexFor hJ1 hκ.1.le (s := { s.toCoupledEnd with β₂ := β })
    (s' := { s'.toCoupledEnd with β₂ := β' }) hi h6.isInvertible_snd hi' h9 n₁ n₂ h8 h7
    (h3 (fun _ _ => hs.inner_eq) hβ hs.isStaticEnd.isPairOperator)
    (h4 (fun _ _ => hs'.inner_eq) hβ' hs'.isStaticEnd.isPairOperator)
  simp only [add_sub_cancel] at h10
  exact h10.arePartnerPaths_moved h5.isComplexFor hi hs.isInvertible hi' hs'.isInvertible

end SeibergWitten.VortexSurface
