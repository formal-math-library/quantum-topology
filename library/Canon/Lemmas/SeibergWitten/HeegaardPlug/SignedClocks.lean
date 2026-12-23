/-
The clocks of rigid discs with the signs that a diagram gives them.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscVelocity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscClocks

/-!
# Signed clocks of rigid discs

The linearised equation of a rigid disc with the clock of one of its points is invertible, and it
has the sign of the disc. Near the edges the frame along the disc is the one of the collars.

## Main definition

* `SeibergWitten.HeegaardPlug.IsDiscClock`: the clock of a disc as a form on the functions on the
  strip.

## Main result

* `SeibergWitten.HeegaardPlug.StripSigns.exists_isDiscClock`: **the clock of a rigid disc** has its
  sign.
-/

open FarFloer.Signs Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open FloerAnalysis.TR HeegaardFloer MeasureTheory Metric FurtherProofs.InstantonKnot Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (Weight)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g n : ℕ} {a b : Fin g → Circle → S} {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {K : Set S}

/-- On functions on the strip `[0, 1] × ℝ` with the coordinate `m + k ζ` the form `θ` is the clock
`C` of the disc `D`, in the frame `G`. With this clock the equation with the potential `Q` is
invertible. The number `A` bounds the clock and the solutions. -/
structure IsDiscClock (D : RegularDisc p a b z x y u n)
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K)
    (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (m k : ℝ)
    (Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) (A : ℝ)
    (θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ) : Prop where
  norm_le : ‖θ‖ ≤ A
  apply_eq {α β : ℝ} {f : ℂ → EuclideanSpace ℂ (Fin g)}
    {v : SquarePaths (IntervalFunctions g α β)} (hα : α ≤ 0) (hβ : 1 ≤ β)
    (hf : AEStronglyMeasurable f) (hv : IsPlanePath f v) :
    θ ((changeInterval α β 0 1).compLpL 2 volume v) 0 =
      ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
        pointVelocity D.chart C.chart C.center C.radius ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im))
          (G (ζ.re, ζ.im) (f (m + k * ζ)).ofLp)⟫
  isInvertible : ((clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 Q) θ).coprod
    (0 : (Fin 0 → ℝ) →L[ℝ] _)).IsInvertible
  norm_le_mul (x : SquarePaths (IntervalFunctions g 0 1) × (Fin 0 → ℝ)) :
    ‖x‖ ≤ A * ‖(clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 Q) θ).coprod
      (0 : (Fin 0 → ℝ) →L[ℝ] _) x‖

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ ℓ : ℝ}

/-- **The clock of a rigid disc has its sign**, in a frame that is the one of the collars near the
edges. The equation with the clock stays invertible for the potential `S` of a strip which is wider
than the disc by `μ / c'` at each edge. The number `A` bounds everything for all small `μ`. -/
theorem StripSigns.exists_isDiscClock (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2))
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {x y : E.spinGenerators s} {n : ℤ} (q : RigidDisc y x n)
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)} (hu : Duality.halfTurn u ∈ q.1.2.1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 u 1)
    {H : Fin 1 → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hH : D.AreClocks H) {X : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → ℂ}
    (hX : ∀ j (ζ : ℂ), ζ.re ∈ Ioo 0 ℓ → |(X j ζ).im| < δ ∧ P j (X j ζ) ∈
      points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - ζ.re), ζ.im)))
    (B : PageFunction c → ℝ) :
    let r := Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)
    ∃ (k : ℤ) (G : ℝ × ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ))
      (Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
        EuclideanSpace ℂ (Fin (E.genus + 1 - 1))) (A : ℝ),
      2 * k = 1 + levelSum Ω.tori x.1.1 - levelSum Ω.tori y.1.1 ∧
      IsWideFrame D P ν X (ℓ / 5) G ∧
      ConvergesAtEnd (fun q => (r.frameInChart x.1.1 q).comp (G q)) (fun s =>
        ((Ω.tori.frameβ x.1.1).restrictScalars ℝ).comp
          ((endRotation (Ω.tori.angle x.1.1) s).comp (Ω.corner ℓ x.1.1 0 1 s))) (-1) ∧
      ConvergesAtEnd (fun q => (r.frameInChart y.1.1 q).comp (G q)) (fun s =>
        ((Ω.tori.frameβ y.1.1).restrictScalars ℝ).comp
          ((endRotation (shiftEnd k (Ω.tori.angle y.1.1)) s).comp (Ω.corner ℓ y.1.1 k 1 s))) 1 ∧
      Tendsto (pageStripTerm 0 1 Q) atBot (𝓝 (Ω.term ℓ (x.1, 0))) ∧
      Tendsto (pageStripTerm 0 1 Q) atTop (𝓝 (Ω.term ℓ (y.1, k))) ∧ ‖Q‖ ≤ A ∧
      ∀ t > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ c' ∈ Icc (1 / 2 : ℝ) 1,
        ∃ (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
            EuclideanSpace ℂ (Fin (E.genus + 1 - 1)))
          (θ : SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1) →L[ℝ] Fin 1 → ℝ),
          (∀ q ∈ strip, S q =
            widePotential r G (-μ / c') ((c' + 2 * μ) / c') (q.1 + q.2 * Complex.I)) ∧
          ‖S - Q‖ ≤ t ∧ ‖S‖ ≤ A ∧
          (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ).IsInvertible ∧
          (∀ v, ‖v‖ ≤
            A * ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ v‖) ∧
          IsDiscClock D (H 0) G (-μ / c') ((c' + 2 * μ) / c') Q A θ ∧
          ∀ k₀ : Weight × PageFunction c, (∀ t, k₀.1.1 t = (H 0).im (-t)) →
            (∀ q, k₀.2.1 q = -((H 0).re (2 - q.2) * (H 0).weight q.1)) →
            Ω.sign ℓ (x.1, 0) (y.1, k) ((clockOperator (timeGreen (intervalInverse 0 1))
              (pageStripTerm 0 1 Q) θ).coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)) =
                (if 0 < discMeans B u 0 (Prod.map Weight.velocity id k₀) then -1 else 1) *
                  (Ω.weight x.1 * Ω.weight y.1 * Ω.parity y.1 * q.sign or) := by
  intro r
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  obtain ⟨k, G, Q, hk, hG, hGx, hGy, hQ, hS, hs, ht, hsign⟩ := Ω.exists_frame hℓ q hu D hX
  have hxy : y.1.1 ≠ x.1.1 := fun h => by
    have h1 := Ω.parity_eq q
    rw [← Subtype.ext h] at h1
    exact (units_ne_neg_self _ h1)
  obtain ⟨k₀, hk₀, hk₀', h0⟩ := discMeans_ne_zero hxy D hH
  obtain ⟨A, hA, h⟩ := exists_clockOperator D (H 0) hG.contDiffOn.continuousOn (Ω.isGreenLine hℓ)
    hsign hQ hs ht hk₀ hk₀' (h0 B)
  obtain ⟨t₁, ht₁, h'⟩ := exists_isInvertible_clockOperator_of_near (E.genus + 1 - 1) A
  have hA1 : A ≤ 2 * |A| + 1 := by linarith [le_abs_self A, abs_nonneg A]
  refine ⟨k, G, Q, 2 * |A| + 1, hk, hG, hGx, hGy, hs, ht, hA.trans hA1, fun t ht => ?_⟩
  obtain ⟨μ₀, hμ₀, hS⟩ := hS (min t (min t₁ 1)) (by positivity)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min μ₀ (ρ / 8), by positivity, fun μ hμ c' hc' => ?_⟩
  obtain ⟨S, hS1, hS2⟩ := hS μ ⟨hμ.1, hμ.2.trans (min_le_left _ _)⟩ c' hc'
  obtain ⟨hSt, hS2⟩ := le_min_iff.1 hS2
  obtain ⟨hSt₁, hS1'⟩ := le_min_iff.1 hS2
  have hμρ := hμ.2.trans (min_le_right _ _)
  have hc0 : 0 < c' := by linarith [hc'.1]
  have h1 : μ / c' ≤ 2 * μ := by
    rw [div_le_iff₀ hc0]
    nlinarith [hc'.1, hμ.1]
  have h2 : 0 < μ / c' := div_pos hμ.1 hc0
  obtain ⟨θ, h3, h4, h5, h6, h7⟩ := h (y := (-μ / c', (c' + 2 * μ) / c')) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, neg_div, abs_neg,
      abs_of_pos h2, add_div, div_self hc0.ne', add_sub_cancel_left, mul_div_assoc,
      abs_of_pos (by positivity)]
    constructor <;> linarith)
  obtain ⟨h8, h9⟩ := h' hSt₁ h5 h6
  refine ⟨S, θ, hS1, hSt, ?_, h8, fun v => (h9 v).trans ?_, ⟨h3.trans hA1, h4, h5, fun v =>
    (h6 v).trans (mul_le_mul_of_nonneg_right hA1 (norm_nonneg _))⟩, fun k₁ hk₁ hk₁' => ?_⟩
  · have h10 := norm_le_norm_add_norm_sub' S Q
    linarith [le_abs_self A, abs_nonneg A]
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain rfl : k₁ = k₀ := Prod.ext (Subtype.ext (funext fun t => (hk₁ t).trans (hk₀ t).symm))
    (Subtype.ext (funext fun q => (hk₁' q).trans (hk₀' q).symm))
  exact h7

end SeibergWitten.HeegaardPlug
