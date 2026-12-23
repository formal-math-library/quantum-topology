/-
The clock of a rigid disc in all fine fields of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SignedClocks

/-!
# The clock of a rigid disc in all fine fields

The wide strip of a disc depends on the sizes of a fine field. Its frames have limits at both ends,
and from one end to the other they turn. The number of turns depends on the disc alone. For all late
fields the clock of the disc makes the equation on the strip invertible, with a sign which is that
of the disc.

## Main result

* `SeibergWitten.HeegaardPlug.StripSigns.exists_eventually_isDiscClock`
-/

open FurtherProofs.MonopoleKnot (Weight)
open FarFloer.Signs Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open FloerAnalysis.TR HeegaardFloer Metric FurtherProofs.InstantonKnot Set SymmetricProductSpace
open Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L w δ₀ : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The clock of a rigid disc** in the frames of all late fine fields. The number of turns is
always the same. -/
theorem StripSigns.exists_eventually_isDiscClock (Ω : StripSigns E or P ν δ₀)
    (hA : IsAligning F w A P ν ε δ δ₀)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {x y : E.spinGenerators s} {i : ℤ} (q : RigidDisc y x i)
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)} (hu : Duality.halfTurn u ∈ q.1.2.1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 u 1)
    {H : Fin 1 → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hH : D.AreClocks H) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) {C : ℕ → ℝ}
    {e : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ × ℝ → ℂ}
    (he : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (e j) ∧ ∀ s, ∀ r ∈ Ico 0 ℓ, P j (e j (s, r)) ∈
      points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)))
    (B : PageFunction c → ℝ) :
    let r := Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)
    ∃ (k : ℤ) (G : ℕ → ℝ × ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ))
      (Q : ℕ → ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
        EuclideanSpace ℂ (Fin (E.genus + 1 - 1))) (A' : ℕ → ℝ),
      2 * k = 1 + levelSum Ω.tori x.1.1 - levelSum Ω.tori y.1.1 ∧ ∀ᶠ n in atTop,
      IsWideFrame D P ν (fun j z => e j (z.im, z.re)) (ε n * δ n / 5) (G n) ∧
      ConvergesAtEnd (fun q => (r.frameInChart x.1.1 q).comp (G n q)) (fun s =>
        ((Ω.tori.frameβ x.1.1).restrictScalars ℝ).comp
          ((endRotation (Ω.tori.angle x.1.1) s).comp (Ω.corner (ε n * δ n) x.1.1 0 1 s))) (-1) ∧
      ConvergesAtEnd (fun q => (r.frameInChart y.1.1 q).comp (G n q)) (fun s =>
        ((Ω.tori.frameβ y.1.1).restrictScalars ℝ).comp
          ((endRotation (shiftEnd k (Ω.tori.angle y.1.1)) s).comp
            (Ω.corner (ε n * δ n) y.1.1 k 1 s))) 1 ∧
      Tendsto (pageStripTerm 0 1 (Q n)) atBot (𝓝 (Ω.term (ε n * δ n) (x.1, 0))) ∧
      Tendsto (pageStripTerm 0 1 (Q n)) atTop (𝓝 (Ω.term (ε n * δ n) (y.1, k))) ∧
      ‖Q n‖ ≤ A' n ∧
      ∀ t > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ c' ∈ Icc (1 / 2 : ℝ) 1,
        ∃ (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
            EuclideanSpace ℂ (Fin (E.genus + 1 - 1)))
          (θ : SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1) →L[ℝ] Fin 1 → ℝ),
          (∀ q ∈ strip, S q =
            widePotential r (G n) (-μ / c') ((c' + 2 * μ) / c') (q.1 + q.2 * Complex.I)) ∧
          ‖S - Q n‖ ≤ t ∧ ‖S‖ ≤ A' n ∧
          (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ).IsInvertible ∧
          (∀ v, ‖v‖ ≤ A' n *
            ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ v‖) ∧
          IsDiscClock D (H 0) (G n) (-μ / c') ((c' + 2 * μ) / c') (Q n) (A' n) θ ∧
          ∀ k₀ : Weight × PageFunction c, (∀ t, k₀.1.1 t = (H 0).im (-t)) →
            (∀ q, k₀.2.1 q = -((H 0).re (2 - q.2) * (H 0).weight q.1)) →
            Ω.sign (ε n * δ n) (x.1, 0) (y.1, k) ((clockOperator (timeGreen (intervalInverse 0 1))
              (pageStripTerm 0 1 (Q n)) θ).coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)) =
                (if 0 < discMeans B u 0 (Prod.map Weight.velocity id k₀) then -1 else 1) *
                  (Ω.weight x.1 * Ω.weight y.1 * Ω.parity y.1 * q.sign or) := by
  intro r
  have h0 : Tendsto (fun n => ε n * δ n) atTop (𝓝 0) := by
    simpa using hA.tendsto.mul hA.tendsto_right
  have hsmall : ∀ᶠ n in atTop, ε n * δ n ≤ 1 / 2 ∧ ε n * δ n < ℓ ∧ |C 1| * (ε n * δ n) < δ₀ :=
    ((h0.eventually_le_const (by norm_num)).and (h0.eventually_lt_const hℓ)).and
      (Tendsto.eventually_lt_const (v := 0) hA.pos (by simpa using h0.const_mul |C 1|)) |>.mono
        fun n h => ⟨h.1.1, h.1.2, h.2⟩
  have hex (n : ℕ) (hn : ε n * δ n ≤ 1 / 2 ∧ ε n * δ n < ℓ ∧ |C 1| * (ε n * δ n) < δ₀) :=
    Ω.exists_isDiscClock (ℓ := ε n * δ n) ⟨mul_pos (hA.pos_left n) (hA.pos_right n), hn.1⟩ q hu D hH
      (X := fun j z => e j (z.im, z.re)) (fun j ζ hζ => by
        have h1 := hζ.2.trans hn.2.1
        exact ⟨((he j).1.abs_im_le hκ ζ.im ⟨by linarith [hζ.1], h1⟩).trans_lt
          ((mul_le_mul_of_nonneg_left ((abs_of_pos hζ.1).trans_le hζ.2.le)
            (abs_nonneg _)).trans_lt hn.2.2),
            (he j).2 _ _ ⟨hζ.1.le, h1⟩⟩) B
  obtain ⟨n₀, hn₀⟩ := hsmall.exists
  obtain ⟨k, -, -, -, hk, -⟩ := hex n₀ hn₀
  choose! k' G Q A' h using hex
  refine ⟨k, G, Q, A', hk, hsmall.mono fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h n hn
  obtain rfl : k = k' n := by omega
  exact h2

end SeibergWitten.HeegaardPlug
