/-
Coherent signs on the strip for the rigid discs of a diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Parity
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.SquareStrip.DiscSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.StaticTurns
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WidePotential

/-!
# Signs on the strip

The rigid discs of a diagram have signs, which a system of orientations gives them. They are signs
of operators on the strip, if the signs of these operators are coherent. This file collects what we
know of such operators, in frames that the collars of the curves give near the edges.

At the ends the frames may turn. If each turn changes the sign of an end by `-σ₀`, then the signs of
the two ends of a rigid disc leave a sign that changes by `σ₀` along the disc.

## Main definitions

* `SeibergWitten.HeegaardPlug.StripSigns`: coherent signs on the strip.
* `SeibergWitten.HeegaardPlug.StripSigns.endSign`: the signs of the ends.
* `SeibergWitten.HeegaardPlug.StripSigns.generatorSign`: the signs that the ends leave.

## Main results

* `SeibergWitten.HeegaardPlug.StripSigns.generatorSign_eq`: they change by `σ₀`.
* `SeibergWitten.HeegaardPlug.StripSigns.endSign_mul_endSign`: the two ends of a rigid disc.
-/

open FarFloer.Signs Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold Metric Set
open FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer.CurveFamily MeasureTheory
open FurtherProofs.InstantonKnot SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **Signs of operators on the strip** for the diagram `E`, in the frames of the collars `P`. The
labels of the ends are the generators with the numbers of turns of the frames. The signs are
coherent, whole turns in the middle of the strip keep them, and the rigid discs have the signs that
the orientations `or` give them, up to signs at the generators. -/
structure StripSigns (E : AnalyticDiagram o) (or : E.Orientations)
    (P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface)
    (ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ) (δ : ℝ) where
  /-- The frames of the two tori. -/
  tori : FramedTori (d := E.genus + 1 - 1) (torus (range ∘ E.upper)) (torus (range ∘ E.lower))
  /-- The signs of the generators. -/
  weight : E.Generator → ℤˣ
  /-- Signs that change along each rigid disc. -/
  parity : E.Generator → ℤˣ
  /-- The paths to frames that are those of the collars in the distance `ℓ / 5` from the edges. -/
  corner (ℓ : ℝ) : SymmetricProductSpace E.Surface (E.genus + 1 - 1) → ℤ → ℝ → ℝ →
    (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ)
  /-- The limits of the operators. -/
  term (ℓ : ℝ) : E.Generator × ℤ → IntervalFunctions (E.genus + 1 - 1) 0 1 →L[ℝ]
    IntervalFunctions (E.genus + 1 - 1) 0 1
  /-- The signs of the operators. -/
  sign (ℓ : ℝ) : E.Generator × ℤ → E.Generator × ℤ →
    BorderFunction (SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1))
      (SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1))
  isCornerFrame {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) :
    IsCornerFrame tori P ν δ (ℓ / 5) (corner ℓ)
  isSliceTerm {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (l : E.Generator × ℤ) :
    IsSliceTerm (frameEnd (corner ℓ l.1 l.2 1) (shiftEnd l.2 (tori.angle l.1))) (term ℓ l)
  isGreenLine {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) :
    IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) (term ℓ) (sign ℓ)
  framesTurnSigns {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (x y : E.Generator) (k m j : ℤ) :
    FramesTurnSigns (middleTurn j) (term ℓ) (sign ℓ) (x, j + k) (y, j + m) (x, k) (y, m)
  parity_eq {s : Manifold.VectorFieldClass (𝓡 3) Y} {x y : E.spinGenerators s} {n : ℤ}
    (q : RigidDisc y x n) : parity x.1 = -parity y.1
  odd_levelSum {s : Manifold.VectorFieldClass (𝓡 3) Y} {x y : E.spinGenerators s} {n : ℤ}
    (q : RigidDisc y x n) : Odd (levelSum tori x.1.1 + levelSum tori y.1.1)
  exists_frame {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {x y : E.spinGenerators s} {n : ℤ} (q : RigidDisc y x n)
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)} (hu : Duality.halfTurn u ∈ q.1.2.1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : E.Surface} {m : ℕ}
    (D : RegularDisc p E.upper E.lower z x.1.1 y.1.1 u m)
    {X : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → ℂ}
    (hX : ∀ j (ζ : ℂ), ζ.re ∈ Ioo 0 ℓ → |(X j ζ).im| < δ ∧ P j (X j ζ) ∈
      points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - ζ.re), ζ.im))) :
    let r := Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)
    ∃ (k : ℤ) (G : ℝ × ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ))
      (Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
        EuclideanSpace ℂ (Fin (E.genus + 1 - 1))),
      2 * k = 1 + levelSum tori x.1.1 - levelSum tori y.1.1 ∧
      IsWideFrame D P ν X (ℓ / 5) G ∧
      ConvergesAtEnd (fun q => (r.frameInChart x.1.1 q).comp (G q)) (fun s =>
        ((tori.frameβ x.1.1).restrictScalars ℝ).comp
          ((endRotation (tori.angle x.1.1) s).comp (corner ℓ x.1.1 0 1 s))) (-1) ∧
      ConvergesAtEnd (fun q => (r.frameInChart y.1.1 q).comp (G q)) (fun s =>
        ((tori.frameβ y.1.1).restrictScalars ℝ).comp
          ((endRotation (shiftEnd k (tori.angle y.1.1)) s).comp (corner ℓ y.1.1 k 1 s))) 1 ∧
      (∀ q ∈ strip, Q q = widePotential r G 0 1 (q.1 + q.2 * Complex.I)) ∧
      (∀ ε > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ c ∈ Icc (1 / 2 : ℝ) 1,
        ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
          EuclideanSpace ℂ (Fin (E.genus + 1 - 1)), (∀ q ∈ strip, S q =
            widePotential r G (-μ / c) ((c + 2 * μ) / c) (q.1 + q.2 * Complex.I)) ∧
          ‖S - Q‖ ≤ ε) ∧
      Tendsto (pageStripTerm 0 1 Q) atBot (𝓝 (term ℓ (x.1, 0))) ∧
      Tendsto (pageStripTerm 0 1 Q) atTop (𝓝 (term ℓ (y.1, k))) ∧
      HasClockSign r G (sign ℓ (x.1, 0) (y.1, k)) (weight x.1 * weight y.1 * parity y.1 * q.sign or)

namespace StripSigns

variable {E : AnalyticDiagram o} {or : E.Orientations}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ : ℝ}
  (Ω : StripSigns E or P ν δ)

/-- The sign of the end with the label `l`, if each turn of its frame changes the sign by `-σ₀`. -/
def endSign (σ₀ : ℤˣ) (l : E.Generator × ℤ) : ℤˣ :=
  Ω.weight l.1 * (-σ₀) ^ (l.2 + levelSum Ω.tori l.1.1 / 2)

/-- The sign of the generator `x` which is left in the signs of the rigid discs that end there. -/
def generatorSign (σ₀ : ℤˣ) (x : E.Generator) : ℤˣ :=
  Ω.parity x * (-σ₀) ^ levelSum Ω.tori x.1

/-- **The signs of the generators change by `σ₀`** along each rigid disc. -/
theorem generatorSign_eq (σ₀ : ℤˣ) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {x y : E.spinGenerators s} {n : ℤ} (q : RigidDisc x y n) :
    Ω.generatorSign σ₀ y.1 = σ₀ * Ω.generatorSign σ₀ x.1 := by
  obtain ⟨c, hc⟩ := Ω.odd_levelSum q
  have h1 : levelSum Ω.tori y.1.1 = 2 * c + 1 - levelSum Ω.tori x.1.1 := by omega
  rw [generatorSign, generatorSign, Ω.parity_eq q, h1, zpow_sub, zpow_add, zpow_mul, zpow_one,
    Int.units_inv_eq_self]
  have h2 : (-σ₀) ^ (2 : ℤ) = 1 := Int.units_sq (-σ₀)
  rw [h2, one_zpow, one_mul]
  simp only [neg_mul, mul_neg, neg_neg]
  exact mul_left_comm _ _ _

/-- **The signs of the ends of a rigid disc** leave the sign of the generator `x`. -/
theorem endSign_mul_endSign (σ₀ : ℤˣ) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {x y : E.spinGenerators s} {n : ℤ} (q : RigidDisc y x n) {k : ℤ}
    (hk : 2 * k = 1 + levelSum Ω.tori x.1.1 - levelSum Ω.tori y.1.1) :
    Ω.weight x.1 * Ω.weight y.1 * Ω.parity y.1 * Ω.endSign σ₀ (x.1, 0) * Ω.endSign σ₀ (y.1, k) =
      -Ω.generatorSign σ₀ x.1 := by
  have h1 : levelSum Ω.tori x.1.1 = 0 + levelSum Ω.tori x.1.1 / 2 +
      (k + levelSum Ω.tori y.1.1 / 2) := by omega
  rw [generatorSign, Ω.parity_eq q, h1, zpow_add, endSign, endSign]
  have h2 (a b c d e : ℤˣ) : a * b * c * (a * d) * (b * e) = -(-c * (d * e)) := by
    have h3 : a * b * c * (a * d) * (b * e) = a * a * (b * b) * (c * (d * e)) := by ac_rfl
    rw [h3, Int.units_mul_self, Int.units_mul_self, one_mul, one_mul, neg_mul, neg_neg]
  exact h2 _ _ _ _ _

end StripSigns

end SeibergWitten.HeegaardPlug
