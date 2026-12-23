/-
The frame and the potential of a constant disc with whole turns.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndTerms

/-!
# Constant discs with whole turns

The frame along a disc of a Heegaard diagram turns some whole times between the two ends. So at one
of the ends it is the frame of the constant disc with whole turns in the middle of the strip.

## Main results

* `SeibergWitten.HeegaardPlug.StripSigns.restFrame_middleTurn`: the frames at the corners with whole
  turns.
* `SeibergWitten.HeegaardPlug.StripSigns.exists_isWideFrame_turned`: **a constant disc has a frame
  with whole turns** that does not move, and its operators are invertible with one bound.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer FurtherProofs.InstantonKnot Set SymmetricProductSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold
open private re_discPlace_eq from Canon.Lemmas.SeibergWitten.HeegaardPlug.RestPotential
open private eq_endPotential from Canon.Lemmas.SeibergWitten.HeegaardPlug.EndTerms

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.StripSigns

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {w δ ℓ : ℝ}

/-- **The frame at a corner with whole turns.** -/
theorem restFrame_middleTurn (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2))
    (x : E.Generator) (k : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : Fin (E.genus + 1 - 1) → ℂ) :
    Ω.restFrame ℓ x s (middleTurn k s v) = Ω.tori.frameβ x.1
      (endRotation (shiftEnd k (Ω.tori.angle x.1)) s (Ω.corner ℓ x.1 k 1 s v)) := by
  have h1 := (Ω.isCornerFrame hℓ).endRotation_mul x.2.symm k 1 hs
  rw [movedTurn_of_ge k (by norm_num)] at h1
  rw [restFrame, shiftEnd_zero]
  exact congrArg (Ω.tori.frameβ x.1) (DFunLike.congr_fun h1 v).symm

/-- **The frame and the potential of a constant disc with `k` whole turns.** Both do not move. The
potential is the one without turns, in the frames with `k` turns, and the operator with it is
invertible, with one bound for all wide strips which are short enough. -/
theorem exists_isWideFrame_turned (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2))
    (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim E.upper E.lower j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : E.Surface} {x : E.Generator}
    (D : RegularDisc p E.upper E.lower z x.1 x.1 (.const _ x.1) 0)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1)
    (k : ℤ) :
    ∃ G : ℝ × ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ),
      IsWideFrame D P ν (fun j _ => x' j) (ℓ / 5) G ∧
      (∀ q ∈ strip, ∀ v, GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G q v) =
        Ω.restFrame ℓ x q.1 (middleTurn k q.1 v)) ∧
      ∃ A : ℝ, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
        ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
          EuclideanSpace ℂ (Fin (E.genus + 1 - 1)), ‖S‖ ≤ A ∧
          (∀ {S₁ S₂}, (∀ q ∈ strip, S₁ q = Ω.restPotential ℓ ε μ x q.1) →
            IsFramePotential (fun s => middleTurn k (discPlace ε μ s).re) S₁ S₂ →
              ∀ q ∈ strip, S q = S₂ q) ∧
          (∀ q ∈ strip, S q =
            widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G
              (-μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) (q.1 + q.2 * I)) ∧
          ∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1) →L[ℝ] Fin k → ℝ,
            ‖w‖ ≤ A ∧
            let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) w
            T.IsInvertible ∧ ∀ x, ‖x‖ ≤ A * ‖T x‖ := by
  obtain ⟨δ', hδ', hPd⟩ := exists_disjoint_collars hw hδ fun j => (hP j).1
  have hΓ := (Ω.isCornerFrame hℓ).mono hδ'.2
  obtain ⟨G, hG, hGE⟩ := hΓ.exists_isWideFrame (by linarith [hℓ.2])
    (fun j => ⟨(hP j).1.mono hδ'.2, (hP j).2.mono hδ'.2⟩) hPd D (X := fun j => x' j)
      (fun j => ⟨by simpa using hδ'.1, hx' j⟩) k
  obtain ⟨Q, hQ, hQS⟩ := (Ω.isCornerFrame hℓ).exists_potential ⟨x.2.2, x.2.1⟩
    (Ω.isSliceTerm hℓ (x, k))
  obtain ⟨A, ε₀, hε₀, hA⟩ := exists_forall_clockOperator (Q := Q)
    (R := timeGreen (intervalInverse 0 1)) (by
      rw [hQ]
      exact (Ω.isGreenLine hℓ).isInvertible (x, k))
  obtain ⟨μ₀, hμ₀, hS⟩ := hQS ε₀ hε₀
  refine ⟨G, hG, fun q hq v => (hGE q hq v).trans (Ω.restFrame_middleTurn hℓ x k hq.1 v).symm, A,
    μ₀, hμ₀, fun μ hμ ε hε => ?_⟩
  obtain ⟨S, hS1, hS2⟩ := hS μ hμ (1 - 2 * ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
  obtain ⟨h1, h2⟩ := hA S hS1
  have hS3 (q : ℝ × ℝ) (hq : q ∈ strip) : S q =
      widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G
        (-μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) (q.1 + q.2 * I) := by
    refine (hS2 q hq).trans ?_
    have h4 : (q.1 + q.2 * I : ℂ).re = q.1 := by simp
    rw [widePotential, h4, re_discPlace_eq hμ.1 hε.2,
      hΓ.gaugePotential_eq hG hGE ⟨re_discPlace_mem hμ.1 hε.2 hq.1, mem_univ _⟩]
  refine ⟨S, h1, fun {S₁ S₂} h3 h4 q hq => ?_, hS3, h2⟩
  rw [eq_endPotential Ω hℓ (by linarith [hε.2]) hμ.1.le h4 hq (h3 q hq)]
  refine (hS2 q hq).trans ?_
  rw [re_discPlace_eq hμ.1 hε.2]
  rfl

end SeibergWitten.HeegaardPlug.StripSigns
