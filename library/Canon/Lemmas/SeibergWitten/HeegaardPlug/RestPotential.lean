/-
The potential of a constant disc over the wide strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearPotentials
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideRegion

/-!
# Constant discs over the wide strip

A generator of a Heegaard diagram is a constant disc. We give its potential over the wide strip in
the frame of its label, and a bound for the operator with this potential.

## Main definitions

* `SeibergWitten.HeegaardPlug.StripSigns.restPotential`: the potential.
* `SeibergWitten.HeegaardPlug.StripSigns.restFrame`: the frame.

## Main results

* `SeibergWitten.HeegaardPlug.StripSigns.exists_restPotential`: the operators with this potential
  are invertible, with one bound.
* `SeibergWitten.HeegaardPlug.StripSigns.exists_isWideFrame_const`: **a constant disc has a frame
  that does not move**, and its operators are invertible with one bound.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer FurtherProofs.InstantonKnot Set SymmetricProductSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- The frames at the corners, for thinner collars. -/
theorem IsCornerFrame.mono {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S}
    {F : FramedTori (d := g) (torus (range ∘ a)) (torus (range ∘ b))} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {δ δ' ℓ : ℝ}
    {Γ : SymmetricProductSpace S g → ℤ → ℝ → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (h : IsCornerFrame F P ν δ ℓ Γ) (hδ : δ' ≤ δ) : IsCornerFrame F P ν δ' ℓ Γ :=
  { h with
    edge_zero := fun hz => h.edge_zero fun i => (hz i).trans_le hδ
    edge_one := fun hz => h.edge_one fun i => (hz i).trans_le hδ }

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {w δ : ℝ}

/-- The places of the wide strip in the strip of the disc. -/
private theorem re_discPlace_eq {ε μ : ℝ} (hμ : 0 < μ) (hε : ε ≤ 1 / 4) (s : ℝ) :
    (s - -μ / (1 - 2 * ε)) / ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) = (discPlace ε μ s).re := by
  have h1 : 1 - 2 * ε ≠ 0 := by linarith
  have h2 : 1 - 2 * ε + 2 * μ ≠ 0 := by linarith
  rw [re_discPlace, ofReal_re]
  field_simp
  ring

/-- The wide strip lies over the strip of the disc. -/
theorem re_discPlace_mem {ε μ : ℝ} (hμ : 0 < μ) (hε : ε ≤ 1 / 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (discPlace ε μ s).re ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 < 1 - 2 * ε := by linarith
  have h2 : 0 < 1 - 2 * ε + 2 * μ := by linarith
  have h3 := mul_nonneg h1.le hs.1
  have h4 := mul_le_of_le_one_right h1.le hs.2
  rw [re_discPlace, ofReal_re]
  exact ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).2 (by linarith)⟩

namespace StripSigns

/-- The potential of the constant disc `x` over the wide strip, in the frame of the label
`(x, 0)`. -/
def restPotential (Ω : StripSigns E or P ν δ) (ℓ ε μ : ℝ) (x : E.Generator) (s : ℝ) :
    EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ] EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) :=
  let k : ℝ := (1 - 2 * ε + 2 * μ) / (1 - 2 * ε)
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (E.genus + 1 - 1) => ℂ
  (-(I / k)) • e.symm.toContinuousLinearMap.comp
    ((frameEnd (Ω.corner ℓ x.1 0 1) (shiftEnd 0 (Ω.tori.angle x.1)) (discPlace ε μ s).re).comp
      e.toContinuousLinearMap)

/-- The frame of the constant disc `x` with the label `(x, 0)`. -/
def restFrame (Ω : StripSigns E or P ν δ) (ℓ : ℝ) (x : E.Generator) (s : ℝ)
    (v : Fin (E.genus + 1 - 1) → ℂ) : TangentSpace 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) x.1 :=
  Ω.tori.frameβ x.1 (endRotation (shiftEnd 0 (Ω.tori.angle x.1)) s (Ω.corner ℓ x.1 0 1 s v))

/-- Thin collars are disjoint. -/
theorem exists_disjoint_collars (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim E.upper E.lower j)) w δ (P j)) :
    ∃ δ' ∈ Ioc 0 δ, ∀ i j, i ≠ j → zeroSign i = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ'}) (P j '' {z | |z.im| < δ'}) := by
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses E.isDiagram (a := E.lower)
    (b := E.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨δ', ⟨ha, hb⟩, hδ'⟩ := (((eventually_pairwise_disjoint_collar (fun i => hP (.inl i)) hw hδ
    (fun i => isCompact_range (hb.continuous i)) hb.disjoint).and
      (eventually_pairwise_disjoint_collar (fun i => hP (.inr i)) hw hδ
        (fun i => isCompact_range (ha.continuous i)) ha.disjoint)).and (Ioc_mem_nhdsGT hδ)).exists
  refine ⟨δ', hδ', fun i j hij hs => ?_⟩
  have h3 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases i with i | i <;> rcases j with j | j
  exacts [ha fun h => hij (congrArg _ h), (h3 hs.symm).elim, (h3 hs).elim,
    hb fun h => hij (congrArg _ h)]

/-- **The operators with the potential of a constant disc** are invertible, with one bound for all
wide strips which are short enough. -/
theorem exists_restPotential (Ω : StripSigns E or P ν δ) {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2))
    (x : E.Generator) :
    ∃ A : ℝ, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
      ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
        EuclideanSpace ℂ (Fin (E.genus + 1 - 1)), ‖S‖ ≤ A ∧
        (∀ q ∈ strip, S q = Ω.restPotential ℓ ε μ x q.1) ∧
        ∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1) →L[ℝ] Fin k → ℝ,
          ‖w‖ ≤ A ∧
          let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) w
          T.IsInvertible ∧ ∀ x, ‖x‖ ≤ A * ‖T x‖ := by
  obtain ⟨Q, hQ, hQS⟩ := (Ω.isCornerFrame hℓ).exists_potential ⟨x.2.2, x.2.1⟩
    (Ω.isSliceTerm hℓ (x, 0))
  obtain ⟨A, ε₀, hε₀, hA⟩ := exists_forall_clockOperator (Q := Q)
    (R := timeGreen (intervalInverse 0 1)) (by
      rw [hQ]
      exact (Ω.isGreenLine hℓ).isInvertible (x, 0))
  obtain ⟨μ₀, hμ₀, hS⟩ := hQS ε₀ hε₀
  refine ⟨A, μ₀, hμ₀, fun μ hμ ε hε => ?_⟩
  obtain ⟨S, hS1, hS2⟩ := hS μ hμ (1 - 2 * ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
  obtain ⟨h1, h2⟩ := hA S hS1
  refine ⟨S, h1, fun q hq => (hS2 q hq).trans ?_, h2⟩
  rw [restPotential, re_discPlace_eq hμ.1 hε.2]

/-- **The frame and the potential of a constant disc.** Both do not move, and the operator with
this potential is invertible, with one bound for all wide strips which are short enough. -/
theorem exists_isWideFrame_const (Ω : StripSigns E or P ν δ) {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2))
    (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim E.upper E.lower j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : E.Surface} {x : E.Generator}
    (D : RegularDisc p E.upper E.lower z x.1 x.1 (.const _ x.1) 0)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1) :
    ∃ G : ℝ × ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ),
      IsWideFrame D P ν (fun j _ => x' j) (ℓ / 5) G ∧
      (∀ q ∈ strip, ∀ v,
        GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G q v) = Ω.restFrame ℓ x q.1 v) ∧
      ∃ A : ℝ, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
        ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
          EuclideanSpace ℂ (Fin (E.genus + 1 - 1)), ‖S‖ ≤ A ∧
          (∀ q ∈ strip, S q = Ω.restPotential ℓ ε μ x q.1) ∧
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
      (fun j => ⟨by simpa using hδ'.1, hx' j⟩) 0
  obtain ⟨A, μ₀, hμ₀, hS⟩ := Ω.exists_restPotential hℓ x
  refine ⟨G, hG, hGE, A, μ₀, hμ₀, fun μ hμ ε hε => ?_⟩
  obtain ⟨S, h1, h2, h3⟩ := hS μ hμ ε hε
  refine ⟨S, h1, h2, fun q hq => (h2 q hq).trans ?_, h3⟩
  have h4 : (q.1 + q.2 * I : ℂ).re = q.1 := by simp
  rw [widePotential, restPotential, h4, re_discPlace_eq hμ.1 hε.2, hΓ.gaugePotential_eq hG hGE
    ⟨re_discPlace_mem hμ.1 hε.2 hq.1, mem_univ _⟩]

end StripSigns

end SeibergWitten.HeegaardPlug
