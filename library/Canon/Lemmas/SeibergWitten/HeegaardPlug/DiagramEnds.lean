/-
Lines of a Heegaard diagram come to rest at the generators, with whole turns.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedFrames

/-!
# Lines of a diagram come to rest

The frame along a disc of a Heegaard diagram turns some whole times between the two ends. So at one
of the ends the curve of a line tends to that of the constant disc, in a frame with whole turns.

## Main result

* `SeibergWitten.HeegaardPlug.StripSigns.exists_holds_hasRestingEnds`
-/

open Filter FloerAnalysis.GenericCurves FloerAnalysis.Orientation HeegaardFloer
open SeibergWitten.VortexSurface Set SymmetricProductSpace
open scoped ContDiff ENNReal Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  [CompactSpace E.Surface]
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Lines of a diagram come to rest at the generator `x`**, where the frame has `k` whole
turns. -/
theorem StripSigns.exists_holds_hasRestingEnds (Ω : StripSigns E or P ν δ₀)
    (hD : IsPlugDiagram E.upper E.lower c T) (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : E.Generator}
    (D : RegularDisc p E.upper E.lower (c.symm 0) x.1 x.1 (.const _ x.1) 0)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1)
    (k : ℤ) :
    ∃ (K₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ) (A₀ : ℕ → ℝ),
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ), K₀ n { s with bound := M } = K₀ n s) ∧
    HoldsWithScale F w A P ν ε δ fun {n _ _ μ _} s η N => ∀ {Z : StripSize (E.genus + 1 - 1)},
      N.IsStripSize s Z → K₀ n s ≤ Z.K → 3 * (K₀ n s / 2) ≤ Z.κ → A₀ n ≤ Z.A → ∃ S₁,
        N.HasRestingEnds s η x' (fun t v => Ω.restFrame (ε n * δ n) x t (middleTurn k t v)) Z S₁ ∧
        ∀ {S₀ S₂}, (∀ q ∈ strip, S₀ q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) →
          IsFramePotential (fun t => middleTurn k (discPlace (ε n) μ t).re) S₀ S₂ →
            ∀ q ∈ strip, S₁ q = S₂ q := by
  choose! G hG hGE A₀ μ₀ hμ₀ hS using fun (n : ℕ) (h : ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2)) =>
    Ω.exists_isWideFrame_turned h hw hA.pos (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) D hx' k
  have hsmall : ∀ᶠ n in atTop, ε n ∈ Ioc 0 (1 / 4) ∧ ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2) := by
    filter_upwards [hA.tendsto.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
      hA.tendsto_right.eventually_le_const one_pos] with n h1 h2
    have h3 := hA.pos_left n
    have h4 := hA.pos_right n
    exact ⟨⟨h3, h1⟩, mul_pos h3 h4, by nlinarith⟩
  obtain ⟨K₀, hK₀, hrest⟩ := HeegaardPlug.exists_holds_hasRestingEnds hD hF hwind hw hA D hx'
    (G₀ := G) (W := fun n t v => Ω.restFrame (ε n * δ n) x t (middleTurn k t v))
    (hsmall.mono fun n h => ⟨hG n h.2, hGE n h.2⟩)
  refine ⟨K₀, A₀, hK₀, (hrest.and (HoldsWithScale.of_sizes (F := F) (A := A) (P := P) (ν := ν)
    (ε := ε) (δ := δ) 0 0
    (E := fun n {_} _ => ε n ∈ Ioc 0 (1 / 4) ∧ ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2))
    (fun _ _ _ => hsmall.mono fun n h _ => h) (fun _ _ _ => 0) (t := fun n {_} _ _ => μ₀ n)
    fun n _ _ h _ _ => hμ₀ n h.2)).mono ?_⟩
  rintro n d H μ B s η N ⟨hrest, ⟨hε, hεδ⟩, -, -, -, hμ⟩ Z hZ hK hκ hZA
  obtain ⟨S, hSA, hS2, hS, -⟩ := hS n hεδ μ hμ (ε n) hε
  refine ⟨S, hrest hZ hK hκ hS (fun t ht t' => ?_) (hSA.trans hZA), hS2⟩
  -- the potential does not move
  have hm : (t - -μ / (1 - 2 * ε n)) / ((1 - 2 * ε n + 2 * μ) / (1 - 2 * ε n)) ∈ Icc (0 : ℝ) 1 := by
    have h1 : 0 < 1 - 2 * ε n := by linarith [hε.2]
    have h2 := hμ.1
    have h3 : 0 ≤ μ / (1 - 2 * ε n) := by positivity
    rw [neg_div, sub_neg_eq_add]
    refine ⟨div_nonneg (by linarith [ht.1]) (by positivity), (div_le_one (by positivity)).2 ?_⟩
    rw [add_div, div_self h1.ne', mul_div_assoc]
    linarith [ht.2]
  have h1 (t' : ℝ) : S (t, t') = _ := (hS (t, t') ⟨ht, mem_univ _⟩).trans (by
    rw [widePotential, (Ω.isCornerFrame hεδ).gaugePotential_eq (hG n hεδ) (k := k)
      (fun q hq v => (hGE n hεδ q hq v).trans (Ω.restFrame_middleTurn hεδ x k hq.1 v))
      ⟨by simpa using hm, mem_univ _⟩])
  rw [h1, h1]
  simp

end SeibergWitten.HeegaardPlug
