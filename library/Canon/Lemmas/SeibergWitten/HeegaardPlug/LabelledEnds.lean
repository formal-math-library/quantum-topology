/-
The ends of lines with labels.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiagramEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SameLabels

/-!
# The ends of lines with labels

The static ends of the stops have labels, and each label has a reference curve, which is chosen
once. A line with an end at the generator of a label has the same end as this curve, in a frame with
whole turns.

## Main result

* `SeibergWitten.HeegaardPlug.StripSigns.exists_holds_isEnd`
-/

open FloerAnalysis.GenericCurves FloerAnalysis.Orientation HeegaardFloer
open SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  [CompactSpace E.Surface] {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)}
  {T L w δ₀ : ℝ} {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The ends of lines with a label.** A line with an end at the generator `x`, where the frame has
`k` whole turns, has the same end as the reference curve of the label. -/
theorem StripSigns.exists_holds_isEnd (Ω : StripSigns E or P ν δ₀)
    (hD : IsPlugDiagram E.upper E.lower c T) (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : E.Generator}
    (D : RegularDisc p E.upper E.lower (c.symm 0) x.1 x.1 (.const _ x.1) 0)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1)
    (k : ℤ) (m : Y → Fin 3 → ℝ) :
    ∃ (K₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ) (A₀ : ℕ → ℝ),
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ), K₀ n { s with bound := M } = K₀ n s) ∧
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s η N => ∀ {Z : StripSize (E.genus + 1 - 1)},
      N.IsStripSize s Z → K₀ n s ≤ Z.K → 3 * (K₀ n s / 2) ≤ Z.κ → A₀ n ≤ Z.A →
      N.HoldsAtEnds s η x' (fun t v => Ω.restFrame (ε n * δ n) x t (middleTurn k t v)) Z
        fun u G ς X => (u = fun y => N.vector (m y) y) → ∀ {l : ℕ} {e : StopEnd E} {X'},
          N.IsEndCurve Ω s l m e X' → Z.toStripBounds.IsAtLeast l → e.1 = G → G.frame = N.frame →
          e.2.1 = x → ∃ X₀, X.IsEnd N.isFrame u Z ((ς : ℤ) : ℝ) X₀ ∧
            X₀.HasSameEnd N.isFrame u Z (X'.curve.turned (N.wholeTurn k)) := by
  obtain ⟨K₀, A₀, hK₀, hrest⟩ := Ω.exists_holds_hasRestingEnds hD hF hwind hw hA D hx' k
  refine ⟨K₀, A₀, hK₀, (hrest.and (HoldsWithScale.of_sizes (F := F) (A := A) (P := P) (ν := ν)
    (ε := ε) (δ := δ) 156 3
    (E := fun _ {_} s => 156 ≤ s.room) (fun _ hs _ => .of_forall fun _ _ => hs) (fun _ _ _ => 0)
    (t := fun n {_} _ _ => min 1 (ε n * δ n / 10)) fun n _ _ _ _ _ => ?_)).mono ?_⟩
  · have h1 := mul_pos (hA.pos_left n) (hA.pos_right n)
    exact lt_min one_pos (by linarith)
  rintro n d H μ B s η N ⟨hrest, hroom, -, -, -, hμ⟩ Z hZ hK hκ hZA
  obtain ⟨S₁, hrest, hS₁⟩ := hrest hZ hK hκ hZA
  refine hrest.mono ?_
  rintro u G ς X ⟨X₀, hX₀, rfl, hX⟩ rfl l e X' he hl rfl hG rfl
  obtain ⟨h1, h2⟩ := le_min_iff.1 hμ.2
  exact ⟨X₀, hX, he.hasSameEnd hD hroom (by linarith) h1 hZ hl hG hX₀ hX.isWide hX.isStatic hS₁⟩

end SeibergWitten.HeegaardPlug
