/-
The official signs of lines with one clock in a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopLines
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockedStrips

/-!
# Lines with one clock

The solutions near the surface of a holomorphic disc form a line, and a clock keeps the time on it.
The curve of the line leads from one static end to another one. We find the official sign of the
solutions, with the clock, from this curve.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_hasClockSign`: **the official sign of a line with one
  clock.**
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  {m : Y → Fin 3 → ℝ}

/-- **The official sign of a line with one clock** is the sign `ς` of the equation with the clock on
the wide strip, times the signs of the two ends. The curve leaves out only places near `Z₁`, nearer
than `t`. -/
theorem holdsWithScale_hasClockSign (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (n₀ : ℕ)
    (b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hb : ∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} sc η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → ∀ {v : (y : Y) → TangentSpace (𝓡 3) y}, (∀ y, v y = N.vector (m y) y) →
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize sc Z → Z.toStripBounds = b n sc →
        N.HasEnds Ω sc η n₀ Q Z →
      ∀ {Z₁ T' : Set ℂ}, Z.ArePlaces Z₁ T' → ∃ t > 0,
      ∀ {w' : Fin 1 → ℝ → ℝ} {η' : Fin 1 → Y → Fin 3 → ℝ} {z : ℝ → ℝ → MonopoleFloer.Field Y}
        {l l' : N.StripLabel Ω sc n₀ m} {x y : E.Generator} {u u' : EndLabel (E.genus + 1 - 1)}
        {k k' ς : ℤ} {X : WideCurve Y (E.genus + 1 - 1)} {θ : ℝ → Y → ℝ} {A' φ : ℝ → ℝ → Y → ℍ[ℝ]},
        l.1 = (N.liftEnd η x u, k) → l'.1 = (N.liftEnd η y u', k') → IsEndLabel P n₀ x u →
        IsEndLabel P n₀ y u' → X.Z ⊆ thickening t Z₁ →
        N.IsLineCurve Ω sc Z v (w' 0) (η' 0) T' θ A' φ z l l' ς X →
      ∀ᶠ r in atTop, let B := Q.opposite.datum r
        ∀ ρ, B.IsLimitLine ρ → ∀ σ₀ e, N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e →
        ∀ γ ∈ gaugeGroup Y, ∀ {W : ℝ → Y → Fin 3 → ℝ} {S : ℝ} {left right : MonopoleFloer.Field Y},
          let path t := gaugeField B.isLocalFrameOn B.field γ (reverseField (z r) t)
          B.IsRigidLine W S (fun j t => w' j (-t)) η' left right path →
          ∀ s t, B.IsLimitAt (W (-S)) left s → B.IsLimitAt (W S) right t →
            B.HasClockSign ρ (fun j t => w' j (-t)) η' s t path
              (-(frameSign (Pi.basisFun ℝ (Fin 1)) * ς * (Ω.endSign σ₀ (x, k) *
                Ω.endSign σ₀ (y, k')) * e u' * e u)) := by
  have hL := holdsWithScale_of_holdsForStrips hA
    (fun B => exists_hasStripSign_clock B (VortexLine.exists_isProfile (κ := 1 / 2)
      (by norm_num)).choose_spec) b hb
  have hξ := holdsWithScale_exists_isEdgeCutoff (F := F) hA hw
  have h0 := holdsWithScale_hasClockSign_common (x' := x') hA hF hwind hw Ω hm1 n₀ b hb 0 1
  refine ((hL.and hξ).and h0).mono ?_
  rintro n d H μ B sc η N ⟨⟨hL, hξ⟩, h0⟩ G G₀ Q hN hQ v hvN Z hZ hZb hends Z₁ T'
    ⟨hfin, hre, δ', hδ', hdis⟩
  have h1 := Z.isEdgeCutoff_cutoff (hξ hZ)
  obtain ⟨δ₁, hδ₁, hL⟩ := hL Z hZb hZ Z₁ hfin hre _ h1
  obtain ⟨δ₂, hδ₂, h0⟩ := h0 G G₀ Q hN hQ hvN hZ hZb hends Z₁ hfin hre _ h1
  obtain ⟨χ, hχ⟩ := exists_isPointCutoff hfin (lt_min (lt_min hδ₁ hδ₂) hδ')
  have h2 {x : ℝ} (hx : min (min δ₁ δ₂) δ' ≤ x) : IsPointCutoff x Z₁ χ :=
    { hχ with eq_one := fun h => hχ.eq_one fun h' => h (thickening_mono hx _ h') }
  obtain ⟨t₁, ht₁, hL⟩ := hL χ (h2 ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨t₂, ht₂, h0⟩ := h0 χ (h2 ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, ?_⟩
  rintro w' η' z l l' x y u u' k k' ς X θ A' φ hl hl' hu hu' hXZ
    ⟨⟨v₁, X₀, X₁, hX, hpart⟩, θ', hθ, hς⟩
  obtain ⟨w₁, rfl⟩ : ∃ w₁, w' = fun _ => w₁ :=
    ⟨w' 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨η₁, rfl⟩ : ∃ η₁, η' = fun _ => η₁ :=
    ⟨η' 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  by_cases hσ : N.AreStripSigns Ω sc n₀ m Z (N.stripSigns Ω sc n₀ m Z)
  swap
  · refine .of_forall fun r => ?_
    rintro D ρ hρ σ₀ e ⟨e', y₀, v₀, -, -, -, -, ⟨S, hS, -⟩, -⟩
    exact (hσ (hQ ▸ (hS Z hZ).1)).elim
  obtain ⟨hS, hς⟩ := hς _ hσ
  have h3 := hXZ.trans (thickening_mono (min_le_left _ _) _)
  have h4 := h0 X.Z (hXZ.trans (thickening_mono (min_le_right _ _) _)) rfl rfl hl hl' hu hu' hX
    fun l₀ h1 h2 h3' => by
      obtain ⟨Q₀, hQ₀, hQ₁⟩ := hpart l₀ h1 h2 h3'
      exact ⟨Q₀, hQ₀, hQ₁, Q₀.areLinear_zero _ _ _ _ _ _, hL X.Z h3 rfl hX.hasLine hQ₁ hθ
        (fun z hz => hχ.eq_one fun h =>
          disjoint_left.1 hdis hz (thickening_mono (min_le_right _ _) _ h)) hS⟩
  refine h4.mono fun r h => ?_
  intro D ρ hρ σ₀ e he γ hγ W S left right path hpath s₁ t₁ hs₁ ht₁
  convert h ρ hρ σ₀ e he γ hγ hpath s₁ t₁ hs₁ ht₁ using 1
  rw [hς]
  ring

end SeibergWitten.HeegaardPlug
