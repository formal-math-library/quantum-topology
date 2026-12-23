/-
Circles of discs of the tunnels of a book that stay close to the page over it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.SmoothFamily

/-!
# Thin circles

On the surface of a book every tunnel has a circle that bounds a disc, made of an arc over the page
and its mirror image.  The arc crosses the lower circle of its tunnel in a middle point.  From this
point each half has an exit to a given point: a connected set off the lower circles that crosses the
arcs only on halves of greater rank.

## Main definitions

* `RefinedNotions.OpenBookClass.ThinCircles F w`: the circles with exits to the point `w`.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open FarFloer.LensSpace
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S}

/-- Circles of discs of the tunnels, with arcs over the page, exits from the halves of the arcs to
the point `w`, and a closed set that contains the exits over the page and can stay fixed when the
circles are moved into general position. -/
structure ThinCircles (F : WindingFrame B.Surface (B.number + 1)) (w : B.Surface) where
  /-- The circles. -/
  circle : Fin B.number → Circle → B.Surface
  /-- Strips at the middle points. -/
  strip : Fin B.number → ℝ × ℝ → B.Surface
  /-- The heights of the middle points over the belts. -/
  height : Fin B.number → ℝ
  /-- Their angles. -/
  angle : Fin B.number → ℝ
  isEmbedding : ∀ j, IsEmbedding (circle j)
  isDoubledFamily : IsDoubledFamily F circle strip height angle
  mirror_mem : ∀ j, ∀ p ∈ range (circle j), ∀ q,
    B.inclusion q = mirror ρ B.turn (B.inclusion p) → q ∈ range (circle j)
  re_neg : ∀ j u, (ρ (B.inclusion (circle j u))).re < 0
  notMem_core : ∀ i j k, ∀ p ∈ range (circle i), p ∈ range (F.lower j) → p ∉ range (F.core k)
  /-- The arcs over the page. -/
  arc : Fin B.number → ℝ → B.Surface
  continuousOn_arc : ∀ j, ContinuousOn (arc j) (Icc (-3) 3)
  injOn_arc : ∀ j, InjOn (arc j) (Icc (-3) 3)
  arc_mem : ∀ j, ∀ t ∈ Icc (-3 : ℝ) 3, arc j t ∈ range (circle j)
  mem_arc : ∀ j, ∀ p ∈ range (circle j), (ρ (B.inclusion p)).im ≤ 0 → p ∈ arc j '' Icc (-3) 3
  im_arc_neg : ∀ j, ∀ t ∈ Ioo (-3 : ℝ) 3, (ρ (B.inclusion (arc j t))).im < 0
  im_arc_end : ∀ j t, |t| = 3 → (ρ (B.inclusion (arc j t))).im = 0
  /-- The arcs run along the strips at this speed. -/
  slope : Fin B.number → ℝ
  slope_ne_zero : ∀ j, slope j ≠ 0
  arc_eq_strip : ∀ j, ∀ᶠ q in 𝓝 (1 / 2 : ℝ),
    arc j (1 / 8 + slope j * (q - 1 / 2)) = strip j (q, 0)
  /-- The closed set. -/
  fixedSet : Set B.Surface
  isClosed_fixedSet : IsClosed fixedSet
  mem_fixedSet : ∀ p, 0 ≤ (ρ (B.inclusion p)).re ∨ p ∈ range (F.lower (Fin.last B.number)) ∨
    (∃ j k, p ∈ range (F.lower j) ∧ p ∈ range (F.core k)) → p ∈ fixedSet
  finite_inter : (fixedSet ∩ ⋃ i, range (circle i)).Finite
  exists_chart : ∀ p ∈ fixedSet, p ∈ ⋃ i, range (circle i) →
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B.Surface ℂ ∞, p ∈ φ.source ∧
      (∀ᶠ y in 𝓝 p, y ∈ (⋃ i, range (circle i)) ↔ (φ y).im = 0) ∧
      ∀ k, p ∈ range (Fin.append F.lower F.core k) →
        ∀ᶠ y in 𝓝 p, y ∈ range (Fin.append F.lower F.core k) → (φ y).re = (φ p).re
  /-- The ranks of the halves. -/
  rank : Fin B.number → SignType → ℝ
  /-- The exits. -/
  exit : Fin B.number → SignType → Set B.Surface
  isPreconnected_exit : ∀ j s, s ≠ 0 → IsPreconnected (exit j s)
  mem_exit : ∀ j s, s ≠ 0 → w ∈ exit j s
  notMem_exit : ∀ j s, s ≠ 0 → ∀ i, ∀ p ∈ range (F.lower i), p ∉ exit j s
  rank_lt : ∀ j s, s ≠ 0 → ∀ l, ∀ t ∈ Ioo (-3 : ℝ) 3, arc l t ∈ exit j s →
    rank j s < rank l (SignType.sign (t - 1 / 8))
  exit_subset : ∀ j s, s ≠ 0 → ∀ p ∈ exit j s, (ρ (B.inclusion p)).im ≤ 0 → p ∈ fixedSet
  exists_start : ∀ j s, s ≠ 0 → ∀ U ∈ 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ∃ p ∈ U,
    SignType.sign (slope j * (p.1 - 1 / 2)) = s ∧ 0 < p.2 * (p.1 - 1 / 2) ∧
      |p.2| < |2 * p.1 - 1| ∧ strip j p ∈ exit j s

end RefinedNotions.OpenBookClass

end
