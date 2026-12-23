/-
Signed counts of the triangles of a two-handle turned around.
-/
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.IntegralTriples
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TriangleChoice
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TriangleValues
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.ChernValueExists

/-!
# Signed choices for the second map of the surgery triangle

The generators whose structures have one value of the first Chern class on a map to the circle are
closed under discs, and triangles with a torsion corner join those of two manifolds that have the
map in common on the surface.  A choice for the two-handle turned around is signed on two such sets
if its top generator is one over the integers and, with absolute signs, its map between them is
bijective on homology.

## Main definitions

* `RefinedNotions.ClosedTwist.valueGenerators`: the generators of the structures with one value.
* `RefinedNotions.ClosedTwist.TurnedChoice.IsSigned`: the signed map is bijective on homology.

## Main result

* `RefinedNotions.ClosedTwist.mem_valueGenerators_iff_of_triangle`: triangles keep the value.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle
open FloerAnalysis.FlavourLevels (IsClassClosed)
open MonopoleFloer (HasChernValue)
open RefinedNotions.SignedNaturality
open FurtherProofs.MonopoleKnot (exists_hasChernValue hasChernValue_unique)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.ClosedTwist

section Values

variable {X X' : BasedThreeManifold} {κ : ℤ}

/-- The generators of the structures whose first Chern class has the value `κ` on the fibres of
`f`. -/
def valueGenerators (D : AnalyticDiagram X.orientation) (f : X.carrier → ℂ) (κ : ℤ) :
    Set D.Generator :=
  {x | ∃ t : X.SpinClass, x ∈ D.spinGenerators t ∧ HasChernValue X.orientation t f κ}

/-- The value of the structure of a generator. -/
theorem mem_valueGenerators_iff {D : AnalyticDiagram X.orientation} {x : D.Generator}
    {s : X.SpinClass} (hs : x ∈ D.spinGenerators s) {f : X.carrier → ℂ} {k : ℤ}
    (hk : HasChernValue X.orientation s f k) : x ∈ valueGenerators D f κ ↔ k = κ := by
  refine ⟨fun ⟨t, ht, h⟩ => ?_, fun h => ⟨s, hs, h ▸ hk⟩⟩
  obtain rfl := (SpinClass.existsUnique_mem_spinGenerators D x).unique ht hs
  exact hasChernValue_unique hk h

/-- Discs keep the value. -/
theorem isClassClosed_valueGenerators {D : AnalyticDiagram X.orientation}
    (hd : 0 < D.genus + 1 - 1) (f : X.carrier → ℂ) (κ : ℤ) :
    IsClassClosed (AnalyticBridge.pointed D hd) (valueGenerators D f κ) := fun x y h =>
  exists_congr fun t => and_congr_left' (HeegaardFloer.isClassClosed_spinGenerators hd t x y h)

/-- **Triangles with a torsion corner** keep the value on a map to the circle that the two manifolds
have in common on the surface. -/
theorem mem_valueGenerators_iff_of_triangle {Q : MultiDiagram 4} [Subsingleton (Fin Q.k)]
    {Δ : MultiAnalyticData Q} {m : Fin Q.k} {i j l : Fin 4} {hij : i < j} (hjl : j < l)
    (E : PairEmbedding X Δ m hij) (E' : PairEmbedding X' Δ m (hij.trans hjl)) {θ : X.carrier → ℂ}
    {θ' : X'.carrier → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ') (h1 : ∀ x, ‖θ x‖ = 1) (h1' : ∀ x, ‖θ' x‖ = 1)
    {v : Q.Surface → ℝ} (hv : Continuous v)
    (h : ∀ p, θ' (E'.inclusion p) = θ (E.inclusion p) * Complex.exp (v p * Complex.I))
    {x : Q.Generator i j} {q : Q.Generator j l} {y : Q.Generator i l}
    (hq : IsTorsionGenerator (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m) q)
    (ψ : Q.TriClass x q y) :
    x ∈ valueGenerators E.diagram θ κ ↔ y ∈ valueGenerators E'.diagram θ' κ := by
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators E.diagram x
  obtain ⟨s', hs', -⟩ := SpinClass.existsUnique_mem_spinGenerators E'.diagram y
  obtain ⟨k, hk⟩ := exists_hasChernValue X.orientation s ⟨hθ, h1⟩
  exact (mem_valueGenerators_iff hs hk).trans (mem_valueGenerators_iff hs'
    (hasChernValue_of_triangle (hjl := hjl) E E' hθ hθ' h1 h1' hv h hq ψ hs hs' hk)).symm

end Values

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Y Z : BasedThreeManifold} {C : Knot.Link (𝓡 3) Y.carrier 1}
  {S : Knot.Tube C} {E : DualTube Y Z S} {W : BasedCobordism Y Z}
  {c : Y.carrier × unitInterval → W.bordism.carrier} {hW : W.IsTwoHandle S c}
  {hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)}

/-- The top generator of the two-handle turned around is one over the integers, and with absolute
signs the map of its triangles is bijective on homology from the generators of `S₂` to those of
`S₃`. -/
structure TurnedChoice.IsSigned (T : TurnedChoice E hW hE) (S₂ : Set (T.quadruple.Generator 0 2))
    (S₃ : Set (T.quadruple.Generator 0 3)) : Prop where
  /-- The top generator is one over the integers. -/
  top : ∃ o, Supplements.ContactIndependence.IsSignedTop T.data (by decide) T.point (T.path 2 3)
    T.top₂ o
  /-- The map is injective on homology. -/
  injective :
    let σ := absoluteRule T.quadruple.Surface T.quadruple.d
    let μ := matrixMap fun (x : S₂) (y : S₃) => σ.triangles T.point (T.family 0 2 3) x.1 T.top₂ y.1
    ∀ b, σ.differential T.point (T.path 0 2) S₂ b = 0 →
      μ b ∈ LinearMap.range (σ.differential T.point (T.path 0 3) S₃) →
        b ∈ LinearMap.range (σ.differential T.point (T.path 0 2) S₂)
  /-- The map is surjective on homology. -/
  surjective :
    let σ := absoluteRule T.quadruple.Surface T.quadruple.d
    let μ := matrixMap fun (x : S₂) (y : S₃) => σ.triangles T.point (T.family 0 2 3) x.1 T.top₂ y.1
    ∀ c, σ.differential T.point (T.path 0 3) S₃ c = 0 →
      ∃ b, σ.differential T.point (T.path 0 2) S₂ b = 0 ∧ μ b = c

end RefinedNotions.ClosedTwist

end
