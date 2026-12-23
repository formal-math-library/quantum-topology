import Canon.Other.Proofs.Manifold.Morse.GradientLike
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Flows with linear zeros and their splitting of a three-manifold

What the proof of the existence of surgery presentations uses of a gradient-like field: every
orbit runs between zeros at which the field is linear in a chart, there is one source and one
sink, and the descending branches of the saddles of index one end at the source, the ascending
branches of those of index two at the sink. No function and no ordering of critical values is
needed: the two graphs of branches already cut the manifold into a product of a surface and a line.

## Main definitions

* `IsFlowOf φ X`: `φ` is the smooth global flow of the vector field `X`;
* `IsLinearZero X p i`: in a chart centred at `p` the field is linear with `i` rates `-1` and
  the others `1`;
* `LinearZeroFlow M`: a flow whose orbits run between finitely many linear zeros;
* `LinearZeroFlow.HasBranchesToExtrema`: saddle branches end at sources and at sinks;
* `HeegaardFlow M`: such a flow with one source and one sink.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- `φ` is the flow of the vector field `X`, defined and smooth for all times. -/
structure IsFlowOf [IsManifold (𝓡 n) ∞ M] (φ : ℝ → M → M) (X : M → EuclideanSpace ℝ (Fin n)) :
    Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × M => φ p.1 p.2
  map_zero : ∀ x, φ 0 x = x
  map_add : ∀ s t x, φ (s + t) x = φ s (φ t x)
  isIntegralCurve : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => φ t x) fun y => X y

/-- In a chart centred at `p` the field is the linear one with rates `-1` on the first `i`
coordinates and `1` on the others. -/
def IsLinearZero (X : M → EuclideanSpace ℝ (Fin n)) (p : M) (i : ℕ) : Prop :=
  i ≤ n ∧ ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
    φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ p ∈ φ.source ∧ φ p = 0 ∧
      ∀ x ∈ φ.source, ∀ l, differential (𝓡 n) (𝓡 n) φ x (X x) l = morseSign i l * φ x l

/-- A vector field with finitely many zeros, all linear, and its flow, each orbit of which
converges to zeros in both directions. -/
structure LinearZeroFlow (M : ClosedOrientedManifold 3) where
  /-- The field. -/
  field : M.carrier → EuclideanSpace ℝ (Fin 3)
  /-- Its flow. -/
  flow : ℝ → M.carrier → M.carrier
  /-- The zeros with a given number of negative rates. -/
  zeros : ℕ → Finset M.carrier
  isFlow : IsFlowOf flow field
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (𝓡 3) M.carrier)
  isLinearZero : ∀ i, ∀ p ∈ zeros i, IsLinearZero field p i
  exists_mem_zeros : ∀ x, field x = 0 → ∃ i, x ∈ zeros i
  exists_tendsto_atBot : ∀ x, ∃ p, field p = 0 ∧ Tendsto (fun t => flow t x) atBot (𝓝 p)
  exists_tendsto_atTop : ∀ x, ∃ p, field p = 0 ∧ Tendsto (fun t => flow t x) atTop (𝓝 p)

namespace LinearZeroFlow

variable {M : ClosedOrientedManifold 3} (H : LinearZeroFlow M)

/-- The branches into saddles of index one come from sources, and those out of saddles of index
two go to sinks. -/
def HasBranchesToExtrema : Prop :=
  (∀ x, ∀ q ∈ H.zeros 1, x ≠ q → Tendsto (fun t => H.flow t x) atTop (𝓝 q) →
    ∃ p ∈ H.zeros 0, Tendsto (fun t => H.flow t x) atBot (𝓝 p)) ∧
  ∀ x, ∀ q ∈ H.zeros 2, x ≠ q → Tendsto (fun t => H.flow t x) atBot (𝓝 q) →
    ∃ p ∈ H.zeros 3, Tendsto (fun t => H.flow t x) atTop (𝓝 p)

/-- The lower graph: sources, saddles of index one and the branches into these. -/
def lowGraph : Set M.carrier :=
  ↑(H.zeros 0) ∪ {x | ∃ q ∈ H.zeros 1, Tendsto (fun t => H.flow t x) atTop (𝓝 q)}

/-- The upper graph: sinks, saddles of index two and the branches out of these. -/
def highGraph : Set M.carrier :=
  ↑(H.zeros 3) ∪ {x | ∃ q ∈ H.zeros 2, Tendsto (fun t => H.flow t x) atBot (𝓝 q)}

/-- The number of saddles of index one less the number of sources, plus one. -/
def genus : ℤ := (H.zeros 1).card - (H.zeros 0).card + 1

end LinearZeroFlow

/-- A flow with linear zeros, branches to extrema, one source and one sink. -/
structure HeegaardFlow (M : ClosedOrientedManifold 3) extends LinearZeroFlow M where
  hasBranchesToExtrema : toLinearZeroFlow.HasBranchesToExtrema
  card_zeros_zero : (zeros 0).card = 1
  card_zeros_three : (zeros 3).card = 1

end Canon
