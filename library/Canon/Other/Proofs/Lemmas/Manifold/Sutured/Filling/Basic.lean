import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Irreducible
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Fillings of sutured pieces

A filling of a piece in a manifold is given by a diffeomorphism of a neighbourhood of the piece
and, for each filled suture, a smooth chart about its handle, crossed upwards by the core loop
along the axis, in which the filling is given by a profile. `Filling.Handles` reads off
the middle slab of a handle (`IsHandle`), the two caps (`IsCaps`) and a level function. The claim
about a piece is that every such filling with classes outside is taut; as it is over all
diffeomorphisms, it moves along those of pieces.

## Main definitions

* `Canon.Sutured.IsHandle`, `Canon.Sutured.IsCaps`
* `Canon.Sutured.handleHeight`, `Canon.Sutured.IsHandleProfile`
* `Canon.Sutured.IsHandleChart`, `Canon.Sutured.IsFilling`
* `Canon.Sutured.Claim`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The middle slab of a handle. -/
def handleSlab (η : ℝ) : Set (ℂ × ℝ) := ball 0 2 ×ˢ Ioo (-η) η

/-- `e` is a chart of the middle slab of the handle along the filled suture through `x`: outside
the unit circle it runs in the piece, it lies in the interior of `Q`, and the core loop runs on its
axis upwards. -/
structure IsHandle (ι : N → M) (γ : ℝ → M) (P : Piece N) (Q : Piece M) (x : N)
    (e : ℂ × ℝ → M) (η : ℝ) : Prop where
  pos : 0 < η
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e (handleSlab η)
  isOpenEmbedding : IsOpenEmbedding ((handleSlab η).domRestrict e)
  bijective : ∀ p ∈ handleSlab η, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p)
  circle : e '' (sphere 0 1 ×ˢ {0}) = ι '' connectedComponentIn P.filled x
  mem_side : ∀ p ∈ handleSlab η, e p ∈ ι '' P.side ↔ 1 ≤ ‖p.1‖
  sign_edge : ∀ p ∈ handleSlab η, ∀ y ∈ P.edge, ι y = e p →
    (0 < P.sign y ↔ 0 < p.2) ∧ (P.sign y = 0 ↔ p.2 = 0)
  mapsTo : MapsTo e (closedBall 0 1 ×ˢ Ioo (-η) η) {y | 0 < Q.height y}
  axis : ∀ t ∈ Ioo (-η) η, e (0, t) ∈ range γ
  core : ∀ s, γ s ∈ e '' handleSlab η →
    ∃ V ∈ 𝓝 s, ∃ f : ℝ → ℝ, StrictMonoOn f V ∧ ∀ r ∈ V, f r ∈ Ioo (-η) η ∧ γ r = e (0, f r)

/-- On the edge of `P` the inside `|t| < 1` of the annulus `c` about the filled suture through `x`
is replaced in `Q` by the two caps `fp`, `fm`; the collars `1 ≤ |t| ≤ 2` stay on the edge. -/
structure IsCaps (ι : N → M) (P : Piece N) (Q : Piece M) (x : N) (c : Circle × ℝ → N)
    (fp fm : ℂ → M) : Prop where
  continuousOn : ContinuousOn c (univ ×ˢ Icc (-2) 2)
  injOn : InjOn c (univ ×ˢ Icc (-2) 2)
  mapsTo : MapsTo c (univ ×ˢ Icc (-2) 2) P.edge
  zero : c '' (univ ×ˢ {0}) = connectedComponentIn P.filled x
  sign : ∀ z, ∀ t ∈ Icc (-2 : ℝ) 2, (0 < P.sign (c (z, t)) ↔ 0 < t) ∧
    (P.sign (c (z, t)) = 0 ↔ t = 0)
  isOpen : IsOpen ((↑) ⁻¹' (c '' (univ ×ˢ Ioo (-2) 2)) : Set P.edge)
  cap_pos : ContinuousOn fp (closedBall 0 1) ∧ InjOn fp (closedBall 0 1) ∧
    MapsTo fp (ball 0 1) {y | y ∈ Q.edge ∧ 0 < Q.sign y} ∧
    fp '' sphere 0 1 = ι '' (c '' (univ ×ˢ {1}))
  cap_neg : ContinuousOn fm (closedBall 0 1) ∧ InjOn fm (closedBall 0 1) ∧
    MapsTo fm (ball 0 1) {y | y ∈ Q.edge ∧ Q.sign y < 0} ∧
    fm '' sphere 0 1 = ι '' (c '' (univ ×ˢ {-1}))

/-- The domain of the chart about a handle. -/
def handleBox : Set (ℂ × ℝ) := ball 0 2 ×ˢ Ioo (-2) 2

/-- The model of a handle with profile `τ`: outside the circle of radius squared `1 - τ t`. -/
def handleHeight (τ : ℝ → ℝ) (p : ℂ × ℝ) : ℝ := ‖p.1‖ ^ 2 - 1 + τ p.2

/-- The profile of a handle is above one in the middle and falls strictly on either side to zero,
which it keeps to the ends. -/
structure IsHandleProfile (τ : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ τ (Ioo (-2) 2)
  one_lt : ∀ t ∈ Icc (-1 : ℝ) 1, 1 < τ t
  nonneg : ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ τ t
  deriv_neg : ∀ t ∈ Ioo (-2 : ℝ) 2, 1 ≤ |t| → 0 < τ t → t * deriv τ t < 0
  exists_ends : ∃ a ∈ Ioo (-2 : ℝ) (-1), ∃ b ∈ Ioo (1 : ℝ) 2,
    ∀ t ∈ Ioo (-2 : ℝ) 2, τ t = 0 ↔ t ≤ a ∨ b ≤ t

/-- `e` is a chart about the handle along the filled suture through `x`: the inside of the unit
cylinder is the outside of the piece, the core loop runs on the axis upwards in the middle, and
`Q` is where the model with profile `τ` is not negative; the caps have the signs of the level. -/
structure IsHandleChart (ι : N → M) (γ : ℝ → M) (P : Piece N) (Q : Piece M) (x : N)
    (e : ℂ × ℝ → M) (τ : ℝ → ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e handleBox
  isOpenEmbedding : IsOpenEmbedding (handleBox.domRestrict e)
  bijective : ∀ p ∈ handleBox, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p)
  circle : e '' (sphere 0 1 ×ˢ {0}) = ι '' connectedComponentIn P.filled x
  mem_side : ∀ p ∈ handleBox, e p ∈ ι '' P.side ↔ 1 ≤ ‖p.1‖
  sign_edge : ∀ p ∈ handleBox, ∀ y ∈ P.edge, ι y = e p →
    (0 < P.sign y ↔ 0 < p.2) ∧ (P.sign y = 0 ↔ p.2 = 0)
  axis : ∀ t ∈ Ioo (-1 : ℝ) 1, e (0, t) ∈ range γ
  core : ∀ s, γ s ∈ e '' handleSlab 1 →
    ∃ V ∈ 𝓝 s, ∃ f : ℝ → ℝ, StrictMonoOn f V ∧
      ∀ r ∈ V, f r ∈ Ioo (-1 : ℝ) 1 ∧ γ r = e (0, f r)
  isHandleProfile : IsHandleProfile τ
  mem_filling : ∀ p ∈ handleBox, e p ∈ Q.side ↔ 0 ≤ handleHeight τ p
  sign_cap : ∀ p ∈ handleBox, ‖p.1‖ < 1 → handleHeight τ p = 0 →
    (0 < Q.sign (e p) ↔ 0 < p.2) ∧ Q.sign (e p) ≠ 0

/-- `Q` is `P` moved by `ι` with a handle at each filled suture, all crossed by the loop `γ`
coherently: outside the charts about the handles it is the moved piece. -/
structure IsFilling (ι : N → M) (γ : ℝ → M) (P : Piece N) (Q : Piece M) : Prop where
  filled : Q.filled = ∅
  continuous_core : Continuous γ
  periodic_core : Periodic γ 1
  core_notMem : ∀ s, γ s ∉ ι '' P.side
  exists_nhds : ∃ U, IsOpen U ∧ P.side ⊆ U ∧ IsOpenEmbedding (U.domRestrict ι) ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι U ∧ ∀ y ∈ U, Bijective (mfderiv (𝓡 3) (𝓡 3) ι y)
  subset : ι '' P.side ⊆ Q.side
  exists_charts : ∃ (e : N → ℂ × ℝ → M) (τ : N → ℝ → ℝ),
    (∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x)) ∧
    (∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x) ∧
    (∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox)) ∧
    ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox
  sign : ∀ x ∈ P.edge, ι x ∈ Q.edge →
    (0 < P.sign x ↔ 0 < Q.sign (ι x)) ∧ (P.sign x = 0 ↔ Q.sign (ι x) = 0)

/-- The filling of `P` is taut, whichever filling with classes outside is taken. -/
def Claim (γ : ℝ → M) (P : Piece N) : Prop :=
  ∀ (ι : N → M) (Q : Piece M), IsFilling ι γ P Q → Q.HasClassOutside → Q.IsTaut

end Canon.Sutured

end
