/-
Normal position of a multicurve with respect to an ideal triangulation: the vocabulary.
-/
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Surface.SmoothMulticurve
import Canon.Skein.TangleLift

/-!
# Normal multicurves of an ideal triangulation

Vocabulary for the injectivity of the quantum trace (Bonahon–Wong, *Quantum traces*,
Proposition 29): a multicurve of a triangulated punctured surface is in *normal position* when it
crosses the edges transversally and no piece of it inside a face comes back to the side of the
face through which it entered.

## Main definitions

* `Surface.IsCurveSystem γ`: the closed curves `γ i` are smooth, immersed, of period `1`, lie in
  the interior and are jointly injective up to the period.
* `Surface.LoopHomotopic γ γ'`: two closed curves of period `1` are freely homotopic.
* `Surface.IdealTriangulation.IsEdgeTransverse lam γ`: the curve `γ` crosses the edges of `lam`
  transversally.
* `Surface.IdealTriangulation.HasNoReturn lam γ`: no piece of `γ` in a face has both ends on the
  same side of the face.
* `Surface.IdealTriangulation.IsNormalSystem lam γ`: a curve system each of whose curves meets
  an edge, crossing the edges transversally and without returning pieces.
* `Surface.IdealTriangulation.IsNormalCurve lam C k`: the subset `C` is swept out by a normal
  curve system and meets the edge `e` in `k e` points.
* `Surface.IdealTriangulation.IsCutStructure lam γ m t f a b y`: the cut times, faces, sides and
  lifted pieces of a closed curve.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- The closed curves `γ i : ℝ → S`, `i : Fin n`, form a *curve system*: each is smooth, of
period `1`, with nowhere vanishing velocity, lies in the interior of the surface, and two
parameters of two of the curves give the same point only for the same curve and parameters that
differ by an integer.  So the images are pairwise disjoint smooth simple closed curves. -/
structure IsCurveSystem {n : ℕ} (γ : Fin n → ℝ → S) : Prop where
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i)
  periodic : ∀ i, Function.Periodic (γ i) 1
  mfderiv_ne_zero : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t ≠ 0
  eq_imp : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k
  isInteriorPoint : ∀ i t, (𝓡∂ 2).IsInteriorPoint (γ i t)

/-- The closed curves `γ` and `γ'` of period `1` are *freely homotopic*: there is a continuous
family of closed curves of period `1` from the first to the second. -/
def LoopHomotopic {S : Type*} [TopologicalSpace S] (γ γ' : ℝ → S) : Prop :=
  ∃ H : ℝ × ℝ → S, Continuous H ∧ (∀ t, H (0, t) = γ t) ∧ (∀ t, H (1, t) = γ' t) ∧
    ∀ u t, H (u, t + 1) = H (u, t)

namespace IdealTriangulation

/-- The curve `γ` crosses the edges of the ideal triangulation `lam` *transversally*: at every
parameter at which it lies on an edge, it crosses this edge transversally
(`Skein.IsTransverseAtB`). -/
def IsEdgeTransverse (lam : IdealTriangulation S F E) (γ : ℝ → S) : Prop :=
  ∀ (t : ℝ) (e : E), γ t ∈ lam.edgeSet e → Skein.IsTransverseAtB (𝓡∂ 2) (lam.edgeSet e) γ t

/-- The curve `γ` has *no returning piece* for the ideal triangulation `lam`: whenever a piece
`γ [t₁, t₂]` of the curve is the image under the characteristic map of a face `f` of a path `y`
in the triangle which starts on the side `k`, given in barycentric coordinates by
`y t₁ (k + 2) = 0`, and runs in the open triangle between `t₁` and `t₂`, the path does not end
on the side `k`. -/
def HasNoReturn (lam : IdealTriangulation S F E) (γ : ℝ → S) : Prop :=
  ∀ (f : F) (k : Fin 3) (y : ℝ → Fin 3 → ℝ) (t₁ t₂ : ℝ), t₁ < t₂ →
    ContinuousOn y (Set.Icc t₁ t₂) →
    (∀ t ∈ Set.Icc t₁ t₂, ∃ h : y t ∈ idealTriangle, lam.faceMap f ⟨y t, h⟩ = γ t) →
    (∀ t ∈ Set.Ioo t₁ t₂, ∀ j, 0 < y t j) → y t₁ (k + 2) = 0 → y t₂ (k + 2) ≠ 0

/-- The closed curves `γ i` form a *normal curve system* of the ideal triangulation `lam`: a
curve system (`Surface.IsCurveSystem`) each of whose curves meets an edge, crosses the edges
transversally and has no returning piece.  A curve which met no edge would lie in one open face;
it is excluded, so that every curve of the system is cut by the edges into arcs. -/
structure IsNormalSystem (lam : IdealTriangulation S F E) {n : ℕ} (γ : Fin n → ℝ → S) : Prop
    extends IsCurveSystem γ where
  exists_mem_edgeSet : ∀ i, ∃ t e, γ i t ∈ lam.edgeSet e
  isEdgeTransverse : ∀ i, lam.IsEdgeTransverse (γ i)
  hasNoReturn : ∀ i, lam.HasNoReturn (γ i)

/-- The subset `C` of the surface is in *normal position* for the ideal triangulation `lam`, with
the *edge numbers* `k`: it is swept out by a normal curve system (`IsNormalSystem`: disjoint
smooth simple closed curves each of which meets an edge, crosses the edges transversally and has
no returning piece), and `k e` is the number of its points on the edge `e`.  Nothing is asked here about discs: a
normal multicurve is a subset in normal position which is a smooth multicurve
(`Surface.IsSmoothMulticurve`). -/
def IsNormalCurve (lam : IdealTriangulation S F E) (C : Set S) (k : E → ℤ) : Prop :=
  ∃ (n : ℕ) (γ : Fin n → ℝ → S), lam.IsNormalSystem γ ∧ C = ⋃ i, Set.range (γ i) ∧
    ∀ e, k e = ((C ∩ lam.edgeSet e).ncard : ℤ)

/-- The *cut structure* of a closed curve `γ` of period `1` with respect to the ideal
triangulation `lam`: the curve is on an edge exactly at the times `t j`, `j : ℤ`, of which there
are `m` in each period; between `t j` and `t (j + 1)` it runs in the face `f j`, where it is the
image of the path `y j` of the triangle, smooth up to its two ends, which starts on the side
`a j`, ends on the side `b j` (with nonzero derivative of the vanishing coordinate there) and
runs in the open triangle in between; consecutive pieces lie on the two different sides of the
edge they share; everything is periodic.  Sides are given by barycentric coordinates: the side
`k` of the triangle is `{x | x (k + 2) = 0}`. -/
structure IsCutStructure (lam : IdealTriangulation S F E) (γ : ℝ → S) (m : ℕ) (t : ℤ → ℝ)
    (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) : Prop where
  pos : 0 < m
  strictMono : StrictMono t
  t_add : ∀ j, t (j + m) = t j + 1
  f_add : ∀ j, f (j + m) = f j
  a_add : ∀ j, a (j + m) = a j
  b_add : ∀ j, b (j + m) = b j
  y_add : ∀ j s, y (j + m) (s + 1) = y j s
  mem_edgeSet_iff : ∀ s, (∃ e, γ s ∈ lam.edgeSet e) ↔ s ∈ Set.range t
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (y j) (Set.Icc (t j) (t (j + 1)))
  lift : ∀ j, ∀ s ∈ Set.Icc (t j) (t (j + 1)),
    ∃ h : y j s ∈ idealTriangle, lam.faceMap (f j) ⟨y j s, h⟩ = γ s
  pos_of_mem_Ioo : ∀ j, ∀ s ∈ Set.Ioo (t j) (t (j + 1)), ∀ i, 0 < y j s i
  start : ∀ j, y j (t j) (a j + 2) = 0
  stop : ∀ j, y j (t (j + 1)) (b j + 2) = 0
  deriv_start : ∀ j,
    derivWithin (fun s => y j s (a j + 2)) (Set.Icc (t j) (t (j + 1))) (t j) ≠ 0
  deriv_stop : ∀ j,
    derivWithin (fun s => y j s (b j + 2)) (Set.Icc (t j) (t (j + 1))) (t (j + 1)) ≠ 0
  side_eq : ∀ j, lam.side (f j) (b j) = lam.side (f (j + 1)) (a (j + 1))
  side_ne : ∀ j, (f j, b j) ≠ (f (j + 1), a (j + 1))

end IdealTriangulation

end Surface
