/-
Forms on pairs of points that are flat on the faces at infinity and at the diagonal.
-/
import Canon.Lemmas.Manifold3.KKT.Primitive.Transfer

/-!
# Tame forms

A form on the pairs of distinct finite points is tame when it is smooth there and flat, along
each of the polar maps and its exchanged map, at the points where the first depth of the maps at
infinity or the depth at the diagonal vanishes.  Then it is flat along all four maps on their
whole domains.

## Main definitions and results

* `Manifold3.KKT.IsTame`: the notion.
* `Manifold3.KKT.IsTame.swap`: it is stable under the exchange of the points.
* `Manifold3.KKT.IsTame.isFlatAlong_diagonal` and its three companions: flatness everywhere.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] {n m : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The form is flat at a point along a map of pairs and along the exchanged map. -/
def IsFlatBothWays (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ) (Q : P → M × M)
    (dom : Set P) (depth : Fin m → P →L[ℝ] ℝ) (q : P) : Prop :=
  IsFlatAt I₂ α Q dom depth q ∧ IsFlatAt I₂ α (Prod.swap ∘ Q) dom depth q

variable [IsManifold (𝓡 3) ∞ M]

/-- The form is smooth at the pairs of distinct finite points and flat on the faces of the polar
maps where their first depth vanishes. -/
structure IsTame (e : E₃ → M) (r : ℝ)
    (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ) : Prop where
  /-- It is smooth. -/
  smooth : IsSmoothFormOn I₂ (finitePairs e) α
  /-- The diagonal. -/
  diagonal : ∀ x₀ : M, ∀ q ∈ diagonalDomain e x₀, q.2.1 = 0 →
    IsFlatBothWays α (diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth q
  /-- The first point at infinity. -/
  first : ∀ x₀ : M, ∀ q ∈ firstDomain e r x₀, q.1 = 0 →
    IsFlatBothWays α (firstMap e x₀) (firstDomain e r x₀) (firstDepth _) q
  /-- Both points at infinity. -/
  infinity : ∀ q ∈ infinityDomain r, q.1 = 0 →
    IsFlatBothWays α (infinityMap e) (infinityDomain r) (twoDepths _) q
  /-- Both points at infinity, the first one faster. -/
  faster : ∀ q ∈ fasterDomain r, q.1 = 0 →
    IsFlatBothWays α (fasterMap e) (fasterDomain r) (twoDepths _) q

variable {e : E₃ → M} {r : ℝ} {Q : P → M × M} {dom O : Set P} {depth : Fin m → P →L[ℝ] ℝ} {q : P}
  {α α' : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A form that agrees at the pairs of distinct finite points with one flat both ways is so. -/
theorem IsFlatBothWays.congr (h : IsFlatBothWays α Q dom depth q)
    (hQ : IsPolarMap e Q dom depth O) (he : ∀ p ∈ finitePairs e, α' p = α p) :
    IsFlatBothWays α' Q dom depth q :=
  ⟨h.1.congr (Eventually.of_forall fun x hx hp => he _ (hQ.mapsTo x ((hQ.mem_iff x).1 hx).1 hp)),
    h.2.congr (Eventually.of_forall fun x hx hp =>
      he _ (swap_mem_finitePairs (hQ.mapsTo x ((hQ.mem_iff x).1 hx).1 hp)))⟩

/-- The pull-back by the exchange of a form flat both ways is so. -/
theorem IsFlatBothWays.swap (h : IsFlatBothWays α Q dom depth q)
    (hQ : IsPolarMap e Q dom depth O) :
    IsFlatBothWays (pullback I₂ I₂ Prod.swap α) Q dom depth q :=
  ⟨hQ.isFlatAt_swap_iff.2 h.2, hQ.swap.isFlatAt_swap_iff.2 h.1⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Sums. -/
theorem IsFlatBothWays.add (h : IsFlatBothWays α Q dom depth q)
    (h' : IsFlatBothWays α' Q dom depth q) : IsFlatBothWays (α + α') Q dom depth q :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Multiples by numbers. -/
theorem IsFlatBothWays.smul (c : ℝ) (h : IsFlatBothWays α Q dom depth q) :
    IsFlatBothWays (c • α) Q dom depth q :=
  ⟨h.1.smul c, h.2.smul c⟩

namespace IsTame

/-- Sums. -/
theorem add (h : IsTame e r α) (h' : IsTame e r α') : IsTame e r (α + α') :=
  ⟨h.smooth.add h'.smooth, fun x q hq h0 => (h.diagonal x q hq h0).add (h'.diagonal x q hq h0),
    fun x q hq h0 => (h.first x q hq h0).add (h'.first x q hq h0),
    fun q hq h0 => (h.infinity q hq h0).add (h'.infinity q hq h0),
    fun q hq h0 => (h.faster q hq h0).add (h'.faster q hq h0)⟩

/-- Multiples by numbers. -/
theorem smul (c : ℝ) (h : IsTame e r α) : IsTame e r (c • α) :=
  ⟨h.smooth.smul c, fun x q hq h0 => (h.diagonal x q hq h0).smul c,
    fun x q hq h0 => (h.first x q hq h0).smul c,
    fun q hq h0 => (h.infinity q hq h0).smul c, fun q hq h0 => (h.faster q hq h0).smul c⟩

/-- Differences. -/
theorem sub (h : IsTame e r α) (h' : IsTame e r α') : IsTame e r (α - α') := by
  have := h.add (h'.smul (-1))
  rwa [show α + (-1 : ℝ) • α' = α - α' by rw [neg_one_smul, sub_eq_add_neg]] at this

variable [T2Space M] {o : Orientation (𝓡 3) M} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- Forms that agree at the pairs of distinct finite points are tame together. -/
theorem congr (h : IsTame e r α) (hs : IsStandardAtInfinity o e r τ)
    (he : ∀ p ∈ finitePairs e, α' p = α p) : IsTame e r α' :=
  ⟨h.smooth.congr (isOpen_finitePairs e) he,
    fun x q hq h0 => (h.diagonal x q hq h0).congr (isPolarMap_diagonal e x) he,
    fun x q hq h0 => (h.first x q hq h0).congr (isPolarMap_first hs x) he,
    fun q hq h0 => (h.infinity q hq h0).congr (isPolarMap_infinity hs) he,
    fun q hq h0 => (h.faster q hq h0).congr (isPolarMap_faster hs) he⟩

/-- The exchange of the points. -/
theorem swap (h : IsTame e r α) (hs : IsStandardAtInfinity o e r τ) :
    IsTame e r (pullback I₂ I₂ Prod.swap α) :=
  ⟨h.smooth.pullback (isOpen_finitePairs e) (fun p _ => contMDiff_swap p)
      fun _ hp => swap_mem_finitePairs hp,
    fun x q hq h0 => (h.diagonal x q hq h0).swap (isPolarMap_diagonal e x),
    fun x q hq h0 => (h.first x q hq h0).swap (isPolarMap_first hs x),
    fun q hq h0 => (h.infinity q hq h0).swap (isPolarMap_infinity hs),
    fun q hq h0 => (h.faster q hq h0).swap (isPolarMap_faster hs)⟩

variable (h : IsTame e r α)

include h

/-- **Flatness along the map of the diagonal.** -/
theorem isFlatAlong_diagonal (x₀ : M) :
    IsFlatAlong I₂ α (diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth :=
  (isPolarMap_diagonal e x₀).isFlatAlong h.smooth fun q hq _ hi => (h.diagonal x₀ q hq hi).1

/-- **Flatness along the map of the first point at infinity.** -/
theorem isFlatAlong_first (hs : IsStandardAtInfinity o e r τ) (x₀ : M) :
    IsFlatAlong I₂ α (firstMap e x₀) (firstDomain e r x₀) (firstDepth _) :=
  (isPolarMap_first hs x₀).isFlatAlong h.smooth fun q hq _ hi => (h.first x₀ q hq hi).1

/-- **Flatness along the map of both points at infinity.** -/
theorem isFlatAlong_infinity (hs : IsStandardAtInfinity o e r τ) :
    IsFlatAlong I₂ α (infinityMap e) (infinityDomain r) (twoDepths _) := by
  have hm := isPolarMap_infinity hs
  refine hm.isFlatAlong h.smooth fun q hq i hi => ?_
  rcases (hm.nonneg q hq 0).eq_or_lt with h0 | h0
  · exact (h.infinity q hq h0.symm).1
  · fin_cases i
    · exact absurd hi h0.ne'
    · exact isFlatAt_infinity_of_diagonal hs (ς := id) contMDiff_id hq h0 hi
        fun x₀ p hp hp0 => (h.diagonal x₀ p hp hp0).1

/-- **Flatness along the map of both points at infinity, the first one faster.** -/
theorem isFlatAlong_faster (hs : IsStandardAtInfinity o e r τ) :
    IsFlatAlong I₂ α (fasterMap e) (fasterDomain r) (twoDepths _) := by
  have hm := isPolarMap_faster hs
  refine hm.isFlatAlong h.smooth fun q hq i hi => ?_
  rcases (hm.nonneg q hq 0).eq_or_lt with h0 | h0
  · exact (h.faster q hq h0.symm).1
  · fin_cases i
    · exact absurd hi h0.ne'
    · exact isFlatAt_faster_of_first hs (ς := id) contMDiff_id hq h0 hi
        fun x₀ p hp hp0 => (h.first x₀ p hp hp0).1

end IsTame

end Manifold3.KKT

end
