/-
Families with regular rectangles, for the source's notion of a regular rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndsOfRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEitherFrame
import Canon.Lemmas.Links5.Proofs.RegularRectangle
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Family
import Canon.Published5.TransverseRectangles

/-!
# Families with regular rectangles

`FloerAnalysis.MultiDiagram.HasRegularRectangles` asks for holomorphic rectangles of index at most
one that avoid the basepoints, and reads each in its own frame, if its height is at least a fifth,
or in the turned one.  For the exponent `4` and a multi-diagram it says that all these rectangles
are regular in the sense of `Published5.IsRegularRectangle`, since a rectangle is regular if and
only if the turned one is.

## Main results

* `Links5.hasRegularRectangles_iff`: the rectangles that avoid the basepoints are regular.
* `Links5.hasRegularRectangles_of_forall`: so they are if all rectangles of index at most one are.
-/

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace Links5

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}

/-- A rectangle is regular if and only if it is so for the proofs, in its own frame or in the turned
one. -/
theorem isRegularRectangle_iff_frames (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    {x y z v : SymmetricProductSpace D.Surface D.d}
    {φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => J (h, w)) φ) :
    Published5.IsRegularRectangle (fun h w => J (h, w)) φ q.1 q.2 ↔
      (1 / 5 ≤ q.1 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) 4 J q) ∨
        1 / 5 ≤ dualHeight q.1 ∧ IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i)
          4 (turnedFamily J) (turnPair q) := by
  have hq' := turnPair_mem_rectangleModuli Δ hij hjl hlo hio hJ hq
  have e₁ := fun h => isRegularRectangle_iff Δ hij hjl hlo hio hP hJ (h := q.1) (u := q.2) h hq
  have e₂ := fun h => (isRegularRectangle_iff_turned Δ hij hjl hlo hio hP hJ hq hq').trans
    (isRegularRectangle_iff Δ hjl hlo hio.symm hij.symm (isNearlySymmetricPathFor_turnedPaths hP)
      hJ.turned (h := (turnPair q).1) (u := (turnPair q).2) h hq')
  refine ⟨fun H => ?_, fun H => H.elim (fun h => (e₁ h.1).2 h.2) fun h => (e₂ h.1).2 h.2⟩
  exact (fifth_le_or_fifth_le_dualHeight hq.1.1).imp (fun h => ⟨h, (e₁ h).1 H⟩) fun h =>
    ⟨h, (e₂ h).1 H⟩

/-- **A family has regular rectangles** in a multi-diagram if and only if every holomorphic
rectangle of index at most one that avoids the basepoints is regular; near the vertices the family
is a nearly symmetric path in moved coordinates. -/
theorem hasRegularRectangles_iff (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) :
    (∀ (x y z v : SymmetricProductSpace D.Surface D.d)
        (φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v),
      Published5.IsWFreeRectangle D.w φ → ∀ μ ≤ 1, Published5.IsRectangleIndex (range ∘ D.curve i)
        (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) φ μ →
        ∀ q ∈ Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => J (h, w)) φ,
          Published5.IsRegularRectangle (fun h w => J (h, w)) φ q.1 q.2) ↔
      D.HasRegularRectangles 4 i j l o J := by
  have hfree : ∀ {x y z v : SymmetricProductSpace D.Surface D.d}
      (φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v),
      Published5.IsWFreeRectangle D.w φ ↔
        ∀ m, HasRectangleWinding (D.w m) (rectangleClassEquiv _ _ _ _ x y z v φ) 0 := fun φ => by
    refine forall_congr' fun m => ?_
    have off := D.w_notMem_circle' m
    simp only [isRectangleMultiplicity_iff (off i) (off j) (off l) (off o)]
    exact ⟨fun h => (h 0).2 rfl, fun h n => ⟨fun h' => (existsUnique_hasRectangleWinding (off i)
      (off j) (off l) (off o) _).unique h' h, fun h' => h' ▸ h⟩⟩
  have hind := fun {x y z v : SymmetricProductSpace D.Surface D.d}
      (φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v) (μ : ℤ) =>
    isRectangleIndex_iff (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse l o hlo) (D.transverse i o hio) φ μ
  have hmod := fun {x y z v : SymmetricProductSpace D.Surface D.d}
      (φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v) =>
    rectangleModuli_eq Δ hij hlo hio hJ.smooth hJ.nearlySymmetric φ
  constructor
  · intro H x y z v R hR μ hμ hR' q hq
    obtain ⟨φ, rfl⟩ := (rectangleClassEquiv _ _ _ _ _ _ _ _).surjective R
    rw [← hmod] at hq
    exact (isRegularRectangle_iff_frames Δ hij hjl hlo hio hP hJ hq).1
      (H _ _ _ _ φ ((hfree φ).2 hR) (μ + 1) (by omega) ((hind φ μ).2 hR') q hq)
  · intro H x y z v φ h1 μ hμ h2 q hq
    have hq' := hq
    obtain ⟨⟨hx, hy⟩, hz, hv⟩ := rectangle_vertices_mem hq.1.1 (isWhitneyRectangle_iff.1 hq.1).2
    rw [hmod] at hq'
    exact (isRegularRectangle_iff_frames Δ hij hjl hlo hio hP hJ hq).2
      (H ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨v, hv⟩ _ ((hfree φ).1 h1) (μ - 1) (by omega)
        ((hind φ (μ - 1)).1 (by rwa [sub_add_cancel])) q hq')

/-- A family whose moduli spaces of rectangles are cut out transversally, up to index one, has
regular rectangles in the multi-diagram. -/
theorem hasRegularRectangles_of_forall (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (h : Published5.HasRegularRectangles (fun h w => J (h, w)) (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)) :
    D.HasRegularRectangles 4 i j l o J :=
  (hasRegularRectangles_iff Δ hij hjl hlo hio hP hJ).1 fun _ _ _ _ φ _ => h _ _ _ _ φ

end Links5
