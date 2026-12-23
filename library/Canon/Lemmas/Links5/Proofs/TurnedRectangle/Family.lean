/-
A rectangle is regular for a family if and only if the turned one is for the turned family.
-/
import Canon.Lemmas.Links5.Proofs.RectangleModuli
import Canon.Lemmas.Links5.Proofs.RegularRectangle.SettledEnds
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Regular

/-!
# Regular rectangles of a turned family

Four turns of a family over the rectangles give the family back.  So a rectangle of a multi-diagram
is regular if and only if the turned rectangle is regular for the turned family.

## Main results

* `Links5.isRegularRectangle_turnPair`: the turned rectangle is regular.
* `Links5.isRegularRectangle_iff_turned`: regular rectangles are those with a regular turn.
-/

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace Links5

section Family

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {σ : Fin 4 → ℝ → ℝ}
  {J K : RectangleFields S d} {Tα Tβ Tγ Tδ : Set (SymmetricProductSpace S d)}
  {x y v w : SymmetricProductSpace S d} {φ : Published5.RectangleClass Tα Tβ Tγ Tδ x y v w}
  {φ' : Published5.RectangleClass Tβ Tγ Tδ Tα y v w x}
  {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The turned rectangle is regular** for a family that is the turned one over the rectangles. -/
theorem isRegularRectangle_turnPair (hJ : IsMovedRectangleFamily V g P σ J)
    (hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (P k))
    (hK : Published5.IsSmoothOverRectangles (Ioi 0) fun h z => K (h, z))
    (hKJ : EqOn K (turnedFamily J) rectangleDomain)
    (hq : Published5.IsRegularRectangle (fun h z => J (h, z)) φ q.1 q.2)
    (hq' : turnPair q ∈ Published5.rectangleModuli 𝓘(ℝ, Fin d → ℂ) (fun h z => K (h, z)) φ') :
    Published5.IsRegularRectangle (fun h z => K (h, z)) φ' (turnPair q).1 (turnPair q).2 := by
  have h0 : 0 < q.1 := hq.1.1.1
  have hk := dualHeight_pos h0
  have e := dualHeight_dualHeight h0
  refine isRegularRectangle_turned (φ := φ) hk (isSmoothOverRectangles_of_moved hJ) hK
    (fun h z hz => hKJ hz) (fun h z hz => (hJ.nearlySymmetric _ hz).1.1 0 ⟨le_rfl, zero_le_one⟩)
    ?_ hq' ?_
  · rw [e]
    exact settlesAt_of_moved hJ hP h0
  · rwa [e]

end Family

/-- Four turns give a family over the rectangles back. -/
theorem eqOn_turnedFamily_four {α : Type*} (J : ℝ × ℂ → α) :
    EqOn J (turnedFamily (turnedFamily (turnedFamily (turnedFamily J)))) rectangleDomain := by
  rintro ⟨h, z⟩ ⟨hh, hz, -⟩
  have e := congrArg (fun f : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) =>
    (f ⟨z, hz⟩ : ℂ)) (turnMap_four hh)
  simp only [turnedFamily, dualHeight_dualHeight hh]
  exact congrArg (fun w => J (h, w)) e.symm

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
  {φ' : Published5.RectangleClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
    (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) y z v x}
  {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The turned rectangles are those of the turned family, in the turned class. -/
theorem turnPair_mem_rectangleModuli (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hq : q ∈ Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => J (h, w)) φ) :
    turnPair q ∈ Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => turnedFamily J (h, w))
      ((rectangleClassEquiv (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) y z v x).symm
          (turnClass (rectangleClassEquiv _ _ _ _ x y z v φ))) := by
  rw [rectangleModuli_eq Δ hij hlo hio hJ.smooth hJ.nearlySymmetric] at hq
  rw [rectangleModuli_eq Δ hjl hio.symm hij.symm hJ.turned.smooth hJ.turned.nearlySymmetric,
    Equiv.apply_symm_apply]
  exact turnPair_mem hq

/-- **A rectangle is regular if and only if the turned one is.** -/
theorem isRegularRectangle_iff_turned (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hq : q ∈ Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => J (h, w)) φ)
    (hq' : turnPair q ∈
      Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => turnedFamily J (h, w)) φ') :
    Published5.IsRegularRectangle (fun h w => J (h, w)) φ q.1 q.2 ↔
      Published5.IsRegularRectangle (fun h w => turnedFamily J (h, w)) φ' (turnPair q).1
        (turnPair q).2 := by
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hP₂ := isNearlySymmetricPathFor_turnedPaths hP₁
  have hP₃ := isNearlySymmetricPathFor_turnedPaths hP₂
  refine ⟨fun h => isRegularRectangle_turnPair hJ (fun k => (hP k).1)
    (isSmoothOverRectangles_of_moved hJ.turned) (fun _ _ => rfl) h hq', fun h => ?_⟩
  have m₂ := turnPair_mem_rectangleModuli Δ hjl hlo hio.symm hij.symm hJ.turned hq'
  have h₂ := isRegularRectangle_turnPair hJ.turned (fun k => (hP₁ k).1)
    (isSmoothOverRectangles_of_moved hJ.turned.turned) (fun _ _ => rfl) h m₂
  have m₃ := turnPair_mem_rectangleModuli Δ hlo hio.symm hij hjl.symm hJ.turned.turned m₂
  have h₃ := isRegularRectangle_turnPair hJ.turned.turned (fun k => (hP₂ k).1)
    (isSmoothOverRectangles_of_moved hJ.turned.turned.turned) (fun _ _ => rfl) h₂ m₃
  have e := turnPair_four hq.1.1
  have h₄ := isRegularRectangle_turnPair (φ' := φ) hJ.turned.turned.turned (fun k => (hP₃ k).1)
    (isSmoothOverRectangles_of_moved hJ) (eqOn_turnedFamily_four J) h₃ (by rwa [e])
  rwa [e] at h₄

end Links5

end
