/-
Orthonormal charts about every point in which a Dirac bundle has constant Clifford multiplication.
-/
import Canon.Lemmas.Manifold.DiracBundle.Dirac
import Canon.Lemmas.Manifold.SpincFour.SpinorBundle
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.ChartFrame

/-!
# Gauged charts of a Dirac bundle

A Dirac bundle over the cover of a spin-c structure has gauged charts for generators `c` when
about every point an orthonormal chart and a unitary change of frame of the bundle are given in
which Clifford multiplication by the frame is `c`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Orthonormal charts about the points with unitary changes of frame making the Clifford
multiplication of `B` the constant `c`. -/
structure GaugedCharts (B : DiracBundle g S.frameCover κ) (c : Fin 4 → Matrix κ κ ℂ) where
  /-- The chart about a point. -/
  chart : M → OrthonormalChart S
  /-- It is centred there. -/
  center_eq : ∀ x, (chart x).center = x
  /-- It contains the point. -/
  mem_domain : ∀ x, chartAt (EuclideanSpace ℝ (Fin 4)) x x ∈ (chart x).domain
  /-- The change of frame. -/
  gauge : M → EuclideanSpace ℝ (Fin 4) → Matrix κ κ ℂ
  /-- It is smooth. -/
  contDiffOn_gauge : ∀ x, ContDiffOn ℝ ∞ (fun z r q => gauge x z r q) (chart x).domain
  /-- It is unitary. -/
  gauge_unitary : ∀ x, ∀ z ∈ (chart x).domain, (gauge x z)ᴴ * gauge x z = 1
  /-- Clifford multiplication by the frame is constant in it. -/
  cliff_eq : ∀ x, ∀ z ∈ (chart x).domain, ∀ a, (gauge x z)ᴴ *
    B.clifford (chart x).index ((chart x).point z) ((chart x).tangent a z) * gauge x z = c a

end Manifold.SpincStructureFour
