/-
Spinor fields over a uniformised surface immersed in space.
-/
import Canon.Lemmas.Skein.FrameSign.SurfaceSpin
import Canon.Lemmas.Skein.RogerYang.Classical.DirectionTransfer

/-!
# Spinor fields

Let `D` be a direction transfer of a uniformisation of a surface that is immersed in space.  A
spinor field lifts the direction of every tangent vector to a matrix of `SL(2, ℝ)`, the lift
being followed along paths of vectors with the sign of their frames in space.  The matrices that
commute with it are the spin group of the immersion, and along an arc it fixes the sheets of the
two horocycle vectors.

## Main definitions

* `Skein.RogerYang.Classical.signMatrix`: the signs as the matrices `1` and `-1`.
* `Skein.RogerYang.Classical.IsSpinor`: the spinor fields.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Teichmuller Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

/-- A sign as one of the matrices `1` and `-1`. -/
def signMatrix : ℤˣ →* SL(2, ℝ) where
  toFun σ := if σ = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' σ σ' := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
      simp

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*}

/-- The frame in space of a tangent vector and the transverse field. -/
def vectorFrame (j N : Sbar → EuclideanSpace ℝ (Fin 3))
    (v : PuncturedTangentBundle (𝓡 2) Sbar) : Frame :=
  immersionFrame (𝓡 2) j N v.1

/-- The field `Ψ` is a spinor field: it moves `i` with the upward direction to the direction of
the vector, and along a continuous path of vectors it changes by the frame lift of the
directions times the sign of the frames in space. -/
structure IsSpinor (ι : S → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (p : ℍ → S)
    (D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ)
    (Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)) : Prop where
  /-- The matrix moves the standard frame to the direction. -/
  carries : ∀ q ∈ tangentPoints ι p,
    CarriesFrame (Ψ q) UpperHalfPlane.I Complex.I q.1 (D q)
  /-- The change along a path. -/
  along : ∀ (P : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar) (a b : ℝ), a ≤ b →
    ContinuousOn P (Icc a b) → MapsTo P (Icc a b) (tangentPoints ι p) → ∀ M : SL(2, ℝ),
      IsFrameLiftOn (fun t => (P t).1) (fun t => D (P t)) a b M →
        Ψ (P b) = signMatrix (seg (fun t => vectorFrame j N (P t).2) a b) * M * Ψ (P a)

end Skein.RogerYang.Classical
