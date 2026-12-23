/-
Meridians of fibred tubes on tori oriented from the outside.
-/
import Canon.Manifold3.FibredTube

/-!
# Fibred tubes and tori oriented from the outside

Some authors orient the boundary torus of a fibred tube as the boundary of what remains when the
tube is removed.  This changes the sign of the integer `β` for which the meridian is `α Q + β H`.

* `Manifold3.SeifertFibration.FibredTube.HasOuterPair`: the meridian for this orientation.
* `Manifold3.SeifertFibration.FibredTube.hasOuterPair_iff`: the sign.
-/

namespace Manifold3.SeifertFibration.FibredTube

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The meridian of the tube is `α Q + β H` relative to the section `σ`, with the boundary torus
oriented as the boundary of the outside, the negative of its orientation as `(u, w)`.  The curve `Q`
in which `σ` meets the torus has the class `(a, d)` in the coordinates `(u, w)`, and the fibre `H`
with `Q · H = 1` has the class `-(p, α)`. -/
def HasOuterPair (V : S.FibredTube) (σ : Set M) (β : ℤ) : Prop :=
  ∃ (c : C(Circle, Circle × Circle)) (a d : ℤ), Function.Injective c ∧
    Set.range (fun t => V.boundaryPoint (c t)) = σ ∩ Set.range V.boundaryPoint ∧
    c.Homotopic ⟨fun t => (t ^ a, t ^ d), by fun_prop⟩ ∧ -(a * -V.α - d * -V.p) = 1 ∧
    V.α * a + β * -V.p = 1 ∧ V.α * d + β * -V.α = 0

/-- The two orientations of the torus give opposite integers. -/
theorem hasOuterPair_iff {V : S.FibredTube} {σ : Set M} {β : ℤ} :
    V.HasOuterPair σ β ↔ V.HasBoundaryPair σ (-β) := by
  refine exists₃_congr fun c a d => ?_
  rw [show -(a * -(V.α : ℤ) - d * -V.p) = a * V.α - d * V.p by ring]
  simp only [mul_neg, neg_mul]

end Manifold3.SeifertFibration.FibredTube
