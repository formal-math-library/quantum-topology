import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Canon.Lemmas.Port.Notions.Knot.Diagram.Projection
import Mathlib.Topology.Connected.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Diagrams in the plane

A plane diagram is a family of immersed closed curves in `ℝ × ℝ` that meet themselves and each
other in transversal double points only, with the branch that passes over chosen at each of them.
This is the geometric form of a link diagram: unlike a planar diagram code it remembers the
position in the plane, so that ambient isotopy of the plane makes sense for it.
-/

noncomputable section

open scoped ContDiff

namespace Port

/-- Two parameters on numbered circles `ℝ/ℤ` name the same point: same circle, and an integral
difference. -/
def SameParam {n : ℕ} (p q : Fin n × ℝ) : Prop := p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k

lemma SameParam.symm {n : ℕ} {p q : Fin n × ℝ} (h : SameParam p q) : SameParam q p := by
  obtain ⟨h₁, k, hk⟩ := h
  exact ⟨h₁.symm, -k, by push_cast; linarith⟩

lemma SameParam.trans {n : ℕ} {p q r : Fin n × ℝ} (h : SameParam p q) (h' : SameParam q r) :
    SameParam p r := by
  obtain ⟨h₁, k, hk⟩ := h
  obtain ⟨h₂, l, hl⟩ := h'
  exact ⟨h₁.trans h₂, k + l, by push_cast; linarith⟩

/-- An oriented link diagram in the plane: closed curves of period one, smooth with non-zero
velocity, whose only singularities are transversal double points, together with a choice of the
branch passing over at each double point.

-/
structure PlaneDiagram where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The components, as periodic curves. -/
  curve : Fin numComponents → ℝ → ℝ × ℝ
  /-- The parameter is that of an overcrossing branch. -/
  IsOver : Fin numComponents → ℝ → Prop
  smooth : ∀ i, ContDiff ℝ ∞ (curve i)
  periodic : ∀ i, Function.Periodic (curve i) 1
  deriv_ne_zero : ∀ i t, deriv (curve i) t ≠ 0
  no_triple : ∀ p q r : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 →
    curve p.1 p.2 = curve r.1 r.2 → SameParam p q ∨ SameParam p r ∨ SameParam q r
  transverse : ∀ p q : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 →
    ¬ SameParam p q → Link.planeCross (deriv (curve p.1) p.2) (deriv (curve q.1) q.2) ≠ 0
  over_iff : ∀ p q : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 →
    ¬ SameParam p q → (IsOver p.1 p.2 ↔ ¬ IsOver q.1 q.2)
  over_double : ∀ p : Fin numComponents × ℝ, IsOver p.1 p.2 →
    ∃ q : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 ∧ ¬ SameParam p q

namespace PlaneDiagram

variable (D : PlaneDiagram)

/-- A diagram with exactly one component.
-/
def IsKnotDiagram : Prop := D.numComponents = 1

/-- The subset of the plane covered by a diagram. -/
def image : Set (ℝ × ℝ) := ⋃ i, Set.range (D.curve i)

/-- The direction of a parameter: `-t` if `b` holds and `t` otherwise. -/
def flipParam (b : Bool) (t : ℝ) : ℝ := if b then -t else t

@[simp] lemma flipParam_flipParam (b : Bool) (t : ℝ) : flipParam b (flipParam b t) = t := by
  cases b <;> simp [flipParam]

end PlaneDiagram

/-- An ambient isotopy of the plane: a smooth family of diffeomorphisms starting at the identity,
with the inverse family also smooth.

-/
structure PlaneIsotopy where
  /-- The family. -/
  toFun : ℝ → ℝ × ℝ → ℝ × ℝ
  /-- The family of inverses. -/
  invFun : ℝ → ℝ × ℝ → ℝ × ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry toFun)
  smooth_inv : ContDiff ℝ ∞ (Function.uncurry invFun)
  left_inv : ∀ t x, invFun t (toFun t x) = x
  right_inv : ∀ t x, toFun t (invFun t x) = x
  map_zero : ∀ x, toFun 0 x = x

namespace PlaneIsotopy

/-- The constant isotopy. -/
protected def refl : PlaneIsotopy where
  toFun _ x := x
  invFun _ x := x
  smooth := by fun_prop
  smooth_inv := by fun_prop
  left_inv := by intros; rfl
  right_inv := by intros; rfl
  map_zero _ := rfl

/-- The inverse isotopy. -/
def symm (ψ : PlaneIsotopy) : PlaneIsotopy where
  toFun := ψ.invFun
  invFun := ψ.toFun
  smooth := ψ.smooth_inv
  smooth_inv := ψ.smooth
  left_inv := ψ.right_inv
  right_inv := ψ.left_inv
  map_zero x := by simpa [ψ.right_inv] using (ψ.map_zero (ψ.invFun 0 x)).symm

/-- The pointwise composite of two isotopies. -/
def trans (φ ψ : PlaneIsotopy) : PlaneIsotopy where
  toFun t x := ψ.toFun t (φ.toFun t x)
  invFun t x := φ.invFun t (ψ.invFun t x)
  smooth := ψ.smooth.comp (contDiff_fst.prodMk φ.smooth)
  smooth_inv := φ.smooth_inv.comp (contDiff_fst.prodMk ψ.smooth_inv)
  left_inv := by intros; simp [ψ.left_inv, φ.left_inv]
  right_inv := by intros; simp [φ.right_inv, ψ.right_inv]
  map_zero x := by simp [φ.map_zero, ψ.map_zero]

end PlaneIsotopy

end Port
