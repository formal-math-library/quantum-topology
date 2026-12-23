/-
Contact structures on three-manifolds, overtwisted discs and supporting open books.
-/
import Canon.Knot.Basic
import Canon.Manifold.DifferentialForm
import Canon.Manifold3.OrientedSurgery
import Canon.Topology.FiberBundle.Classical
import Mathlib.Analysis.Complex.Circle

/-!
# Contact structures on three-manifolds

A positive cooriented contact structure on an oriented three-manifold is the field of planes
`ker α` of a one-form `α` with `α ∧ dα > 0`, cooriented by `α`; the form is determined by the
structure up to a positive function.  So structures are given by their forms here.

## Main definitions

* `Manifold3.IsContactForm o α`: `α` is a positive contact form.
* `Manifold3.IsContactIsotopic o α α'`: the structures of `α` and `α'` are isotopic.
* `Manifold3.IsOvertwisted α`: there is an overtwisted disc.
* `Manifold3.IsSupportingOpenBook o α L π`: the open book with binding `L` and fibration `π`
  supports the structure of `α`.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The one-form `α` is a *positive contact form* of the oriented three-manifold `(M, o)`: it is
smooth and `α ∧ dα` is positive on every positive basis of every tangent space.

See more: standard textbooks
Convention: a positive cooriented contact structure is given by such a form, two forms giving the same structure when they differ by a positive function. -/
def IsContactForm (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  Manifold.IsSmoothForm (𝓡 3) α ∧
    ∀ (x : M) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)),
      b.orientation = o.toFun x →
        0 < Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
          (Manifold.extDeriv (𝓡 3) α) x (fun i => b (finCongr finrank_euclideanSpace_fin.symm i))

/-- The contact structures of `α` and `α'` on the closed manifold `M` are *isotopic*: a family of
positive contact forms, smooth in the time and the point together, leads from `α` to `α'`. On a
closed manifold this is the same as an isotopy that carries one structure to the other:
`RefinedNotions.isContactIsotopic_iff_exists_isotopy`.

See more: ghiggini-genus-one-fibred p.4
See more: standard textbooks
Convention: `M` is closed, that is compact and Hausdorff, and on another there are none; forms of one structure are joined by the segment between them, so this is homotopy of cooriented contact structures, on a closed manifold the same as isotopy by Gray's theorem; the time runs over the real line. -/
def IsContactIsotopic (o : Manifold.Orientation (𝓡 3) M)
    (α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  CompactSpace M ∧ T2Space M ∧
  ∃ A : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
    (∀ x₀ : M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Manifold.formInChartB (𝓡 3) x₀ (A p.1) p.2)
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target)) ∧
    (∀ t, IsContactForm o (A t)) ∧ A 0 = α ∧ A 1 = α'

/-- The map `F` is an overtwisted disc of `ker α`: on the closed unit disc it is a smooth
embedding, and along the boundary circle its tangent plane is the kernel of `α`. -/
def IsOvertwisted.IsDisc (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (F : ℂ → M) :
    Prop :=
  ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ F ∧ InjOn F (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z)) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v, α (F z) (fun _ => v) = 0 ↔ ∃ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z a = v

/-- The plane field `ker α` is *overtwisted*: some embedded closed disc has the plane of `ker α`
as its tangent plane at every point of its boundary circle.

See more: standard textbooks
Convention: for any one-form on any three-manifold; a disc that is an embedding of the closed unit disc extends to a smooth map of the plane. -/
def IsOvertwisted (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  ∃ F : ℂ → M, IsOvertwisted.IsDisc α F

/-- The pair of the link `L` and the map `π` is an *open book decomposition* of `(M, o)`: `π`
fibres the complement of `L` over the unit circle by a smooth submersion that is locally trivial
and, in positively oriented solid tori about the components, is the angle of the disc
coordinate. -/
def IsSupportingOpenBook.IsOpenBook (o : Manifold.Orientation (𝓡 3) M) {n : ℕ}
    (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) : Prop :=
  (∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) ∧
  (∃ p : ↥((⋃ i, range (L i))ᶜ) → Circle,
    (∀ x, (p x : ℂ) = π x) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p) ∧
  ∃ T : Knot.Tube L, T.PreservesOrientation o ∧
    ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)

/-- The form `α` is *adapted* to the open book with binding `L` and fibration `π`: it is positive
along the binding, and on every positive frame whose first two vectors are tangent to a page and
whose third turns forward, its differential is positive on the first two. -/
def IsSupportingOpenBook.IsAdapted (o : Manifold.Orientation (𝓡 3) M) {n : ℕ}
    (L : Knot.Link (𝓡 3) M n) (π : M → ℂ)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  (∀ i t, 0 < α (L i t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ))) ∧
  ∀ x ∉ ⋃ i, range (L i),
    ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x),
      b.orientation = o.toFun x →
      (∀ k : Fin 3, (k : ℕ) < 2 →
        (starRingEnd ℂ (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x
          (b (finCongr finrank_euclideanSpace_fin.symm k)))).im = 0) →
      0 < (starRingEnd ℂ (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x
          (b (finCongr finrank_euclideanSpace_fin.symm 2)))).im →
      0 < Manifold.extDeriv (𝓡 3) α x
        ![b (finCongr finrank_euclideanSpace_fin.symm 0),
          b (finCongr finrank_euclideanSpace_fin.symm 1)]

/-- The open book with binding `L` and fibration `π` of the closed oriented three-manifold `(M, o)`
*supports* the contact structure of `α`: the binding is not empty and the structure is isotopic to
that of a contact form that is positive on the binding and whose differential is a positive area
form on every page, the pages being oriented so that the binding is their oriented boundary.

See more: standard textbooks
Convention: `M` is closed, as isotopy requires, so on another no open book supports anything; pages are cooriented by the increasing angle, which orients the binding as their boundary as the tubes are positive; a fibration is a smooth submersion that is a topological fibre bundle, for closed manifolds a smooth bundle by Ehresmann; pages need not be connected. -/
def IsSupportingOpenBook (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {n : ℕ}
    (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) : Prop :=
  0 < n ∧ IsSupportingOpenBook.IsOpenBook o L π ∧
  ∃ α', IsContactIsotopic o α α' ∧ IsSupportingOpenBook.IsAdapted o L π α'

end Manifold3
