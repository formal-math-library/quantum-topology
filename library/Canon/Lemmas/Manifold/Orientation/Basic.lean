/-
Basic lemmas on orientations of manifolds.
-/
import Canon.Manifold.Orientation

/-!
# Basic lemmas on `Manifold.Orientation`

Extensionality, behaviour of the reversed orientation, and the fact that two orientations which
agree (or are opposite) at a point do so on a neighbourhood; hence a preconnected manifold of
finite dimension has at most two orientations, opposite to each other.
-/

open scoped Manifold Topology
open Module

namespace Manifold
namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Two orientations of a manifold are equal as soon as they agree on every tangent space. -/
@[ext]
theorem ext {o o' : Orientation I M} (h : ∀ x, o.toFun x = o'.toFun x) : o = o' := by
  cases o; cases o'; congr; funext x; exact h x

/-- The reversed orientation is the opposite orientation on each tangent space. -/
theorem neg_toFun (o : Orientation I M) (x : M) : (-o).toFun x = -o.toFun x := rfl

/-- Two orientations that agree at a point agree on a neighbourhood of it. -/
theorem eventually_eq_of_eq {o o' : Orientation I M} {x₀ : M} (h : o.toFun x₀ = o'.toFun x₀) :
    ∀ᶠ x in 𝓝 x₀, o.toFun x = o'.toFun x := by
  filter_upwards [o.locally_const x₀, o'.locally_const x₀] with x hx hx'
  obtain ⟨A, hA, h1⟩ := hx
  obtain ⟨A', hA', h2⟩ := hx'
  have hAA' : A = A' := LinearEquiv.ext fun v => by rw [hA, hA']
  subst hAA'
  exact (_root_.Orientation.map (Fin (finrank ℝ E)) A).injective (by rw [h1, h2, h])

/-- Two orientations that are opposite at a point are opposite on a neighbourhood of it. -/
theorem eventually_eq_neg_of_eq_neg {o o' : Orientation I M} {x₀ : M}
    (h : o.toFun x₀ = -o'.toFun x₀) : ∀ᶠ x in 𝓝 x₀, o.toFun x = -o'.toFun x :=
  eventually_eq_of_eq (o := o) (o' := -o') h

/-- The set of points at which two orientations agree is open. -/
theorem isOpen_setOf_eq (o o' : Orientation I M) : IsOpen {x | o.toFun x = o'.toFun x} :=
  isOpen_iff_eventually.2 fun _ hx => eventually_eq_of_eq hx

/-- The set of points at which two orientations are opposite is open. -/
theorem isOpen_setOf_eq_neg (o o' : Orientation I M) : IsOpen {x | o.toFun x = -o'.toFun x} :=
  isOpen_setOf_eq o (-o')

/-- At each point two orientations of a finite-dimensional manifold agree or are opposite. -/
theorem toFun_eq_or_eq_neg [FiniteDimensional ℝ E] (o o' : Orientation I M) (x : M) :
    o.toFun x = o'.toFun x ∨ o.toFun x = -o'.toFun x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  _root_.Orientation.eq_or_eq_neg (o.toFun x) (o'.toFun x)
    (by rw [Fintype.card_fin]; rfl)

/-- On a preconnected finite-dimensional manifold, any two orientations are equal or opposite:
there are at most two orientations. -/
theorem eq_or_eq_neg [FiniteDimensional ℝ E] [PreconnectedSpace M] (o o' : Orientation I M) :
    o = o' ∨ o = -o' := by
  have hcompl : {x | o.toFun x = o'.toFun x}ᶜ = {x | o.toFun x = -o'.toFun x} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact (toFun_eq_or_eq_neg o o' x).resolve_left h
    · intro h1 h2
      rw [h2] at h1
      exact Module.Ray.ne_neg_self _ h1
  have hclopen : IsClopen {x | o.toFun x = o'.toFun x} :=
    ⟨⟨by rw [hcompl]; exact isOpen_setOf_eq_neg o o'⟩, isOpen_setOf_eq o o'⟩
  rcases isClopen_iff.1 hclopen with h | h
  · right
    ext x
    have hx : x ∈ {x | o.toFun x = o'.toFun x}ᶜ := by rw [h]; simp
    rw [hcompl] at hx
    exact hx
  · left
    ext x
    have hx : x ∈ {x | o.toFun x = o'.toFun x} := by rw [h]; trivial
    exact hx

end Orientation
end Manifold
