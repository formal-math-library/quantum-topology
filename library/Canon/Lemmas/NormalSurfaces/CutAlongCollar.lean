/-
Cutting along a surface, read through a collar.
-/
import Canon.Manifold3.CutAlong

/-!
# The collar of a cut

The other files reach `Manifold3.IsCutAlong` through the two lemmas of this file: a collar of a
surface gives the manifold cut along it, and a manifold cut along a surface has such a collar.

## Main results

* `NormalSurfaces.isCutAlong_of_collar`
* `NormalSurfaces.exists_collar_of_isCutAlong`
-/

open Set Topology Manifold3

namespace NormalSurfaces

variable {M : Type*} [TopologicalSpace M] {S X : Set M}

/-- An open embedding of `S × ℝ` extending the inclusion, with closed band, cuts the space
along `S`. -/
theorem isCutAlong_of_collar {c : S × ℝ → M} (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) :
    IsCutAlong S (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
  ⟨c, hc, h0, hcl, rfl⟩

/-- A space cut along `S` has a collar of `S` with closed band, and is the complement of its open
band. -/
theorem exists_collar_of_isCutAlong (h : IsCutAlong S X) :
    ∃ c : S × ℝ → M, IsOpenEmbedding c ∧ (∀ x : S, c (x, 0) = x) ∧
      IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∧ X = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
  h

end NormalSurfaces
