/-
A manifold and the open subset of all its points.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# A manifold as an open subset of itself

The open subset `⊤` of a manifold `M`, with its structure of an open subset, is diffeomorphic to
`M` by the inclusion, and the inclusion carries the restricted orientation to the orientation
of `M`.

## Main definitions

* `Manifold.diffeomorphOpensTop I M n`: the diffeomorphism from `M` to the open subset `⊤`.

## Main results

* `Manifold.Orientation.preserves_diffeomorphOpensTop`: it carries an orientation of `M` to its
  restriction.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The diffeomorphism from a manifold `M` to the open subset `⊤` of all its points, the inverse
of the inclusion. -/
def diffeomorphOpensTop (n : WithTop ℕ∞) : M ≃ₘ^n⟮I, I⟯ ↥(⊤ : TopologicalSpace.Opens M) where
  toFun x := ⟨x, trivial⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun x := by
    have h : ContMDiffAt I I n
        (fun y : M => ((⟨y, trivial⟩ : ↥(⊤ : TopologicalSpace.Opens M)) : M)) x := contMDiffAt_id
    rw [contMDiffAt_iff_target] at h ⊢
    exact ⟨(continuous_id.subtype_mk _).continuousAt, h.2⟩
  contMDiff_invFun := contMDiff_subtype_val

variable {I M}

/-- The diffeomorphism from a manifold to the open subset of all its points carries an
orientation to its restriction. -/
theorem Orientation.preserves_diffeomorphOpensTop [IsManifold I 1 M] (o : Orientation I M) :
    o.Preserves (o.restrictOpens ⊤) (diffeomorphOpensTop I M ∞) :=
  Orientation.Preserves.diffeomorph_symm (f := (diffeomorphOpensTop I M ∞).symm)
    (o.restrictOpens_preserves ⊤)

end Manifold
