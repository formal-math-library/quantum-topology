/-
Ad-invariant bilinear forms on the Lie algebra of a complex reductive algebraic group.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Canon.Lemmas.LinearAlgebraicGroup.Adjoint

/-!
# Ad-invariant bilinear forms

Let `G` be a reductive algebraic group over the complex numbers, a Zariski closed subgroup of
`GL n ℂ` with trivial unipotent radical, with Lie algebra `𝔤`, a Lie algebra of matrices.  The
group acts on `𝔤` through the adjoint representation, `Ad g x = g x g⁻¹`, and a bilinear form `B`
on `𝔤` with values in `ℂ` is Ad-invariant when every `Ad g` preserves it.

## Main definitions

* `LinearAlgebraicGroup.IsAdInvariant G hG B`: the bilinear form `B` on the Lie algebra of the
  reductive group `G` is Ad-invariant.
-/

open scoped Matrix.Norms.L2Operator

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- A bilinear form `B` with values in `ℂ` on the Lie algebra `𝔤` of a reductive algebraic
group `G` over `ℂ` is **Ad-invariant**: `B (Ad g x) (Ad g y) = B x y` for every element `g` of `G`
and all `x`, `y` in `𝔤`, where `Ad g x = g x g⁻¹`, a matrix of `𝔤` again, is the adjoint action of
`g` on `𝔤`.

See more: sikora-character-varieties p.25
See more: sikora-character-varieties p.25
Convention: the reductive algebraic group over `ℂ` is a subgroup `G` of `GL n ℂ` with `LinearAlgebraicGroup.IsReductive G`, and its Lie algebra is `LinearAlgebraicGroup.lieAlgebra G`; the hypothesis that `G` is reductive is the source's standing assumption, and the condition on `B` does not use it. -/
def IsAdInvariant (_hG : IsReductive G) (B : LinearMap.BilinForm ℂ (lieAlgebra G)) : Prop :=
  ∀ (g : GL n ℂ) (hg : g ∈ G) (x y : lieAlgebra G),
    B ⟨(g : Matrix n n ℂ) * (x : Matrix n n ℂ) * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ),
        conj_mem_lieAlgebra_of_mem G hg x.2⟩
      ⟨(g : Matrix n n ℂ) * (y : Matrix n n ℂ) * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ),
        conj_mem_lieAlgebra_of_mem G hg y.2⟩ = B x y

end LinearAlgebraicGroup
