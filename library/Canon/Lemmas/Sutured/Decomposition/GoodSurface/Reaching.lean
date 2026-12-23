/-
Bad curves whose outer side reaches the edges of the annuli.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Curves
import Mathlib.Topology.Connected.PathConnected

/-!
# Reaching curves

A bad curve in `R₊` can be moved by a finger move across the suture without changing the
decomposition when its negative side reaches an edge of the annuli; one in `R₋` when its positive
side does.  For nice surfaces every family of bad curves in one of the two parts has such a curve,
with paths that avoid the family only.  This property passes to fewer bad curves.

## Main definitions

* `Sutured.GoodSurface.signedPart γ σ`: `R₊` for `σ = 1` and `R₋` for `σ = -1`.
* `Sutured.GoodSurface.Reaches S σ F C`: the side `-σ` of `C` reaches an edge, avoiding `F`.
* `Sutured.GoodSurface.HasReachingCurves S`: every family has a curve that reaches.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The part `R₊` for the sign `1` and `R₋` for the sign `-1`. -/
def signedPart (γ : SuturedManifold o) (σ : ℤˣ) : Set M :=
  if σ = 1 then γ.rPlus else γ.rMinus

@[simp]
theorem signedPart_one : signedPart γ 1 = γ.rPlus :=
  if_pos rfl

@[simp]
theorem signedPart_neg_one : signedPart γ (-1) = γ.rMinus :=
  if_neg (by decide)

variable (S : DecomposingSurface γ)

/-- Next to some point of `C`, the side `-σ` of the surface is joined to an edge of the annuli
inside the part of sign `σ`, outside the curves of `F`. -/
def Reaches (σ : ℤˣ) (F : Set (Set M)) (C : Set M) : Prop :=
  ∃ x : (𝓡∂ 2).boundary S.Surface, curvePoint S x ∈ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∃ e ∈ signedPart γ σ ∩ γ.annuli,
      JoinedIn (signedPart γ σ \ ⋃₀ F) (S.tube (x.1, -((σ : ℤ) : ℝ) * t)) e

/-- Every non-empty family of bad curves inside `R₊`, and inside `R₋`, has a curve that
reaches. -/
def HasReachingCurves : Prop :=
  ∀ (σ : ℤˣ) (F : Set (Set M)), F ⊆ {C ∈ badCurves S | C ⊆ signedPart γ σ \ γ.annuli} →
    F.Nonempty → ∃ C ∈ F, Reaches S σ F C

end Sutured.GoodSurface
