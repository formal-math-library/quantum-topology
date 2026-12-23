/-
Exact fields that change in time, and holomorphic curves for them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameState

/-!
# Moving fields

A path of exact fields on a three-manifold with a fixed frame gives an almost complex structure on
the product with the line where the fields have length one. We consider paths that change in a small
set only, and surfaces that are holomorphic for them. A field of varying length can follow a given
surface: it is enough that its length is one along the surface, to second order.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsMovingField`: paths of exact fields with exponential ends.
* `SeibergWitten.HeegaardPlug.IsCurveAt`: small immersed discs with complex tangent planes.
* `SeibergWitten.HeegaardPlug.IsMovingCurve`: holomorphic curves for such a path.
-/

open Filter Manifold MonopoleFloer Set SeibergWitten.LargeField SeibergWitten.VortexSurface
open Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The exact fields `F t` have the same frame. They change in the set `A` only, and tend to `G` and
`G'` exponentially, with all derivatives of their one-forms. -/
structure IsMovingField (F : ℝ → ExactField o) (A : Set M) (G G' : ExactField o) : Prop where
  frame_eq (t : ℝ) : (F t).frame = G.frame
  frame_end_eq : G'.frame = G.frame
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
    fun p : ℝ × M => formField G.frame (F p.1).form p.2
  form_eq (t : ℝ) (x : M) (hx : x ∉ A) : (F t).form x = G.form x
  hasEnd_neg : HasEnd G.frame (fun x => imQ (formField G.frame G.form x))
    fun t x => imQ (formField G.frame (F (-t)).form x)
  hasEnd : HasEnd G.frame (fun x => imQ (formField G.frame G'.form x))
    fun t x => imQ (formField G.frame (F t).form x)

/-- Near the point `p` the set `S` is a small immersed disc with complex tangent planes, for the
moving field `F`. -/
def IsCurveAt (F : ℝ → ExactField o) (S : Set (ℝ × M)) (p : ℝ × M) : Prop :=
  ∃ w : ℂ → ℝ × M, w 0 = p ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w z) ∧
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w 0) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), ∀ a : ℂ, ∃ b : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z b =
      leftMul (F (w z).1).isFrame (F (w z).1).field (w z).2
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z a)) ∧
    ∀ r > 0, ∀ᶠ q in 𝓝 (w 0), q ∈ S ↔ ∃ z, ‖z‖ < r ∧ w z = q

/-- In the set `Ω` the surface `S` is a holomorphic curve for the moving field `F`. Along `S` the
field has length one, to second order. -/
structure IsMovingCurve (F : ℝ → ExactField o) (Ω S : Set (ℝ × M)) : Prop where
  isClosed : IsClosed (S ∪ Ωᶜ)
  isCurveAt (p : ℝ × M) (hp : p ∈ S ∩ Ω) : IsCurveAt F S p
  dotProduct_self (p : ℝ × M) (hp : p ∈ S ∩ Ω) : (F p.1).field p.2 ⬝ᵥ (F p.1).field p.2 = 1
  mfderiv_dotProduct_self (p : ℝ × M) (hp : p ∈ S ∩ Ω) : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
    (fun q : ℝ × M => (F q.1).field q.2 ⬝ᵥ (F q.1).field q.2) p = 0

end SeibergWitten.HeegaardPlug
