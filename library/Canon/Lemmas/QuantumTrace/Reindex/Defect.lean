/-
The relabelling defect of a family of traces at a stated tangle, for two ideal triangulations
of one surface.
-/
import Canon.Lemmas.QuantumTrace.Naturality.Relabel
import Canon.QuantumTrace.Trace
import Canon.Lemmas.Skein.TangleDisjointSum

/-!
# The relabelling defect

Let `lam` and `lam'` be two smooth ideal triangulations of one oriented surface whose faces and
edges correspond through bijections `τ` and `σ`, the sides of the faces being renumbered
cyclically by `r`.  The statement that a family `Tr` of traces takes for `lam'` the value which
is the image, under the relabelling map of the Chekhov–Fock algebras, of its value for `lam`,
is linear in the two values.  Its failure at a stated tangle is measured by the *relabelling
defect*, which is the quantity that the State Sum Property transports through gluings.

## Main definitions and statements

* `Skein.IsQuantumTrace.relabelDefect`: the defect at a stated tangle.
* `Skein.IsQuantumTrace.relabelDefect_eq_zero_iff`: it vanishes exactly when the two values
  correspond.
* `Skein.IsQuantumTrace.relabelDefect_eq_of_isotopicB`: it is an isotopy invariant.
-/

open scoped Manifold ContDiff
open MulOpposite

noncomputable section

universe u v t

namespace Skein

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)))
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F F' : Type v} {E E' : Type t}
  [Fintype F] [Fintype F'] {lam : Surface.IdealTriangulation S F E}
  {lam' : Surface.IdealTriangulation S F' E'}

/-- The *relabelling defect* of the family `Tr` at a stated tangle `K`, for two smooth ideal
triangulations `lam`, `lam'` of one oriented surface whose faces and edges correspond through
`τ`, `r` and `σ`: the value of `Tr` for `lam'` at the class of `K`, minus the image under the
relabelling map of the Chekhov–Fock algebras of its value for `lam`. -/
def relabelDefect (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E')
    (τ : F ≃ F') (r : F → Fin 3) (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (K : StatedSurfaceTangle (𝓡∂ 2) S) : ChekhovFock R w lam'.side :=
  (Tr S o F' E' lam' h' (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam'.side) -
    ChekhovFock.relabel w lam.side lam'.side σ τ r hside
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side)

variable {Tr}

/-- The relabelling defect vanishes at a stated tangle exactly when the value of the trace for
`lam'` is the image of its value for `lam` under the relabelling map. -/
theorem relabelDefect_eq_zero_iff {h : lam.IsSmooth (𝓡∂ 2) o} {h' : lam'.IsSmooth (𝓡∂ 2) o}
    {σ : E ≃ E'} {τ : F ≃ F'} {r : F → Fin 3}
    {hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k)}
    {K : StatedSurfaceTangle (𝓡∂ 2) S} :
    relabelDefect Tr h h' σ τ r hside K = 0 ↔
      (Tr S o F' E' lam' h' (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam'.side) =
        ChekhovFock.relabel w lam.side lam'.side σ τ r hside
          (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) :=
  sub_eq_zero

/-- The relabelling defect takes the same value at isotopic stated tangles. -/
theorem relabelDefect_eq_of_isotopicB (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    {K K' : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K.IsotopicB K') :
    relabelDefect Tr h h' σ τ r hside K = relabelDefect Tr h h' σ τ r hside K' := by
  have e : CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K = CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K' :=
    TangleSkein.mk_eq_of_isotopicB _ _ _ _ _ hK
  rw [relabelDefect, relabelDefect, e]

end IsQuantumTrace

end Skein
