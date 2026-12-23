/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.CapStep
import Canon.Lemmas.QuantumTrace.Reindex.EarStep

/-!
# A quantum trace and face-homotopic triangulations

Let `lam` and `lam'` be smooth ideal triangulations of an oriented surface which are
face-homotopic: a homotopy of the surface, from the identity, keeps every boundary edge and ends
at a map that carries every face `f` of `lam` into the face `τ f` of `lam'`, the side `k` into
the side `k + r f`.  Let the edges correspond through a bijection `σ`.  Then a quantum trace
takes, at the class of every stated tangle, values for `lam'` and for `lam` which correspond
under the relabelling map of the Chekhov–Fock algebras.

The proof reduces the statement to triangulations by the triangles of an affinely glued space
and goes by induction on the number of arcs of the tangle
(`Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_steps`); this file puts together the case of
framed links, the cap step `Skein.IsQuantumTrace.relabelsArcs_succ_of_cap` and the ear step
`Skein.IsQuantumTrace.relabelsArcs_succ_of_ends_over_one_edge`.

## Main statements

* `Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_isFaceHomotopic`: the relabelling relation
  for face-homotopic smooth ideal triangulations.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F F' : Type v} {E E' : Type t}
  [Fintype F] [Fintype F'] {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}

/-- **A quantum trace relabels face-homotopic triangulations.**  Let `lam` and `lam'` be smooth
ideal triangulations of an oriented surface such that `lam` is face-homotopic to `lam'`, for the
bijection `τ` of the faces and the rotations `r`, and let the side `k + r f` of the face `τ f`
of `lam'` carry the label `σ` of the side `k` of the face `f` of `lam`, for a bijection `σ` of
the edges.  Then, at the class of every stated tangle, the value of a quantum trace for `lam'`
is the image of its value for `lam` under the relabelling map of the Chekhov–Fock algebras. -/
theorem coe_apply_mk_eq_relabel_of_isFaceHomotopic (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E') (τ : F ≃ F')
    (r : F → Fin 3) (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hhom : lam.IsFaceHomotopic lam' τ r) (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    (Tr S o F' E' lam' h' (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
        ChekhovFock R w lam'.side) =
      ChekhovFock.relabel w lam.side lam'.side σ τ r hside
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
          ChekhovFock R w lam.side) :=
  hTr.coe_apply_mk_eq_relabel_of_steps (fun m => hTr.relabelsArcs_succ_of_cap m)
    (fun m => hTr.relabelsArcs_succ_of_ends_over_one_edge m) h h' σ τ r hside hhom K

end IsQuantumTrace

end Skein
