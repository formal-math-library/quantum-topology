/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcHeights
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Lemmas.QuantumTrace.Unique.ArcSpan
import Canon.Lemmas.QuantumTrace.Unique.Assembly
import Canon.Lemmas.QuantumTrace.Unique.MissSide

/-!
# Uniqueness of the quantum trace on surfaces without inner edges

Two quantum trace families agree on every smooth triangulated surface all of whose edges are
boundary edges, that is, on every disjoint union of triangles.  The coarse stated skein module
of such a surface is spanned by the classes of the stated tangles of the arc systems
(`Skein.IsQuantumTrace.span_arcSystemTangle`); two families which agree on the tangles with one
arc agree on all arc systems (`Skein.IsQuantumTrace.algHom_eq_of_arcSystems`), and on the
tangles with one arc both are given by the Elementary Cases.

## Main results

* `Skein.IsQuantumTrace.eq_of_forall_isElementaryValue`: two families which agree on the
  tangles to which the Elementary Cases prescribe a value agree on the surface.
* `Skein.IsQuantumTrace.eq_of_triangle`: uniqueness on a triangle.
* `Skein.IsQuantumTrace.eq_of_injective_side`: uniqueness on a disjoint union of triangles.
-/

open scoped Manifold ContDiff
open MulOpposite Set

universe u v t

namespace Skein

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : Surface.IdealTriangulation S F E} {m : ℕ}

/-- **Uniqueness on surfaces without inner edges.**  Two quantum trace families which agree on
the stated tangles of a smooth triangulated surface, all of whose edges are boundary edges, to
which the Elementary Cases prescribe a value over one of its faces, agree on that surface. -/
theorem eq_of_forall_isElementaryValue (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (helem : ∀ (f : F) (K : StatedSurfaceTangle (𝓡∂ 2) S) (y : ChekhovFock R w lam.side),
      IsElementaryValue w lam f K y →
        Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) =
          Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) :
    Tr S o F E lam h = Tr' S o F E lam h := by
  refine algHom_eq_of_arcSystems _ _ (span_arcSystemTangle h hside _)
    (fun hx _ _ hη hr hsep => hx.isArcParam h hside hη hr hsep)
    (fun hx _ _ _ _ hη hη' hag σ => agree_of_agree_heights hTr hTr' h hside hx hη hη' hag σ)
    (fun hx _ _ hη htop => ⟨hx.castSucc.1, hx.castSucc.2, hη.castSucc.1, hη.castSucc.2,
      fun σ => mk_arcSystemTangle_eq_mul _ hη htop σ⟩)
    fun hx _ _ hη hret σ => ?_
  obtain ⟨y, hy⟩ := exists_isElementaryValue_arcSystemTangle (R := R) (w := w) h hside hx hη hret σ
  exact helem _ _ y hy

/-- **Uniqueness on a triangle**: two quantum trace families agree on every smooth triangulated
surface with one face whose three sides lie on three different edges. -/
theorem eq_of_triangle (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hinj : ∀ f : F, Function.Injective (lam.side f)) :
    Tr S o F E lam h = Tr' S o F E lam h := by
  refine eq_of_forall_isElementaryValue hTr hTr' h (fun p q hpq => ?_) fun f K y hy => ?_
  · obtain ⟨f, k⟩ := p
    obtain ⟨f', k'⟩ := q
    obtain rfl : f = f' := Subsingleton.elim f f'
    exact congrArg (Prod.mk f) (hinj f hpq)
  · exact Subtype.ext ((hTr.2.2 S o F E lam h f (hinj f) K y hy).trans
      (hTr'.2.2 S o F E lam h f (hinj f) K y hy).symm)

/-- **Uniqueness on disjoint unions of triangles**: two quantum trace families agree on every
smooth triangulated surface no two sides of which carry the same label. -/
theorem eq_of_injective_side (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
    [Fintype F] (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective (fun p : F × Fin 3 => lam.side p.1 p.2)) :
    Tr S o F E lam h = Tr' S o F E lam h :=
  eq_of_forall_isElementaryValue hTr hTr' h hinj
    (apply_mk_eq_of_isElementaryValue hTr hTr'
      (fun _ _ _ _ _ _ _ _ _ _ h hinj => eq_of_triangle hTr hTr' h hinj) h hinj)

end IsQuantumTrace

end Skein
