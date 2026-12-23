/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.FaceCut
import Canon.Lemmas.QuantumTrace.FaceTraceElementary
import Canon.Lemmas.QuantumTrace.FaceTraceExists
import Canon.Lemmas.QuantumTrace.FaceTraceGluing
import Canon.Lemmas.QuantumTrace.GluingCut
import Canon.Lemmas.QuantumTrace.TraceCut
import Canon.Lemmas.QuantumTrace.TriangleIso
import Canon.Lemmas.QuantumTrace.Unique.Uniqueness
import Canon.Lemmas.Skein.Cut.Tangent
import Canon.Lemmas.Skein.Cut.Theorem
import Canon.Lemmas.Surface.Cut.SelfGluing
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# The quantum trace exists and is unique

A family which assigns to every smooth triangulated surface a face trace of its triangulation
(`Skein.IsFaceTrace`) is a quantum trace (`Skein.IsQuantumTrace`), such a family exists, and
two quantum traces are equal.

* Existence.  Every smooth triangulated surface has a face trace
  (`Skein.exists_isFaceTrace_of_isSmooth`): the stated skein module is cut along all the edges
  of the triangulation, the cut along one glued edge being the cut map of a wall cut
  (`Skein.IsWallCut.existsUnique_linearMap_finsum_lifts`), and the stated skein algebra of the
  triangle is presented by its corner arcs (`Skein.exists_isCornerArcPresentation`).  The face
  traces of the surfaces of a gluing or of a self-gluing satisfy the State Sum Property, for
  every stated tangle that is cut into pieces, because the cut map sends the class of every
  stated tangle with a lift to the sum of the classes of its lifts
  (`Skein.IsWallCut.exists_linearMap_finsum_lifts_of_nonempty`), and the face trace of one
  triangle takes the values of the Elementary Cases
  (`Skein.IsFaceTrace.coe_apply_mk_eq_of_isElementaryValue`).
* Uniqueness.  Every smooth triangulated surface is reached from a disjoint union of triangles
  by self-gluings (`Surface.IdealTriangulation.induction_selfGluing`); two quantum traces agree
  on the disjoint unions of triangles (`Skein.IsQuantumTrace.eq_of_injective_side`), and they
  agree on a surface glued from one on which they agree
  (`Skein.IsQuantumTrace.eq_of_selfGluing_of_isSmooth`).

## Main statements

* `Skein.IsWallCut.exists_linearMap_finsum_lifts_of_nonempty`: the cut map on the stated tangles
  with a lift.
* `Skein.IsQuantumTrace.of_forall_isFaceTrace`: a family of face traces is a quantum trace.
* `Skein.IsQuantumTrace.exists_isQuantumTrace`: a quantum trace exists.
* `Skein.IsQuantumTrace.eq_of_isQuantumTrace`: two quantum traces are equal.
* `Skein.IsQuantumTrace.isFaceTrace`: the members of a quantum trace are face traces.
-/

open scoped Manifold ContDiff Topology TensorProduct
open MulOpposite Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace Skein

/-- **The cut map of a wall cut on the stated tangles with a lift.**  Let the map `j` cut the
oriented surface `S` along the wall curve `W`.  There is a linear map from the stated skein
module of `S` to that of the cut surface which sends the class of every stated tangle that has
a lift, transverse to the wall or not, to the sum of the classes of its lifts. -/
theorem IsWallCut.exists_linearMap_finsum_lifts_of_nonempty {S₁ S : Type u}
    [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S}
    {W : Set S} [T2Space S] [SecondCountableTopology S] [T2Space S₁] (R : Type*) [CommRing R]
    (r : Rˣ) (h : IsWallCut o₁ o j W) :
    ∃ θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r,
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, (IsSplittingHom.lifts j K).Nonempty →
        θ (StatedSkein.mk o R r K) =
          ∑ᶠ L ∈ IsSplittingHom.lifts j K, StatedSkein.mk o₁ R r L := by
  obtain ⟨θ, hθ, -⟩ := h.existsUnique_linearMap_finsum_lifts (R := R) (r := r)
  exact ⟨θ, h.apply_mk_eq_finsum_lifts_of_nonempty θ hθ⟩

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

/-- **A family of face traces is a quantum trace.**  A family of algebra homomorphisms, one from
the skein algebra of every smooth triangulated surface to the balanced Chekhov–Fock algebra of
its triangulation, each of which is a face trace, has the State Sum Property and takes the
values of the Elementary Cases. -/
theorem of_forall_isFaceTrace
    (hTr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
      [Fintype F] (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
      IsFaceTrace w o lam (Tr S o F E lam h)) : IsQuantumTrace w Tr := by
  refine ⟨?_, ?_, ?_⟩
  · intro S₁ S₂ S _ _ _ _ _ _ _ _ _ o₁ o₂ o F₁ F₂ F E₁ E₂ E _ _ _ lam₁ lam₂ lam h₁ h₂ h G
      hG₁ hG₁' hG₂ hG₂' K K₁ K₂ hK
    have := lam.t2Space
    have := lam.secondCountableTopology
    have := (lam₁.sum lam₂).t2Space
    obtain ⟨θ, hθ⟩ :=
      (G.isWallCut_sumElim h hG₁ hG₂ hG₁' hG₂').exists_linearMap_finsum_lifts_of_nonempty R w⁻¹
    exact (hTr S₁ o₁ F₁ E₁ lam₁ h₁).chekhovFockHom_eq_stateSum_of_isGluing
      (hTr S₂ o₂ F₂ E₂ lam₂ h₂) (hTr S o F E lam h) G hG₁ hG₁' hG₂ hG₂' hθ hK
  · intro S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam h₁ h G hG hG' K K₁ hK
    have := lam.t2Space
    have := lam.secondCountableTopology
    have := lam₁.t2Space
    obtain ⟨θ, hθ⟩ := (G.isWallCut h hG hG').exists_linearMap_finsum_lifts_of_nonempty R w⁻¹
    exact (hTr S₁ o₁ F₁ E₁ lam₁ h₁).balancedHom_eq_selfStateSum_of_isSelfGluing
      (hTr S o F E lam h) G hG hG' hθ hK
  · intro S _ _ _ o F E _ _ lam h f hf K x hK
    exact (hTr S o F E lam h).coe_apply_mk_eq_of_isElementaryValue f hf hK

/-- **A quantum trace exists.** -/
theorem exists_isQuantumTrace (w : Rˣ) :
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr := by
  obtain ⟨Tr, hTr⟩ := exists_forall_isFaceTrace.{u, v, t} w
  exact ⟨Tr, of_forall_isFaceTrace hTr⟩

/-- **Two quantum traces are equal.** -/
theorem eq_of_isQuantumTrace (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr') :
    Tr = Tr' := by
  funext S _ _ _ o F E _ lam h
  refine Surface.IdealTriangulation.induction_selfGluing
    (P := fun S _ _ _ o F E _ lam h => Tr S o F E lam h = Tr' S o F E lam h) ?_ ?_ S o F E lam h
  · intro S _ _ _ o F E _ lam h hinj
    exact eq_of_injective_side hTr hTr' S o F E lam h hinj
  · intro S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam h₁ h G hG hG' heq
    exact eq_of_selfGluing_of_isSmooth hTr hTr' h₁ h G hG hG' heq

/-- **The members of a quantum trace are face traces**: the homomorphism which a quantum trace
assigns to a smooth triangulated surface is the face trace of its triangulation. -/
theorem isFaceTrace (hTr : IsQuantumTrace w Tr) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t} [Fintype F]
    {lam : Surface.IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) :
    IsFaceTrace w o lam (Tr S o F E lam h) := by
  obtain ⟨Tr₀, h₀⟩ := exists_forall_isFaceTrace.{u, v, t} w
  rw [eq_of_isQuantumTrace hTr (of_forall_isFaceTrace h₀)]
  exact h₀ S o F E lam h

end IsQuantumTrace

end Skein
