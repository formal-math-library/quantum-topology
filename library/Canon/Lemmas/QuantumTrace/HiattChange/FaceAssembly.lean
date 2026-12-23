import Canon.Lemmas.QuantumTrace.Components.FaceChain
import Canon.Lemmas.QuantumTrace.Components.Unique
import Canon.Lemmas.QuantumTrace.HiattChange.Assembly
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Surface.PuncturedBordered

/-!
# Naturality of the quantum trace: assembly along straight exchanges and face-wise isotopies

The naturality of the quantum trace of Bonahon and Wong under the coordinate changes of Hiatt
is assembled here from four facts, taken as hypotheses.  Since any two coordinate changes of
Hiatt between two ideal triangulations are equal, it is enough to compare the quantum traces
along one sequence of smooth ideal triangulations, and the steps of that sequence can be taken
of a special kind: a diagonal exchange whose new diagonal is straight in the two old faces, or
an isotopy and a re-indexing that carry the faces onto the faces
(`Surface.IdealTriangulation.IsFaceMoveChain`).  Along such a sequence the coordinate changes of
the steps compose to a coordinate change of Hiatt that intertwines the quantum traces
(`Skein.IsTraceIntertwiner`), and every coordinate change of Hiatt between the two
triangulations is equal to that one.  The first two facts are reduced to the connected
components of the surface in `Canon.Lemmas.QuantumTrace.Components`.

* Uniqueness on connected surfaces: any two coordinate changes of Hiatt between two ideal
  triangulations of a connected surface are equal.
* Connectivity on connected surfaces: any two smooth ideal triangulations of a connected
  oriented surface are joined by a sequence of smooth ideal triangulations, each obtained from
  the previous one by a straight diagonal exchange or by a face-wise isotopy and a re-indexing.
* The straight exchange step: the coordinate change of Hiatt of a straight diagonal exchange
  between two smooth ideal triangulations intertwines their quantum traces.
* The face-wise re-indexing step: the coordinate change of a face-wise isotopy and a
  re-indexing between two smooth ideal triangulations intertwines their quantum traces.

## Main statements

* `Skein.exists_isHiattChange_isTraceIntertwiner_of_isFaceMoveChain`: a sequence of straight
  diagonal exchanges and face-wise isotopies between smooth ideal triangulations has a
  coordinate change of Hiatt that intertwines the quantum traces.
* `Skein.exists_isQuantumTrace_isHiattChange_apply_of_face_steps`: the naturality of the
  quantum trace, from the four facts.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

open Surface Surface.IdealTriangulation

section

variable {w : ℂˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F]

/-- **Along a sequence of straight diagonal exchanges and face-wise isotopies between smooth
ideal triangulations, the quantum traces are intertwined by a coordinate change of Hiatt**, if
they are intertwined by the coordinate changes of the straight diagonal exchanges and by those
of the face-wise isotopies and re-indexings between smooth ideal triangulations. -/
theorem exists_isHiattChange_isTraceIntertwiner_of_isFaceMoveChain [DecidableEq F]
    [DecidableEq E]
    (hstraight : ∀ (lam : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
      (k₂ : Fin 3) (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
      (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o)
      (θ : ↥(ChekhovFock.balancedFraction w (lam.diagonalExchange hf hd).side) ≃ₐ[ℂ]
        ↥(ChekhovFock.balancedFraction w lam.side)),
      ChekhovFock.IsHiattFlip w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂ θ →
      IsTraceIntertwiner Tr o lam (lam.diagonalExchange hf hd) h h' θ)
    (hface : ∀ (lam lam' : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
      (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3)
      (θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
        ↥(ChekhovFock.balancedFraction w lam.side)),
      lam.IsFaceIsotopic lam' σ τ r →
      (∀ k ∈ Surface.balancedExponents lam'.side,
        ∀ x : ChekhovFock.balancedFraction w lam'.side,
          (x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam'.side)) =
              QuantumTorus.toFractionField w (Surface.edgeForm lam'.side)
                (ChekhovFock.monomial w lam'.side k) →
            (θ x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
              QuantumTorus.toFractionField w (Surface.edgeForm lam.side)
                (ChekhovFock.monomial w lam.side (k ∘ σ))) →
      IsTraceIntertwiner Tr o lam lam' h h' θ)
    {lam lam' : Surface.IdealTriangulation S F E}
    (hc : IsFaceMoveChain (IsSmooth (𝓡∂ 2) o) lam lam') :
    ∃ θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
        ↥(ChekhovFock.balancedFraction w lam.side),
      IsHiattChange w lam lam' θ ∧ ∀ (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o),
        IsTraceIntertwiner Tr o lam lam' h h' θ := by
  have := lam.finite_edges
  induction hc with
  | exchange T f₁ k₁ f₂ k₂ hf hd _ _ =>
    have hex := T.isDiagonalExchange_diagonalExchange hf hd
    obtain ⟨θ, hθ⟩ := ChekhovFock.exists_isHiattFlip (R := ℂ) w hf hd
      (fun f k hfk => hex.side_eq_diag hf f k hfk) hex.2.2.1
    exact ⟨θ, IsHiattChange.exchange T _ f₁ k₁ f₂ k₂ θ hex hθ,
      fun h h' => hstraight T f₁ k₁ f₂ k₂ hf hd h h' θ hθ⟩
  | reindex T T' σ τ r _ _ hiso =>
    exact ⟨ChekhovFock.reindexEquiv T.side T'.side σ τ r hiso.1 w,
      IsHiattChange.reindex T T' σ τ r _ hiso.isIsotopic hiso.1
        (ChekhovFock.coe_reindexEquiv T.side T'.side σ τ r hiso.1 w),
      fun h h' => hface T T' h h' σ τ r _ hiso
        (ChekhovFock.coe_reindexEquiv T.side T'.side σ τ r hiso.1 w)⟩
  | trans T T' T'' hc₁ _ ih ih' =>
    obtain ⟨θ, hθ, hint⟩ := ih
    obtain ⟨θ', hθ', hint'⟩ := ih'
    exact ⟨θ'.trans θ, IsHiattChange.trans T T' T'' θ θ' hθ hθ',
      fun h h'' => (hint h hc₁.right).trans (hint' hc₁.right h'')⟩

end

/-- **Naturality of the quantum trace under change of ideal triangulation, assembled along
straight exchanges and face-wise isotopies.**  Suppose that on connected surfaces any two
coordinate changes of Hiatt between two ideal triangulations are equal, and any two smooth
ideal triangulations are joined by a sequence of straight diagonal exchanges and of face-wise
isotopies and re-indexings through smooth ideal triangulations; and that on punctured surfaces
the coordinate changes of the straight diagonal exchanges, and those of the face-wise isotopies
and re-indexings, between smooth ideal triangulations intertwine the quantum traces of every
quantum trace family.  Then a quantum trace family exists, any two smooth ideal triangulations
of a punctured surface have a coordinate change of Hiatt, and every such coordinate change
intertwines the quantum traces of every quantum trace family. -/
theorem exists_isQuantumTrace_isHiattChange_apply_of_face_steps (w : ℂˣ)
    (huniq : ∀ (S : Type u) [TopologicalSpace S] [ConnectedSpace S] (F : Type v) (E : Type t)
      [Fintype F] [DecidableEq F] [DecidableEq E] (lam lam' : Surface.IdealTriangulation S F E)
      (θ θ' : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
        ↥(ChekhovFock.balancedFraction w lam.side)),
      IsHiattChange w lam lam' θ → IsHiattChange w lam lam' θ' → θ = θ')
    (hconn : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [ConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [DecidableEq F] (lam lam' : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o → lam'.IsSmooth (𝓡∂ 2) o →
        IsFaceMoveChain (IsSmooth (𝓡∂ 2) o) lam lam')
    (hstraight : ∀ Tr : ∀ (S : Type u) [TopologicalSpace S]
        [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
        (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
        (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] [DecidableEq F] [DecidableEq E]
        (lam : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
        (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂) (h : lam.IsSmooth (𝓡∂ 2) o)
        (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o)
        (θ : ↥(ChekhovFock.balancedFraction w (lam.diagonalExchange hf hd).side) ≃ₐ[ℂ]
          ↥(ChekhovFock.balancedFraction w lam.side)),
        Surface.IsPuncturedBordered o →
        ChekhovFock.IsHiattFlip w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂ θ →
        IsTraceIntertwiner Tr o lam (lam.diagonalExchange hf hd) h h' θ)
    (hface : ∀ Tr : ∀ (S : Type u) [TopologicalSpace S]
        [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
        (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
        (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] [DecidableEq F] [DecidableEq E]
        (lam lam' : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
        (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3)
        (θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
          ↥(ChekhovFock.balancedFraction w lam.side)),
        Surface.IsPuncturedBordered o → lam.IsFaceIsotopic lam' σ τ r →
        (∀ k ∈ Surface.balancedExponents lam'.side,
          ∀ x : ChekhovFock.balancedFraction w lam'.side,
            (x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam'.side)) =
                QuantumTorus.toFractionField w (Surface.edgeForm lam'.side)
                  (ChekhovFock.monomial w lam'.side k) →
              (θ x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
                QuantumTorus.toFractionField w (Surface.edgeForm lam.side)
                  (ChekhovFock.monomial w lam.side (k ∘ σ))) →
        IsTraceIntertwiner Tr o lam lam' h h' θ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr) ∧
    (∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] [DecidableEq F] [DecidableEq E]
        (lam lam' : Surface.IdealTriangulation S F E),
        Surface.IsPuncturedBordered o → lam.IsSmooth (𝓡∂ 2) o → lam'.IsSmooth (𝓡∂ 2) o →
        ∃ θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
            ↥(ChekhovFock.balancedFraction w lam.side), IsHiattChange w lam lam' θ) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] [DecidableEq F] [DecidableEq E]
        (lam lam' : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
        (h' : lam'.IsSmooth (𝓡∂ 2) o)
        (θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
          ↥(ChekhovFock.balancedFraction w lam.side)),
        Surface.IsPuncturedBordered o → IsHiattChange w lam lam' θ →
        ∀ x : (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ,
          ∃ y : ↥(ChekhovFock.balancedFraction w lam'.side),
            (y : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam'.side)) =
                OreLocalization.numeratorRingHom
                  (R := QuantumTorus ℂ w (Surface.edgeForm lam'.side))
                  (Tr S o F E lam' h' x : ChekhovFock ℂ w lam'.side) ∧
              (θ y : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
                OreLocalization.numeratorRingHom
                  (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
                  (Tr S o F E lam h x : ChekhovFock ℂ w lam.side) := by
  refine ⟨IsQuantumTrace.exists_isQuantumTrace.{u, v, t} w,
    fun S _ _ _ o F E _ _ _ lam lam' _ h h' =>
      (isFaceMoveChain_isSmooth_of_connected hconn o h h').isMoveChain.exists_isHiattChange w,
    fun Tr hTr S _ _ _ o F E _ _ _ lam lam' h h' θ hpb hθ => ?_⟩
  obtain ⟨θ₀, hθ₀, hint⟩ := exists_isHiattChange_isTraceIntertwiner_of_isFaceMoveChain (Tr := Tr)
    (fun T f₁ k₁ f₂ k₂ hf hd hT hT' θ₁ hflip =>
      hstraight Tr hTr S o F E T f₁ k₁ f₂ k₂ hf hd hT hT' θ₁ hpb hflip)
    (fun T T' hT hT' σ τ r θ₁ hiso hmon =>
      hface Tr hTr S o F E T T' hT hT' σ τ r θ₁ hpb hiso hmon)
    (isFaceMoveChain_isSmooth_of_connected hconn o h h')
  have := lam.finite_edges
  have hθθ₀ : θ = θ₀ := IsHiattChange.eq_of_forall_isConnected
    (fun C _ hCc F₀ E₀ _ _ _ T₀ T₀' θ₁ θ₂ h₁ h₂ => by
      have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCc
      exact huniq C F₀ E₀ T₀ T₀' θ₁ θ₂ h₁ h₂) hθ hθ₀
  rw [hθθ₀]
  exact hint h h'

end Skein
