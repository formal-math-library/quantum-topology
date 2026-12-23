/-
The State Sum Property for connected marked surfaces.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.PieceGluing
import Canon.Lemmas.Links5.Proofs.QuantumTrace.Smoothing
import Canon.Lemmas.Links5.Proofs.QuantumTrace.TorusEquiv
import Canon.Lemmas.Links5.Proofs.StatedCut.Representative
import Canon.Lemmas.Links5.Proofs.StatedCut.Splitting
import Canon.Lemmas.QuantumTrace.GluingCut
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms
import Canon.QuantumTrace.StateSumProperty

/-!
# The State Sum Property for connected marked surfaces

A family of homomorphisms attaches to every smooth oriented surface with a smooth triangulation a
homomorphism from the skein algebra of stated tangles of bands to the balanced Chekhov–Fock algebra.
An assignment gives every stated tangle of framed curves of a connected marked surface with an ideal
triangulation an element of the Chekhov–Fock algebra.  It takes the values of the family when, on
tangles that are thickened by tangles of bands, both have the same coordinates in the monomials.

The State Sum Property of a family speaks of all surfaces with a smooth triangulation, connected or
not.  The one for assignments speaks of connected marked surfaces glued from one or two connected
pieces along one arc.  It is the first one, restricted to these surfaces.

## Main definitions

* `Links5.SurfaceTraces w`: families of homomorphisms.
* `Links5.TakesValuesOf τ Tr`: the assignment `τ` takes the values of the family `Tr`.

## Main results

* `Links5.TakesValuesOf.hasStateSumProperty`: if the family has the State Sum Property, so has the
  assignment.
-/

open Set Canon Skein MulOpposite
open Canon.Skein (TangleClass)
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Links5

/-- Families of homomorphisms, one for each smooth oriented surface with a smooth triangulation. -/
abbrev SurfaceTraces (w : ℂˣ) : Type 1 :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F E : Type) [Fintype F]
    (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side))

variable {w : ℂˣ}

/-- The assignment `τ` takes the values of the family `Tr`: for every smooth triangulation of the
punctured surface by ideal triangles with the edges of `T`, and every tangle of bands along a stated
tangle of framed curves, the values have the same coordinates in the bases of monomials. -/
def TakesValuesOf (τ : TraceAssignment w) (Tr : SurfaceTraces w) : Prop :=
  ∀ (S : MarkedSurface) (T : Canon.IdealTriangulation S) (hS : ConnectedSpace S.carrier)
    (lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges))
    (h : lam.IsSmooth (𝓡∂ 2) (puncturedOrientation S)),
    (∀ e, Subtype.val '' lam.edgeSet e = (T.edge e).inner) →
    ∀ (α : Canon.Skein.StatedTangle S.punctured) (K : StatedSurfaceTangle (𝓡∂ 2) S.punctured),
      Thickens α K → torusEquiv w T.gluing.skewAdjacency lam.side (τ S T hS α) =
        Tr S.punctured _ _ _ lam h (op (CoarseStatedSkein.mk _ ℂ _ K))

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- A stated tangle has states on the pieces that are compatible with it. -/
theorem compatibleStates_nonempty (α : Canon.Skein.StatedTangle S.punctured)
    (β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured) : (G.compatibleStates α β).Nonempty := by
  classical
  let σ : S.punctured × ℝ → ℤˣ := fun z =>
    if h : ∃ q, (α.endPoint q).proj = z then α.state h.choose else 1
  refine ⟨fun k p => σ (G.thickProj k ((β k).endPoint p).proj), Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun k p k' p' h => congrArg σ h, fun k p q h => ?_⟩⟩
  have hq : ∃ q', (α.endPoint q').proj = G.thickProj k ((β k).endPoint p).proj := ⟨q, h.symm⟩
  change σ _ = _
  rw [show σ _ = α.state hq.choose from dif_pos hq]
  exact congrArg α.state (Canon.Skein.Tangle.endPoint_injective _ (hq.choose_spec.trans h))

/-- The lifts to two pieces glued along a boundary component of each are the pairs of pieces of the
tangle. -/
theorem isCutLift_iff_isGluing {k₁ k₂ : Fin G.numPieces} (hk : ∀ j, j = k₁ ∨ j = k₂)
    (hj : IsBoundaryGluing (𝓡∂ 2) (G.proj k₁) (G.proj k₂))
    {K : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    {K₁ : ∀ j, StatedSurfaceTangle (𝓡∂ 2) (G.piece j).punctured} :
    StatedTangle.IsCutLift (fun j => G.proj j) K K₁ ↔
      K.IsGluing (G.proj k₁) (G.proj k₂) (K₁ k₁) (K₁ k₂) := by
  refine ⟨fun ⟨h, h', h''⟩ => ⟨hj, h k₁, h k₂, h' k₁, h' k₂, h'' k₁ k₂⟩,
    fun ⟨_, h₁, h₂, h₁', h₂', h⟩ => ⟨fun j => ?_, fun j => ?_, fun i j l p q hpq hh => ?_⟩⟩
  · rcases hk j with rfl | rfl
    exacts [h₁, h₂]
  · rcases hk j with rfl | rfl
    exacts [h₁', h₂']
  · rcases hk i with rfl | rfl <;> rcases hk j with rfl | rfl
    · rw [Prod.ext (hj.1.injective hpq) hh]
    · exact h l p q hpq hh
    · exact (h l q p hpq.symm hh.symm).symm
    · rw [Prod.ext (hj.2.1.injective hpq) hh]

/-- The value of a family of homomorphisms on an isotopy class of tangles of framed curves. -/
def classTrace {F E : Type} [Fintype F] (Tr : SurfaceTraces w)
    {lam : Surface.IdealTriangulation S.punctured F E}
    (h : lam.IsSmooth (𝓡∂ 2) (puncturedOrientation S))
    (c : TangleClass S.punctured) : ChekhovFock ℂ w lam.side :=
  Tr S.punctured _ F E lam h (op (Submodule.Quotient.mk (Finsupp.single
    ((tangleClassEquiv (puncturedOrientation S)).symm c) 1)))

/-- The value on the class of a tangle of bands. -/
theorem classTrace_tangleClassEquiv {F E : Type} [Fintype F] (Tr : SurfaceTraces w)
    {lam : Surface.IdealTriangulation S.punctured F E}
    (h : lam.IsSmooth (𝓡∂ 2) (puncturedOrientation S))
    (K : StatedSurfaceTangle (𝓡∂ 2) S.punctured) :
    classTrace Tr h (tangleClassEquiv (puncturedOrientation S) (Quot.mk _ K)) =
      Tr S.punctured _ F E lam h (op (CoarseStatedSkein.mk _ ℂ _ K)) :=
  congrArg (fun c => (Tr S.punctured _ F E lam h (op (Submodule.Quotient.mk (Finsupp.single c 1))) :
    ChekhovFock ℂ w lam.side)) ((tangleClassEquiv (puncturedOrientation S)).symm_apply_apply _)

/-- The values of an assignment with the values of a family. -/
theorem TakesValuesOf.eq_classTrace {τ : TraceAssignment w} {Tr : SurfaceTraces w}
    (hτ : TakesValuesOf τ Tr) {T : Canon.IdealTriangulation S} (hS : ConnectedSpace S.carrier)
    {lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges)}
    (h : lam.IsSmooth (𝓡∂ 2) (puncturedOrientation S))
    (he : ∀ e, Subtype.val '' lam.edgeSet e = (T.edge e).inner)
    (α : Canon.Skein.StatedTangle S.punctured) :
    torusEquiv w T.gluing.skewAdjacency lam.side (τ S T hS α) =
      classTrace Tr h (TangleClass.mk α) := by
  obtain ⟨K, hK⟩ := exists_thickens α
  rw [hτ S T hS lam h he α K hK, ← tangleClassEquiv_mk (puncturedOrientation S) hK,
    classTrace_tangleClassEquiv]

/-- **The State Sum Property.**  An assignment with the values of a family of homomorphisms with the
State Sum Property has the State Sum Property for connected marked surfaces. -/
theorem TakesValuesOf.hasStateSumProperty {τ : TraceAssignment w} {Tr : SurfaceTraces w}
    (hτ : TakesValuesOf τ Tr) (hTr : HasStateSumAndElementaryCases.StateSumProperty w Tr) :
    HasStateSumProperty w τ := by
  intro S T hS G hG Tp π α β hc hT hβ
  obtain ⟨lam, hlam, -, hedge⟩ := exists_isSmooth_idealTriangulation T
  obtain ⟨φ, μ, hμ, hμe, hμs, hμf⟩ := exists_isSmooth_piece hT hlam hedge
  obtain ⟨K, hK, hW, hsum⟩ := exists_thickens_of_isPreimage.{0} hT hβ
    fun k => puncturedOrientation (G.piece k)
  -- the tangle of bands has a lift
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, StatedTangle.IsCutLift (fun k => G.proj k) K K₀ := by
    by_contra! hne
    have h := hsum (N := ℕ) fun _ => 1
    rw [show {K₁ | StatedTangle.IsCutLift (fun k => G.proj k) K K₁} = ∅ from
      eq_empty_of_forall_notMem hne, finsum_mem_empty, Finset.sum_const, smul_eq_mul, mul_one] at h
    exact (compatibleStates_nonempty α β).card_pos.ne h
  refine ⟨fun k hk => ?_, fun k₁ k₂ hne hk => ?_⟩
  · obtain ⟨H, hHm, hHe⟩ := exists_selfGluing hT hc hk (hμe k) φ (hμs k) (hμf k)
    have hbij : BijOn (fun K₁ : ∀ j, StatedSurfaceTangle (𝓡∂ 2) (G.piece j).punctured => K₁ k)
        {K₁ | StatedTangle.IsCutLift (fun k => G.proj k) K K₁}
        {L | K.IsSelfGluing H.map L} := by
      rw [← H.lifts_eq, hHm]
      refine ⟨fun K₁ h => (isCutLift_iff_mem_lifts hk).1 h, fun K₁ _ K₁' _ h => funext fun j => ?_,
        fun L hL => ?_⟩
      · obtain rfl := hk j
        exact h
      · refine ⟨fun j => (hk j).symm ▸ L, (isCutLift_iff_mem_lifts hk).2 hL, rfl⟩
    refine (torusEquiv w (Tp k).gluing.skewAdjacency (μ k).side).injective ?_
    rw [← hHe, torusEquiv_gluingMap, hτ S T hS lam hlam hedge α K hK, ← H.coe_balancedHom,
      hTr.2 _ _ _ _ _ _ _ _ (μ k) lam (hμ k) hlam H (hHm ▸ G.proj_contMDiff k) (hHm ▸
        (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (G.proj_orientation k)) K (K₀ k)
        (hbij.mapsTo hK₀), map_sum]
    have hfin : {L | K.IsSelfGluing H.map L}.Finite :=
      H.lifts_eq K ▸ IsSplittingHom.finite_lifts _ K
    refine ((ChekhovFock.balanced w (μ k).side).val.toLinearMap.toAddMonoidHom.map_finsum_mem _
      hfin).trans ?_
    refine (finsum_mem_eq_of_bijOn _ hbij fun K₁ _ => (classTrace_tangleClassEquiv Tr (hμ k)
      (K₁ k))).symm.trans ((hsum fun c => classTrace Tr (hμ k) (c k)).trans ?_)
    exact Finset.sum_congr rfl fun s _ => (hτ.eq_classTrace (hG k) (hμ k) (hμe k) _).symm
  · obtain ⟨H, hm₁, hm₂, he₁, he₂⟩ := exists_gluing (fun k => (hG k).toNonempty) hT hc hne hk hμe φ
      hμs hμf
    have hbij : BijOn (fun K₁ : ∀ j, StatedSurfaceTangle (𝓡∂ 2) (G.piece j).punctured =>
        (K₁ k₁, K₁ k₂)) {K₁ | StatedTangle.IsCutLift (fun k => G.proj k) K K₁}
        {q | K.IsGluing H.map₁ H.map₂ q.1 q.2} := by
      have hj := H.boundaryGluing
      rw [hm₁, hm₂] at hj ⊢
      refine ⟨fun K₁ h => (isCutLift_iff_isGluing hk hj).1 h,
        fun K₁ _ K₁' _ h => funext fun j => ?_, fun ⟨L₁, L₂⟩ hL => ?_⟩
      · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        rcases hk j with rfl | rfl
        exacts [h₁, h₂]
      · let K₁ : ∀ j, StatedSurfaceTangle (𝓡∂ 2) (G.piece j).punctured := fun j =>
          if h : j = k₁ then h.symm ▸ L₁ else ((hk j).resolve_left h).symm ▸ L₂
        have h₁ : K₁ k₁ = L₁ := dif_pos rfl
        have h₂ : K₁ k₂ = L₂ := dif_neg hne.symm
        exact ⟨K₁, (isCutLift_iff_isGluing hk hj).2 (by rw [h₁, h₂]; exact hL), Prod.ext h₁ h₂⟩
    refine (TensorProduct.congr (torusEquiv w (Tp k₁).gluing.skewAdjacency (μ k₁).side)
      (torusEquiv w (Tp k₂).gluing.skewAdjacency (μ k₂).side)).injective ?_
    rw [← he₁, ← he₂, torusEquiv_gluingMapTensor, hτ S T hS lam hlam hedge α K hK,
      hTr.1 _ _ _ _ _ _ _ _ _ _ _ _ (μ k₁) (μ k₂) lam (hμ k₁) (hμ k₂) hlam H
        (hm₁ ▸ G.proj_contMDiff k₁) (hm₁ ▸
          (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (G.proj_orientation k₁))
        (hm₂ ▸ G.proj_contMDiff k₂) (hm₂ ▸
          (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (G.proj_orientation k₂)) K (K₀ k₁)
        (K₀ k₂) (hbij.mapsTo hK₀), map_sum]
    have hterm : ∀ K₁ : ∀ j, StatedSurfaceTangle (𝓡∂ 2) (G.piece j).punctured,
        classTrace Tr (hμ k₁) (tangleClassEquiv (puncturedOrientation _) (Quot.mk _ (K₁ k₁))) ⊗ₜ[ℂ]
          classTrace Tr (hμ k₂) (tangleClassEquiv (puncturedOrientation _) (Quot.mk _ (K₁ k₂))) =
        (Tr _ _ _ _ (μ k₁) (hμ k₁) (op (CoarseStatedSkein.mk _ ℂ _ (K₁ k₁))) :
            ChekhovFock ℂ w (μ k₁).side) ⊗ₜ[ℂ]
          (Tr _ _ _ _ (μ k₂) (hμ k₂) (op (CoarseStatedSkein.mk _ ℂ _ (K₁ k₂))) :
            ChekhovFock ℂ w (μ k₂).side) := fun K₁ => by
      rw [classTrace_tangleClassEquiv, classTrace_tangleClassEquiv]
    refine (finsum_mem_eq_of_bijOn _ hbij fun K₁ _ => hterm K₁).symm.trans
      ((hsum fun c => classTrace Tr (hμ k₁) (c k₁) ⊗ₜ[ℂ] classTrace Tr (hμ k₂) (c k₂)).trans ?_)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [TensorProduct.congr_tmul, hτ.eq_classTrace (hG k₁) (hμ k₁) (hμe k₁),
      hτ.eq_classTrace (hG k₂) (hμ k₂) (hμe k₂)]

end Links5
