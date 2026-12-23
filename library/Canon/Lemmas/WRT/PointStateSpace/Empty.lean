/-
Surfaces without banded points: the vector space of the universal construction of `θ_p`.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.RelativeClosed
import Canon.WRT.BandedPoints
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Topology.Constructions

/-!
# The space of a surface without banded points

With no banded points a tangle is a framed link, no tangle turns back, and the two universal
constructions are one.

## Main results

* `WRT.BandedPoints.isTangle_empty_iff`: tangles without points are framed links.
* `WRT.PointStateSpace.exists_linearEquiv_stateSpace`: the isomorphism, vector to vector.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

variable {S : ExtendedSurface}

namespace BandedPoints

/-- A surface without banded points has no cables. -/
theorem cableSet_empty : (BandedPoints.empty S).cableSet = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨j, _⟩ => Fin.elim0 j

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- With no banded points a tangle is the set of a framed link, for a collar which is continuous
and sends the end into the boundary. -/
theorem isTangle_empty_iff {c : EuclideanHalfSpace 1 × S.surface.carrier → X} (hc : Continuous c)
    (hc₀ : ∀ y, c (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary X) (L : Set X) :
    (BandedPoints.empty S).IsTangle c L ↔
      ∃ L' : Skein.FramedLink (𝓡∂ (2 + 1)) X, (L' : Set X) = L := by
  constructor
  · rintro ⟨⟨-, n, m, b, a, hp, rfl⟩, -⟩
    obtain rfl : m = 0 := by
      rcases m with _ | m
      · rfl
      · obtain ⟨i, -⟩ := hp.2.2.2.2.2.2.2.1 0
        exact Fin.elim0 i
    refine ⟨⟨Skein.bandSet b, n, b, hp.1, rfl⟩, ?_⟩
    have ha : Skein.arcSet a = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => Fin.elim0 j
    exact (union_empty _).symm.trans (congrArg (Skein.bandSet b ∪ ·) ha.symm)
  · rintro ⟨L', rfl⟩
    obtain ⟨n, b, hb, hL⟩ := L'.exists_bands
    have hclosed : IsClosed (L' : Set X) := by
      change IsClosed L'.carrier
      rw [hL, Skein.bandSet_eq_iUnion]
      exact isClosed_iUnion_of_finite fun i => (hb.isCompact_band i).isClosed
    refine ⟨L'.isDirectedRelLink_univ _, ?_⟩
    obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := Manifold.halfLineMk 0)) (isCompact_univ (X := S.surface.carrier))
      (hclosed.isOpen_compl.preimage hc) (by
        rintro ⟨t, y⟩ ⟨rfl, -⟩ hy
        obtain ⟨i, s, r, hr, he⟩ := (show c (Manifold.halfLineMk 0, y) ∈ Skein.bandSet b from
          hL ▸ hy)
        exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hb.2.2.2.2 i s r hr)
          (he ▸ hc₀ y))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hu.preimage Manifold.continuous_halfLineMk) 0 (h0u rfl)
    refine ⟨ε, hε, fun q hq => iff_of_false (fun hq' => ?_) (by simp [cableSet_empty])⟩
    have hq₁ : q.1 ∈ u := by
      rw [← Manifold.halfLineMk_coord q.1]
      refine hball ?_
      have h0 : 0 ≤ Manifold.halfLineCoord q.1 := q.1.2
      simpa [Metric.mem_ball, abs_of_nonneg h0] using hq
    exact huv (mk_mem_prod hq₁ (hv (mem_univ q.2))) hq'

end BandedPoints

namespace PointStateSpace

variable (p : ℕ) (A : ℂˣ)

/-- The tangles without points at the outgoing end are the framed links. -/
theorem isTangle_empty_outCollar_iff {E : ExtendedSurface} (M : ExtendedBordismB E S)
    (L : Set M.toBordismB.carrier) :
    (BandedPoints.empty S).IsTangle M.toBordismB.outCollar L ↔
      ∃ L' : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
        (L' : Set M.toBordismB.carrier) = L :=
  BandedPoints.isTangle_empty_iff M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (fun y => M.toBordismB.boundary_eq ▸ Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩) L

/-- The tangles without points at the incoming end are the framed links. -/
theorem isTangle_empty_inCollar_iff {E : ExtendedSurface} (N : ExtendedBordismB S E)
    (K : Set N.toBordismB.carrier) :
    (BandedPoints.empty S).IsTangle N.toBordismB.inCollar K ↔
      ∃ K' : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier,
        (K' : Set N.toBordismB.carrier) = K :=
  BandedPoints.isTangle_empty_iff N.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.continuous
    (fun y => N.toBordismB.boundary_eq ▸ Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩) K

variable (S) in
/-- Without banded points the space is `WRT.StateSpace`, vector to vector. -/
theorem exists_linearEquiv_stateSpace :
    ∃ e : StateSpace p A S ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S),
      ∀ (E : ExtendedSurface) (hE : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        e (StateSpace.mk p A M L) =
          mk p A ⟨⟨E, hE⟩, M, L, (isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩ := by
  classical
  let σ : Filling S ≃ PointFilling (BandedPoints.empty S) :=
    Equiv.sigmaCongrRight fun E => Equiv.sigmaCongrRight fun M => Equiv.ofBijective
      (fun L => ⟨L, (isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩)
      ⟨fun L L' h => SetLike.coe_injective (congrArg Subtype.val h), fun L => by
        obtain ⟨L', hL'⟩ := (isTangle_empty_outCollar_iff M L.1).1 L.2
        exact ⟨L', Subtype.ext hL'⟩⟩
  have hT : turnbackSpan (BandedPoints.empty S) = ⊥ := by
    rw [turnbackSpan, show {F : PointFilling (BandedPoints.empty S) | F.HasTurnback} = ∅ from
      eq_empty_iff_forall_notMem.2 fun F ⟨i, _⟩ => Fin.elim0 i, Finsupp.supported_empty]
  let Φ : (Filling S →₀ ℂ) ≃ₗ[ℂ] (PointFilling (BandedPoints.empty S) →₀ ℂ) :=
    Finsupp.domLCongr σ
  have hΦ : ∀ (x : Filling S →₀ ℂ) (z : PointFilling (BandedPoints.empty S) → ℂ),
      Finsupp.linearCombination ℂ z (Φ x) = Finsupp.linearCombination ℂ (z ∘ σ) x := fun x z => by
    simp [Φ, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.linearCombination_mapDomain]
  have hk : (stateKernel p A S).map Φ.toLinearMap =
      pointKernel p A (BandedPoints.empty S) ⊔ turnbackSpan (BandedPoints.empty S) := by
    rw [hT, sup_bot_eq]
    ext y
    rw [Submodule.mem_map_equiv]
    obtain ⟨x, rfl⟩ := Φ.surjective y
    simp only [LinearEquiv.symm_apply_apply, stateKernel, pointKernel, Submodule.mem_iInf,
      LinearMap.mem_ker, hΦ]
    constructor
    · rintro h E' N ⟨K, hK⟩ z
      obtain ⟨K', rfl⟩ := (isTangle_empty_inCollar_iff N K).1 hK
      exact h E' N K' ⟨z.1 ∘ σ, fun M => z.2 (σ M)⟩
    · intro h E' N K z
      have := h E' N ⟨K, (isTangle_empty_inCollar_iff N K).2 ⟨K, rfl⟩⟩ ⟨z.1 ∘ σ.symm, fun F => by
        obtain ⟨M, rfl⟩ := σ.surjective F
        rw [Function.comp_apply, σ.symm_apply_apply]
        exact z.2 M⟩
      simpa [Function.comp_def] using this
  refine ⟨Submodule.Quotient.equiv _ _ Φ hk, fun E hE M L => ?_⟩
  change Submodule.Quotient.mk (Φ (Finsupp.single (⟨⟨E, hE⟩, M, L⟩ : Filling S) 1)) = _
  rw [show Φ (Finsupp.single (⟨⟨E, hE⟩, M, L⟩ : Filling S) 1) =
    Finsupp.single (σ ⟨⟨E, hE⟩, M, L⟩) 1 from Finsupp.domLCongr_single _ _ _]
  rfl

end PointStateSpace

end WRT
