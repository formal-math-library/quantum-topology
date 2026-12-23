/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants
import Canon.Lemmas.Manifold3.SeifertFibred.TubeSection
import Canon.Lemmas.Manifold3.SeifertInvariants.Neg
import Canon.Lemmas.NormalSurfaces.SeifertClass.DiscChart

/-!
# Tubes, section and disc of given invariants

Seifert invariants give tubes with centres at `0, …, r` of one chart of the space of fibres, the
regular one last, and a section off these centres.  The tubes are positive, and the integers of the
symbol are the indices of the section, for the reversed orientation.  What lies over the space of
fibres less the centres is path connected.

## Main results

* `NormalSurfaces.SeifertClass.pathConnectedSpace_preimage`: the part over an open connected set.
* `NormalSurfaces.SeifertClass.exists_markedSetup`: the data.
-/

open Set Manifold3 Topology
open scoped Manifold

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

omit [IsManifold (𝓡 3) 1 M] in
/-- The part over an open connected set of fibres is path connected. -/
theorem pathConnectedSpace_preimage {R : Set (Quotient S.fibres)} (hR : IsOpen R)
    (hc : IsConnected R) : PathConnectedSpace ↥(S.fibreMk ⁻¹' R) := by
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  refine (hR.preimage S.continuous_fibreMk).isConnected_iff_isPathConnected.1 ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := hc.nonempty
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    exact ⟨x, hb⟩
  · intro u v hu hv huv ⟨x, hxR, hxu⟩ ⟨y, hyR, hyv⟩
    obtain ⟨b, hbR, ⟨x', hx', rfl⟩, ⟨y', hy', hxy⟩⟩ :=
      hc.2 (S.fibreMk '' u) (S.fibreMk '' v) (S.isOpenMap_fibreMk u hu)
        (S.isOpenMap_fibreMk v hv) (fun b hb => by
          obtain ⟨z, rfl⟩ := S.fibreMk_surjective b
          exact (huv hb).imp (mem_image_of_mem _) (mem_image_of_mem _))
        ⟨_, hxR, x, hxu, rfl⟩ ⟨_, hyR, y, hyv, rfl⟩
    have hsub : {z | S.fibres.r z x'} ⊆ S.fibreMk ⁻¹' R := fun z hz => by
      rw [mem_preimage, S.fibreMk_eq_iff.2 hz]
      exact hbR
    obtain ⟨z, hz, hzu, hzv⟩ := (S.isConnected_fibre x').2 u v hu hv (hsub.trans huv)
      ⟨x', S.fibres.refl x', hx'⟩ ⟨y', S.fibreMk_eq_iff.1 hxy, hy'⟩
    exact ⟨z, hsub hz, hzu, hzv⟩

/-- **The tubes, the section and the disc of given invariants**, read for the reversed
orientation. -/
theorem exists_markedSetup [CompactSpace M] [ConnectedSpace M] {I : SeifertSymbol}
    (h : S.HasInvariants o I) :
    ∃ (r : ℕ) (W : Fin (r + 1) → S.FibredTube) (β : Fin (r + 1) → ℤ)
      (J : ℂ → Quotient S.fibres) (F : Set (Quotient S.fibres)) (s : Quotient S.fibres → M),
      (∀ k, (W k).IsPositive (-o)) ∧ (W (Fin.last r)).α = 1 ∧ IsOpenEmbedding J ∧
      (∀ k : Fin (r + 1), J ((k : ℕ) : ℂ) = S.fibreMk (W k).centre) ∧
      (F = range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ)) ∧ Fᶜ ⊆ S.regularPart ∧
      S.IsSectionOn univ F s ∧
      (∀ k : Fin (r + 1), S.HasIndex (-o) s (J ((k : ℕ) : ℂ)) (β k)) ∧
      PathConnectedSpace ↥(S.fibreMk ⁻¹' Fᶜ) ∧
      IsPathConnected (J '' Metric.closedBall 0 ((r : ℝ) + 2))ᶜ ∧ I.b = β (Fin.last r) ∧
      I.pairs = Finset.univ.val.map fun i : Fin r => ((W i.castSucc).α, β i.castSucc) := by
  obtain ⟨r, V, σ, β₀, hV, hpos, hσ, hβ, hb, hpairs⟩ := h.exists_mirror
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  obtain ⟨s, hs, hidx⟩ := SeifertFibration.exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  simp only [neg_neg] at hidx
  let π : Fin (r + 1) → Fin (r + 1) := Fin.lastCases 0 Fin.succ
  have hπ : Function.Surjective π := fun k => by
    induction k using Fin.cases with
    | zero => exact ⟨Fin.last r, Fin.lastCases_last⟩
    | succ i => exact ⟨i.castSucc, Fin.lastCases_castSucc i⟩
  have := S.t2Space_fibreSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace hM
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  obtain ⟨J, hJ, hJc, hJout⟩ := exists_discChart
    (c := fun k => S.fibreMk (V (π k)).centre)
    (hV.injective_centre.comp ((Finite.injective_iff_surjective (f := π)).2 hπ))
  have hF : (range fun i => S.fibreMk (V i).centre) =
      range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ) := by
    simp only [hJc]
    exact (hπ.range_comp fun i => S.fibreMk (V i).centre).symm
  rw [hF] at hs
  refine ⟨r, fun k => V (π k), fun k => β₀ (π k), J, _, s, fun k => hpos _, ?_, hJ, hJc, rfl,
    fun b hb => ?_, hs, fun k => (hJc k).symm ▸ hidx _, ?_, hJout _ (by positivity), ?_, ?_⟩
  · show (V (π (Fin.last r))).α = 1
    simp only [π, Fin.lastCases_last]
    exact hV.2.1
  · exact hV.mem_regularPart_iff.2 fun i hi => hb (hF.subset ⟨i.succ, hi.symm⟩)
  · refine pathConnectedSpace_preimage (finite_range _).isClosed.isOpen_compl ?_
    have hc := Surface.isConnected_compl_discs_union (M := Quotient S.fibres) (n := 0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (finite_range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ))
      (fun x _ => isPlanarAt_of_charted x) fun j => j.elim0
    simpa using hc
  · simp only [π, Fin.lastCases_last, hb]
  · simp only [π, Fin.lastCases_castSucc]
    exact hpairs

end NormalSurfaces.SeifertClass
