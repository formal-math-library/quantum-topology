import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CanonicalCycles
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CanonicalOrientationUnique
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CapOneDuality
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SphereCanonicalOrientation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteFirstHomology

/-!
# Every closed oriented 3-manifold has a canonical homology orientation

Points of the components, cycles that generate first homology up to torsion, the surfaces dual to
them and the parts of a fundamental cycle have classes that form a basis of the total real
homology, by Poincaré duality.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] {m b : ℕ}

/-- Classes of the listed cycles are independent when no block has a relation up to boundaries. -/
private lemma linearIndependent_blocks {p : Fin m → M} {c : singularChains M 3}
    {h : Fin b → singularChains M 1} {f : Fin b → SingularSimplex M 1 → ℤ}
    {u : CycleBlocks m b → TotalRealHomology M}
    (hu : ∀ x, IsRealClassOf (blockCycle p c h f x) (u x))
    (h0 : ∀ (k : Fin m → ℤ) w, ∑ i, k i • Hurewicz.pointChain (p i) = singularBoundary M 0 w →
      k = 0)
    (h1 : ∀ (k : Fin b → ℤ) w, ∑ i, k i • h i = singularBoundary M 1 w → k = 0)
    (h2 : ∀ (k : Fin b → ℤ) w, ∑ i, k i • capOne (f i) 2 c = singularBoundary M 2 w → k = 0)
    (h3 : ∀ (k : Fin m → ℤ) w,
      ∑ i, k i • chainPart (connectedComponent (p i)) 3 c = singularBoundary M 3 w → k = 0) :
    LinearIndependent ℝ u := by
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  have hd : ∀ d, ∑ x, a x • (if (blockCycle p c h f x).1 = d then u x else 0) = 0 := fun d => by
    have e := congrArg (realDegreePart d) ha
    rw [map_zero, map_sum] at e
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) e
    rw [map_smul]
    split_ifs with hx
    · rw [← hx, (hu x).realDegreePart_eq]
    · rw [(hu x).realDegreePart_ne (Ne.symm hx)]
  have e0 := Fintype.linearIndependent_iff.1
    (linearIndependent_of_isRealClassOf (fun i => hu (.inl (.inl (.inl i)))) h0) _
    (by simpa [Fintype.sum_sum_type, blockCycle] using hd 0)
  have e1 := Fintype.linearIndependent_iff.1
    (linearIndependent_of_isRealClassOf (fun i => hu (.inl (.inl (.inr i)))) h1) _
    (by simpa [Fintype.sum_sum_type, blockCycle] using hd 1)
  have e2 := Fintype.linearIndependent_iff.1
    (linearIndependent_of_isRealClassOf (fun i => hu (.inl (.inr i))) h2) _
    (by simpa [Fintype.sum_sum_type, blockCycle] using hd 2)
  have e3 := Fintype.linearIndependent_iff.1
    (linearIndependent_of_isRealClassOf (fun i => hu (.inr i)) h3) _
    (by simpa [Fintype.sum_sum_type, blockCycle] using hd 3)
  rintro (((i | i) | i) | i)
  exacts [e0 i, e1 i, e2 i, e3 i]

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The classes listed from points of the components, a fundamental cycle, and cycles that
generate first homology up to torsion with dual cocycles form a basis of the total real
homology. -/
theorem exists_basis_dualCycleList {o : ManifoldOrientation (𝓡 3) M} {p : Fin m → M}
    (hp : Function.Bijective fun k => ConnectedComponents.mk (p k)) {c : singularChains M 3}
    (hc : IsFundamentalCycle o c) {h : Fin b → singularChains M 1}
    {f : Fin b → SingularSimplex M 1 → ℤ} (hf : IsDualCocycles h f)
    (hh : ∀ i, singularBoundary M 0 (h i) = 0)
    (hspan : ∀ z : singularChains M 1, singularBoundary M 0 z = 0 → ∃ (N : ℤ) (k : Fin b → ℤ) (w :
      singularChains M 2), N ≠ 0 ∧ N • z = ∑ i, k i • h i + singularBoundary M 1 w) :
    ∃ (hN : m + b + b + m = Module.finrank ℝ (TotalRealHomology M))
      (B : Basis (Fin (Module.finrank ℝ (TotalRealHomology M))) ℝ (TotalRealHomology M)),
      ∀ i, IsRealClassOf (dualCycleList p c h f i) (B (finCongr hN i)) := by
  classical
  have : IsManifold (𝓡 (1 + 2)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hc0 : singularBoundary M 2 c = 0 := hc.isSingularCycle
  have hcap : ∀ i, singularBoundary M 1 (capOne (f i) 2 c) = 0 := fun i => by
    rw [singularBoundary_capOne (hf.1 i), hc0, map_zero, neg_zero]
  have hcyc : ∀ x, IsSingularCycle (blockCycle p c h f x).2 := by
    rintro (((k | i) | i) | k)
    · exact isSingularCycle_zero _
    · exact isSingularCycle_succ.2 (hh i)
    · exact isSingularCycle_succ.2 (hcap i)
    · exact isSingularCycle_succ.2 ((singularBoundary_chainPart isClopen_connectedComponent
        (U := connectedComponent (p k)) c).trans (by rw [hc0, map_zero]))
  choose u hu using fun x => exists_isRealClassOf (hcyc x)
  have hind : LinearIndependent ℝ u := linearIndependent_blocks hu
    (fun k w e => eq_zero_of_sum_pointChain_eq_boundary hp e)
    (fun k w e => funext fun j => by
      have e' := congrArg (evalChain (f j)) e
      rw [hf.1 j, map_sum] at e'
      simpa [hf.2] using e')
    (fun k w e => eq_zero_of_sum_capOne_eq_boundary hc hf hh k e)
    (fun k w e => hc.eq_zero_of_sum_chainPart_eq_boundary (n := 1) hp.1 e)
  have htop : Submodule.span ℝ (range u) = ⊤ := by
    refine mem_top_of_forall_cycle _ fun d z hz v hv => ?_
    have hsub : ∀ {ι : Type} (g : ι → CycleBlocks m b) {y : TotalRealHomology M},
        y ∈ Submodule.span ℝ (range fun i => u (g i)) → y ∈ Submodule.span ℝ (range u) :=
      fun g _ hy => Submodule.span_mono (range_comp_subset_range g u) hy
    match d with
    | 0 =>
      obtain ⟨k, w, e⟩ := exists_sum_pointChain_add_boundary hp z
      exact hsub _ (hv.mem_span (fun i => hu (.inl (.inl (.inl i)))) one_ne_zero k
        (by rw [one_zsmul]; exact e))
    | 1 =>
      obtain ⟨N, k, w, hN, e⟩ := hspan z (isSingularCycle_succ.1 hz)
      exact hsub _ (hv.mem_span (fun i => hu (.inl (.inl (.inr i)))) hN k e)
    | 2 =>
      obtain ⟨a, w, e⟩ := exists_sub_sum_capOne_eq_boundary hc hf hspan (isSingularCycle_succ.1 hz)
      rw [hv.eq_sum_of_boundary (fun i => hu (.inl (.inr i))) a e]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | 3 =>
      obtain ⟨k, w, e⟩ :=
        hc.exists_sum_chainPart_add_boundary (n := 1) hp (isSingularCycle_succ.1 hz)
      exact hsub _ (hv.mem_span (fun i => hu (.inr i)) one_ne_zero k (by rw [one_zsmul]; exact e))
    | d + 4 =>
      obtain ⟨w, hw⟩ := (isTopExact_univ (M := M) (n := 3) (by omega) (d + 4) z (by omega)
        (by rw [isCycleAway_succ, isSingularCycle_succ.1 hz]; exact zero_mem _)
        fun h' => absurd h' (by omega)).exists_eq_boundary
      rw [hv.unique (hw ▸ isRealClassOf_boundary w)]
      exact Submodule.zero_mem _
  let B := Basis.mk hind htop.ge
  have hN : m + b + b + m = Module.finrank ℝ (TotalRealHomology M) := by
    rw [Module.finrank_eq_card_basis B]
    simp
  refine ⟨hN, B.reindex ((cycleBlockEquiv m b).trans (finCongr hN)), fun i => ?_⟩
  obtain ⟨x, rfl⟩ := (cycleBlockEquiv m b).surjective i
  rw [dualCycleList_cycleBlockEquiv, Basis.reindex_apply,
    show ((cycleBlockEquiv m b).trans (finCongr hN)).symm
      (finCongr hN (cycleBlockEquiv m b x)) = x by simp,
    Basis.mk_apply]
  exact hu x

/-- A closed oriented 3-manifold has a canonical homology orientation. -/
theorem exists_isCanonicalHomologyOrientation (o : ManifoldOrientation (𝓡 3) M) :
    ∃ η, IsCanonicalHomologyOrientation o η := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := finite_connectedComponents M
  have := addGroup_fg_singularHomology_one (hasConvexNhds_of_modelWithCorners (𝓡 3) (M := M))
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents M)
  choose p hp' using fun k => ConnectedComponents.surjective_coe (e.symm k)
  have hp : Function.Bijective fun k => ConnectedComponents.mk (p k) := by
    rw [show (fun k => ConnectedComponents.mk (p k)) = e.symm from funext hp']
    exact e.symm.bijective
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 2) o
  obtain ⟨b, h, f, hf, hh, hspan⟩ := exists_dualCocycles (X := M)
  obtain ⟨hN, B, hB⟩ := exists_basis_dualCycleList hp hc hf hh hspan
  exact ⟨_, m, p, c, b, h, f, hN, B, hp, hc, hf, rfl, hB⟩

end Canon

end
