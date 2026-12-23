/-
Transverse chains that are boundaries up to a chain of the submanifold.
-/
import Canon.Lemmas.Manifold.LocallyFiniteFundamental
import Canon.Lemmas.Manifold.TransverseChains

/-!
# Transverse cycles

Let a locally finite chain be transverse to a closed submanifold `L`, on all the faces of its
simplices, and let it be a boundary up to a chain of `L`.  If its degree is above the dimension of
`L`, which is below that of the manifold, it is a cycle and the boundary of a transverse chain.

## Main results

* `Manifold.exists_transverse_boundary_eq`.
-/

open AlgebraicTopology Module Set
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The vertices of a transverse simplex do not lie in a submanifold of smaller dimension. -/
theorem IsTransverseSimplex.vertex_notMem {i : M → X} {s : stdSimplex ℝ (Fin (k + 1)) → X}
    (hs : IsTransverseSimplex E IM i s) (hd : finrank ℝ F < finrank ℝ E)
    (a : Fin (k + 1)) : s (stdSimplex.vertex a) ∉ range i := by
  rintro ⟨m, hm⟩
  obtain ⟨U, g, -, -, -, -, h⟩ := hs
  refine hd.not_ge (LinearMap.finrank_le_finrank_of_surjective
    (f := (show F →ₗ[ℝ] E from (mfderiv IM 𝓘(ℝ, E) i m).toLinearMap)) fun e => ?_)
  obtain ⟨v, u, hv, hv', rfl⟩ := h (stdSimplex.vertex a) m hm.symm e
  have h0 (b : Fin (k + 1)) (hb : b ≠ a) : v b = 0 := hv' b (Pi.single_eq_of_ne hb 1)
  have h1 : v = 0 := funext fun b => by
    by_cases hb : b = a
    · rw [hb, ← Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb => h0 b hb, hv]
      rfl
    · exact h0 b hb
  refine ⟨u, ?_⟩
  rw [h1, sumDeriv, LinearMap.coprod_apply, map_zero, zero_add]

variable [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [SigmaCompactSpace X] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M]

/-- **A transverse chain that is a boundary up to a chain of the submanifold** is the boundary of a
transverse chain, if its degree is above the dimension of the submanifold, which is below that of
the manifold. -/
theorem exists_transverse_boundary_eq {i : C(M, X)} (hi : Topology.IsClosedEmbedding i)
    (his : ContMDiff IM 𝓘(ℝ, E) ∞ i) (hd : finrank ℝ F < finrank ℝ E) (hk : finrank ℝ F < k + 1)
    {t : locallyFiniteChains X (k + 1)} (ht : ∀ s, t.1 s ≠ 0 → SimplexMeets s (range i) →
      IsTransverseSimplex E IM i (SingularSimplex.toMap s))
    {b : locallyFiniteChains X (k + 2)} {e : locallyFiniteChains M (k + 1)}
    (h : t = locallyFiniteBoundary (k + 1) b + locallyFinitePush (k + 1) hi.isProperMap e) :
    ∃ b' : locallyFiniteChains X (k + 2), (∀ s, b'.1 s ≠ 0 → SimplexMeets s (range i) →
      IsTransverseSimplex E IM i (SingularSimplex.toMap s)) ∧
        locallyFiniteBoundary (k + 1) b' = t := by
  have : T2Space M := hi.isEmbedding.t2Space
  have : SigmaCompactSpace M := hi.sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  -- the boundary lies in the submanifold, and no face of a transverse simplex does
  have h1 : locallyFiniteBoundary k t =
      locallyFinitePush k hi.isProperMap (locallyFiniteBoundary k e) := by
    rw [h, map_add, locallyFiniteBoundary_boundary, zero_add, locallyFiniteBoundary_push]
  have h2 : locallyFiniteBoundary k t = 0 := Subtype.ext (funext fun s => by
    by_contra hs
    have hs' : ∀ p, SingularSimplex.toMap s p ∈ range i := by
      have h3 : locallyFiniteBoundary k t ∈ locallyFiniteChainsIn (range i) k := h1 ▸
        locallyFinitePush_mem _ (S := univ) (fun m _ => mem_range_self m) fun _ _ _ => mem_univ _
      exact h3 s hs
    obtain ⟨r, hr, j, hj⟩ := exists_face_of_locallyFiniteBoundary_ne_zero hs
    have h3 := hs' (stdSimplex.vertex 0)
    rw [← hj] at h3
    change SingularSimplex.toMap r (stdSimplex.map j.succAbove (stdSimplex.vertex 0)) ∈ _ at h3
    rw [stdSimplex.map_vertex] at h3
    exact (ht r hr ⟨_, h3⟩).vertex_notMem hd _ h3)
  have h3 : locallyFiniteBoundary k e = 0 :=
    locallyFinitePush_injective hi.isProperMap hi.injective (by rw [← h1, h2, map_zero])
  obtain ⟨a, rfl⟩ := exists_locallyFiniteBoundary_eq_of_lt hk (fun K hK =>
    isLocallyDetected_of_isInteriorPoint (I := IM) rfl hK fun x _ =>
      BoundarylessManifold.isInteriorPoint) h3
  have h4 : locallyFiniteBoundary (k + 1) (b + locallyFinitePush (k + 2) hi.isProperMap a) = t := by
    rw [map_add, locallyFiniteBoundary_push, h]
  have : SecondCountableTopology HM := IM.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact HM M
  obtain ⟨b', -, -, hb', h5, -⟩ := exists_transverse_locallyFiniteChain (E := E) his
    hi.isClosed_range isOpen_univ (fun _ _ _ => mem_univ _) (h4.symm ▸ ht)
  exact ⟨b', hb', h5.trans h4⟩

end Manifold
