import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linking

/-!
# Chains of edges with ends in a given set

A chain of edges off a set whose boundary lies on finitely many points has the boundary of one
of edges off that set with both ends among the points, as points joined off the set may be
replaced by one of them.

## Main results

* `Canon.FieldDegree.exists_chain_ends_mem`
-/

noncomputable section

open Set

namespace Canon.FieldDegree

/-- A chain of edges off a set with boundary on given points has the boundary of one of edges off
the set whose ends are among the points. -/
theorem exists_chain_ends_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    {Q P : Finset (EuclideanSpace ℝ (Fin 3))} (hPQ : P ⊆ Q) {c : (EuclideanSpace ℝ (Fin 3)) → ℤ}
    {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
        (hη : η ∈ chainsOf fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => ∀ t, e t ∉ K)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η = ∑ p ∈ P, c p • pointChain p)
        (hP : ∀ p ∈ P, p ∉ K) :
    ∃ η' ∈ chainsOf (fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => e
        (stdSimplex.vertex 0) ∈ Q ∧
        e (stdSimplex.vertex 1) ∈ Q ∧ ∀ t, e t ∉ K),
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η' = singularBoundary
          (EuclideanSpace ℝ (Fin 3)) 0 η := by
  classical
  -- a point of `Q` in the component of each point, itself on `P`
  have hex : ∀ v, (∃ p ∈ Q, JoinedIn Kᶜ v p) → ∃ p ∈ Q, JoinedIn Kᶜ v p ∧ (v ∈ P → p = v) :=
    fun v hv => if h : v ∈ P then ⟨v, hPQ h, JoinedIn.refl (hP v h), fun _ => rfl⟩
      else hv.elim fun p hp => ⟨p, hp.1, hp.2, fun hvP => absurd hvP h⟩
  choose π hπQ hπ hπP using hex
  let proj : singularChains (EuclideanSpace ℝ (Fin 3)) 0 →+ singularChains
      (EuclideanSpace ℝ (Fin 3)) 0 := evalChain fun σ =>
    if h : ∃ p ∈ Q, JoinedIn Kᶜ (σ (stdSimplex.vertex 0)) p then pointChain (π _ h) else 0
  have hproj : ∀ v, proj (pointChain v) =
      if h : ∃ p ∈ Q, JoinedIn Kᶜ v p then pointChain (π v h) else 0 := fun v => evalChain_toChain
          _ _
  -- the boundary of each edge is moved to that of such an edge
  suffices h : proj (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η) ∈
      (chainsOf fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 =>
      e (stdSimplex.vertex 0) ∈ Q ∧ e (stdSimplex.vertex 1) ∈ Q ∧ ∀ t, e t ∉ K).map
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0) by
    obtain ⟨η', hη', e⟩ := AddSubgroup.mem_map.1 h
    refine ⟨η', hη', e.trans ?_⟩
    rw [hb, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : ∃ p ∈ Q, JoinedIn Kᶜ v p := ⟨v, hPQ hv, JoinedIn.refl (hP v hv)⟩
    rw [map_zsmul, hproj, dif_pos hv', hπP v hv' hv]
  refine map_mem_of_mem_chainsOf (proj.comp (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0))
      (fun e he => ?_) hη
  have : PathConnectedSpace (stdSimplex ℝ (Fin 2)) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_stdSimplex ℝ _).isPathConnected ⟨_, single_mem_stdSimplex ℝ (0 : Fin 2)⟩)
  have hj : JoinedIn Kᶜ (e (stdSimplex.vertex 0)) (e (stdSimplex.vertex 1)) :=
    ⟨(PathConnectedSpace.somePath _ _).map e.continuous, fun t => he _⟩
  rw [AddMonoidHom.comp_apply, singularBoundary_edge]
  show proj (pointChain _ - pointChain _) ∈ _
  rw [map_sub, hproj, hproj]
  by_cases h0 : ∃ p ∈ Q, JoinedIn Kᶜ (e (stdSimplex.vertex 0)) p
  · have h1 : ∃ p ∈ Q, JoinedIn Kᶜ (e (stdSimplex.vertex 1)) p :=
      h0.imp fun p hp => ⟨hp.1, hj.symm.trans hp.2⟩
    rw [dif_pos h0, dif_pos h1]
    obtain ⟨γ, hγ⟩ := (hπ _ h0).symm.trans (hj.trans (hπ _ h1))
    refine ⟨(pathSimplex γ.toContinuousMap).toChain, toChain_mem_chainsOf ⟨?_, ?_, fun t => hγ _⟩,
      (singularBoundary_pathSimplex _).trans (by simp [pointChain])⟩
    · simpa [pathSimplex] using hπQ _ h0
    · simpa [pathSimplex] using hπQ _ h1
  · have h1 : ¬∃ p ∈ Q, JoinedIn Kᶜ (e (stdSimplex.vertex 1)) p :=
      fun h1 => h0 (h1.imp fun p hp => ⟨hp.1, hj.trans hp.2⟩)
    rw [dif_neg h0, dif_neg h1, sub_self]
    exact zero_mem _

end Canon.FieldDegree

end
