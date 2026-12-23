/-
Fundamental cycles of closed oriented manifolds: existence and uniqueness up to boundaries.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCycleConstancy

/-!
# Fundamental cycles of closed manifolds

For a compact set `A` of interior points of an
oriented manifold there is a chain whose boundary misses `A` and which represents the
orientation at every point of `A`.  Hence a closed oriented manifold has a fundamental cycle,
any two fundamental cycles differ by a boundary, and every cycle of degree above the dimension
is a boundary.

## Main results

* `Manifold.exists_forall_isLocalCycleAt`: the existence in Lemma 3.27 (a).
* `Manifold.exists_isFundamentalCycle_of_compactSpace`: existence of a fundamental cycle.
* `Manifold.IsFundamentalCycle.exists_boundary_eq_sub`: uniqueness up to boundaries.
* `Manifold.exists_boundary_eq_of_finrank_lt`: no homology above the dimension.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The boundary of the boundary of a singular chain vanishes, in every degree. -/
private theorem singularChainBoundary_boundary {X : Type*} [TopologicalSpace X] (n : ℕ)
    (c : singularChain X (n + 1)) :
    singularChainBoundary X n (singularChainBoundary X (n + 1) c) = 0 := by
  cases n with
  | zero => rfl
  | succ m => exact singularChainBoundary_singularChainBoundary m c

/-- **The union step of the existence in Hatcher's Lemma 3.27 (a).**  Chains which represent
the orientation on two compact sets of interior points, and whose boundaries miss them, give
such a chain for the union of the two sets. -/
private theorem exists_forall_isLocalCycleAt_union [T2Space M] [FiniteDimensional ℝ E]
    {o : Orientation I M} {n : ℕ} (hn : finrank ℝ E = n) {A B : Set M} (hA : IsCompact A)
    (hB : IsCompact B) (hAi : ∀ x ∈ A, I.IsInteriorPoint x)
    {zA zB : singularChain M n}
    (hzA : singularChainBoundary M n zA ∈ singularChainsIn M Aᶜ (n - 1))
    (hlA : ∀ x ∈ A, IsLocalCycleAt o zA x)
    (hzB : singularChainBoundary M n zB ∈ singularChainsIn M Bᶜ (n - 1))
    (hlB : ∀ x ∈ B, IsLocalCycleAt o zB x) :
    ∃ z : singularChain M n,
      singularChainBoundary M n z ∈ singularChainsIn M (A ∪ B)ᶜ (n - 1) ∧
        ∀ x ∈ A ∪ B, IsLocalCycleAt o z x := by
  -- the difference of the two chains is locally zero on the intersection
  have hloc : ∀ x ∈ A ∩ B, HomologousRel {x}ᶜ (zA - zB) 0 := by
    rintro x ⟨hxA, hxB⟩
    obtain ⟨w, u, hu, hw⟩ :=
      IsLocalCycleAt.homologousRel hn (hAi x hxA) (hlA x hxA) (hlB x hxB)
    exact ⟨w, u, hu, by rw [hw]; abel⟩
  have hb : singularChainBoundary M n (zA - zB) ∈ singularChainsIn M (A ∩ B)ᶜ (n - 1) := by
    rw [map_sub]
    exact Submodule.sub_mem _
      (singularChainsIn_mono (Set.compl_subset_compl.2 Set.inter_subset_left) _ hzA)
      (singularChainsIn_mono (Set.compl_subset_compl.2 Set.inter_subset_right) _ hzB)
  -- hence zero relative to the complement of the intersection
  obtain ⟨e, u, hu, he⟩ := (isLocallyDetected_of_isInteriorPoint (I := I) hn (hA.inter hB)
    fun x hx => hAi x hx.1).2 (zA - zB) hb hloc
  rw [Set.compl_inter] at hu
  -- the boundary of the error term splits
  have hdu : singularChainBoundary M n u ∈
      singularChainsIn M Aᶜ (n - 1) ⊔ singularChainsIn M Bᶜ (n - 1) := by
    have h1 := congrArg (singularChainBoundary M n) he
    rw [singularChainBoundary_boundary, map_sub, map_sub, map_zero, map_sub] at h1
    have h2 : singularChainBoundary M n u =
        -singularChainBoundary M n zA + singularChainBoundary M n zB :=
      calc singularChainBoundary M n u
          = singularChainBoundary M n u + 0 := (add_zero _).symm
        _ = singularChainBoundary M n u + (0 - (singularChainBoundary M n zA -
              singularChainBoundary M n zB) - singularChainBoundary M n u) := by rw [← h1]
        _ = -singularChainBoundary M n zA + singularChainBoundary M n zB := by abel
    rw [h2]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ hzA) hzB
  -- small simplices: the error term splits up to a boundary
  obtain ⟨e', -, uA, huA, uB, huB, he'⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hA.isClosed.isOpen_compl
      hB.isClosed.isOpen_compl hu hdu
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : singularChain M n, d₁ = singularChainBoundary M (n + 1) e :=
    ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : singularChain M n, d₂ = singularChainBoundary M (n + 1) e' :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : singularChain M n, d = singularChainBoundary M (n + 1) (e + e') :=
    ⟨_, rfl⟩
  have he₁ : d₁ = 0 - (zA - zB) - u := hd₁.trans he
  have he₂ : d₂ = u - uA - uB := hd₂.trans he'
  have hdd : d = d₁ + d₂ := by
    rw [hd, hd₁, hd₂]
    exact map_add _ e e'
  have hd0 : singularChainBoundary M n d = 0 := by
    rw [hd]
    exact singularChainBoundary_boundary n _
  have hz : zA + uA = zB - uB - d := by
    rw [hdd, he₁, he₂]
    abel
  refine ⟨zA + uA, ?_, ?_⟩
  · rw [Set.compl_union]
    refine mem_singularChainsIn_inter ?_ ?_
    · rw [map_add]
      exact Submodule.add_mem _ hzA (singularChainBoundary_mem_singularChainsIn huA)
    · rw [hz, map_sub, map_sub, hd0, sub_zero]
      exact Submodule.sub_mem _ hzB (singularChainBoundary_mem_singularChainsIn huB)
  · rintro x (hx | hx)
    · refine (hlA x hx).of_homologousRel ⟨0, uA, singularChainsIn_mono
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)) _ huA, ?_⟩
      rw [map_zero]
      abel
    · have h5 : singularChainBoundary M (n + 1) (-(e + e')) = -d :=
        (map_neg (singularChainBoundary M (n + 1)) (e + e')).trans (congrArg Neg.neg hd.symm)
      refine (hlB x hx).of_homologousRel ⟨-(e + e'), -uB, Submodule.neg_mem _
        (singularChainsIn_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)) _
          huB), h5.trans ?_⟩
      rw [hz]
      abel

/-- **Hatcher, Lemma 3.27 (a), existence.**  For a compact set `A` of interior points of an
oriented manifold there is a chain whose boundary misses `A` and which represents the
orientation at every point of `A`. -/
theorem exists_forall_isLocalCycleAt [T2Space M] [FiniteDimensional ℝ E] (o : Orientation I M)
    {n : ℕ} (hn : finrank ℝ E = n) {A : Set M} (hA : IsCompact A)
    (hAi : ∀ x ∈ A, I.IsInteriorPoint x) :
    ∃ z : singularChain M n, singularChainBoundary M n z ∈ singularChainsIn M Aᶜ (n - 1) ∧
      ∀ x ∈ A, IsLocalCycleAt o z x := by
  classical
  -- every point of `A` has a neighbourhood on which one chain represents the orientation
  have hloc : ∀ x ∈ A, ∃ N ∈ 𝓝 x, (∀ y ∈ N, I.IsInteriorPoint y) ∧
      ∃ z₀ : singularChain M n, singularChainBoundary M n z₀ ∈ singularChainsIn M Nᶜ (n - 1) ∧
        ∀ y ∈ N, IsLocalCycleAt o z₀ y := by
    intro x hx
    obtain ⟨N, hN, -, hNi, hz₀, -⟩ :=
      exists_nhds_isLocalCycleAt o hn (hAi x hx) Filter.univ_mem
    exact ⟨N, hN, hNi, hz₀⟩
  choose! N hN hNi z₀ hz₀ hz₀l using hloc
  -- finitely many of them cover `A`, and `A` is a union of compact sets inside them
  obtain ⟨t, htA, hcover⟩ := hA.elim_nhds_subcover (fun x => interior (N x))
    fun x hx => interior_mem_nhds.2 (hN x hx)
  obtain ⟨K, hK, hKN, hAK⟩ := hA.finite_compact_cover t (fun x => interior (N x))
    (fun x _ => isOpen_interior) hcover
  -- the union step, along the finite cover
  have key : ∀ s : Finset M, (∀ x ∈ s, x ∈ A) → ∃ z : singularChain M n,
      singularChainBoundary M n z ∈ singularChainsIn M (⋃ x ∈ s, K x)ᶜ (n - 1) ∧
        ∀ y ∈ ⋃ x ∈ s, K x, IsLocalCycleAt o z y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, by rw [map_zero]; exact Submodule.zero_mem _, by simp⟩
    | insert a s _ ih =>
      intro hs
      have ha : a ∈ A := hs a (Finset.mem_insert_self a s)
      obtain ⟨zB, hzB, hlB⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      have hKa : K a ⊆ N a := (hKN a).trans interior_subset
      rw [Finset.set_biUnion_insert]
      exact exists_forall_isLocalCycleAt_union hn (hK a) (s.isCompact_biUnion fun x _ => hK x)
        (fun y hy => hNi a ha y (hKa hy))
        (singularChainsIn_mono (Set.compl_subset_compl.2 hKa) _ (hz₀ a ha))
        (fun y hy => hz₀l a ha y (hKa hy)) hzB hlB
  obtain ⟨z, hz, hl⟩ := key t htA
  rw [← hAK] at hz hl
  exact ⟨z, hz, hl⟩

/-- **Every closed oriented manifold has a fundamental cycle.** -/
theorem exists_isFundamentalCycle_of_compactSpace [T2Space M] [CompactSpace M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] (o : Orientation I M) {n : ℕ}
    (hn : finrank ℝ E = n) : ∃ z : singularChain M n, IsFundamentalCycle o z := by
  obtain ⟨z, hz, hloc⟩ := exists_forall_isLocalCycleAt o hn isCompact_univ
    fun x _ => BoundarylessManifold.isInteriorPoint
  refine ⟨z, hn, ?_, fun x _ => hloc x (Set.mem_univ x)⟩
  rw [eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz hz]
  exact Submodule.zero_mem _

/-- **The fundamental cycles of a closed oriented manifold differ by boundaries.** -/
theorem IsFundamentalCycle.exists_boundary_eq_sub [T2Space M] [CompactSpace M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] {o : Orientation I M} {n : ℕ}
    {z z' : singularChain M n} (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o z') :
    ∃ w : singularChain M (n + 1), singularChainBoundary M (n + 1) w = z' - z := by
  have hn : finrank ℝ E = n := hz.1
  have hloc : ∀ x ∈ (Set.univ : Set M), HomologousRel {x}ᶜ (z' - z) 0 := fun x _ => by
    have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
    obtain ⟨w, u, hu, hw⟩ := IsLocalCycleAt.homologousRel hn hx
      (show IsLocalCycleAt o z x from hz.2.2 x hx) (show IsLocalCycleAt o z' x from hz'.2.2 x hx)
    exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩
  have hb : singularChainBoundary M n (z' - z) ∈
      singularChainsIn M (Set.univ : Set M)ᶜ (n - 1) := by
    rw [map_sub, hz.boundary_eq_zero, hz'.boundary_eq_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨w, u, hu, hw⟩ := (isLocallyDetected_of_isInteriorPoint (I := I) hn isCompact_univ
    fun x _ => BoundarylessManifold.isInteriorPoint).2 (z' - z) hb hloc
  refine ⟨-w, ?_⟩
  rw [map_neg, hw, eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hu hu]
  abel

omit [IsManifold I 1 M] in
/-- **A closed manifold has no homology above its dimension**: every singular cycle of degree
above the dimension is a boundary. -/
theorem exists_boundary_eq_of_finrank_lt [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] {i : ℕ} (hi : finrank ℝ E < i) {c : singularChain M i}
    (hc : singularChainBoundary M i c = 0) :
    ∃ b : singularChain M (i + 1), singularChainBoundary M (i + 1) b = c := by
  have hb : singularChainBoundary M i c ∈ singularChainsIn M (Set.univ : Set M)ᶜ (i - 1) := by
    rw [hc]
    exact Submodule.zero_mem _
  obtain ⟨w, u, hu, hw⟩ := (isLocallyDetected_of_isInteriorPoint (I := I) rfl isCompact_univ
    fun x _ => BoundarylessManifold.isInteriorPoint).1 i hi c hb
  refine ⟨-w, ?_⟩
  rw [map_neg, hw, eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hu hu]
  abel

end Manifold
