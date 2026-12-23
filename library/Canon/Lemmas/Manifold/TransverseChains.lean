/-
Locally finite chains of a manifold in general position.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteChains
import Canon.Lemmas.Geometry.Manifold.SingularChainMaps
import Canon.Lemmas.Manifold.DeformationOperator
import Canon.Lemmas.Manifold.TransverseSimplices

/-!
# General position of locally finite chains

Let `i` be a smooth map to a manifold without boundary, with a closed image.  A locally finite
singular chain is in general position if its simplices that meet `i` are smooth and transverse to
`i` on all their faces.  Every chain whose boundary is in general position is so itself up to the
boundary of a locally finite chain, which stays in any open set that contains the given one.

## Main results

* `AlgebraicTopology.exists_locallyFiniteChain_homotopy`: chain homotopies of locally finite chains.
* `Manifold.exists_smooth_locallyFiniteChain`: smoothing.
* `Manifold.exists_transverse_locallyFiniteChain`: general position.
-/

open AlgebraicTopology CategoryTheory Function MeasureTheory Metric Set Simplicial Topology
open scoped ContDiff Manifold

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k l : ℕ}

/-- A locally finite chain of a σ-compact space has countably many simplices. -/
theorem countable_support_locallyFiniteChain [SigmaCompactSpace X] (c : locallyFiniteChains X k) :
    {s | c.1 s ≠ 0}.Countable := by
  refine (countable_iUnion fun n => (c.2 _ (isCompact_compactCovering X n)).countable).mono
    fun s hs => ?_
  obtain ⟨n, hn⟩ := exists_mem_compactCovering (SingularSimplex.toMap s (stdSimplex.vertex 0))
  exact mem_iUnion.2 ⟨n, hs, _, hn⟩

/-- The union of any simplices of a locally finite chain is closed. -/
theorem isClosed_setOf_simplex_of_locallyFiniteChain [T2Space X] [WeaklyLocallyCompactSpace X]
    (c : locallyFiniteChains X k) (p : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ → Prop) :
    IsClosed {x | ∃ s, c.1 s ≠ 0 ∧ p s ∧ x ∈ range (SingularSimplex.toMap s)} := by
  have h : {x | ∃ s, c.1 s ≠ 0 ∧ p s ∧ x ∈ range (SingularSimplex.toMap s)} =
      ⋃ s : {s // c.1 s ≠ 0 ∧ p s}, range (SingularSimplex.toMap s.1) := by
    ext x
    simp [and_assoc]
  rw [h]
  refine LocallyFinite.isClosed_iUnion (fun x => ?_) fun s =>
    (isCompact_range (SingularSimplex.toMap s.1).continuous).isClosed
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  refine ⟨K, hx, ((c.2 K hK).preimage Subtype.val_injective.injOn).subset ?_⟩
  rintro s ⟨_, ⟨t, rfl⟩, ht⟩
  exact ⟨s.2.1, t, ht⟩

/-- Small moves keep a locally finite chain in an open set `O`, and those of its simplices that miss
a closed set `L` off this set. -/
theorem exists_isOpen_near [T2Space X] [WeaklyLocallyCompactSpace X] {O : Set X} (hO : IsOpen O)
    {c : locallyFiniteChains X k} (hc : c ∈ locallyFiniteChainsIn O k) {L : Set X}
    (hL : IsClosed L) : ∃ R : Set (X × X), IsOpen R ∧ (∀ x, (x, x) ∈ R) ∧
      ∀ s, c.1 s ≠ 0 → ∀ t y, (SingularSimplex.toMap s t, y) ∈ R →
        y ∈ O ∧ (¬SimplexMeets s L → y ∉ L) := by
  have hA := isClosed_setOf_simplex_of_locallyFiniteChain c fun _ => True
  have hB := isClosed_setOf_simplex_of_locallyFiniteChain c fun s => ¬SimplexMeets s L
  refine ⟨_, ((hA.isOpen_compl.preimage continuous_fst).union (hO.preimage continuous_snd)).inter
    ((hB.isOpen_compl.preimage continuous_fst).union (hL.isOpen_compl.preimage continuous_snd)),
    fun x => ⟨?_, ?_⟩, fun s hs t y hy => ⟨?_, fun hsL => ?_⟩⟩
  · by_cases hx : x ∈ O
    · exact Or.inr hx
    · refine Or.inl ?_
      rintro ⟨s, hs, -, t, rfl⟩
      exact hx (hc s hs t)
  · by_cases hx : x ∈ L
    · refine Or.inl ?_
      rintro ⟨s, -, hs, t, rfl⟩
      exact hs ⟨t, hx⟩
    · exact Or.inr hx
  · exact hy.1.resolve_left fun h => h ⟨s, hs, trivial, t, rfl⟩
  · exact hy.2.resolve_left fun h => h ⟨s, hs, hsL, t, rfl⟩

variable (X k) in
/-- The identity of the finite chains is proper. -/
theorem isProperChainMap_id : IsProperChainMap (LinearMap.id : singularChain X k →ₗ[ℤ] _) :=
  fun K hK => ⟨K, hK, fun s t hst ht => by
    obtain rfl : s = t := by
      by_contra h
      exact hst (Finsupp.single_eq_of_ne' h)
    exact ht⟩

/-- The extension of the identity is the identity. -/
theorem extendChainMap_id (c : locallyFiniteChains X k) :
    extendChainMap (isProperChainMap_id X k) c = c := by
  refine Subtype.ext (funext fun t => ?_)
  rw [extendChainMap_apply, finsum_eq_single _ t fun s hs => by
    rw [LinearMap.id_apply, Finsupp.single_eq_of_ne' hs, mul_zero]]
  simp

/-- A simplex of the image of a locally finite chain lies in that of one of its simplices. -/
theorem exists_of_extendChainMap_ne_zero {T : singularChain X k →ₗ[ℤ] singularChain Y l}
    {hT : IsProperChainMap T} {c : locallyFiniteChains X k}
    {t : (TopCat.toSSet.obj (TopCat.of Y)) _⦋l⦌}
    (h : (extendChainMap hT c).1 t ≠ 0) : ∃ s, c.1 s ≠ 0 ∧ T (Finsupp.single s 1) t ≠ 0 := by
  by_contra! h'
  refine h (finsum_eq_zero_of_forall_eq_zero fun s => ?_)
  by_cases hs : c.1 s = 0
  · rw [hs, zero_mul]
  · rw [h' s hs, mul_zero]

/-- A locally finite chain is the sum of its simplices with a property and of those without. -/
theorem exists_eq_add_of_locallyFiniteChain (c : locallyFiniteChains X k)
    (p : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ → Prop) :
    ∃ c₁ c₂ : locallyFiniteChains X k, c = c₁ + c₂ ∧ (∀ s, c₁.1 s ≠ 0 → c.1 s ≠ 0 ∧ p s) ∧
      ∀ s, c₂.1 s ≠ 0 → c.1 s ≠ 0 ∧ ¬p s := by
  classical
  let c₁ : locallyFiniteChains X k := ⟨fun s => if p s then c.1 s else 0, fun K hK =>
    (c.2 K hK).subset fun s ⟨hs, hsK⟩ => ⟨fun h => hs (by simp [h]), hsK⟩⟩
  have h1 (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) : c₁.1 s = if p s then c.1 s else 0 := rfl
  have h2 (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
      (c - c₁).1 s = if p s then 0 else c.1 s := by
    change c.1 s - c₁.1 s = _
    rw [h1]
    split_ifs <;> simp
  refine ⟨c₁, c - c₁, (add_sub_cancel _ _).symm, fun s hs => ?_, fun s hs => ?_⟩
  · rw [h1] at hs
    by_cases hp : p s <;> simp_all
  · rw [h2] at hs
    by_cases hp : p s <;> simp_all

/-- The simplices of the boundary of a locally finite chain are faces of its simplices. -/
theorem exists_face_of_locallyFiniteBoundary_ne_zero {c : locallyFiniteChains X (k + 1)}
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌} (hs : (locallyFiniteBoundary k c).1 s ≠ 0) :
    ∃ r, c.1 r ≠ 0 ∧ ∃ j, (TopCat.toSSet.obj (TopCat.of X)).δ j r = s := by
  classical
  obtain ⟨r, hr, h⟩ := exists_of_extendChainMap_ne_zero hs
  refine ⟨r, hr, by_contra fun h' => h ?_⟩
  rw [succBoundary, singularChainBoundary_single_eq_sum_single, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne' fun hj => h' ⟨j, hj⟩

/-- A closed subspace of a proper metric space has a proper neighbourhood of the diagonal. -/
theorem exists_isOpen_near_of_isClosedEmbedding {V : Type*} [PseudoMetricSpace V] [ProperSpace V]
    {e : X → V} (he : IsClosedEmbedding e) : ∃ R : Set (X × X), IsOpen R ∧ (∀ x, (x, x) ∈ R) ∧
      ∀ K, IsCompact K → ∃ K', IsCompact K' ∧ ∀ x, ∀ y ∈ K, (x, y) ∈ R → x ∈ K' := by
  refine ⟨{p | dist (e p.1) (e p.2) < 1}, isOpen_lt ((he.continuous.comp continuous_fst).dist
    (he.continuous.comp continuous_snd)) continuous_const, fun x => by simp, fun K hK => ?_⟩
  exact ⟨e ⁻¹' cthickening 1 (e '' K),
    he.isCompact_preimage (hK.image he.continuous).cthickening, fun x y hy hxy =>
      mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem e hy) (le_of_lt hxy)⟩

open SingularSubdivision in
/-- **Chain homotopies of locally finite chains.** A chain homotopy `D` of the finite chains that
moves no point far moves a locally finite chain `c` by the boundary of a locally finite chain `d`.
The pairs of points that matter lie in a relation `R`, which is proper and keeps `d` in a set `O`.
The simplices of the moved chain come from those of `c` or, by `D`, from those of its boundary. -/
theorem exists_locallyFiniteChain_homotopy {R : Set (X × X)} (hR : ∀ K, IsCompact K →
      ∃ K', IsCompact K' ∧ ∀ x, ∀ y ∈ K, (x, y) ∈ R → x ∈ K')
    {D : ∀ n, SChain X n →ₗ[ℤ] SChain X (n + 1)}
    (hD : ∀ n σ, ∀ τ ∈ (D n (.single σ 1)).support, ∀ t, ∃ s, (σ s, τ t) ∈ R)
    {c : locallyFiniteChains X (k + 1)} {O : Set X}
    (hO : ∀ s, c.1 s ≠ 0 → ∀ t y, (SingularSimplex.toMap s t, y) ∈ R → y ∈ O) :
    ∃ d ∈ locallyFiniteChainsIn O (k + 2),
      ∀ s, (c + locallyFiniteBoundary (k + 1) d).1 s ≠ 0 →
        (∃ ρ, c.1 ρ ≠ 0 ∧ SingularSimplex.toMap s ∈
          (.single (SingularSimplex.toMap ρ) 1 +
            sbdry X (k + 1) (D (k + 1) (.single (SingularSimplex.toMap ρ) 1)) +
              D k (sbdry X k (.single (SingularSimplex.toMap ρ) 1)) : SChain X (k + 1)).support) ∨
        ∃ ρ, (locallyFiniteBoundary k c).1 ρ ≠ 0 ∧
          SingularSimplex.toMap s ∈ (D k (.single (SingularSimplex.toMap ρ) 1)).support := by
  let T (n : ℕ) : singularChain X n →ₗ[ℤ] singularChain X (n + 1) :=
    (schainEquiv X (n + 1)).symm.toLinearMap ∘ₗ D n ∘ₗ (schainEquiv X n).toLinearMap
  have hTD (n : ℕ) (z : singularChain X n) :
      schainEquiv X (n + 1) (T n z) = D n (schainEquiv X n z) :=
    (schainEquiv X (n + 1)).apply_symm_apply _
  have hz {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
      schainEquiv X n (.single s 1) = .single (SingularSimplex.toMap s) 1 :=
    chainEquiv_single _ _ _
  have hsupp {n : ℕ} {z : singularChain X n} {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
      (hs : z s ≠ 0) : SingularSimplex.toMap s ∈ (schainEquiv X n z).support :=
    (mem_support_chainEquiv _ _ _ _).1 (Finsupp.mem_support_iff.2 hs)
  have hT {n : ℕ} {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
      {t : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌} (hst : T n (.single s 1) t ≠ 0) :
      SingularSimplex.toMap t ∈ (D n (.single (SingularSimplex.toMap s) 1)).support := by
    have h2 := hsupp hst
    rwa [hTD, hz] at h2
  have hTP (n : ℕ) : IsProperChainMap (T n) := fun K hK => by
    obtain ⟨K', hK', h⟩ := hR K hK
    refine ⟨K', hK', fun s t hst ⟨q, hq⟩ => ?_⟩
    obtain ⟨p, hp⟩ := hD n _ _ (hT hst) q
    exact ⟨p, h _ _ hq hp⟩
  refine ⟨extendChainMap (hTP (k + 1)) c, fun s hs t => ?_, fun s hs => ?_⟩
  · obtain ⟨ρ, hρ, h2⟩ := exists_of_extendChainMap_ne_zero hs
    obtain ⟨q, hq⟩ := hD _ _ _ (hT h2) t
    exact hO ρ hρ q _ hq
  by_cases hs' : (extendChainMap (hTP k) (locallyFiniteBoundary k c)).1 s = 0
  · have hB := isProperChainMap_succBoundary X
    have h1 := isProperChainMap_id X (k + 1)
    have h2 := (hB (k + 1)).comp (hTP (k + 1))
    have h3 := (hTP k).comp (hB k)
    have h4 : (extendChainMap ((h1.add h2).add h3) c).1 s ≠ 0 := by
      rw [extendChainMap_add (h1.add h2) h3, extendChainMap_add h1 h2, extendChainMap_id,
        extendChainMap_comp (hB (k + 1)) (hTP (k + 1)), extendChainMap_comp (hTP k) (hB k)]
      exact fun h0 => hs ((add_eq_left.2 hs').symm.trans h0)
    obtain ⟨ρ, hρ, h5⟩ := exists_of_extendChainMap_ne_zero h4
    refine Or.inl ⟨ρ, hρ, ?_⟩
    let z : singularChain X (k + 1) := .single ρ 1
    have h6 : schainEquiv X (k + 1) (succBoundary X (k + 1) (T (k + 1) z)) =
        sbdry X (k + 1) (D (k + 1) (schainEquiv X (k + 1) z)) :=
      (schainEquiv_boundary _).trans (congrArg _ (hTD _ _))
    have h7 : schainEquiv X (k + 1) (T k (succBoundary X k z)) =
        D k (sbdry X k (schainEquiv X (k + 1) z)) :=
      (hTD k _).trans (congrArg (D k) (schainEquiv_boundary z))
    have h8 := hsupp h5
    change _ ∈ (schainEquiv X (k + 1) (z + succBoundary X (k + 1) (T (k + 1) z) +
      T k (succBoundary X k z))).support at h8
    rwa [map_add, map_add, h6, h7, hz] at h8
  · obtain ⟨ρ, hρ, h2⟩ := exists_of_extendChainMap_ne_zero hs'
    exact Or.inr ⟨ρ, hρ, hT h2⟩

end AlgebraicTopology

namespace Manifold

open SingularSubdivision

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [SigmaCompactSpace X]
  {k : ℕ} {L O : Set X}

/-- **Smoothing of locally finite chains.** Let the simplices of the boundary of a locally finite
chain that meet a closed set `L` be smooth.  Then so are those of the chain, up to the boundary of a
locally finite chain, which lies in any open set `O` that contains the chain. -/
theorem exists_smooth_locallyFiniteChain (hL : IsClosed L) (hO : IsOpen O)
    {c : locallyFiniteChains X (k + 1)} (hcO : c ∈ locallyFiniteChainsIn O (k + 1))
    (hc : ∀ s, (locallyFiniteBoundary k c).1 s ≠ 0 → SimplexMeets s L →
      IsSmoothOnSimplex 𝓘(ℝ, E) X k (SingularSimplex.toMap s)) :
    ∃ d ∈ locallyFiniteChainsIn O (k + 2), ∀ s, (c + locallyFiniteBoundary (k + 1) d).1 s ≠ 0 →
      SimplexMeets s L → IsSmoothOnSimplex 𝓘(ℝ, E) X (k + 1) (SingularSimplex.toMap s) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, zero_mem _, fun s => isEmptyElim (SingularSimplex.toMap s (stdSimplex.vertex 0))⟩
  obtain ⟨N, e, U, r, he, heC, -, hU, hr, heU, hre⟩ := exists_retraction_of_sigmaCompact (E := E) X
  obtain ⟨R₀, hR₀, hR₀d, hR₀K⟩ := exists_isOpen_near_of_isClosedEmbedding heC
  obtain ⟨R₁, hR₁, hR₁d, hR₁c⟩ := exists_isOpen_near hO hcO hL
  obtain ⟨R₂, hR₂, hR₂d, hR₂c⟩ := exists_isOpen_near isOpen_univ
    (c := locallyFiniteBoundary k c) (fun _ _ _ => mem_univ _) hL
  obtain ⟨D, hD, hDs, hDR⟩ := exists_smoothing_operator_near he hU hr heU hre
    (hR₀.inter (hR₁.inter hR₂)) fun x => ⟨hR₀d x, hR₁d x, hR₂d x⟩
  obtain ⟨d, hdO, hd⟩ := exists_locallyFiniteChain_homotopy (fun K hK => by
    obtain ⟨K', hK', h⟩ := hR₀K K hK
    exact ⟨K', hK', fun x y hy hxy => h x y hy hxy.1⟩) hDR fun s hs t y hy =>
      (hR₁c s hs t y hy.2.1).1
  refine ⟨d, hdO, fun s hs ⟨t, ht⟩ => ?_⟩
  obtain ⟨ρ, -, h⟩ | ⟨ρ, hρ, h⟩ := hd s hs
  · exact hD k _ h
  · refine hDs k _ (Finsupp.single_mem_supported ℤ 1 (hc ρ hρ (by_contra fun hρL => ?_))) h
    obtain ⟨q, hq⟩ := hDR k _ _ h t
    exact (hR₂c ρ hρ q _ hq.2.2).2 hρL ht

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {Z : Type}
  [TopologicalSpace Z] [ChartedSpace E' Z] [IsManifold 𝓘(ℝ, E') ∞ Z]
  {F HM M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [SecondCountableTopology M]

/-- **General position in the source of a map.** Let the smooth maps `Φ` and `i` be transverse, and
let `i` have a closed image.  Let the simplices of the boundary of a locally finite chain of the
source of `Φ` that meet `i` be smooth and transverse to `i`, after `Φ`, on all their faces.  Then so
are those of the chain, up to the boundary of a locally finite chain, which lies in any open set `O`
that contains the chain. -/
theorem exists_transverse_locallyFiniteChain_of_transverse {Φ : X → Z}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ Φ) {i : M → Z} (hi : ContMDiff IM 𝓘(ℝ, E') ∞ i)
    (hΦi : ∀ x m, Φ x = i m → Surjective (sumDeriv 𝓘(ℝ, E) IM 𝓘(ℝ, E') Φ i x m))
    (hiL : IsClosed (range i)) (hO : IsOpen O) {c : locallyFiniteChains X (k + 1)}
    (hcO : c ∈ locallyFiniteChainsIn O (k + 1))
    (hc : ∀ s, (locallyFiniteBoundary k c).1 s ≠ 0 → SimplexMeets s (Φ ⁻¹' range i) →
      IsSmoothOnSimplex 𝓘(ℝ, E) X k (SingularSimplex.toMap s) ∧
        IsTransverseSimplex E' IM i (Φ ∘ SingularSimplex.toMap s)) :
    ∃ c' : locallyFiniteChains X (k + 1), ∃ d ∈ locallyFiniteChainsIn O (k + 2),
      (∀ s, c'.1 s ≠ 0 → SimplexMeets s (Φ ⁻¹' range i) →
        IsSmoothOnSimplex 𝓘(ℝ, E) X (k + 1) (SingularSimplex.toMap s) ∧
          IsTransverseSimplex E' IM i (Φ ∘ SingularSimplex.toMap s)) ∧
      locallyFiniteBoundary k c' = locallyFiniteBoundary k c ∧
        locallyFiniteBoundary (k + 1) d = c' - c := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  set L : Set X := Φ ⁻¹' range i
  have hL : IsClosed L := hiL.preimage hΦ.continuous
  suffices h : ∃ d ∈ locallyFiniteChainsIn O (k + 2), ∀ s,
      (c + locallyFiniteBoundary (k + 1) d).1 s ≠ 0 → SimplexMeets s L →
        IsSmoothOnSimplex 𝓘(ℝ, E) X (k + 1) (SingularSimplex.toMap s) ∧
          IsTransverseSimplex E' IM i (Φ ∘ SingularSimplex.toMap s) by
    obtain ⟨d, hdO, hd⟩ := h
    exact ⟨_, d, hdO, hd, by rw [map_add, locallyFiniteBoundary_boundary, add_zero],
      (add_sub_cancel_left _ _).symm⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, zero_mem _, fun s => isEmptyElim (SingularSimplex.toMap s (stdSimplex.vertex 0))⟩
  -- a chain that is smooth at `i`
  obtain ⟨d₁, hd₁O, hd₁⟩ := exists_smooth_locallyFiniteChain (E := E) hL hO hcO fun s hs hsi =>
    (hc s hs hsi).1
  set c₁ := c + locallyFiniteBoundary (k + 1) d₁
  have hc₁ : locallyFiniteBoundary k c₁ = locallyFiniteBoundary k c := by
    rw [map_add, locallyFiniteBoundary_boundary, add_zero]
  obtain ⟨N, e, -, -, he, heC, -⟩ := exists_retraction_of_sigmaCompact (E := E) X
  obtain ⟨R₀, hR₀, hR₀d, hR₀K⟩ := exists_isOpen_near_of_isClosedEmbedding heC
  obtain ⟨R₁, hR₁, hR₁d, hR₁c⟩ := exists_isOpen_near hO
    (add_mem hcO (locallyFiniteBoundary_mem hd₁O)) hL
  obtain ⟨R₂, hR₂, hR₂d, hR₂c⟩ := exists_isOpen_near isOpen_univ
    (c := locallyFiniteBoundary k c) (fun _ _ _ => mem_univ _) hL
  -- a parameter for which all prisms are transverse
  obtain ⟨N', h, hh, hhR⟩ := exists_isFreeDeformation (E := E) isClosed_empty
    (hR₀.inter (hR₁.inter hR₂)) fun x => ⟨hR₀d x, hR₁d x, hR₂d x⟩
  have h1 : ∀ᵐ w, ∀ s ∈ {s | c₁.1 s ≠ 0}, w ∈ ball 0 1 → SimplexMeets s L →
      IsTransverseSimplex E' IM i fun t => Φ (h (w, 1, SingularSimplex.toMap s t)) := by
    refine (ae_ball_iff (countable_support_locallyFiniteChain c₁)).2 fun s hs => ?_
    by_cases hsi : SimplexMeets s L
    · obtain ⟨U, g, hU, hΔ, hg, hgs⟩ := hd₁ s hs hsi
      have h1 (t : stdSimplex ℝ (Fin (k + 2))) : ∑ j, t j = 1 := t.2.2
      filter_upwards [hh.ae_isTransverseSimplex hΦ hi hΦi hU hΔ hg (τ := fun _ => 1)
        (fun _ => zero_le_one) fun t m ht => by
          have h2 : ∀ j, t j = 0 := fun j => by_contra fun hj => one_ne_zero (ht j hj)
          simpa [h2] using h1 t] with w hw hwb _
      simpa only [mul_one, h1, hgs] using hw hwb
    · exact Filter.Eventually.of_forall fun w _ h' => (hsi h').elim
  have h2 : ∀ᵐ w, ∀ s ∈ {s | (locallyFiniteBoundary k c).1 s ≠ 0},
      ∀ v : Fin (k + 2) → Fin (k + 1) ⊕ Fin (k + 1), w ∈ ball 0 1 → SimplexMeets s L →
        IsTransverseSimplex E' IM i fun t : stdSimplex ℝ (Fin (k + 2)) =>
          Φ (h (w, ∑ j, t j * Sum.elim (fun _ => 0) (fun _ => 1) (v j),
            SingularSimplex.toMap s (stdSimplex.map (Sum.elim id id ∘ v) t))) := by
    refine (ae_ball_iff (countable_support_locallyFiniteChain _)).2 fun s hs => ae_all_iff.2
      fun v => ?_
    by_cases hsi : SimplexMeets s L
    · filter_upwards [hh.ae_isTransverseSimplex_of_isTransverseSimplex hΦ hi hΦi
        ((hc s hs hsi).1.comp_map (Sum.elim id id ∘ v))
        ((hc s hs hsi).2.comp_map (Sum.elim id id ∘ v))
        (τ := fun j => Sum.elim (fun _ => 0) (fun _ => 1) (v j)) fun j => by
          cases v j <;> simp] with w hw hwb _
      exact hw hwb
    · exact Filter.Eventually.of_forall fun w _ h' => (hsi h').elim
  obtain ⟨w, hwb, hw1, hw2⟩ :=
    ((frequently_ae_mem_iff.2 (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N'))
      one_pos).ne').and_eventually (h1.and h2)).exists
  -- the prisms
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × X => h (w, p) :=
    contMDiffOn_univ.1 (hh.contMDiffOn.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun p _ => ⟨hwb, mem_univ _⟩)
  let G : C(ℝ × X, X) := ⟨_, hG.continuous⟩
  obtain ⟨d₂, hd₂O, hd₂⟩ := exists_locallyFiniteChain_homotopy (R := R₀ ∩ (R₁ ∩ R₂)) (O := O)
    (c := c₁) (D := homotopyPrism G) (fun K hK => by
      obtain ⟨K', hK', h⟩ := hR₀K K hK
      exact ⟨K', hK', fun x y hy hxy => h x y hy hxy.1⟩)
    (fun n σ τ hτ t => by
      obtain ⟨v, hv⟩ := exists_eq_of_mem_support_homotopyPrism hτ
      refine ⟨stdSimplex.map (Sum.elim id id ∘ v) t, ?_⟩
      rw [hv]
      exact hhR w hwb _ _) fun s hs t y hy => (hR₁c s hs t y hy.2.1).1
  refine ⟨d₁ + d₂, add_mem hd₁O hd₂O, fun s hs ⟨t, ht⟩ => ?_⟩
  rw [map_add, ← add_assoc] at hs
  obtain ⟨ρ, hρ, h3⟩ | ⟨ρ, hρ, h3⟩ := hd₂ s hs
  · rw [sbdry_homotopyPrism fun x => hh.apply_eq w 0 x (Or.inl le_rfl), push_single] at h3
    have h4 := Finset.mem_singleton.1 (Finsupp.support_single_subset h3)
    rw [h4] at ht ⊢
    have h5 : SimplexMeets ρ L := by_contra fun hρi =>
      (hR₁c ρ hρ t _ (hhR w hwb 1 _).2.1).2 hρi ht
    have h6 := hh.isSmoothOnSimplex hwb (hd₁ ρ hρ h5) fun _ => 1
    have h7 (t : stdSimplex ℝ (Fin (k + 2))) : ∑ j, t j = 1 := t.2.2
    simp only [mul_one, h7] at h6
    exact ⟨h6, hw1 ρ hρ hwb h5⟩
  · rw [hc₁] at hρ
    obtain ⟨v, hv⟩ := exists_eq_of_mem_support_homotopyPrism h3
    rw [hv] at ht
    rw [show ⇑(SingularSimplex.toMap s) = _ from funext hv]
    have h5 : SimplexMeets ρ L := by_contra fun hρi =>
      (hR₂c ρ hρ _ _ (hhR w hwb _ _).2.2).2 hρi ht
    exact ⟨hh.isSmoothOnSimplex hwb ((hc ρ hρ h5).1.comp_map (Sum.elim id id ∘ v)) fun j =>
      Sum.elim (fun _ => 0) (fun _ => 1) (v j), hw2 ρ hρ v hwb h5⟩

/-- **General position of locally finite chains.** Let `i` be a smooth map with a closed image, and
let the simplices of the boundary of a locally finite chain that meet `i` be smooth and transverse
to `i` on all their faces.  Then so are those of the chain, up to the boundary of a locally finite
chain, which lies in any open set `O` that contains the chain. -/
theorem exists_transverse_locallyFiniteChain {i : M → X} (hi : ContMDiff IM 𝓘(ℝ, E) ∞ i)
    (hiL : IsClosed (range i)) (hO : IsOpen O) {c : locallyFiniteChains X (k + 1)}
    (hcO : c ∈ locallyFiniteChainsIn O (k + 1))
    (hc : ∀ s, (locallyFiniteBoundary k c).1 s ≠ 0 → SimplexMeets s (range i) →
      IsTransverseSimplex E IM i (SingularSimplex.toMap s)) :
    ∃ c' : locallyFiniteChains X (k + 1), ∃ d ∈ locallyFiniteChainsIn O (k + 2),
      (∀ s, c'.1 s ≠ 0 → SimplexMeets s (range i) →
        IsTransverseSimplex E IM i (SingularSimplex.toMap s)) ∧
      locallyFiniteBoundary k c' = locallyFiniteBoundary k c ∧
        locallyFiniteBoundary (k + 1) d = c' - c := by
  obtain ⟨c', d, hdO, hc', h⟩ := exists_transverse_locallyFiniteChain_of_transverse (Φ := id)
    contMDiff_id hi (fun x m _ e => ⟨(e, 0), by
      rw [sumDeriv, LinearMap.coprod_apply, map_zero, add_zero, mfderiv_id]
      rfl⟩) hiL hO hcO fun s hs hsi => by
        obtain ⟨U, g, hU, hΔ, hg, hgs, -⟩ := hc s hs hsi
        exact ⟨⟨U, g, hU, hΔ, hg, hgs⟩, hc s hs hsi⟩
  exact ⟨c', d, hdO, fun s hs hsi => (hc' s hs hsi).2, h⟩

/-- **Relative general position.** The simplices of the chain need not lie in `O`: those that leave
`O` and meet `i` have to be smooth and transverse to `i` on all their faces already. -/
theorem exists_transverse_locallyFiniteChain_of_isOpen {i : M → X} (hi : ContMDiff IM 𝓘(ℝ, E) ∞ i)
    (hiL : IsClosed (range i)) (hO : IsOpen O) {c : locallyFiniteChains X (k + 1)}
    (hcO : ∀ s, c.1 s ≠ 0 → SimplexMeets s Oᶜ → SimplexMeets s (range i) →
      IsTransverseSimplex E IM i (SingularSimplex.toMap s))
    (hc : ∀ s, (locallyFiniteBoundary k c).1 s ≠ 0 → SimplexMeets s (range i) →
      IsTransverseSimplex E IM i (SingularSimplex.toMap s)) :
    ∃ c' : locallyFiniteChains X (k + 1), ∃ d ∈ locallyFiniteChainsIn O (k + 2),
      (∀ s, c'.1 s ≠ 0 → SimplexMeets s (range i) →
        IsTransverseSimplex E IM i (SingularSimplex.toMap s)) ∧
      locallyFiniteBoundary k c' = locallyFiniteBoundary k c ∧
        locallyFiniteBoundary (k + 1) d = c' - c := by
  obtain ⟨c₁, c₂, rfl, h1, h2⟩ := exists_eq_add_of_locallyFiniteChain c fun s => ¬SimplexMeets s Oᶜ
  have h3 (s) (hs : c₂.1 s ≠ 0) := hcO s (h2 s hs).1 (not_not.1 (h2 s hs).2)
  obtain ⟨c', d, hdO, hc', hcc', hd⟩ := exists_transverse_locallyFiniteChain hi hiL hO
    (fun s hs t => by_contra fun ht => (h1 s hs).2 ⟨t, ht⟩) (c := c₁) fun s hs hsi => by
      by_cases hs' : (locallyFiniteBoundary k c₂).1 s = 0
      · refine hc s ?_ hsi
        rw [map_add]
        exact fun h => hs ((add_eq_left.2 hs').symm.trans h)
      · obtain ⟨r, hr, j, rfl⟩ := exists_face_of_locallyFiniteBoundary_ne_zero hs'
        obtain ⟨t, ht⟩ := hsi
        have h4 := funext (SingularSimplex.toMap_δ_apply r j)
        rw [h4]
        exact (h3 r hr ⟨_, (congrFun h4 t).symm ▸ ht⟩).comp_map j.succAbove
  refine ⟨c' + c₂, d, hdO, fun s hs hsi => ?_, by rw [map_add, map_add, hcc'],
    by rw [hd, add_sub_add_right_eq_sub]⟩
  by_cases hs' : c₂.1 s = 0
  · exact hc' s (fun h => hs ((add_eq_left.2 hs').trans h)) hsi
  · exact h3 s hs' hsi

end Manifold
