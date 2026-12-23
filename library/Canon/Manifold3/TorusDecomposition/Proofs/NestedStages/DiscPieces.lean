import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Swap
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.LevelChart
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.LevelCut
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapMesh
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TetraFaces
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.TetraChart

/-!
# Nested stages whose pieces in the tetrahedra are discs

As for a chain of stages, nested stages meshed by a complex without holes in the open set are
changed by disc swaps into ones of no larger weight whose pieces in every tetrahedron are discs;
where the edges of the new stages are carried into those before them, those of the old ones are.

## Main results

* `Canon.Chartwise.IsNestedStages.exists_hasDiscPieces`
-/

noncomputable section

open Set Metric Filter Function Topology Geometry NormalSurfaces.TorusFiniteness
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type*} [TopologicalSpace N]
  [ChartedSpace E3 N] {O : Set N} {K : SimplicialComplex ℝ E} {φ : E → N}
  {s : Finset E} {b : AffineBasis (Fin 4) ℝ E3} {a : E3 →ᵃ[ℝ] E}
  {ψ : OpenPartialHomeomorph E3 N} {h : ℕ → N → ℝ} {n : ℕ}

/-- The tetrahedron `s` of a mesh read in space: it is the image of that of the basis `b` by an
affine map, after which the map of the mesh is the smooth chart `ψ`. -/
private structure IsTetraFrame (K : SimplicialComplex ℝ E) (φ : E → N) (s : Finset E)
    (b : AffineBasis (Fin 4) ℝ E3) (a : E3 →ᵃ[ℝ] E) (ψ : OpenPartialHomeomorph E3 N) : Prop where
  mem : s ∈ K.faces
  card_eq : s.card = 4
  injective : Injective a
  image_eq : a '' range b = s
  subset_source : convexHull ℝ (range b) ⊆ ψ.source
  eqOn : EqOn ψ (φ ∘ a) ψ.source
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ.symm ψ.target

namespace IsTetraFrame

/-- The hull goes onto the tetrahedron. -/
private theorem image_convexHull (hF : IsTetraFrame K φ s b a ψ) :
    a '' convexHull ℝ (range b) = convexHull ℝ (s : Set E) := by
  rw [a.image_convexHull, hF.image_eq]

/-- Points of the hull lie in the space of the complex. -/
private theorem mem_space (hF : IsTetraFrame K φ s b a ψ) {x : E3}
    (hx : x ∈ convexHull ℝ (range b)) :
    a x ∈ K.space :=
  K.convexHull_subset_space hF.mem (hF.image_convexHull ▸ mem_image_of_mem a hx)

/-- The chart carries the hull into the mesh. -/
private theorem image_subset (hF : IsTetraFrame K φ s b a ψ) :
    ψ '' convexHull ℝ (range b) ⊆ φ '' K.space := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨a x, hF.mem_space hx, (hF.eqOn (hF.subset_source hx)).symm⟩

/-- The chart carries the open tetrahedron into the inside of the mesh. -/
private theorem image_interior_subset (hF : IsTetraFrame K φ s b a ψ) :
    ψ '' interior (convexHull ℝ (range b)) ⊆ interior (φ '' K.space) :=
  interior_maximal ((image_mono interior_subset).trans hF.image_subset)
    (ψ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hF.subset_source))

/-- The open tetrahedron misses the faces that do not hold it. -/
private theorem disjoint_face_interior (hF : IsTetraFrame K φ s b a ψ) (hK : IsMesh K φ)
    {t : Finset E}
    (ht : t ∈ K.faces) (hst : ¬ s ⊆ t) :
    Disjoint (φ '' convexHull ℝ (t : Set E)) (ψ '' interior (convexHull ℝ (range b))) := by
  classical
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, hxy⟩
  have hxΔ := interior_subset hx
  obtain rfl : a x = y := hK.injOn (hF.mem_space hxΔ) (K.convexHull_subset_space ht hy)
    ((hF.eqOn (hF.subset_source hxΔ)).symm.trans hxy)
  obtain ⟨v, hvs, hvt⟩ := Finset.not_subset.1 hst
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hF.image_eq.superset (Finset.mem_coe.2 hvs)
  have hxi : a x ∈ a '' convexHull ℝ (range b ∩ a ⁻¹' t) := by
    rw [a.image_convexHull, image_inter_preimage, hF.image_eq, inter_comm]
    exact K.inter_subset_convexHull ht hF.mem
      ⟨hy, hF.image_convexHull ▸ mem_image_of_mem a hxΔ⟩
  obtain ⟨x', hx', he⟩ := hxi
  obtain rfl := hF.injective he
  have h0 : b.coord i x' = 0 := by
    refine (convexHull_min (fun z hz => ?_)
      ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i))) hx'
    obtain ⟨⟨c, rfl⟩, hzt⟩ := hz
    show b.coord i (b c) = 0
    exact b.coord_apply_ne fun h => hvt (h ▸ hzt)
  have := ((mem_interior_convexHull_iff_baryHeight_pos b x').1 hx).2
  rw [baryHeight, Finset.prod_eq_zero (Finset.mem_univ i) h0] at this
  exact lt_irrefl _ this

/-- A smooth function read in the chart agrees near the hull with a smooth function of space,
which is regular on it and, when the function is transverse to the mesh, transverse to the faces
of the hull. -/
private theorem exists_contDiff [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ N]
    (hF : IsTetraFrame K φ s b a ψ) (hK : IsMesh K φ) {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ H : E3 → ℝ, ContDiff ℝ ∞ H ∧ H =ᶠ[𝓝ˢ (convexHull ℝ (range b))] f ∘ ψ ∧
      (∀ x ∈ convexHull ℝ (range b), H x = 0 → fderiv ℝ H x ≠ 0) ∧
      (IsTransverseTo K (f ∘ φ) → ∀ u : Finset E3, (u : Set E3) ⊆ range b →
        ∀ y ∈ convexHull ℝ (u : Set E3), H y = 0 →
          ∃ v ∈ vectorSpan ℝ (u : Set E3), fderiv ℝ H y v ≠ 0) := by
  classical
  obtain ⟨F, hFs, hFe⟩ := (hK.isSmoothNear hf).exists_contDiff hK.finite
  let L : E3 →L[ℝ] E := a.linear.toContinuousLinearMap
  have hadec : (a : E3 → E) = fun x => L x + a 0 := a.decomp
  have had : ContDiff ℝ ∞ a := hadec ▸ L.contDiff.add contDiff_const
  have hdaff : ∀ x, HasFDerivAt a L x := fun x => hadec ▸ L.hasFDerivAt.add_const (a 0)
  have heq : F ∘ a =ᶠ[𝓝ˢ (convexHull ℝ (range b))] f ∘ ψ := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    filter_upwards [had.continuous.continuousAt.eventually
      (hFe.filter_mono (nhds_le_nhdsSet (hF.mem_space hx))),
      ψ.open_source.eventually_mem (hF.subset_source hx)] with y hy hys
    exact hy.trans (congrArg f (hF.eqOn hys).symm)
  refine ⟨F ∘ a, hFs.comp had, heq, fun x hx h0 hd => ?_, fun hT u hu y hy h0 => ?_⟩
  · have hxs := hF.subset_source hx
    refine hreg (ψ x) ((heq.self_of_nhdsSet hx).symm.trans h0) ?_
    have hev := heq.filter_mono (nhds_le_nhdsSet hx)
    have h1 := ((hev.hasFDerivAt_iff.1 ((hFs.comp had).differentiable (by simp)
      x).hasFDerivAt).hasMFDerivAt)
    have h2 := ((hF.contMDiffOn_symm.contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hxs))).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hd, ← ψ.left_inv hxs] at h1
    have h3 := (h1.comp (ψ x) h2).congr_of_eventuallyEq
      (eventually_of_mem (ψ.open_target.mem_nhds (ψ.map_source hxs)) fun z hz =>
        (congrArg f (ψ.right_inv hz)).symm)
    rw [h3.mfderiv]
    exact ContinuousLinearMap.zero_comp _
  · have hne : u.Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨y, hy⟩
    have hsub : u.image a ⊆ s := by
      rw [← Finset.coe_subset, Finset.coe_image, ← hF.image_eq]
      exact image_mono hu
    have hyu : a y ∈ convexHull ℝ (↑(u.image a) : Set E) := by
      rw [Finset.coe_image, ← a.image_convexHull]
      exact mem_image_of_mem a hy
    obtain ⟨v, hv, hv'⟩ := (hT.congr hFe) (u.image a)
      (K.down_closed hF.mem hsub (hne.image a)) (a y) hyu h0
    rw [Finset.coe_image, ← AffineMap.map_vectorSpan] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨w, hw, ?_⟩
    rw [((hFs.differentiable (by simp) (a y)).hasFDerivAt.comp y (hdaff y)).fderiv]
    exact hv'

end IsTetraFrame

/-- A swap with slab inside the mesh and off its triangles keeps nested stages meshed. -/
theorem IsNestedStages.isMeshed_update_swap [T2Space N] [IsManifold (𝓡 3) ∞ N]
    [FiniteDimensional ℝ E]
    (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) {j : ℕ} {σ τ σ' : ℝ}
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} {f' : N → ℝ} {R : Set N}
    (hj : j ≤ n) (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ)
    (hS : IsDiscSwap O (fun x => σ * h j x) e τ σ' f' R)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space)
    (hslab : e '' slab τ ⊆ interior (φ '' K.space))
    (hfaces : ∀ t ∈ K.faces, t.card ≤ 3 →
      Disjoint (φ '' convexHull ℝ (t : Set E)) (e '' slab τ)) :
    IsMeshed K φ (update h j fun x => σ * f' x) n := by
  have h₀ : IsMeshed K φ (fun _ => h j) 0 :=
    ⟨hm.isMesh, hc.subset_interior hm hj, fun i hi => absurd (Finset.mem_Icc.1 hi) (by omega)⟩
  have h₁ := (h₀.update_swap (hc.single hj) (le_refl 0) hσ hτ hS hKB hslab hfaces).zero_subset
  simp only [update_self] at h₁
  refine ⟨hm.isMesh, ?_, fun i hi => ?_⟩
  · rcases eq_or_ne 0 j with rfl | h0
    · rwa [update_self]
    · rw [update_of_ne h0]
      exact hm.zero_subset
  · rcases eq_or_ne i j with rfl | hij
    · rw [update_self]
      exact hS.isTransverseTo hm.isMesh (hc.isCompactSide i hj).contMDiff (hm.isTransverseTo i hi)
        hσ hτ hfaces
    · rw [update_of_ne hij]
      exact hm.isTransverseTo i hi

/-- The weight of nested stages is not raised by a swap off the edges. -/
theorem IsNestedStages.stageWeight_update_swap_le [T2Space N] [FiniteDimensional ℝ E]
    (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) {j : ℕ} {σ τ σ' : ℝ}
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} {f' : N → ℝ} {R : Set N}
    (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ) (hS : IsDiscSwap O (fun x => σ * h j x) e τ σ' f' R)
    (hfaces : ∀ t ∈ K.faces, t.card = 2 →
      Disjoint (φ '' convexHull ℝ (t : Set E)) (e '' slab τ)) :
    stageWeight K (fun i => update h j (fun x => σ * f' x) i ∘ φ) n ≤
      stageWeight K (fun i => h i ∘ φ) n := by
  classical
  refine Finset.sum_le_sum fun i hi => ?_
  rcases eq_or_ne i j with rfl | hij
  swap
  · simp only [update_of_ne hij, le_refl]
  simp only [update_self]
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ncard_le_ncard ?_ (((hm.finite.subset (sep_subset _ fun t => t.card = 2)).biUnion
    fun t ht => (hm.isTransverseTo i hi).finite_edge
      (hc.isSmoothNear hm (Finset.mem_Icc.1 hi).2) ht.1 ht.2).subset ?_)
  · rintro x ⟨hx, t, ht, hcard, hxt⟩
    obtain ⟨hf0, -⟩ := hS.eventually_pos_iff hτ ((mul_eq_zero.1 hx).resolve_left hσ0)
      (disjoint_left.1 (hfaces t ht hcard) (mem_image_of_mem φ hxt))
    exact ⟨(mul_eq_zero.1 hf0).resolve_left hσ0, t, ht, hcard, hxt⟩
  · rintro x ⟨hx, t, ht, hcard, hxt⟩
    exact mem_biUnion (show t ∈ {t ∈ K.faces | t.card = 2} from ⟨ht, hcard⟩) ⟨hx, hxt⟩

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [FiniteDimensional ℝ E]

/-- The tubes near the boundary of one tetrahedron are cut off one after another. -/
private theorem exists_discs_of_shellParts (hB : SpheresBoundBalls O) (hKO : φ '' K.space ⊆ O)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space)
    (hF : IsTetraFrame K φ s b a ψ) {ε : ℝ} {X : Fin (n + 1) → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Finite (ConnectedComponents (X i))] (G : ∀ i, X i × Icc (0 : ℝ) ε → E3)
    (hG : ∀ i, IsEmbedding (G i)) (hht : ∀ i q, baryHeight b (G i q) = q.2) {h₀ : ℕ → E3 → ℝ}
    (hd₀ : ∀ i ≤ n, ContDiff ℝ ∞ (h₀ i))
    (hreg₀ : ∀ i ≤ n, ∀ x ∈ convexHull ℝ (range b), h₀ i x = 0 → fderiv ℝ (h₀ i) x ≠ 0)
    (hker : ∀ i ≤ n, ∀ x ∈ convexHull ℝ (range b), h₀ i x = 0 → 0 < baryHeight b x →
      baryHeight b x ≤ ε → ∃ v, fderiv ℝ (h₀ i) x v = 0 ∧ fderiv ℝ (baryHeight b) x v ≠ 0)
    (M : ℕ) : ∀ (h : ℕ → N → ℝ) (lo hi : ℝ)
      (A : ∀ i, Set (ConnectedComponents (X i))), ∑ i, (A i).ncard = M →
      IsNestedStages O h n → IsMeshed K φ h n → IsTransverseTo K (h 0 ∘ φ) → 0 < lo → lo < hi →
      hi ≤ ε → (∀ i : Fin (n + 1), IsShellPart b (G i) (fun x => h i (ψ x)) (h₀ i) lo hi (A i)) →
      ∃ h2, IsNestedStages O h2 n ∧
        (∀ k < n, EdgesCarried h2 k → EdgesCarried h k) ∧ IsMeshed K φ h2 n ∧ IsTransverseTo K (h2 0 ∘ φ) ∧
        stageWeight K (fun i => h2 i ∘ φ) n ≤ stageWeight K (fun i => h i ∘ φ) n ∧
        (∀ t ∈ K.faces, t.card = 4 → t ≠ s → ∀ i ≤ n,
          IsClopenPart ({x | h2 i (φ x) = 0} ∩ convexHull ℝ (t : Set E))
            ({x | h i (φ x) = 0} ∩ convexHull ℝ (t : Set E))) ∧
        ∀ i ≤ n, AreDiscs (frontier (convexHull ℝ (range b)))
          ({x | h2 i (ψ x) = 0} ∩ convexHull ℝ (range b)) := by
  classical
  induction M using Nat.strong_induction_on with
  | _ M ih => ?_
  intro h lo hi A hM hc hm h0 hlo hlohi hhi hp
  set Δ := convexHull ℝ (range b)
  have hΔc : IsCompact Δ := (finite_range b).isCompact_convexHull (𝕜 := ℝ)
  have hclosed : ∀ i ≤ n, ∀ t ∈ K.faces,
      IsClosed ({x | h i (φ x) = 0} ∩ convexHull ℝ (t : Set E)) := fun i hi' t ht => by
    rw [inter_comm]
    exact (hm.isMesh.isSmoothComplex.continuousOn.mono
      (K.convexHull_subset_space ht)).preimage_isClosed_of_isClosed
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      (hc.isCompactSide i hi').isCompact_zeros.isClosed
  by_cases hA : ∀ i, A i = ∅
  · -- no tube is left, so nothing is above the discs
    refine ⟨h, hc, fun _ _ h => h, hm, h0, le_rfl, fun t ht _ _ i hi' => .refl (hclosed i hi' t ht),
      fun i hi' => ?_⟩
    obtain ⟨D, -, hDlo, hD, -, heq⟩ := (hp ⟨i, Nat.lt_succ_of_le hi'⟩).exists_discs
    have hempty : tube (G ⟨i, Nat.lt_succ_of_le hi'⟩) (A ⟨i, Nat.lt_succ_of_le hi'⟩) hi = ∅ :=
      eq_empty_of_forall_notMem fun y ⟨q, hq, _⟩ => by
        have := hq.1
        rw [hA] at this
        exact this
    rw [hempty, union_empty] at heq
    suffices hall : {x | h i (ψ x) = 0} ∩ Δ = D by rwa [hall]
    refine Subset.antisymm (fun x hx => ?_) fun x hx => (heq.symm.subset hx).1
    by_contra hxD
    have hxhi : hi < baryHeight b x := not_le.1 fun hle => hxD (heq.subset ⟨hx, hle⟩)
    set U := interior Δ ∩ {y | hi < baryHeight b y}
    set C := Δ ∩ {y | hi ≤ baryHeight b y}
    have hUs : U ⊆ ψ.source := fun y hy => hF.subset_source (interior_subset hy.1)
    have hCs : C ⊆ ψ.source := fun y hy => hF.subset_source hy.1
    have hC : IsClosed (ψ '' C) := ((hΔc.inter_right
      (isClosed_le continuous_const (continuous_baryHeight b))).image_of_continuousOn
        (ψ.continuousOn.mono hCs)).isClosed
    have hcov : connectedComponentIn {y | h i y = 0} (ψ x) ⊆ ψ '' U ∪ (ψ '' C)ᶜ := fun z hz => by
      refine (em (z ∈ ψ '' C)).imp (fun hzC => ?_) id
      obtain ⟨y, hyC, rfl⟩ := hzC
      have hy0 : h i (ψ y) = 0 := connectedComponentIn_subset {y | h i y = 0} (ψ x) hz
      have hlt : hi < baryHeight b y := by
        refine (show hi ≤ baryHeight b y from hyC.2).lt_of_ne fun he => ?_
        linarith [hDlo y (heq.subset ⟨⟨hy0, hyC.1⟩, he.ge⟩)]
      exact mem_image_of_mem ψ
        ⟨(mem_interior_convexHull_iff_baryHeight_pos b y).2 ⟨hyC.1, by linarith⟩, hlt⟩
    have hsub : connectedComponentIn {y | h i y = 0} (ψ x) ⊆ ψ '' U :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (ψ.isOpen_image_of_subset_source
          (isOpen_interior.inter (isOpen_lt continuous_const (continuous_baryHeight b))) hUs)
        hC.isOpen_compl (disjoint_left.2 fun z hz hz' => by
          obtain ⟨y, hy, rfl⟩ := hz
          exact hz' ⟨y, ⟨interior_subset hy.1,
            (le_of_lt (show hi < baryHeight b y from hy.2) : hi ≤ baryHeight b y)⟩, rfl⟩)
        hcov ⟨ψ x, mem_connectedComponentIn hx.1, mem_image_of_mem ψ
          ⟨(mem_interior_convexHull_iff_baryHeight_pos b x).2 ⟨hx.2, by linarith⟩, hxhi⟩⟩
    exact hc.not_component_subset_cell hi' hx.1 (e := ψ) (C := Δ) hΔc (convex_convexHull ℝ _)
      (ψ.continuousOn.mono hF.subset_source) (ψ.injOn.mono hF.subset_source)
      (fun y hy => hKO (hF.image_subset (mem_image_of_mem ψ hy))) (hsub.trans (image_mono
        fun y hy => interior_subset hy.1))
  -- the next circle
  push Not at hA
  obtain ⟨i₀, c₀, hc₀⟩ := hA
  obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe c₀
  set m := (lo + hi) / 2 with hmdef
  have hm0 : 0 < m := by linarith
  have hfin : ∀ {i : ℕ}, i ∈ Finset.range (n + 1) → i < n + 1 := Finset.mem_range.1
  have hle : ∀ {i : ℕ}, i ∈ Finset.range (n + 1) → i ≤ n := fun hi' =>
    Nat.le_of_lt_succ (hfin hi')
  choose! H hH hHe hHreg _hHT using fun i (hi' : i ≤ n) => hF.exists_contDiff hm.isMesh
    (hc.isCompactSide i hi').contMDiff (hc.isCompactSide i hi').regular
  have hHval : ∀ i ≤ n, ∀ x ∈ Δ, H i x = h i (ψ x) := fun i hi' x hx =>
    (hHe i hi').self_of_nhdsSet hx
  have htr : ∀ i ∈ Finset.range (n + 1), ∀ x ∈ Δ, H i x = 0 → baryHeight b x = m →
      ∃ v, fderiv ℝ (H i) x v = 0 ∧ fderiv ℝ (baryHeight b) x v ≠ 0 := by
    intro i hi' x hxΔ hx0' hxm
    have hx0 : h i (ψ x) = 0 := (hHval i (hle hi') x hxΔ).symm.trans hx0'
    obtain ⟨D, -, hDlo, -, -, heq⟩ := (hp ⟨i, hfin hi'⟩).exists_discs
    have hxt : x ∈ tube (G ⟨i, hfin hi'⟩) (A ⟨i, hfin hi'⟩) hi := by
      rcases heq.subset ⟨⟨hx0, hxΔ⟩, show baryHeight b x ≤ hi by linarith⟩ with h | h
      · linarith [hDlo x h]
      · exact h
    have hev := (hp ⟨i, hfin hi'⟩).eventually_sign x hxt (by linarith)
    have hx₀ : h₀ i x = 0 := hev.self_of_nhds.2.1 hx0
    obtain ⟨v, hv, hv'⟩ := hker i (hle hi') x hxΔ hx₀ (by linarith) (by linarith)
    refine ⟨v, by_contra fun hne => ?_, hv'⟩
    refine fderiv_apply_ne_zero_of_eventually_pos ((hH i (hle hi')).differentiable (by simp) x)
      ((hd₀ i (hle hi')).differentiable (by simp) x) hx0' hx₀ (hreg₀ i (hle hi') x hxΔ hx₀)
      ?_ hne hv
    filter_upwards [hev, (hHe i (hle hi')).filter_mono (nhds_le_nhdsSet hxΔ)] with y hy hy'
    exact fun hp => hy.1.1 (show 0 < h i (ψ y) by rwa [hy'] at hp)
  obtain ⟨j, hj, σ, hσ, e, he, hheight, hint, hothers⟩ := exists_levelChart b
    (I := Finset.range (n + 1)) (h := H) (fun i hi' => hH i (hle hi'))
    (fun i hi' => hHreg i (hle hi'))
    (fun i hi' k hk hik x hxΔ hx0 hxk => by
      rw [hHval i (hle (Finset.mem_coe.1 hi')) x hxΔ] at hx0
      rw [hHval k (hle (Finset.mem_coe.1 hk)) x hxΔ] at hxk
      exact hik (hc.index_eq (hle (Finset.mem_coe.1 hi')) (hle (Finset.mem_coe.1 hk)) hx0 hxk))
    hm0 htr (by
      obtain ⟨D, -, -, -, -, heq⟩ := (hp i₀).exists_discs
      have hmI : m ∈ Icc (0 : ℝ) ε := ⟨hm0.le, by linarith⟩
      refine ⟨i₀, Finset.mem_range.2 i₀.2, G i₀ (x₀, ⟨m, hmI⟩), ?_⟩
      obtain ⟨⟨h1, h2⟩, -⟩ := heq.symm.subset
        (.inr ⟨(x₀, ⟨m, hmI⟩), ⟨hc₀, show m ≤ hi by linarith⟩, rfl⟩)
      exact ⟨h2, (hHval i₀ (Nat.le_of_lt_succ i₀.2) _ h2).trans h1, hht i₀ _⟩)
  have hjn : j ≤ n := hle hj
  obtain ⟨τ₀, hτ₀, hslab⟩ := exists_slab_subset e.open_source he.disc_subset
  set τ := min (τ₀ / 2) ((hi - lo) / 8)
  have hτ : 0 < τ := lt_min (half_pos hτ₀) (by linarith)
  have hτle : τ ≤ τ₀ / 2 ∧ τ ≤ (hi - lo) / 8 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hsrc : slab (2 * τ) ⊆ e.source := hslab _ (by linarith [hτle.1])
  have hslab' : e '' slab τ ⊆ interior Δ := by
    rintro _ ⟨p, hp', rfl⟩
    exact hint (e.map_source (hslab τ (by linarith [hτle.1]) hp'))
  have hesrc : e.target ⊆ ψ.source := fun y hy => hF.subset_source (interior_subset (hint hy))
  have hhe : ∀ y ∈ e.target, σ * H j y = σ * h j (ψ y) := fun y hy =>
    congrArg (σ * ·) (hHval j hjn y (interior_subset (hint hy)))
  have heN : IsMeridianChart (fun x => σ * h j x) (e.trans ψ) :=
    he.trans hF.contMDiffOn hF.contMDiffOn_symm hesrc hhe
  have he' : IsMeridianChart (fun x => σ * h j (ψ x)) e :=
    ⟨he.contMDiffOn, he.contMDiffOn_symm, he.disc_subset,
      fun p hp' => (iff_of_eq (congrArg (0 < ·) (hhe _ (e.map_source hp')).symm)).trans
        (he.pos_iff p hp'),
      fun p hp' => (iff_of_eq (congrArg (· = 0) (hhe _ (e.map_source hp')).symm)).trans
        (he.eq_zero_iff p hp')⟩
  have htarget : (e.trans ψ).target ⊆ ψ '' e.target := fun z hz =>
    ⟨ψ.symm z, hz.2, ψ.right_inv hz.1⟩
  have hslabN : slab (2 * τ) ⊆ (e.trans ψ).source := fun p hp' =>
    ⟨hsrc hp', hesrc (e.map_source (hsrc hp'))⟩
  have hslabI : (e.trans ψ) '' slab τ ⊆ ψ '' interior Δ := by
    rintro _ ⟨p, hp', rfl⟩
    exact mem_image_of_mem ψ (hslab' (mem_image_of_mem e hp'))
  obtain ⟨σ', f', R, hS, hc', hcar'⟩ := hc.exists_swap hB hjn hσ heN hτ hslabN
    (htarget.trans ((image_mono (hint.trans interior_subset)).trans (hF.image_subset.trans hKO)))
    fun i hi' hij => disjoint_left.2 fun z hz hz0 => by
      obtain ⟨y, hy, rfl⟩ := htarget hz
      exact disjoint_left.1 (hothers i (Finset.mem_range_succ_iff.2 hi') hij) hy
        ((hHval i hi' y (interior_subset (hint hy))).trans hz0)
  set h' := update h j fun x => σ * f' x
  have hdisjface : ∀ t ∈ K.faces, ¬ s ⊆ t →
      Disjoint (φ '' convexHull ℝ (t : Set E)) ((e.trans ψ) '' slab τ) :=
    fun t ht hst => (hF.disjoint_face_interior hm.isMesh ht hst).mono_right hslabI
  have hfaces : ∀ t ∈ K.faces, t.card ≤ 3 →
      Disjoint (φ '' convexHull ℝ (t : Set E)) ((e.trans ψ) '' slab τ) :=
    fun t ht h3 => hdisjface t ht fun hst => by
      have := Finset.card_le_card hst
      have := hF.card_eq
      omega
  have hm' : IsMeshed K φ h' n := hc.isMeshed_update_swap hm hjn hσ hτ hS hKB
    (hslabI.trans hF.image_interior_subset) hfaces
  have h0' : IsTransverseTo K (h' 0 ∘ φ) := by
    rcases eq_or_ne 0 j with rfl | hne
    · rw [show h' 0 = fun x => σ * f' x from update_self _ _ _]
      exact hS.isTransverseTo hm.isMesh (hc.isCompactSide 0 hjn).contMDiff h0 hσ hτ hfaces
    · rw [show h' 0 = h 0 from update_of_ne hne _ _]
      exact h0
  have hw : stageWeight K (fun i => h' i ∘ φ) n ≤ stageWeight K (fun i => h i ∘ φ) n :=
    hc.stageWeight_update_swap_le hm hσ hτ hS fun t ht h2 => hfaces t ht (by omega)
  -- one tube fewer
  let J : Fin (n + 1) := ⟨j, hfin hj⟩
  obtain ⟨lo', hi', A', h₁, h₂, h₃, h₄, hA', hp'⟩ := (hp J).exists_cut (hG J) (hht J) hlo hhi hσ he'
    hheight hint hτ hsrc (by linarith [hτle.2]) (by linarith [hτle.2]) hF.subset_source
    (F := h j) EventuallyEq.rfl hS
  have hlt : ∑ i, (update A J A' i).ncard < M := by
    rw [← hM]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨J, Finset.mem_univ _, ?_⟩
    · rcases eq_or_ne i J with rfl | hne
      · rw [update_self]
        exact ncard_le_ncard hA'.1 (toFinite _)
      · rw [update_of_ne hne]
    · rw [update_self]
      exact ncard_lt_ncard hA' (toFinite _)
  obtain ⟨h2, hc2, hcar2, hm2, h02, hw2, hcl, hdiscs⟩ := ih _ hlt h' lo' hi' (update A J A') rfl
    hc' hm' h0' (hlo.trans_le h₁) h₂ (h₃.trans hhi) fun i => by
      rcases eq_or_ne i J with rfl | hne
      · rw [update_self, show h' ((J : ℕ)) = fun x => σ * f' x from update_self _ _ _]
        exact hp'
      · rw [update_of_ne hne, show h' (i : ℕ) = h i from update_of_ne (Fin.val_ne_of_ne hne) _ _]
        exact (hp i).mono (hht i) h₁ h₃ h₄
  refine ⟨h2, hc2, fun k hk h2k => hcar' k hk (hcar2 k hk h2k), hm2, h02, hw2.trans hw,
    fun t ht ht4 hts i hi'' => ?_, hdiscs⟩
  refine (hcl t ht ht4 hts i hi'').trans ?_
  rcases eq_or_ne i j with rfl | hne
  swap
  · rw [show h' i = h i from update_of_ne hne _ _]
    exact .refl (hclosed i hi'' t ht)
  rw [show h' i = fun x => σ * f' x from update_self _ _ _]
  have hcont := hm.isMesh.isSmoothComplex.continuousOn
  have hoff : ∀ y, σ * f' (φ y) = 0 → y ∈ convexHull ℝ (t : Set E) → φ y ∉ R :=
      fun y hy hyt hyR => by
    have hst : ¬ s ⊆ t := fun hst =>
      hts (Finset.eq_of_subset_of_card_le hst (ht4.trans hF.card_eq.symm).le).symm
    obtain ⟨w, hw', hwe⟩ := hS.cap_eq.subset ⟨hyR, (mul_eq_zero.1 hy).resolve_left
      (by rcases hσ with rfl | rfl <;> norm_num)⟩
    refine disjoint_left.1 (hdisjface t ht hst) (mem_image_of_mem φ hyt) (hwe ▸ mem_image_of_mem _
      (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw') ?_))
    rcases hS.side_eq with h | h <;> simp [h]
  obtain ⟨U, hU, hKU, hφ⟩ := hm.isMesh.contMDiffOn
  refine ⟨fun y hy => ⟨(hS.sign_iff hσ (hoff y hy.1 hy.2)).2.1 hy.1, hy.2⟩, ?_, fun y hy => ?_⟩
  · rw [inter_comm]
    exact (hcont.mono (K.convexHull_subset_space ht)).preimage_isClosed_of_isClosed
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      (isClosed_eq (continuous_const.mul hS.contMDiff.continuous) continuous_const)
  filter_upwards [(hφ.continuousOn.continuousAt (hU.mem_nhds (hKU
    (K.convexHull_subset_space ht hy.2)))).eventually
    (hS.isCompact.isClosed.isOpen_compl.eventually_mem (hoff y hy.1 hy.2))] with z hz hz0
  exact ⟨(hS.sign_iff hσ hz).2.2 hz0.1, hz0.2⟩

/-- A chain can be changed so that the pieces in one tetrahedron are discs, the others keeping
clopen parts of theirs. -/
theorem IsNestedStages.exists_discs_in_tetrahedron (hB : SpheresBoundBalls O)
    (hc : IsNestedStages O h n) (hKO : φ '' K.space ⊆ O)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space)
    (hm : IsMeshed K φ h n) (h0 : IsTransverseTo K (h 0 ∘ φ)) (hs : s ∈ K.faces) (h4 : s.card = 4) :
    ∃ h2, IsNestedStages O h2 n ∧
        (∀ k < n, EdgesCarried h2 k → EdgesCarried h k) ∧ IsMeshed K φ h2 n ∧ IsTransverseTo K (h2 0 ∘ φ) ∧
      stageWeight K (fun i => h2 i ∘ φ) n ≤ stageWeight K (fun i => h i ∘ φ) n ∧
      (∀ t ∈ K.faces, t.card = 4 → t ≠ s → ∀ i ≤ n,
        IsClopenPart ({x | h2 i (φ x) = 0} ∩ convexHull ℝ (t : Set E))
          ({x | h i (φ x) = 0} ∩ convexHull ℝ (t : Set E))) ∧
      ∀ i ≤ n, AreDiscs {x | ∃ v ∈ s, x ∈ convexHull ℝ ((s : Set E) \ {v})}
        ({x | h2 i (φ x) = 0} ∩ convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨T, a, Ψ, hT, hT4, ha, haT, hTs, hΨa⟩ := hm.isMesh.exists_tetraChart hs h4
  let k : Fin 4 ≃ T := (T.equivFinOfCardEq hT4).symm
  have hk : AffineIndependent ℝ fun i => (k i : E3) := hT.comp_embedding k.toEmbedding
  let b : AffineBasis (Fin 4) ℝ E3 := ⟨fun i => k i, hk,
    hk.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩
  have hbT : range b = (T : Set E3) := by
    show range (Subtype.val ∘ k) = _
    rw [range_comp, k.range_eq_univ, image_univ, Subtype.range_coe]
  set ψ := Ψ.toOpenPartialHomeomorph
  have hF : IsTetraFrame K φ s b a ψ :=
    ⟨hs, h4, ha, hbT ▸ haT, hbT ▸ hTs, hΨa, Ψ.contMDiffOn_toFun, Ψ.contMDiffOn_invFun⟩
  set Δ := convexHull ℝ (range b)
  choose! H hH hHe hHreg hHT using fun i (hi : i ≤ n) => hF.exists_contDiff hm.isMesh
    (hc.isCompactSide i hi).contMDiff (hc.isCompactSide i hi).regular
  have hHval : ∀ i ≤ n, {x | H i x = 0} ∩ Δ = {x | h i (ψ x) = 0} ∩ Δ := fun i hi =>
    Set.ext fun x => and_congr_left fun hx =>
      iff_of_eq (congrArg (· = 0) ((hHe i hi).self_of_nhdsSet hx))
  obtain ⟨ε, hε, hker, hGex⟩ := exists_shell b hH fun i hi => hHT i hi <| by
    rcases eq_or_ne i 0 with rfl | hne
    · exact h0
    · exact hm.isTransverseTo i (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hne, hi⟩)
  choose G hG hGr hht hGe using hGex
  have hn : ∀ i : Fin (n + 1), (i : ℕ) ≤ n := fun i => Nat.le_of_lt_succ i.2
  let X : Fin (n + 1) → Type := fun i => {x : E3 //
    x ∈ {x | H (i : ℕ) x = 0} ∩ Δ ∧ baryHeight b x = ε}
  let G' : ∀ i, X i × Icc (0 : ℝ) ε → E3 := fun i => G i (hn i)
  have : ∀ i, CompactSpace (X i) := fun i => isCompact_iff_compactSpace.1 <|
    (((finite_range b).isCompact_convexHull (𝕜 := ℝ)).inter_left
      (isClosed_eq (hH i (hn i)).continuous continuous_const)).inter_right
      (isClosed_eq (continuous_baryHeight b) continuous_const)
  have : ∀ i, Finite (ConnectedComponents (X i)) := fun i => by
    have hside := hc.isCompactSide i (hn i)
    have := (isTopologicalManifoldWithBoundary_zeros hside.contMDiff hside.regular
      hside.isCompact_zeros).locallyPathConnectedSpace
    let ι : X i × Ioo (0 : ℝ) ε → X i × Icc (0 : ℝ) ε := Prod.map id (inclusion Ioo_subset_Icc_self)
    have hmemG : ∀ q, G' i q ∈ {x | h (i : ℕ) (ψ x) = 0} ∩ Δ := fun q =>
      (hHval i (hn i)).subset ((hGr i (hn i)).subset (mem_range_self q)).1
    let k : X i × Ioo (0 : ℝ) ε → {x | h (i : ℕ) x = 0} := fun q =>
      ⟨ψ (G' i (ι q)), (hmemG (ι q)).1⟩
    refine finite_connectedComponents hε (k := k) ⟨?_, ?_⟩
    · exact (((ψ.isOpenEmbedding_restrict.isEmbedding.comp
        (((hG i (hn i)).comp (IsEmbedding.id.prodMap
          (IsEmbedding.inclusion Ioo_subset_Icc_self))).codRestrict _ fun q =>
            hF.subset_source (hmemG (ι q)).2)).codRestrict _ fun q => (hmemG (ι q)).1))
    · have hrange : range k = Subtype.val ⁻¹'
          (ψ '' (interior Δ ∩ {x | baryHeight b x < ε})) := by
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨q, hq⟩
          obtain rfl : ψ (G' i (ι q)) = y := congrArg Subtype.val hq
          have hh : baryHeight b (G' i (ι q)) = q.2 := hht i (hn i) (ι q)
          exact mem_image_of_mem ψ ⟨(mem_interior_convexHull_iff_baryHeight_pos b _).2
            ⟨(hmemG (ι q)).2, hh ▸ q.2.2.1⟩,
              show baryHeight b (G' i (ι q)) < ε from hh ▸ q.2.2.2⟩
        · rintro ⟨x, ⟨hint, hlt⟩, rfl⟩
          obtain ⟨hΔ, hpos⟩ := (mem_interior_convexHull_iff_baryHeight_pos b x).1 hint
          obtain ⟨q, hq⟩ := (hGr i (hn i)).superset
            ⟨(hHval i (hn i)).superset ⟨hy, hΔ⟩, le_of_lt (show baryHeight b x < ε from hlt)⟩
          have hq2 : (q.2 : ℝ) = baryHeight b x := by rw [← hht i (hn i) q, hq]
          exact ⟨(q.1, ⟨q.2, hq2 ▸ hpos, hq2 ▸ hlt⟩), Subtype.ext (congrArg ψ hq)⟩
      rw [hrange]
      exact (ψ.isOpen_image_of_subset_source (isOpen_interior.inter
        (isOpen_lt (continuous_baryHeight b) continuous_const)) fun x hx =>
          hF.subset_source (interior_subset hx.1)).preimage continuous_subtype_val
  obtain ⟨h2, hc2, hcar2, hm2, h02, hw, hcl, hd⟩ := exists_discs_of_shellParts (h₀ := H) hB hKO hKB hF
    G' (fun i => hG i (hn i)) (fun i => hht i (hn i)) hH hHreg
    (fun i hi x hxΔ hx => hker i hi x ⟨hx, hxΔ⟩) _ h (ε / 2) ε (fun _ => univ) rfl hc hm
    h0 (half_pos hε) (half_lt_self hε) le_rfl fun i => by
      refine ⟨⟨∅, isClosed_empty, fun x hx => hx.elim, fun x hx => hx.elim, empty_disjoint _, ?_⟩,
        fun x hx _ => ?_⟩
      · rw [empty_union, tube, ← hHval i (hn i), ← hGr i (hn i), ← image_univ]
        exact congrArg (G' i '' ·) (Set.ext fun q => iff_of_true trivial ⟨mem_univ _, q.2.2.2⟩)
      · obtain ⟨q, -, rfl⟩ := hx
        filter_upwards [(hHe i (hn i)).filter_mono (nhds_le_nhdsSet
          ((hGr i (hn i)).subset (mem_range_self q)).1.2)] with y hy
        exact ⟨iff_of_eq (congrArg (0 < ·) hy.symm), iff_of_eq (congrArg (· = 0) hy.symm)⟩
  refine ⟨h2, hc2, hcar2, hm2, h02, hw, hcl, fun i hi => ?_⟩
  have hae : IsEmbedding a := by
    rw [a.decomp, show (a.linear : E3 → E) + (fun _ => a 0) = (Homeomorph.addRight (a 0)) ∘ a.linear
      from funext fun _ => rfl]
    exact (Homeomorph.addRight (a 0)).isEmbedding.comp (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 (a.linear_injective_iff.2 ha))).isEmbedding
  have hrim : a '' frontier Δ = {x | ∃ v ∈ s, x ∈ convexHull ℝ ((s : Set E) \ {v})} := by
    have himg : ∀ w, a '' convexHull ℝ ((T : Set E3) \ {w}) =
        convexHull ℝ ((s : Set E) \ {a w}) := fun w => by
      rw [a.image_convexHull, image_sdiff ha, image_singleton, haT]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [show Δ = convexHull ℝ (T : Set E3) from congrArg (fun A => convexHull ℝ A) hbT,
        mem_frontier_convexHull_iff hT hT4] at hz
      obtain ⟨w, hw, hz⟩ := hz
      exact ⟨a w, Finset.mem_coe.1 (haT ▸ mem_image_of_mem a (Finset.mem_coe.2 hw)),
        himg w ▸ mem_image_of_mem a hz⟩
    · rintro ⟨v, hv, hx⟩
      obtain ⟨w, hw, rfl⟩ := haT.superset (Finset.mem_coe.2 hv)
      obtain ⟨z, hz, rfl⟩ := (himg w).superset hx
      refine mem_image_of_mem a ?_
      rw [show Δ = convexHull ℝ (T : Set E3) from congrArg (fun A => convexHull ℝ A) hbT,
        mem_frontier_convexHull_iff hT hT4]
      exact ⟨w, Finset.mem_coe.1 hw, hz⟩
  have hA : a '' ({x | h2 i (ψ x) = 0} ∩ Δ) = {x | h2 i (φ x) = 0} ∩ convexHull ℝ (s : Set E) := by
    rw [show {x | h2 i (ψ x) = 0} ∩ Δ = a ⁻¹' {x | h2 i (φ x) = 0} ∩ Δ from Set.ext fun x =>
      and_congr_left fun hx => iff_of_eq (congrArg (fun y => h2 i y = 0)
        (hF.eqOn (hF.subset_source hx))), image_preimage_inter, hF.image_convexHull]
  rw [← hrim, ← hA]
  exact (hd i hi).image hae

/-- A meshed chain can be changed, without raising the weight, into one whose pieces in all
tetrahedra are discs, when the mesh has no holes in the open set. -/
theorem IsNestedStages.exists_hasDiscPieces (hO : IsOpen O) (hB : SpheresBoundBalls O)
    (hc : IsNestedStages O h n) (hKO : φ '' K.space ⊆ O)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space)
    (hm : IsMeshed K φ h n) :
    ∃ h2, IsNestedStages O h2 n ∧
        (∀ k < n, EdgesCarried h2 k → EdgesCarried h k) ∧ IsMeshed K φ h2 n ∧
      stageWeight K (fun i => h2 i ∘ φ) n ≤ stageWeight K (fun i => h i ∘ φ) n ∧
      HasDiscPieces K (fun i => h2 i ∘ φ) n := by
  classical
  obtain ⟨Φ, hΦ, hΦ', hΦO, hm₁, h0₁, hw₁⟩ :=
    hc.exists_isMeshed hO hm.isMesh hKO hm.zero_subset
  set T := hm.finite.toFinset.filter fun t => t.card = 4
  suffices key : ∀ S ⊆ T, ∃ h2, IsNestedStages O h2 n ∧
        (∀ k < n, EdgesCarried h2 k → EdgesCarried h k) ∧ IsMeshed K φ h2 n ∧
      IsTransverseTo K (h2 0 ∘ φ) ∧
      stageWeight K (fun i => h2 i ∘ φ) n ≤ stageWeight K (fun i => h i ∘ φ) n ∧
      ∀ t ∈ S, ∀ i ≤ n, AreDiscs {x | ∃ v ∈ t, x ∈ convexHull ℝ ((t : Set E) \ {v})}
        ({x | h2 i (φ x) = 0} ∩ convexHull ℝ (t : Set E)) by
    obtain ⟨h2, hc2, hcar2, hm2, -, hw2, hd⟩ := key T subset_rfl
    refine ⟨h2, hc2, hcar2, hm2, hw2, fun j hj t ht h4 x hx => ?_⟩
    exact hd t (Finset.mem_filter.2 ⟨hm.finite.mem_toFinset.2 ht, h4⟩) j (Finset.mem_Icc.1 hj).2 x
      hx
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨_, hc.comp hΦ hΦ' hΦO,
      fun _ _ hk => hk.of_comp hΦ.continuous hΦ'.continuous, hm₁, h0₁,
      hw₁ fun j hj t ht _ x hx hx0 => hm.isTransverseTo j hj t ht x hx hx0,
      fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | insert s S hsS ih =>
    intro hsub
    obtain ⟨h1, hc1, hcar1, hm1, h01, hw1, hd1⟩ := ih fun t ht => hsub (Finset.mem_insert_of_mem ht)
    obtain ⟨hsK, h4⟩ := Finset.mem_filter.1 (hsub (Finset.mem_insert_self s S))
    rw [hm.finite.mem_toFinset] at hsK
    obtain ⟨h2, hc2, hcar2, hm2, h02, hw2, hcl, hd⟩ :=
      hc1.exists_discs_in_tetrahedron hB hKO hKB hm1 h01 hsK h4
    refine ⟨h2, hc2, fun k hk h2k => hcar1 k hk (hcar2 k hk h2k), hm2, h02, hw2.trans hw1, fun t ht i hi => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | htS
    · exact hd i hi
    · obtain ⟨htK, ht4⟩ := Finset.mem_filter.1 (hsub ht)
      exact (hd1 t htS i hi).of_isClopenPart
        (hcl t (hm.finite.mem_toFinset.1 htK) ht4 (fun h => hsS (h ▸ htS)) i hi)

end Canon.Chartwise
