/-
The innermost filled pinch between two crossing surfaces.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Transport
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Segment

/-!
# An innermost filling

If some segment of the second of two crossing surfaces has its paths between points of the first
homotopic into the first, then there is a filled pinch that meets the second surface in its paired
part alone.

## Main results

* `NormalSurfaces.TorusPosition.IsSegmentRegion.inter_subset_segment`
* `NormalSurfaces.TorusPosition.exists_innermost_filling`
* `NormalSurfaces.TorusPosition.exists_innermost_filling_ambient`
-/

noncomputable section

open Set Function Topology Filter Canon
open scoped Manifold ContDiff Topology.Homotopy unitInterval

namespace NormalSurfaces.TorusPosition

/-- A crossing surface meets the first in a set with empty interior there. -/
theorem mem_closure_sdiff_of_crossing {X : Type*} [TopologicalSpace X] {S T : Set X}
    (C : Crossing S T univ) {s : X} (hs : s ∈ S) : s ∈ closure (S \ T) := by
  by_cases hT : s ∈ T
  swap
  · exact subset_closure ⟨hs, hT⟩
  have hc : Continuous fun b : Ioo (-1 : ℝ) 1 =>
      C.tube (⟨s, ⟨hs, hT⟩, trivial⟩, ⟨0, by simp⟩, b) :=
    C.isOpenEmbedding_tube.continuous.comp (by fun_prop)
  refine mem_closure_iff.2 fun U hU hsU => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) ⟨0, by simp⟩
    (by show C.tube _ ∈ U; rwa [C.tube_zero])
  let b : Ioo (-1 : ℝ) 1 := ⟨min (r / 2) (1 / 2), lt_min (by linarith) (by norm_num),
    min_lt_of_right_lt (by norm_num)⟩
  have hb : 0 < (b : ℝ) := lt_min (half_pos hr) (by norm_num)
  refine ⟨_, hball (show dist b _ < r from ?_), (C.tube_mem_left _ _ _).2 rfl,
    fun h => hb.ne' ((C.tube_mem_right _ _ _).1 h)⟩
  rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hb]
  exact (min_le_left _ _).trans_lt (half_lt_self hr)

/-- A surface crossing `S` that is absent from the open part of a segment region meets the region
in the segment alone. -/
theorem IsSegmentRegion.inter_subset_segment {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyPathConnectedSpace X] {S T K W : Set X} (h : IsSegmentRegion S K W)
    (C : Crossing S T univ) (hempty : T ∩ (W \ (S ∪ K)) = ∅) : W ∩ T ⊆ K := by
  rintro x ⟨hxW, hxT⟩
  by_contra hxK
  by_cases hxS : x ∈ S
  swap
  · exact hempty.le ⟨hxT, hxW, fun h0 => h0.elim hxS hxK⟩
  have : LocallyPathConnectedSpace ((S ∩ T ∩ univ : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) :=
    C.isOpenEmbedding_tube.locallyPathConnectedSpace
  let p : ↥(S ∩ T ∩ univ) := ⟨x, ⟨hxS, hxT⟩, trivial⟩
  let o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  -- a box off the segment, split in its halves
  have hKo : C.tube ⁻¹' Kᶜ ∈ 𝓝 (p, o, o) :=
    C.isOpenEmbedding_tube.continuous.continuousAt
      ((h.closure_segment ▸ isClosed_closure : IsClosed K).isOpen_compl.mem_nhds
        (by rwa [C.tube_zero]))
  rw [nhds_prod_eq] at hKo
  obtain ⟨G₀, hG₀, J₀, hJ₀, hsub⟩ := Filter.mem_prod_iff.1 hKo
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hJ₀
  have : LocallyPathConnectedSpace ↥(S ∩ T ∩ univ) :=
    IsQuotientMap.locallyPathConnectedSpace (f := fun q : (S ∩ T ∩ univ : Set X) ×
      Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 => q.1) (IsQuotientMap.of_inverse
        (f := fun p => (p, o, o)) (continuous_id.prodMk continuous_const) continuous_fst
        fun p => rfl)
  obtain ⟨G, ⟨hG, hGp, hGc⟩, hGG₀⟩ := (isOpen_isPathConnected_basis p).mem_iff.1 hG₀
  let J : ℝ → Set (Ioo (-1 : ℝ) 1) := fun σ' =>
    {b | dist b o < r ∧ 0 < σ' * (b : ℝ)}
  let B : Set (Ioo (-1 : ℝ) 1) := Metric.ball o r
  have hoff : ∀ q : (S ∩ T ∩ univ : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1,
      q.1 ∈ G → q.2.1 ∈ B → q.2.2 ∈ B → C.tube q ∉ K := fun q h1 h2 h3 =>
    hsub ⟨hGG₀ h1, hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt h2 h3)⟩
  have hhalf : ∀ σ', IsPreconnected (C.tube '' (G ×ˢ (J σ' ×ˢ B))) := fun σ' => by
    have hconv : ∀ {A : Set ℝ}, Convex ℝ A →
        IsPreconnected (Subtype.val ⁻¹' A : Set (Ioo (-1 : ℝ) 1)) := fun {A} hA => by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
      exact ((convex_Ioo _ _).inter hA).isPreconnected
    refine (hGc.isConnected.isPreconnected.prod (IsPreconnected.prod ?_ ?_)).image _
      C.isOpenEmbedding_tube.continuous.continuousOn
    · have h1 : Convex ℝ {u : ℝ | |u| < r ∧ 0 < σ' * u} := fun u hu v hv a b ha hb hab => by
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball, Real.dist_eq] using convex_ball (0 : ℝ) r
            (by simpa [Real.dist_eq] using hu.1) (by simpa [Real.dist_eq] using hv.1) ha hb hab
        · have := convex_Ioi (0 : ℝ) hu.2 hv.2 ha hb hab
          simp only [smul_eq_mul, mem_Ioi] at this ⊢
          linarith
      convert hconv h1 using 1
      ext b
      simp [J, o, Subtype.dist_eq]
    · convert hconv (convex_ball (0 : ℝ) r) using 1
      ext b
      simp [B, o, Subtype.dist_eq]
  -- one half holds a point of the open part
  obtain ⟨u, ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩, hu⟩ := mem_closure_iff.1 (h.closure_open.ge hxW)
    (C.tube '' (G ×ˢ (B ×ˢ B))) (C.isOpenEmbedding_tube.isOpenMap _
      (hG.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)))
    ⟨(p, o, o), ⟨hGp, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩, C.tube_zero p⟩
  have hb0 : (b : ℝ) ≠ 0 := fun h0 => hu.2 (.inl ((C.tube_mem_left _ _ _).2 h0))
  have hin : C.tube '' (G ×ˢ (J b ×ˢ B)) ⊆ W \ (S ∪ K) := by
    refine (hhalf b).subset_left_of_subset_union h.isOpen_open h.isCompact.isClosed.isOpen_compl
      (disjoint_left.2 fun w hw hw' => hw' hw.1) (fun w hw => (em (w ∈ W)).imp (fun hwW => ?_) id)
      ⟨_, ⟨(a, b, c), ⟨ha, ⟨hb, mul_self_pos.2 hb0⟩, hc⟩, rfl⟩, hu⟩
    obtain ⟨q, ⟨h1, ⟨h2, h2'⟩, h3⟩, rfl⟩ := hw
    exact ⟨hwW, fun h0 => h0.elim
      (fun hS => (mul_ne_zero_iff.1 h2'.ne').2 ((C.tube_mem_left _ _ _).1 hS))
      (hoff q h1 h2 h3)⟩
  refine hempty.le ⟨(C.tube_mem_right a b o).2 rfl, ?_⟩
  exact hin ⟨(a, b, o), ⟨ha, ⟨hb, mul_self_pos.2 hb0⟩, Metric.mem_ball_self hr⟩, rfl⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]

/-- If a segment of `T` between points of `S` has its paths between these points homotopic into
`S`, then a filled pinch has a connected paired part and meets `T` in it alone, and its rim is not
empty, if the ways out of `S` come back otherwise, no segment carries the group of a component of
`S` off it and none that of a piece of `T` missing `S`. -/
theorem exists_innermost_filling (o : ManifoldOrientation (𝓡 3) X)
    (hB : Chartwise.SpheresBoundBalls (univ : Set X))
    (hπ₂ : ∀ x, Subsingleton (π_ 2 X x)) {S T : Set X} (hSts : IsTwoSided S) (hSc : IsCompact S)
    (hSint : manifoldInterior 2 S = univ) (hSinj : IsPi1Injective S)
    (hTts : IsTwoSided T) (hTc : IsCompact T)
    (hTint : manifoldInterior 2 T = univ) (hTinj : IsPi1Injective T)
    (hback : ∀ s ∈ S, ∀ (y : X) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ S) →
      ∃ s' ∈ S, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ S) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ S) ∧ (θ.trans θ'.symm).Homotopic η)
    (C : Crossing S T univ)
    (hcirc : ∀ p ∈ S ∩ T ∩ univ,
      ∃ γ : C(Circle, X), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ univ)
    (hinj : IsPi1Injective (S ∩ T))
    (hthick : ∀ y ∈ T \ S, ∀ z ∈ closure (pathComponentIn (T \ S) y) ∩ S, ∀ s ∈ S,
      Disjoint (pathComponentIn S s) (closure (pathComponentIn (T \ S) y)) →
      IsPi1Injective (closure (pathComponentIn (T \ S) y)) →
      (∃ b, JoinedIn T z b ∧ b ∉ closure (pathComponentIn (T \ S) y)) →
      ¬ ∃ δ : Path z s, ∀ l : Path s s, (∀ t, l t ∈ S) → ∃ θ : Path z z,
        (∀ t, θ t ∈ closure (pathComponentIn (T \ S) y)) ∧
          ((δ.trans l).trans δ.symm).Homotopic θ)
    (hwhole : ∀ y₀ ∈ T \ S, ∀ z ∈ closure (pathComponentIn (T \ S) y₀) ∩ S,
      ∀ y ∈ T \ S, Disjoint (closure (pathComponentIn (T \ S) y)) S →
      IsPi1Injective (closure (pathComponentIn (T \ S) y₀)) →
      (∃ b, JoinedIn T z b ∧ b ∉ closure (pathComponentIn (T \ S) y₀)) →
      ¬ ∃ δ : Path z y, ∀ l : Path y y, (∀ t, l t ∈ closure (pathComponentIn (T \ S) y)) →
        ∃ θ : Path z z, (∀ t, θ t ∈ closure (pathComponentIn (T \ S) y₀)) ∧
          ((δ.trans l).trans δ.symm).Homotopic θ)
    {y₀ : X} (hy₀ : y₀ ∈ T \ S) (hne : (closure (pathComponentIn (T \ S) y₀) ∩ S).Nonempty)
    (hpaths : ∀ z ∈ closure (pathComponentIn (T \ S) y₀) ∩ S,
      ∀ z' ∈ closure (pathComponentIn (T \ S) y₀) ∩ S, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (T \ S) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ S) ∧ θ.Homotopic η) :
    ∃ (C' : Crossing S T univ) (P : C'.Pinch) (f : (S ∩ univ : Set X) × ℝ → X),
      P.IsFilling f ∧ P.rim.Nonempty ∧ IsPreconnected ((fun y => (P.pair y : X)) '' P.part) ∧
        ∀ q ∈ P.region, f q ∈ T → q.2 = P.depth q.1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  have hTm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hTint
  have := hTm.locallyPathConnectedSpace
  obtain ⟨D, rfl⟩ := hSts.exists_twoSidedCut hSc
  obtain ⟨y, hy, W, hW, ⟨C', P, f, hf, hfW, hpart, hrim, -⟩, hempty⟩ :=
    exists_minimal_segment D hTc.isClosed (finite_pieces C hSc.isClosed hTc)
      (fun s hs => mem_closure_sdiff_of_crossing C hs) hback
      (fun K W => ∃ (C' : Crossing D.surface T univ) (P : C'.Pinch)
        (f : (D.surface ∩ univ : Set X) × ℝ → X), P.IsFilling f ∧ f '' P.region = W ∧
          Subtype.val '' P.part = W ∩ D.surface ∧ Subtype.val '' P.rim = K ∩ D.surface ∧
            ∀ z ∈ K ∩ D.surface, ∃ b, JoinedIn T z b ∧ b ∉ K)
      (fun y hy ⟨z, hz⟩ hp => by
        obtain ⟨C', P, f, hf, hpart, hrim, hout, hW⟩ := exists_filling_of_segment o hB hπ₂ hSts hSc
          hSint hSinj hTts hTc hTint hTinj hback C hcirc hinj hy hz hp (hthick y hy z hz)
        exact ⟨_, hW, C', P, f, hf, rfl, hpart, hrim, hout⟩)
      (fun y₁ hy₁ z hz y hy hd W hW ⟨_, _, _, _, _, _, _, hout⟩ =>
        hwhole y₁ hy₁ z hz y hy hd hW.isPi1Injective (hout z hz))
      hy₀ hne hpaths
  have hWT := hW.inter_subset_segment C hempty
  have hY : HasPlaneCharts ↥(D.surface ∩ univ) := fun z => by
    obtain ⟨c, hc⟩ := hasPlaneCharts_of_manifoldInterior_eq_univ hSint ⟨z.1, z.2.1⟩
    refine ⟨(Homeomorph.setCongr (inter_univ D.surface)).toOpenPartialHomeomorph.trans c, ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨trivial, hc⟩
  have hO : HasSpaceChartsOn (univ : Set X) := fun x _ => ⟨chartAt _ x, mem_chart_source _ x⟩
  refine ⟨C', P, f, hf, ?_, ?_, fun q hq hqT => ?_⟩
  · obtain ⟨z, hz⟩ := hW.nonempty_inter
    obtain ⟨p, hp, -⟩ := hrim.ge hz
    exact ⟨p, hp⟩
  · have hpc : IsPreconnected P.part := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, hpart]
      exact hW.isPathConnected_inter.isConnected.isPreconnected
    exact hpc.image _ (continuous_subtype_val.comp_continuousOn
      (P.continuousOn_pair.mono subset_union_left))
  have hqK := hWT ⟨hfW.le (mem_image_of_mem f hq), hqT⟩
  by_cases hqS : f q ∈ D.surface
  · -- a point of the rim
    obtain ⟨p, hp, hpe⟩ := hrim.ge ⟨hqK, hqS⟩
    let y' := C'.crossLeft (p, ⟨0, by simp⟩)
    have hd : P.depth y' = 0 := by
      rw [P.depth_crossLeft hp (by simp [P.width_pos])]
      have := P.width_pos
      rw [min_eq_right (by simp; linarith), max_eq_right (by simp; linarith)]
    have hy' : y' ∈ P.part := (P.depth_nonneg_iff _).1 hd.ge
    have h0 : f (y', 0) = f q := (hf.apply_zero y' hy').trans ((C'.tube_zero p).trans hpe)
    rw [← hf.injOn ⟨le_rfl, hd.ge⟩ hq h0]
    exact hd.symm
  by_contra hne'
  rcases hq.1.eq_or_lt with h0 | h0
  · refine hqS ?_
    rw [show q = (q.1, (0 : ℝ)) from Prod.ext rfl h0.symm,
      hf.apply_zero _ (P.mem_part_of_mem_region hq)]
    exact q.1.2.1
  · exact hW.notMem_interior _ hqK hqS
      (hfW ▸ hf.mem_interior hY hO h0 (lt_of_le_of_ne hq.2 hne'))

/-- The innermost filling, for the preimages of two sets under an open embedding, read in the
space. -/
theorem exists_innermost_filling_ambient {M : Type*} [TopologicalSpace M] {ι : X → M} {O : Set M}
    (hι : IsOpenEmbedding ι) (hO : range ι = O) {S T : Set M}
    (o : ManifoldOrientation (𝓡 3) X) (hB : Chartwise.SpheresBoundBalls (univ : Set X))
    (hπ₂ : ∀ x, Subsingleton (π_ 2 X x))
    (hSts : IsTwoSided (ι ⁻¹' S)) (hSc : IsCompact (ι ⁻¹' S))
    (hSint : manifoldInterior 2 (ι ⁻¹' S) = univ) (hSinj : IsPi1Injective (ι ⁻¹' S))
    (hTts : IsTwoSided (ι ⁻¹' T)) (hTc : IsCompact (ι ⁻¹' T))
    (hTint : manifoldInterior 2 (ι ⁻¹' T) = univ) (hTinj : IsPi1Injective (ι ⁻¹' T))
    (hback : ∀ s ∈ ι ⁻¹' S, ∀ (y : X) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ ι ⁻¹' S) →
      ∃ s' ∈ ι ⁻¹' S, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ ι ⁻¹' S) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ ι ⁻¹' S) ∧ (θ.trans θ'.symm).Homotopic η)
    (C : Crossing S T O)
    (hcirc : ∀ p ∈ S ∩ T ∩ O,
      ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ O)
    (hinj : IsPi1Injective (ι ⁻¹' S ∩ ι ⁻¹' T))
    (hthick : ∀ y ∈ ι ⁻¹' T \ ι ⁻¹' S,
      ∀ z ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y) ∩ ι ⁻¹' S, ∀ s ∈ ι ⁻¹' S,
      Disjoint (pathComponentIn (ι ⁻¹' S) s) (closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y)) →
      IsPi1Injective (closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y)) →
      (∃ b, JoinedIn (ι ⁻¹' T) z b ∧ b ∉ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y)) →
      ¬ ∃ δ : Path z s, ∀ l : Path s s, (∀ t, l t ∈ ι ⁻¹' S) → ∃ θ : Path z z,
        (∀ t, θ t ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y)) ∧
          ((δ.trans l).trans δ.symm).Homotopic θ)
    (hwhole : ∀ y₀ ∈ ι ⁻¹' T \ ι ⁻¹' S,
      ∀ z ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀) ∩ ι ⁻¹' S,
      ∀ y ∈ ι ⁻¹' T \ ι ⁻¹' S,
      Disjoint (closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y)) (ι ⁻¹' S) →
      IsPi1Injective (closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀)) →
      (∃ b, JoinedIn (ι ⁻¹' T) z b ∧ b ∉ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀)) →
      ¬ ∃ δ : Path z y,
        ∀ l : Path y y, (∀ t, l t ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y)) →
        ∃ θ : Path z z, (∀ t, θ t ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀)) ∧
          ((δ.trans l).trans δ.symm).Homotopic θ)
    {y₀ : X} (hy₀ : y₀ ∈ ι ⁻¹' T \ ι ⁻¹' S)
    (hne : (closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀) ∩ ι ⁻¹' S).Nonempty)
    (hpaths : ∀ z ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀) ∩ ι ⁻¹' S,
      ∀ z' ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀) ∩ ι ⁻¹' S, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ ι ⁻¹' S) ∧ θ.Homotopic η) :
    ∃ (C' : Crossing S T O) (P : C'.Pinch) (f : (S ∩ O : Set M) × ℝ → M),
      P.IsFilling f ∧ P.rim.Nonempty ∧ IsPreconnected ((fun y => (P.pair y : M)) '' P.part) ∧
        f '' P.region ∩ T ⊆ (fun y => (P.pair y : M)) '' P.part := by
  obtain ⟨C₁⟩ := TorusUniqueness.nonempty_crossing_preimage hι hO C
  obtain ⟨C₂, P, f, hf, ⟨p, hp⟩, hconn, hmeet⟩ := exists_innermost_filling o hB hπ₂ hSts hSc hSint
    hSinj hTts hTc hTint hTinj hback C₁ (fun x hx => by
      obtain ⟨γ, hγ, ⟨z, hz⟩, hsub⟩ := hcirc (ι x) ⟨⟨hx.1.1, hx.1.2⟩, hO ▸ mem_range_self x⟩
      let e : X ≃ₜ O := hι.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hO)
      have hval : ∀ y : O, ι (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
      let γ' : C(Circle, X) := ⟨fun w => e.symm ⟨γ w, (hsub ⟨w, rfl⟩).2⟩,
        e.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
      refine ⟨γ', fun a b hab => hγ (congrArg Subtype.val (e.symm.injective hab) :),
        ⟨z, hι.injective ((hval _).trans hz)⟩, ?_⟩
      rintro _ ⟨w, rfl⟩
      have hw : ι (γ' w) = γ w := hval _
      exact ⟨⟨show ι _ ∈ S from hw.symm ▸ (hsub ⟨w, rfl⟩).1.1,
        show ι _ ∈ T from hw.symm ▸ (hsub ⟨w, rfl⟩).1.2⟩, trivial⟩)
    hinj hthick hwhole hy₀ hne hpaths
  obtain ⟨C', P', f', hf', himg, hpart, hpair⟩ := TorusUniqueness.exists_filling_image hι hO hf
  have hmeet' : f' '' P'.region ∩ T ⊆ (fun y => (P'.pair y : M)) '' P'.part := by
    rintro _ ⟨hW, hxT⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := himg.le hW
    refine hpair.ge (mem_image_of_mem ι ⟨q.1, P.mem_part_of_mem_region hq, ?_⟩)
    rw [show q = (q.1, P.depth q.1) from Prod.ext rfl (hmeet q hq hxT)]
    exact (hf.apply_depth _ (P.mem_part_of_mem_region hq)).symm
  refine ⟨C', P', f', hf', ?_, hpair ▸ hconn.image ι hι.continuous.continuousOn, hmeet'⟩
  -- the rim is carried to points of depth zero
  obtain ⟨y', hy', he⟩ := hpart.ge (mem_image_of_mem ι (mem_image_of_mem Subtype.val
    ((P.mem_part_iff p hp ⟨0, by simp⟩ (by simpa using P.width_pos)).2 le_rfl)))
  have h0 : (y', (0 : ℝ)) ∈ P'.region := ⟨le_rfl, (P'.depth_nonneg_iff y').2 hy'⟩
  have hd := TorusUniqueness.eq_depth_of_image_inter_subset hf' hmeet' _ h0
    (show f' (y', 0) ∈ T by
      rw [hf'.apply_zero y' hy', he]
      exact (C₂.tube_mem_right p ⟨0, by simp⟩ ⟨0, by simp⟩).2 rfl)
  obtain ⟨p', hp', -⟩ := P'.eq_of_depth_eq_zero hd.symm
  exact ⟨p', hp'⟩

end NormalSurfaces.TorusPosition

end
