import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides

/-!
# Regions in which every curve cuts off a piece

Let `Z` be a closed set of an oriented surface meeting every component. If every simple closed
curve in a region off `Z` cuts off a component that misses `Z`, then every compact set of the
region lies in such a component: the circles of a regular level about the set would otherwise,
with the pieces they cut off, fill a component of the surface away from `Z`.

## Main results

* `Canon.not_isCriticalPoint_of_fderiv_chart`: regular points read in charts;
* `Canon.exists_isCompact_isConnected_superset`: compact connected sets in a connected open set;
* `Canon.connectedComponentIn_compl_range_subset`: a piece cut off lies in the region;
* `Canon.exists_curve_cutting_off`: the curve whose piece holds a compact set.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- A compact subset of a connected open set lies in a compact connected one. -/
theorem exists_isCompact_isConnected_superset {R : Set M} (hR : IsOpen R) (hR' : IsConnected R)
    {K : Set M} (hK : IsCompact K) (hKR : K ⊆ R) :
    ∃ L, IsCompact L ∧ IsConnected L ∧ K ⊆ L ∧ L ⊆ R := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have hpath : IsPathConnected R := hR.isConnected_iff_isPathConnected.1 hR'
  obtain ⟨x₀, hx₀, hjoin⟩ := hpath
  suffices h : ∃ L, IsCompact L ∧ IsConnected L ∧ x₀ ∈ L ∧ K ⊆ L ∧ L ⊆ R by
    obtain ⟨L, h1, h2, -, h3, h4⟩ := h
    exact ⟨L, h1, h2, h3, h4⟩
  refine hK.induction_on
    (p := fun s => ∃ L, IsCompact L ∧ IsConnected L ∧ x₀ ∈ L ∧ s ⊆ L ∧ L ⊆ R)
    ⟨{x₀}, isCompact_singleton, isConnected_singleton, rfl, empty_subset _,
      singleton_subset_iff.2 hx₀⟩
    (fun s t hst ⟨L, h1, h2, h3, h4, h5⟩ => ⟨L, h1, h2, h3, hst.trans h4, h5⟩)
    (fun s t ⟨L, h1, h2, h3, h4, h5⟩ ⟨L', g1, g2, g3, g4, g5⟩ =>
      ⟨L ∪ L', h1.union g1, h2.union ⟨x₀, h3, g3⟩ g2, .inl h3, union_subset_union h4 g4,
        union_subset h5 g5⟩) fun y hy => ?_
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) y
  have hcy : c y ∈ c.target ∩ c.symm ⁻¹' R :=
    ⟨c.map_source (mem_chart_source _ y), by
      rw [mem_preimage, c.left_inv (mem_chart_source _ y)]; exact hKR hy⟩
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((c.isOpen_inter_preimage_symm hR).mem_nhds hcy)
  set B := c.symm '' closedBall (c y) ε
  have hcont : ContinuousOn c.symm (closedBall (c y) ε) :=
    c.continuousOn_symm.mono (hball.trans inter_subset_left)
  have hyB : y ∈ B := ⟨c y, mem_closedBall_self hε.le, c.left_inv (mem_chart_source _ y)⟩
  set γ := (hjoin (hKR hy)).somePath
  have hBn : B ∈ 𝓝 y := by
    have h : ∀ᶠ z in 𝓝 y, z ∈ c.source ∧ c z ∈ closedBall (c y) ε :=
      (c.open_source.eventually_mem (mem_chart_source _ y)).and
        ((c.continuousAt (mem_chart_source _ y)).eventually_mem (closedBall_mem_nhds _ hε))
    filter_upwards [h] with z hz
    exact ⟨c z, hz.2, c.left_inv hz.1⟩
  refine ⟨B, mem_nhdsWithin_of_mem_nhds hBn, B ∪ range γ,
    ((isCompact_closedBall _ _).image_of_continuousOn hcont).union (isCompact_range γ.continuous),
    IsConnected.union ⟨y, hyB, 1, γ.target⟩
      (((convex_closedBall (c y) ε).isConnected (nonempty_closedBall.2 hε.le)).image _ hcont)
      (isConnected_range γ.continuous), .inr ⟨0, γ.source⟩, subset_union_left, ?_⟩
  refine union_subset (image_subset_iff.2 fun z hz => (hball hz).2) ?_
  rintro _ ⟨t, rfl⟩
  exact (hjoin (hKR hy)).somePath_mem t

omit [T2Space M] in
/-- A point at which the derivative in some chart does not vanish is not critical. -/
theorem not_isCriticalPoint_of_fderiv_chart {f : M → ℝ} {w y : M}
    (hyw : y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) w).source)
    (hne : fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) w).symm)
      (chartAt (EuclideanSpace ℝ (Fin 2)) w y) ≠ 0) :
    ¬IsCriticalPoint (𝓡 2) f y := fun ⟨hd, h0⟩ => by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) w
  refine hne ?_
  have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm (c y) :=
    ((contMDiffOn_chart_symm (n := ∞) (x := w)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hyw))).mdifferentiableAt (by simp)
  have h := mfderiv_comp (c y) (g := f) (f := c.symm) (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ))
    (by rw [c.left_inv hyw]; exact hd) hcd
  rw [mfderiv_eq_fderiv] at h
  refine h.trans (ContinuousLinearMap.ext fun v => ?_)
  show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f (c.symm (c y)) (mfderiv (𝓡 2) (𝓡 2) c.symm (c y) v) = 0
  rw [c.left_inv hyw, h0]
  rfl

variable {Z : Set M} {x : M}

/-- A component of the complement of a curve in a region that misses `Z` lies in the region. -/
theorem connectedComponentIn_compl_range_subset (o : ManifoldOrientation (𝓡 2) M)
    (hmeet : ∀ y : M, (connectedComponent y ∩ Z).Nonempty) {γ : SimpleClosedCurve (𝓡 2) M}
    (hγ : γ.range ⊆ connectedComponentIn Zᶜ x) {z : M} (hz : z ∉ γ.range)
    (hd : Disjoint (connectedComponentIn γ.rangeᶜ z) Z) :
    connectedComponentIn γ.rangeᶜ z ⊆ connectedComponentIn Zᶜ x := by
  set Q := connectedComponentIn γ.rangeᶜ z
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band_subset o isOpen_univ (subset_univ _)
  have hmeetγ : (connectedComponent z ∩ γ.range).Nonempty := by
    by_contra h
    obtain ⟨w, hw, hwZ⟩ := hmeet z
    exact disjoint_left.1 hd (isPreconnected_connectedComponent.subset_connectedComponentIn
      mem_connectedComponent (fun y hy hyγ => h ⟨y, hy, hyγ⟩) hw) hwZ
  have hpre : IsPreconnected (Q ∪ γ.range) :=
    (isPreconnected_connectedComponentIn).subset_closure subset_union_left
      (union_subset subset_closure (he.range_subset_closure_connectedComponentIn hcore hz hmeetγ))
  have hγ0 : γ 0 ∈ γ.range := ⟨0, rfl⟩
  rw [connectedComponentIn_eq (hγ hγ0)]
  exact subset_union_left.trans (hpre.subset_connectedComponentIn (.inr hγ0)
    (union_subset (fun y hy => disjoint_left.1 hd hy)
      (hγ.trans (connectedComponentIn_subset _ _))))

/-- If each curve in a region off `Z` cuts off a component missing `Z`, each compact set of the
region lies in such a component inside the region. -/
theorem exists_curve_cutting_off [SecondCountableTopology M] (o : ManifoldOrientation (𝓡 2) M)
    (hZ : IsClosed Z) (hmeet : ∀ y : M, (connectedComponent y ∩ Z).Nonempty) (hx : x ∉ Z)
    (hbad : ∀ γ : SimpleClosedCurve (𝓡 2) M, γ.range ⊆ connectedComponentIn Zᶜ x →
      ∃ z ∉ γ.range, Disjoint (connectedComponentIn γ.rangeᶜ z) Z)
    {K : Set M} (hK : IsCompact K) (hKR : K ⊆ connectedComponentIn Zᶜ x) :
    ∃ (γ : SimpleClosedCurve (𝓡 2) M) (z : M), γ.range ⊆ connectedComponentIn Zᶜ x ∧
      z ∉ γ.range ∧ Disjoint (connectedComponentIn γ.rangeᶜ z) Z ∧
      K ⊆ connectedComponentIn γ.rangeᶜ z := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) M
  set R := connectedComponentIn Zᶜ x with hRdef
  have hR : IsOpen R := hZ.isOpen_compl.connectedComponentIn
  have hRZ : R ⊆ Zᶜ := connectedComponentIn_subset _ _
  obtain ⟨C, hC, hC', hKC, hCR⟩ := exists_isCompact_isConnected_superset hR
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩ hK hKR
  obtain ⟨L, hL, hCL, hLR⟩ := exists_compact_between hC hR hCR
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 2) hC.isClosed hCL
  obtain ⟨t, ht, hreg⟩ := exists_regularValue f.contMDiff
  have hpos : ∀ y, t ≤ f y → y ∈ L := fun y hy => by_contra fun hyL =>
    (ht.1.trans_le hy).ne' (hf0 y hyL)
  have hcrit : ∀ y, f y = t → ¬IsCriticalPoint (𝓡 2) f y := fun y hy =>
    let ⟨_, hyw, hne⟩ := hreg y hy
    not_isCriticalPoint_of_fderiv_chart hyw hne
  have hlev : IsCompact (f ⁻¹' {t}) := hL.of_isClosed_subset
    (isClosed_singleton.preimage f.contMDiff.continuous) fun y hy => hpos y (le_of_eq (Eq.symm hy))
  obtain ⟨n, γ, hdisj, hlevel⟩ := exists_levelCurves o f.contMDiff hlev hcrit
  have hγlev : ∀ i, ∀ y ∈ (γ i).range, f y = t := fun i y hy =>
    hlevel.symm.subset (mem_iUnion.2 ⟨i, hy⟩)
  have hγR : ∀ i, (γ i).range ⊆ R := fun i y hy => hLR (hpos y (hγlev i y hy).ge)
  choose z hz hzd using fun i => hbad (γ i) (hγR i)
  set U : Set M := {y | t < f y}
  have hU : IsOpen U := isOpen_lt continuous_const f.contMDiff.continuous
  obtain ⟨k, hk⟩ := hC'.nonempty
  have hCU : C ⊆ U := fun y hy => show t < f y by rw [hf1.self_of_nhdsSet y hy]; exact ht.2
  set D := connectedComponentIn U k
  have hDC : C ⊆ D := hC'.isPreconnected.subset_connectedComponentIn hk hCU
  have hDU : D ⊆ U := connectedComponentIn_subset _ _
  by_contra! hnone
  have hdQ : ∀ i, Disjoint D (connectedComponentIn (γ i).rangeᶜ (z i)) := fun i => by
    refine disjoint_left.2 fun y hyD hyQ => ?_
    refine hnone (γ i) (z i) (hγR i) (hz i) (hzd i) ((hKC.trans hDC).trans ?_)
    rw [connectedComponentIn_eq hyQ]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hyD
      fun w hw hwγ => (hDU hw).ne' (hγlev i w hwγ)
  set I := {i : Fin n | ((γ i).range ∩ closure D).Nonempty}
  set W := D ∪ ⋃ i ∈ I, (connectedComponentIn (γ i).rangeᶜ (z i) ∪ (γ i).range)
  -- about a curve in the frontier the other side lies in the component above the level
  have hband : ∀ i ∈ I, ∃ O, IsOpen O ∧ (γ i).range ⊆ O ∧ O ⊆ W := by
    rintro i ⟨p, hpγ, hpD⟩
    obtain ⟨e, he, hcore, heU⟩ := (γ i).exists_band_subset o
      (U := (⋃ j ∈ {j | j ≠ i}, (γ j).range)ᶜ)
      ((toFinite {j | j ≠ i}).isClosed_biUnion
        fun j _ => (γ j).isCompact_range.isClosed).isOpen_compl
      (fun y hy h => by
        obtain ⟨j, hji, hyj⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hdisj hji) hyj hy)
    have hpe : p ∈ range e := by
      rw [IsAnnularBand.range_core hcore] at hpγ
      exact image_subset_range _ _ hpγ
    refine ⟨range e, he.isLocalDiffeomorph.isOpen_range, ?_, ?_⟩
    · rw [IsAnnularBand.range_core hcore]
      exact image_subset_range _ _
    have hnfull : ¬connectedComponent (z i) ⊆
        connectedComponentIn (γ i).rangeᶜ (z i) ∪ (γ i).range := fun h => by
      obtain ⟨w, hw, hwZ⟩ := hmeet (z i)
      rcases h hw with h' | h'
      · exact disjoint_left.1 (hzd i) h' hwZ
      · exact hRZ (hγR i h') hwZ
    obtain ⟨y, hye, hyD⟩ := mem_closure_iff.1 hpD _ he.isLocalDiffeomorph.isOpen_range hpe
    have hQW : connectedComponentIn (γ i).rangeᶜ (z i) ∪ (γ i).range ⊆ W :=
      (subset_biUnion_of_mem (u := fun j =>
        connectedComponentIn (γ j).rangeᶜ (z j) ∪ (γ j).range)
        (show i ∈ I from ⟨p, hpγ, hpD⟩)).trans subset_union_right
    have key : ∀ S T : Set ℝ, IsConnected S → (0 : ℝ) ∉ S →
        range e ⊆ e '' (univ ×ˢ T) ∪ (γ i).range ∪ e '' (univ ×ˢ S) →
        e '' (univ ×ˢ T) ⊆ connectedComponentIn (γ i).rangeᶜ (z i) → range e ⊆ W := by
      intro S T hS h0 hcov hT
      have hyS : y ∈ e '' (univ ×ˢ S) := by
        rcases hcov hye with (h | h) | h
        · exact absurd (hT h) (disjoint_left.1 (hdQ i) hyD)
        · exact absurd (hγlev i y h) (hDU hyD).ne'
        · exact h
      have hlev' : ∀ w ∈ e '' (univ ×ˢ S), f w ≠ t := fun w hw hwt => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hlevel.subset hwt)
        by_cases hji : j = i
        · exact he.image_prod_subset_compl hcore h0 hw (hji ▸ hj)
        · exact heU (image_subset_range _ _ hw) (mem_iUnion₂.2 ⟨j, hji, hj⟩)
      have hSU : e '' (univ ×ˢ S) ⊆ U := fun w hw => by
        show t < f w
        refine lt_of_not_ge fun hwt => ?_
        obtain ⟨v, hv, hvt⟩ := (he.isConnected_image_prod hS).isPreconnected.intermediate_value₂
          hw hyS f.contMDiff.continuous.continuousOn continuousOn_const hwt (hDU hyD).le
        exact hlev' v hv hvt
      have hSD : e '' (univ ×ˢ S) ⊆ D := by
        show _ ⊆ connectedComponentIn U k
        rw [connectedComponentIn_eq hyD]
        exact (he.isConnected_image_prod hS).isPreconnected.subset_connectedComponentIn hyS hSU
      exact hcov.trans (union_subset (union_subset (hT.trans (subset_union_left.trans hQW))
        (subset_union_right.trans hQW)) (hSD.trans subset_union_left))
    rcases he.side_subset_connectedComponentIn hcore (hz i) hnfull with ⟨hT, -⟩ | ⟨hT, -⟩
    · exact key _ _ isConnected_Iio self_notMem_Iio (IsAnnularBand.range_subset_sides hcore) hT
    · exact key _ _ isConnected_Ioi self_notMem_Ioi (fun w hw => by
        rcases IsAnnularBand.range_subset_sides hcore hw with (h | h) | h
        · exact .inr h
        · exact .inl (.inr h)
        · exact .inl (.inl h)) hT
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    rcases hy with hy | hy
    · exact mem_of_superset (hU.connectedComponentIn.mem_nhds hy) subset_union_left
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
    rcases hy with hy | hy
    · refine mem_of_superset
        ((γ i).isCompact_range.isClosed.isOpen_compl.connectedComponentIn.mem_nhds hy) ?_
      exact fun w hw => .inr (mem_iUnion₂.2 ⟨i, hi, .inl hw⟩)
    · obtain ⟨O, hO, hγO, hOW⟩ := hband i hi
      exact mem_of_superset (hO.mem_nhds (hγO hy)) hOW
  have hclD : closure D ⊆ W := fun y hy => by
    have hty : y ∈ {w | t ≤ f w} := closure_minimal (fun w hw => (hDU hw).le)
      (isClosed_le continuous_const f.contMDiff.continuous) hy
    rcases lt_or_eq_of_le (show t ≤ f y from hty) with hlt | heq
    · refine .inl ?_
      obtain ⟨w, hwy, hwD⟩ := mem_closure_iff.1 hy _ hU.connectedComponentIn
        (mem_connectedComponentIn (F := U) hlt)
      show y ∈ connectedComponentIn U k
      rw [connectedComponentIn_eq hwD, ← connectedComponentIn_eq hwy]
      exact mem_connectedComponentIn hlt
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hlevel.subset heq.symm)
      exact .inr (mem_iUnion₂.2 ⟨i, ⟨y, hi, hy⟩, .inr hi⟩)
  have hWc : IsClosed W := by
    have : W = closure D ∪ ⋃ i ∈ I, (connectedComponentIn (γ i).rangeᶜ (z i) ∪ (γ i).range) :=
      Subset.antisymm (union_subset_union_left _ subset_closure)
        (union_subset hclD subset_union_right)
    rw [this]
    exact isClosed_closure.union ((toFinite I).isClosed_biUnion fun i _ =>
      (γ i).isClosed_connectedComponentIn_union (z i))
  obtain ⟨w, hw, hwZ⟩ := hmeet k
  rcases (IsClopen.connectedComponent_subset ⟨hWc, hWo⟩ (Or.inl (hDC hk)) hw) with h | h
  · exact hRZ (hLR (hpos w (hDU h).le)) hwZ
  · obtain ⟨i, -, h | h⟩ := mem_iUnion₂.1 h
    · exact disjoint_left.1 (hzd i) h hwZ
    · exact hRZ (hγR i h) hwZ

end Canon
