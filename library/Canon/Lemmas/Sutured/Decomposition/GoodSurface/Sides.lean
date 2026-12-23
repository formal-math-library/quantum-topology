/-
The two sides of a boundary curve that misses the annuli, and paths that first meet it.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Reaching
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The sides of a curve in `R₊` or `R₋`

A boundary curve in the interior of `R₊` or of `R₋` has two sides in the product neighbourhood;
each is path connected, lies in the same part and misses the surface.  A path that starts off a
family of such curves and meets it arrives from one of these sides.

## Main results

* `Sutured.GoodSurface.joinedIn_side`: one side of one curve is path connected.
* `Sutured.GoodSurface.exists_side_of_path`: where a path arrives.
* `Sutured.GoodSurface.exists_joinedIn_edge`: every point of a part is joined in it to an edge.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] boundaryCharts curveCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The interior of a part: the part without the annuli. -/
def openPart (γ : SuturedManifold o) (σ : ℤˣ) : Set M :=
  signedPart γ σ \ γ.annuli

theorem openPart_subset (σ : ℤˣ) : openPart γ σ ⊆ signedPart γ σ :=
  sdiff_subset

theorem isClosed_signedPart (σ : ℤˣ) : IsClosed (signedPart γ σ) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using γ.isClosed_rPlus
  · simpa using γ.isClosed_rMinus

theorem signedPart_subset_boundary (σ : ℤˣ) : signedPart γ σ ⊆ (𝓡∂ 3).boundary M := by
  rw [γ.boundary_eq]
  intro q hq
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (by simpa using hq)))
  · exact Or.inl (Or.inl (Or.inr (by simpa using hq)))

theorem isClosed_annuli : IsClosed γ.annuli := by
  refine isClosed_iUnion_of_finite fun i => ?_
  rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 by ext p; simp]
  exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed

theorem collar_mem_signedPart_iff (σ : ℤˣ) (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.collar i p ∈ signedPart γ σ ↔ 1 ≤ ((σ : ℤ) : ℝ) * p.2 := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [γ.mem_rPlus_iff]
  · simp [γ.mem_rMinus_iff, le_neg]

/-- A point of a part in the annuli is on the edge of its side. -/
theorem eq_edge_of_mem {σ : ℤˣ} {q : M} (hq : q ∈ signedPart γ σ) (hA : q ∈ γ.annuli) :
    ∃ i z, γ.collar i (z, ((σ : ℤ) : ℝ)) = q := by
  obtain ⟨i, ⟨z, t⟩, ⟨ht1, ht2⟩, rfl⟩ := mem_iUnion.1 hA
  rw [collar_mem_signedPart_iff] at hq
  refine ⟨i, z, ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hq ht1 ht2 ⊢
  · rw [le_antisymm ht2 hq]
  · rw [show t = -1 by linarith]

/-- The boundary off the annuli, off the given part, is closed. -/
theorem exists_isClosed_compl_openPart (σ : ℤˣ) :
    ∃ K : Set M, IsClosed K ∧ Disjoint K (openPart γ σ) ∧
      (𝓡∂ 3).boundary M ⊆ openPart γ σ ∪ K := by
  refine ⟨signedPart γ (-σ) ∪ γ.tori ∪ γ.annuli,
    ((isClosed_signedPart _).union γ.isClosed_tori).union isClosed_annuli,
    disjoint_left.2 ?_, fun q hq => ?_⟩
  · rintro q ((h | h) | h) ⟨hq, hqA⟩
    · rcases Int.units_eq_one_or σ with rfl | rfl
      · exact disjoint_left.1 γ.disjoint_rPlus_rMinus (by simpa using hq) (by simpa using h)
      · exact disjoint_left.1 γ.disjoint_rPlus_rMinus (by simpa using h) (by simpa using hq)
    · refine disjoint_left.1 γ.disjoint_tori h ?_
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact Or.inl (by simpa using hq)
      · exact Or.inr (by simpa using hq)
    · exact hqA h
  · by_cases hA : q ∈ γ.annuli
    · exact Or.inr (Or.inr hA)
    rw [γ.boundary_eq] at hq
    rcases hq with ((h | h) | h) | h
    · rcases Int.units_eq_one_or σ with rfl | rfl
      · exact Or.inl ⟨by simpa using h, hA⟩
      · exact Or.inr (Or.inl (Or.inl (by simpa using h)))
    · rcases Int.units_eq_one_or σ with rfl | rfl
      · exact Or.inr (Or.inl (Or.inl (by simpa using h)))
      · exact Or.inl ⟨by simpa using h, hA⟩
    · exact Or.inr (Or.inl (Or.inr h))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨p, hp, rfl⟩ := hi
      exact absurd (mem_iUnion.2 ⟨i, mem_image_of_mem _
        (show p ∈ {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} from Ioo_subset_Icc_self hp)⟩) hA

/-- A preconnected subset of the boundary off the annuli that meets the open part lies in it. -/
theorem subset_openPart {σ : ℤˣ} {K : Set M} (hK : IsPreconnected K)
    (hsub : K ⊆ (𝓡∂ 3).boundary M \ γ.annuli) (hne : (K ∩ openPart γ σ).Nonempty) :
    K ⊆ openPart γ σ := by
  obtain ⟨L, hL, hdisj, hcov⟩ := exists_isClosed_compl_openPart (γ := γ) σ
  have h := isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (isClosed_signedPart σ) hL
    (fun q hq => (hcov (hsub hq).1).imp (fun h => h.1) id)
    (eq_empty_iff_forall_notMem.2 fun q ⟨hqK, hq1, hq2⟩ =>
      disjoint_left.1 hdisj hq2 ⟨hq1, (hsub hqK).2⟩)
  rcases h with h | h
  · exact fun q hq => ⟨h hq, (hsub hq).2⟩
  · obtain ⟨q, hqK, hq⟩ := hne
    exact absurd hq (disjoint_left.1 hdisj (h hqK))

/-- Open subsets of the boundary inside the open part. -/
theorem isOpen_preimage_openPart_diff {σ : ℤˣ} {X : Set M} (hX : IsClosed X) :
    IsOpen ((Subtype.val : (𝓡∂ 3).boundary M → M) ⁻¹' (openPart γ σ \ X)) := by
  obtain ⟨L, hL, hdisj, hcov⟩ := exists_isClosed_compl_openPart (γ := γ) σ
  rw [show (Subtype.val : (𝓡∂ 3).boundary M → M) ⁻¹' (openPart γ σ \ X) =
      Subtype.val ⁻¹' (L ∪ X)ᶜ from ?_]
  · exact (hL.union hX).isOpen_compl.preimage continuous_subtype_val
  ext ⟨q, hq⟩
  simp only [mem_preimage, mem_compl_iff, mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨h, hx⟩ (hl | hl)
    · exact disjoint_left.1 hdisj hl h
    · exact hx hl
  · exact fun h => ⟨(hcov hq).resolve_right fun hl => h (Or.inl hl), fun hl => h (Or.inr hl)⟩

/-- A path joined along a segment of the line. -/
theorem joinedIn_of_continuousOn {Y : Type*} [TopologicalSpace Y] {c : ℝ → Y} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) {G : Set Y} (hG : MapsTo c (Icc a b) G) :
    JoinedIn G (c a) (c b) := by
  have hm : MapsTo (fun t : ℝ => (1 - t) * a + t * b) (Icc 0 1) (Icc a b) := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  refine JoinedIn.ofLine (f := fun t => c ((1 - t) * a + t * b))
    (hc.comp (by fun_prop) hm) (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hG (hm ht)

/-- A continuous path that ends in a closed set has a first hit. -/
theorem exists_first_hit {Y : Type*} [TopologicalSpace Y] {c : ℝ → Y} {X : Set Y} (hX : IsClosed X)
    (hc : ContinuousOn c (Icc 0 1)) (h1 : c 1 ∈ X) :
    ∃ τ ∈ Icc (0 : ℝ) 1, c τ ∈ X ∧ ∀ s, 0 ≤ s → s < τ → c s ∉ X := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ c ⁻¹' X) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hX)
      inter_subset_left
  obtain ⟨τ, ⟨hτ, hτX⟩, hmin⟩ := hK.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  exact ⟨τ, hτ, hτX, fun s hs0 hs h =>
    hs.not_ge (hmin ⟨⟨hs0, hs.le.trans hτ.2⟩, h⟩)⟩

omit [CompactSpace M] [T2Space M] in
theorem locallyPathConnectedSpace_boundary_manifold :
    LocallyPathConnectedSpace ((𝓡∂ 3).boundary M) :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _

/-- Every point of a part lies on a path in it to an edge, if the boundary component of the point
meets the annuli. -/
theorem exists_joinedIn_edge (hγ : γ.IsBalanced) {σ : ℤˣ} {q : M} (hq : q ∈ openPart γ σ) :
    ∃ e ∈ signedPart γ σ ∩ γ.annuli, JoinedIn (signedPart γ σ) q e := by
  have := locallyPathConnectedSpace_boundary_manifold (M := M)
  have hqb := signedPart_subset_boundary σ hq.1
  obtain ⟨a, ha, haA⟩ := hγ.2.2 q hqb
  rw [connectedComponentIn_eq_image hqb] at ha
  obtain ⟨a, ha, rfl⟩ := ha
  rw [← pathComponent_eq_connectedComponent] at ha
  set c : ℝ → M := fun s => (ha.somePath.extend s : M)
  have hc : Continuous c := continuous_subtype_val.comp ha.somePath.continuous_extend
  obtain ⟨τ, hτ, hτA, hfirst⟩ := exists_first_hit isClosed_annuli hc.continuousOn
    (show c 1 ∈ γ.annuli by simpa [c] using haA)
  have hsub : c '' Ico 0 τ ⊆ openPart γ σ := by
    rcases hτ.1.eq_or_lt with h | h
    · simp [← h]
    refine subset_openPart (isPreconnected_Ico.image _ hc.continuousOn) ?_
      ⟨q, ⟨0, ⟨le_rfl, h⟩, by simp [c]⟩, hq⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(ha.somePath.extend s).2, hfirst s hs.1 hs.2⟩
  have hmem : MapsTo c (Icc 0 τ) (signedPart γ σ) := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · rcases hτ.1.eq_or_lt with h | h
      · simpa [c, ← h] using hq.1
      have hτc : s ∈ closure (Ico 0 s) := by
        rw [closure_Ico h.ne]
        exact ⟨h.le, le_rfl⟩
      exact (isClosed_signedPart σ).closure_subset_iff.2 (hsub.trans (openPart_subset σ))
        (image_closure_subset_closure_image hc ⟨s, hτc, rfl⟩)
    · exact (hsub ⟨s, ⟨hs.1, hlt⟩, rfl⟩).1
  refine ⟨c τ, ⟨hmem ⟨hτ.1, le_rfl⟩, hτA⟩, ?_⟩
  simpa [c] using joinedIn_of_continuousOn hτ.1 hc.continuousOn hmem

variable (S : DecomposingSurface γ)

theorem isClosed_carrier : IsClosed S.carrier := by
  rw [DecomposingSurface.carrier, show {p : S.Surface × ℝ | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
  exact ((isCompact_univ.prod isCompact_singleton).image
    S.isDecomposingTube.1.continuous).isClosed

/-- The point at signed distance `t` from the curve point. -/
def sidePoint (ε : ℤˣ) (x : (𝓡∂ 2).boundary S.Surface) (t : ℝ) : M :=
  S.tube (x.1, ((ε : ℤ) : ℝ) * t)

theorem tube_mem_openPart {σ : ℤˣ} {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curvePoint S x ∈ openPart γ σ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    S.tube (x.1, s) ∈ openPart γ σ := by
  obtain ⟨hp, hm, ha⟩ := S.isDecomposingTube.2.2.2.2.2.1 x.1 x.2 s hs
  refine ⟨?_, fun h => hx.2 (ha.1 h)⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using hp.2 (by simpa [curvePoint] using hx.1)
  · simpa using hm.2 (by simpa [curvePoint] using hx.1)

theorem tube_notMem_carrier (p : S.Surface) {s : ℝ} (hs : s ≠ 0) :
    S.tube (p, s) ∉ S.carrier := by
  rintro ⟨⟨p', s'⟩, (h : s' = 0), he⟩
  exact hs (by rw [← h]; exact (congrArg Prod.snd (S.isDecomposingTube.2.1.injective he)).symm)

theorem sidePoint_mem {σ ε : ℤˣ} {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curve S x ⊆ openPart γ σ) {y : (𝓡∂ 2).boundary S.Surface}
    (hy : y ∈ connectedComponent x) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    sidePoint S ε y t ∈ openPart γ σ \ S.carrier := by
  refine ⟨tube_mem_openPart S (hx (mem_image_of_mem _ hy)) ?_, tube_notMem_carrier S _ ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl <;>
      constructor <;> simp <;> linarith [ht.1, ht.2]
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [ht.1.ne']

/-- One side of a curve in a part is path connected, off the surface. -/
theorem joinedIn_side {σ : ℤˣ} (ε : ℤˣ) {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curve S x ⊆ openPart γ σ) {y y' : (𝓡∂ 2).boundary S.Surface}
    (hy : y ∈ connectedComponent x) (hy' : y' ∈ connectedComponent x) {t t' : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1) :
    JoinedIn (openPart γ σ \ S.carrier) (sidePoint S ε y t) (sidePoint S ε y' t') := by
  have : LocallyPathConnectedSpace ((𝓡∂ 2).boundary S.Surface) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have hpc : IsPathConnected (connectedComponent x ×ˢ Ioc (0 : ℝ) 1) := by
    refine IsPathConnected.prod ?_ ((convex_Ioc 0 1).isPathConnected ⟨1, one_pos, le_rfl⟩)
    rw [← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent
  have hcont : Continuous fun p : (𝓡∂ 2).boundary S.Surface × ℝ => sidePoint S ε p.1 p.2 :=
    S.isDecomposingTube.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.mul continuous_snd))
  refine ((hpc.joinedIn (y, t) ⟨hy, ht⟩ (y', t') ⟨hy', ht'⟩).map hcont).mono ?_
  rintro _ ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
  exact sidePoint_mem S hx hz hs

/-- Near a curve point, the boundary consists of the fibres over nearby curve points. -/
theorem eventually_exists_tube (y : (𝓡∂ 2).boundary S.Surface)
    {W : Set ((𝓡∂ 2).boundary S.Surface)} (hW : W ∈ 𝓝 y) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 (curvePoint S y), q ∈ (𝓡∂ 3).boundary M →
      ∃ w ∈ W, ∃ s : ℝ, |s| < δ ∧ S.tube (w.1, s) = q := by
  obtain ⟨U, hU, hUW⟩ := mem_nhds_subtype ((𝓡∂ 2).boundary S.Surface) y W |>.1 hW
  have h := S.isDecomposingTube.2.1.isOpenMap.image_mem_nhds
    (prod_mem_nhds hU (Metric.ball_mem_nhds (0 : ℝ) hδ) :
      U ×ˢ Metric.ball (0 : ℝ) δ ∈ 𝓝 (y.1, (0 : ℝ)))
  filter_upwards [h] with q hq hqb
  obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hq
  have hpb : p ∈ (𝓡∂ 2).boundary S.Surface := (S.isDecomposingTube.2.2.2.1 (p, s)).1 hqb
  exact ⟨⟨p, hpb⟩, hUW hp, s, by simpa using hs, rfl⟩

/-- A path in a set of the boundary that arrives at a closed set of curves off which it started
comes there from one side: before the arrival it passes that side. -/
theorem exists_side_before {c : ℝ → M} {τ : ℝ} (hτ : 0 < τ) (hc : ContinuousOn c (Icc 0 τ))
    (hb : MapsTo c (Icc 0 τ) ((𝓡∂ 3).boundary M)) {y : (𝓡∂ 2).boundary S.Surface}
    (hy : c τ = curvePoint S y) (hoff : ∀ s, 0 ≤ s → s < τ → c s ∉ curve S y) :
    ∃ s ∈ Ioo 0 τ, ∃ w ∈ connectedComponent y, ∃ (ε : ℤˣ) (t : ℝ),
      t ∈ Ioc (0 : ℝ) 1 ∧ c s = sidePoint S ε w t := by
  have hev := eventually_exists_tube S y
    ((isOpen_connectedComponent_boundary S y).mem_nhds mem_connectedComponent) one_pos
  rw [← hy] at hev
  have h1 : ∀ᶠ s in 𝓝[<] τ, c s ∈ (𝓡∂ 3).boundary M →
      ∃ w ∈ connectedComponent y, ∃ r : ℝ, |r| < 1 ∧ S.tube (w.1, r) = c s := by
    have hct : Tendsto c (𝓝[<] τ) (𝓝 (c τ)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hτ]
      exact ((hc τ ⟨hτ.le, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto
    exact hct.eventually hev
  have h2 : ∀ᶠ s in 𝓝[<] τ, s ∈ Ioo 0 τ := Ioo_mem_nhdsLT hτ
  obtain ⟨s, hs1, hs⟩ := (h1.and h2).exists
  obtain ⟨w, hw, r, hr, hwr⟩ := hs1 (hb (Ioo_subset_Icc_self hs))
  have hr0 : r ≠ 0 := fun h0 => hoff s hs.1.le hs.2 ⟨w, hw, by rw [← hwr, h0]; rfl⟩
  refine ⟨s, hs, w, hw, ?_⟩
  rcases lt_or_gt_of_ne hr0 with h | h
  · exact ⟨-1, -r, ⟨by linarith, by linarith [(abs_lt.1 hr).1]⟩, by simp [sidePoint, hwr]⟩
  · exact ⟨1, r, ⟨h, by linarith [(abs_lt.1 hr).2]⟩, by simp [sidePoint, hwr]⟩

/-- A path in the boundary from outside the family `F` of curves to a point of one of them is
joined, outside the family, to a side of a curve of the family. -/
theorem exists_side_of_path {G : Set M} (hG : G ⊆ (𝓡∂ 3).boundary M) {F : Set (Set M)}
    (hF : ∀ C ∈ F, ∃ x, curve S x = C) (hfin : F.Finite) {a b : M} (h : JoinedIn G a b)
    (ha : a ∉ ⋃₀ F) (hb : b ∈ ⋃₀ F) :
    ∃ (x : (𝓡∂ 2).boundary S.Surface) (ε : ℤˣ) (t : ℝ), curve S x ∈ F ∧ t ∈ Ioc (0 : ℝ) 1 ∧
      JoinedIn (G \ ⋃₀ F) a (sidePoint S ε x t) := by
  set c : ℝ → M := fun s => h.somePath.extend s
  have hc : Continuous c := h.somePath.continuous_extend
  have hclosed : IsClosed (⋃₀ F) := by
    rw [sUnion_eq_biUnion]
    refine hfin.isClosed_biUnion fun C hC => ?_
    obtain ⟨x, rfl⟩ := hF C hC
    exact (isCompact_curve S x).isClosed
  obtain ⟨τ, hτ, hτF, hfirst⟩ := exists_first_hit hclosed hc.continuousOn
    (show c 1 ∈ ⋃₀ F by simpa [c] using hb)
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h0 => ha ?_
    rw [← h0] at hτF
    simpa [c] using hτF
  have hcG : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ G := fun s hs => by
    simp [c, h.somePath.extend_apply hs]
  obtain ⟨C, hC, hτC⟩ := hτF
  obtain ⟨x, rfl⟩ := hF C hC
  obtain ⟨y, hy, hyc⟩ := hτC
  have hyx : curve S y = curve S x := curve_eq_of_mem S (mem_image_of_mem _ hy)
  obtain ⟨s, hs, w, hw, ε, t, ht, hst⟩ := exists_side_before S hτ0 hc.continuousOn
    (fun s hs => hG (hcG s ⟨hs.1, hs.2.trans hτ.2⟩)) hyc.symm
    fun s hs0 hs hmem => hfirst s hs0 hs ⟨_, hC, hyx ▸ hmem⟩
  refine ⟨w, ε, t, ?_, ht, ?_⟩
  · rw [curve_eq_of_mem S (x := y) (mem_image_of_mem _ hw), hyx]
    exact hC
  · rw [← hst]
    have := joinedIn_of_continuousOn (G := G \ ⋃₀ F) hs.1.le hc.continuousOn fun r hr =>
      ⟨hcG r ⟨hr.1, hr.2.trans (hs.2.le.trans hτ.2)⟩, hfirst r hr.1 (hr.2.trans_lt hs.2)⟩
    simpa [c] using this

end Sutured.GoodSurface
