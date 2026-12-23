/-
Graphs that are pictures in one disc become piecewise linear together.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.Links5.Proofs.StringNet.Approximation
import Canon.Lemmas.Links5.Proofs.StringNet.CommonPicture
import Canon.Lemmas.Links5.Proofs.StringNet.Occurs
import Canon.Lemmas.Links5.Proofs.StringNet.PictureStar
import Canon.Lemmas.Links5.Proofs.StringNet.ReparamRel

/-!
# Pictures become piecewise linear together

Topological graphs that are pictures in the upper half of one piecewise-linear disc, continued by
strands to its bottom, and agree outside the upper half are moved to piecewise-linear graphs which
do so. One of them is made piecewise linear by a move that fixes the upper half and more; the same
move does it for the others, since they are the same outside.

## Main results

* `Links5.StringNet.IsPicture.isPLNear`: pictures are piecewise linear inside the disc.
* `Links5.StringNet.exists_pl_pictures`: the piecewise-linear graphs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc GraphData ColouredGraph)
open BordismPresentation.StringNets (mapData isEmbeddedDisc_comp_affine isOpen_image_disc
  continuousOn_disc isOpen_openUnitSquare openUnitSquare_subset isPLMap_congr)
open Canon.StringNet (SlicedNet unitSquare openUnitSquare)

universe s v u

section Squeeze

/-- Squeezing the square into its upper half, as an affine map. -/
theorem exists_affineMap_squeeze :
    ∃ B : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det B.linear ∧ (B : ℂ → ℂ) = SlicedNet.squeeze := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => ⟨z.re, z.im / 2⟩
      map_add' := fun x y => by apply Complex.ext <;> simp [add_div]
      map_smul' := fun r x => by apply Complex.ext <;> simp [mul_div_assoc] }
  refine ⟨L.toAffineMap + AffineMap.const ℝ ℂ ⟨0, 1 / 2⟩, ?_, funext fun z => ?_⟩
  · have e : (L.toAffineMap + AffineMap.const ℝ ℂ (⟨0, 1 / 2⟩ : ℂ)).linear = L := by simp
    rw [e, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, Complex.coe_basisOneI_repr]
  · apply Complex.ext <;> simp [L, SlicedNet.squeeze]
    ring

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- The upper half of a disc is a disc. -/
theorem isEmbeddedDisc_squeeze (hg : IsEmbeddedDisc σ U g) :
    IsEmbeddedDisc σ U (g ∘ SlicedNet.squeeze) := by
  obtain ⟨B, hB, e⟩ := exists_affineMap_squeeze
  rw [← e]
  refine isEmbeddedDisc_comp_affine hg B hB fun z hz => ?_
  rw [e]
  exact ⟨hz.1, by simp only [SlicedNet.squeeze]; linarith [hz.2.1],
    by simp only [SlicedNet.squeeze]; linarith [hz.2.2]⟩

end Squeeze

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : List (C × Bool)}

/-- The pieces of a picture stay off the upper and the lateral sides of the square. -/
theorem path_mem (N : SlicedNet C L) {s : SlicedNet.Segment C} (hs : s ∈ N.segments) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : s.path t ∈ Ioo (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1 := by
  obtain ⟨top, htop, -, hseg, -⟩ := Collar.exists_bottom N
  have key : s.start ∈ Ioo (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1 ∧
      s.finish ∈ Ioo (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1 := by
    have hup : Collar.upperPart ⊆ Ioo (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1 := fun z hz =>
      ⟨hz.1, (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hz.2.1, hz.2.2⟩
    rcases hseg s hs with h | ⟨i, rfl⟩
    · exact ⟨hup h.1, hup h.2⟩
    · exact Collar.endSegment_forall (P := fun z => z ∈ Ioo (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1)
        (hup (htop i i.2)) ⟨Collar.abscissa_mem i.2, le_rfl, one_pos⟩ _
  have h1 := convex_Ioo (0 : ℝ) 1 key.1.1 key.2.1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have h2 := convex_Ico (0 : ℝ) 1 key.1.2 key.2.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  constructor
  · simpa [SlicedNet.Segment.path] using h1
  · simpa [SlicedNet.Segment.path] using h2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a strand. -/
theorem strand_path_mem (i : Fin L.length) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (strand L i).path t ∈ Ioo (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2) := by
  have key : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r : ℝ) * SlicedNet.middlePoint L.length i +
      (r : ℝ) * SlicedNet.bottomPoint L.length i ∈ Ioo (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2) := by
    intro r hr
    have e : (1 - r : ℝ) * SlicedNet.middlePoint L.length i +
        (r : ℝ) * SlicedNet.bottomPoint L.length i =
          ⟨SlicedNet.abscissa L.length i, (1 - r) / 2⟩ := by
      apply Complex.ext
      · simp [SlicedNet.middlePoint, SlicedNet.bottomPoint]
        ring
      · simp [SlicedNet.middlePoint, SlicedNet.bottomPoint]
        ring
    rw [e]
    exact ⟨Collar.abscissa_mem i.2, by simp only; linarith [hr.2], by simp only; linarith [hr.1]⟩
  obtain ⟨r, hr, e⟩ := (Collar.exists_path_eq_iff _ _ (L.get i) _).1 ⟨t, ht, rfl⟩
  exact e ▸ key r hr

variable {S : Type s} [TopologicalSpace S] {g : ℂ → S} {D : GraphData C S}

/-- A graph keeps the pictures in a set that a move fixes, with any parameters on its edges. -/
theorem presents_of_fix {h : ℂ → S} {N : SlicedNet C L} (hp : (topData D).Presents h N)
    {Φ : S → S} (hΦ : Injective Φ) (hfix : ∀ x ∈ h '' unitSquare, Φ x = x)
    {φ : Fin D.numEdges → ℝ → ℝ} (hφ : ∀ e, IsTimeChange (φ e)) :
    (topData { mapData Φ D with edge := fun e => (Φ ∘ D.edge e) ∘ φ e }).Presents h N := by
  have hback : ∀ x, Φ x ∈ h '' unitSquare → x ∈ h '' unitSquare := fun x hx => by
    rwa [← hΦ (hfix _ hx)]
  have hsq : ∀ s ∈ N.segments, ∀ t ∈ Icc (0 : ℝ) 1, h (s.path t) ∈ h '' unitSquare :=
    fun s hs t ht => mem_image_of_mem h
      ⟨Ioo_subset_Icc_self (path_mem N hs ht).1, Ico_subset_Icc_self (path_mem N hs ht).2⟩
  choose χ hχ hχφ using fun e => (hφ e).exists_inverse
  have hrun : ∀ s ∈ N.segments, ∀ e ψ, (topData D).RunsAlong h s e ψ →
      (topData { mapData Φ D with edge := fun e => (Φ ∘ D.edge e) ∘ φ e }).RunsAlong h s e
        (χ e ∘ ψ) := fun s hs e ψ ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, (hχ e).strictMonoOn.comp h2 h4, (hχ e).continuousOn.comp h3 h4, (hχ e).mapsTo.comp h4,
      fun t ht => (congrArg (Φ ∘ D.edge e) (hχφ e _ (h4 ht))).trans
        ((congrArg Φ (h5 t ht)).trans (hfix _ (hsq s hs t ht)))⟩
  refine ⟨fun s hs => ?_, fun e t ht hm => ?_, fun w hw => ?_, fun v hv => ?_⟩
  · obtain ⟨e, ψ, h'⟩ := hp.segment s hs
    exact ⟨e, _, hrun s hs e ψ h'⟩
  · have hm' := hback _ hm
    obtain ⟨s, hs, u, hu, e'⟩ := hp.edge_mem e (φ e t) ((hφ e).mapsTo ht) hm'
    exact ⟨s, hs, u, hu, (hfix _ hm').trans e'⟩
  · obtain ⟨v, hv, he, hc, hs⟩ := hp.vertex w hw
    have hw' : w.point ∈ unitSquare := by
      obtain ⟨-, -, -, -, h4⟩ := Collar.exists_bottom N
      exact ⟨Ioo_subset_Icc_self (h4 w hw).1, (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (h4 w hw).2.1,
        (h4 w hw).2.2.le⟩
    refine ⟨v, (congrArg Φ hv).trans (hfix _ (mem_image_of_mem h hw')), he, hc, fun i => ?_⟩
    obtain ⟨a, ψ, ha, hr, hend⟩ := hs i
    refine ⟨a, _, ha, hrun _ (Collar.exists_segment_eq N w hw i).1 _ _ hr, ?_⟩
    obtain ⟨e, _ | _⟩ := a
    · exact (congrArg (χ e) hend).trans (hχ e).one
    · exact (congrArg (χ e) hend).trans (hχ e).zero
  · have hv' := hback _ hv
    obtain ⟨w, hw, e⟩ := hp.vertex_mem v hv'
    exact ⟨w, hw, (hfix _ hv').trans e⟩

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {U : Set S}

/-- Where an edge meets the disc above a quarter of its height it is inside the disc. -/
theorem IsPicture.mem_openUnitSquare (hg : IsEmbeddedDisc σ U g) {N : SlicedNet C L}
    (hN : IsPicture (topData D) g N) {e : Fin D.numEdges} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ unitSquare) (h4 : 1 / 4 ≤ z.im) (he : D.edge e t = g z) :
    z ∈ openUnitSquare := by
  rcases hN.edge_mem e t ht ⟨z, hz, he.symm⟩ with h | ⟨i, u, hu, e'⟩
  · obtain ⟨s, hs, u, hu, e'⟩ := hN.presents.edge_mem e t ht h
    have hm := path_mem N hs hu
    have hsq : SlicedNet.squeeze (s.path u) ∈ openUnitSquare := ⟨hm.1, by
      constructor <;> simp only [SlicedNet.squeeze] <;> linarith [hm.2.1, hm.2.2]⟩
    rwa [hg.injOn hz (openUnitSquare_subset hsq) (he.symm.trans e')]
  · have hm := strand_path_mem i hu
    have hz' := hg.injOn hz ⟨Ioo_subset_Icc_self hm.1, hm.2.1, hm.2.2.trans (by norm_num)⟩
      (he.symm.trans e')
    exact ⟨hz' ▸ hm.1, by linarith, hz' ▸ hm.2.2.trans_lt (by norm_num)⟩

/-- **A graph that is a picture in a piecewise-linear disc is piecewise linear** inside the disc. -/
theorem IsPicture.isPLNear
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    (hD : G.toGraphData = topData D) (hg : IsEmbeddedDisc σ U g) {N : SlicedNet C L}
    (hN : IsPicture (topData D) g N) {e : Fin D.numEdges} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hte : D.edge e t ∈ g '' openUnitSquare) : IsPLNear (D.edge e) t := by
  have hc : ∀ e, ContinuousOn (D.edge e) (Icc 0 1) := by
    have := G.continuousOn_edge
    rw [hD] at this
    exact this
  have hpath : ∀ (s : SlicedNet.Segment C) (u : ℝ),
      s.squeeze.path u = SlicedNet.squeeze (s.path u) := fun s u =>
    (Collar.squeeze_line _ _ _).symm
  have hsq : ∀ s ∈ N.segments.map SlicedNet.Segment.squeeze ++ List.ofFn (StringNet.strand L),
      ∀ u ∈ Icc (0 : ℝ) 1, s.path u ∈ BordismPresentation.StringNet.unitSquare := by
    intro s hs u hu
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
      have h := path_mem N hs' hu
      rw [hpath]
      exact ⟨Ioo_subset_Icc_self h.1, by
        constructor <;> simp only [SlicedNet.squeeze] <;> linarith [h.2.1, h.2.2]⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
      have h := strand_path_mem i hu
      exact ⟨Ioo_subset_Icc_self h.1, h.2.1, h.2.2.trans (by norm_num)⟩
  refine isPLNear_of_segments G hD hg (fun s hs =>
    BordismPresentation.StringNets.isPiece_unitSquare.convex.segment_subset
      (by simpa [SlicedNet.Segment.path] using hsq s hs 0 (left_mem_Icc.2 zero_le_one))
      (by simpa [SlicedNet.Segment.path] using hsq s hs 1 (right_mem_Icc.2 zero_le_one)))
    (fun s hs => ?_) ht ?_
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
      obtain ⟨e, φ, h1, h2, h3, h4, h5⟩ := hN.presents.segment s hs'
      exact ⟨e, φ, h1, h2, h3, h4, fun u hu => (h5 u hu).trans (congrArg g (hpath s u).symm)⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
      exact hN.strand i
  · have hO := (isOpen_image_disc hg isOpen_openUnitSquare Subset.rfl).mem_nhds hte
    filter_upwards [hc e t ht hO, self_mem_nhdsWithin] with r hr hrI
    rcases hN.edge_mem e r hrI (image_mono openUnitSquare_subset hr) with h | ⟨i, u, hu, e'⟩
    · obtain ⟨s, hs, u, hu, e'⟩ := hN.presents.edge_mem e r hrI h
      exact ⟨s.squeeze, List.mem_append.2 (.inl (List.mem_map_of_mem hs)), u, hu,
        e'.trans (congrArg g (hpath s u).symm)⟩
    · exact ⟨_, List.mem_append.2 (.inr (List.mem_ofFn.2 ⟨i, rfl⟩)), u, hu, e'⟩

/-- **Pictures become piecewise linear together**: graphs that are pictures in one piecewise-linear
disc and agree outside the pictures are moved to piecewise-linear graphs which do so, by one move
that fixes the pictures. In a closed set near which the graphs are piecewise linear nothing
changes. -/
theorem exists_pl_pictures (hU : IsOpen U) {n : ℕ} (i₀ : Fin n)
    (hg : IsEmbeddedDisc σ U g) {Q : Fin n → Canon.StringNet.ColouredGraph (topOrientation σ) U
      (∅ : Canon.StringNet.BoundaryValue S C)} {D : Fin n → GraphData C S}
    (hD : ∀ i, (Q i).toGraphData = topData (D i)) {N : Fin n → SlicedNet C L}
    (hQ : ∀ i, IsPicture (Q i).toGraphData g (N i))
    (ha : ∀ i j, (Q i).AgreeOutside (Q j).toGraphData ((g ∘ SlicedNet.squeeze) '' unitSquare))
    {F O : Set S} (hF : IsClosed F) (hO : IsOpen O) (hFO : F ⊆ O)
    (hDO : ∀ i, IsPLIn σ U O (D i)) :
    ∃ (Γ : Fin n → ColouredGraph C σ U)
      (Q' : Fin n → Canon.StringNet.ColouredGraph (topOrientation σ) U
        (∅ : Canon.StringNet.BoundaryValue S C)),
      (∀ i, IsIsotopicRel F (Q i) (Q' i) ∧ IsIsotopicRel F (Q' i) (topGraph (Γ i))) ∧
      (∀ i, (topData (Γ i).toGraphData).Presents (g ∘ SlicedNet.squeeze) (N i)) ∧
      ∀ i j, (Γ i).AgreeOutside (Γ j).toGraphData ((g ∘ SlicedNet.squeeze) '' unitSquare) := by
  have := σ.t2Space
  have hQ' : ∀ i, IsPicture (topData (D i)) g (N i) := fun i => hD i ▸ hQ i
  have hg' := isEmbeddedDisc_squeeze hg
  set P := (g ∘ SlicedNet.squeeze) '' unitSquare with hP
  set K := g '' (unitSquare ∩ {z | 1 / 4 ≤ z.im}) with hK
  have hsq : ∀ z ∈ unitSquare, SlicedNet.squeeze z ∈ unitSquare ∩ {z | 1 / 2 ≤ z.im} :=
    fun z hz => ⟨⟨hz.1, by constructor <;> simp only [SlicedNet.squeeze] <;>
      linarith [hz.2.1, hz.2.2]⟩, by
        show 1 / 2 ≤ (1 + z.im) / 2
        linarith [hz.2.1]⟩
  have hcpt : IsCompact unitSquare := BordismPresentation.StringNets.isCompact_unitSquare
  have hKc : IsClosed K := ((hcpt.inter_right (isClosed_le continuous_const
    Complex.continuous_im)).image_of_continuousOn ((continuousOn_disc hg).mono
      inter_subset_left)).isClosed
  have hPc : IsClosed P := (hcpt.image_of_continuousOn (continuousOn_disc hg')).isClosed
  have hPK : P ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨(hsq z hz).1, (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (hsq z hz).2⟩, rfl⟩
  have hc : ∀ i e, ContinuousOn ((D i).edge e) (Icc 0 1) := fun i => by
    have := (Q i).continuousOn_edge
    rwa [hD i] at this
  -- a neighbourhood of the parts of the graphs in `F`
  obtain ⟨K₁, hK₁, hFK₁, hK₁O, hFK⟩ := exists_isClosed_between hF hO hFO
    (isCompact_iUnion fun i => isCompact_iUnion fun e =>
      isCompact_Icc.image_of_continuousOn (hc i e))
  -- points of the edges in `K` are inside the disc
  have hin : ∀ i e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ unitSquare, 1 / 4 ≤ z.im →
      (D i).edge e t = g z → z ∈ openUnitSquare := fun i e t ht z hz h4 he =>
    (hQ' i).mem_openUnitSquare hg ht hz h4 he
  -- a move that makes the first graph piecewise linear
  obtain ⟨H, m, hm, hH, hfix, -, -, hstar, hpl⟩ := exists_isMoveFamily_pl hU (Q i₀) (hD i₀)
    (hKc.union hK₁)
    (fun v hv => hv.elim (fun ⟨z, hz, e⟩ => hasPLStar_of_presents (Q i₀) (hD i₀) hg'
      (hQ i₀).presents ((hQ' i₀).vertex_mem v ⟨z, hz.1, e⟩)) fun h => (hDO i₀).star v (hK₁O h))
    (fun e t ht h => h.elim (fun ⟨z, hz, he⟩ => (hQ' i₀).isPLNear (Q i₀) (hD i₀) hg ht
      ⟨z, hin i₀ e t ht z hz.1 hz.2 he.symm, he⟩) fun h =>
        (hDO i₀).isPLNear hO (hc i₀ e) ht (hK₁O h))
    one_pos (V := fun _ => univ) (fun _ => univ_mem) (W := fun _ _ => univ)
    (fun _ _ => isOpen_univ) fun _ _ => mapsTo_univ _ _
  have hH' : Canon.StringNet.IsMoveFamily (topOrientation σ) U
      (range (∅ : Canon.StringNet.BoundaryValue S C).point) H := by
    have h : range (∅ : Canon.StringNet.BoundaryValue S C).point = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨b, _⟩ => b.elim0
    rwa [h]
  have hΦ := hH'.isMove 1
  have hPfix : ∀ x ∈ P, H 1 x = x := fun x hx => hfix 1 x (.inl (hPK hx))
  have hback : ∀ x, H 1 x ∈ K₁ → H 1 x = x := fun x hx => hΦ.injective (hfix 1 _ (.inr hx))
  have himg : H 1 '' P = P := (image_congr hPfix).trans (image_id' P)
  have hpl₀ : ∀ e, IsPLBetween (H 1 ∘ (D i₀).edge e) 0 1 := fun e => by
    obtain ⟨φ, hφ, -, hφp, -⟩ := exists_timeChange (N := 1 * m) (by simpa using hm) (hpl e)
    exact ⟨φ, hφ.zero, hφ.one, hφ.strictMonoOn, hφ.continuousOn, hφp⟩
  have hagree : ∀ i j, (mapData (H 1) (D i)).AgreeOutside (mapData (H 1) (D j)) P := fun i j => by
    have h := ha i j
    rw [hD i, hD j] at h
    have h' := BordismPresentation.StringNets.AgreeOutside.mapData (φ := H 1)
      (⟨occursOutside_of_topData h.1, occursOutside_of_topData h.2⟩ :
        (D i).AgreeOutside (D j) P)
    rwa [himg] at h'
  -- it makes the other graphs piecewise linear as well
  have key : ∀ i, ∃ (Γ : ColouredGraph C σ U) (φ : Fin (D i).numEdges → ℝ → ℝ),
      Γ.toGraphData = { mapData (H 1) (D i) with edge := fun e => (H 1 ∘ (D i).edge e) ∘ φ e } ∧
        (∀ e, IsTimeChange (φ e)) ∧ IsIsotopicRel F ((Q i).mapMove hΦ) (topGraph Γ) := by
    intro i
    have hD' : ((Q i).mapMove hΦ).toGraphData = topData (mapData (H 1) (D i)) :=
      congrArg (fun E : Canon.StringNet.GraphData ∅ => E.map (H 1)) (hD i)
    have hinj : Injective (D i).vertex := by
      have := (Q i).vertex_injective
      rw [hD i] at this
      exact this
    have hc' : ∀ e, ContinuousOn ((mapData (H 1) (D i)).edge e) (Icc 0 1) := fun e =>
      hΦ.continuous.comp_continuousOn (hc i e)
    have hout : ∀ {x}, x ∉ P → H 1 x ∉ P := fun {x} hx h => by
      rw [← himg] at h
      exact hx (hΦ.injective.mem_set_image.1 h)
    have hnear : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, IsPLNear ((mapData (H 1) (D i)).edge e) t := by
      intro e t ht
      by_cases h : (D i).edge e t ∈ P
      · obtain ⟨z, hz, he⟩ := h
        have h4 : 1 / 4 < (SlicedNet.squeeze z).im :=
          (by norm_num : (1 / 4 : ℝ) < 1 / 2).trans_le (hsq z hz).2
        have hz' := hin i e t ht _ (hsq z hz).1 h4.le he.symm
        refine ((hQ' i).isPLNear (Q i) (hD i) hg ht ⟨_, hz', he⟩).congr ht ?_
        filter_upwards [hc i e t ht ((isOpen_image_disc hg (isOpen_openUnitSquare.inter
          (isOpen_lt continuous_const Complex.continuous_im)) inter_subset_left).mem_nhds
            ⟨_, ⟨hz', h4⟩, he⟩)] with r hr
        obtain ⟨w, hw, hwr⟩ := hr
        exact hfix 1 _ (.inl ⟨w, ⟨openUnitSquare_subset hw.1, (show 1 / 4 < w.im from hw.2).le⟩,
          hwr⟩)
      · exact isPLNear_of_occursOutside hPc (hagree i i₀).1 hpl₀ (hc' e) ht (hout h)
    have hiso : ∀ᶠ n : ℕ in atTop, _ := eventually_exists_isIsotopicRel ((Q i).mapMove hΦ) hD'
      (fun e => isPLBetween_of_isPLNear (hnear e))
      (fun v => by
        by_cases h : (D i).vertex v ∈ P
        · refine hasPLStar_of_presents ((Q i).mapMove hΦ) hD' hg' (N := N i) ?_ (v := v)
            (show H 1 ((D i).vertex v) ∈ P from (hPfix _ h).symm ▸ h)
          rw [hD']
          exact presents_of_fix (hQ' i).presents hΦ.injective hPfix (φ := fun _ => id)
            fun _ => ⟨strictMonoOn_id, continuousOn_id, rfl, rfl⟩
        · exact hasPLStar_of_occursOutside hPc (hagree i i₀).1 (fun w _ => hstar w)
            (hΦ.injective.comp hinj) hc' (hout h)) hF (K := K₁)
      (fun e t ht h => by
        have h1 : H 1 ((D i).edge e t) = (D i).edge e t := hback _ (hFK₁ h)
        change H 1 ((D i).edge e t) ∈ _ at h
        change H 1 ((D i).edge e t) ∈ _
        rw [h1] at h ⊢
        exact hFK ⟨h, mem_iUnion₂.2 ⟨i, e, t, ht, rfl⟩⟩)
      fun e x y hxy h => isPLMap_congr ((hDO i).edge e x y hxy fun r hr =>
        hK₁O (hback _ (h hr) ▸ h hr)) fun r hr => hback _ (h hr)
    obtain ⟨_, Γ, φ, hΓ, hφ, hiso⟩ := hiso.exists
    exact ⟨Γ, φ, hΓ, fun e => (hφ e).1, hiso⟩
  choose Γ φ hΓ hφ hiso using key
  refine ⟨Γ, fun i => (Q i).mapMove hΦ, fun i => ⟨isIsotopicRel_mapMove (Q i) hH' fun t x hx =>
    hfix t x (.inr (hFK₁ hx)), hiso i⟩, fun i => ?_, fun i j => ?_⟩
  · rw [hΓ i]
    exact presents_of_fix (hQ' i).presents hΦ.injective hPfix (hφ i)
  · have h := agreeOutside_comp (D := mapData (H 1) (D i)) (hφ i) P
    rw [hΓ i, hΓ j]
    exact BordismPresentation.StringNets.AgreeOutside.trans ⟨h.2, h.1⟩
      (BordismPresentation.StringNets.AgreeOutside.trans (hagree i j)
        (agreeOutside_comp (D := mapData (H 1) (D j)) (hφ j) P))

end Links5.StringNet
