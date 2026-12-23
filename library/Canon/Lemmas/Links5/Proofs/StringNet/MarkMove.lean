/-
Topological graphs become piecewise linear near their vertices and near points of their edges.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map
import Canon.Lemmas.Links5.Proofs.StringNet.ArcMove
import Canon.Lemmas.Links5.Proofs.StringNet.DiscMove

/-!
# Graphs become piecewise linear near given points

A topological graph on an oriented piecewise-linear surface is moved near a vertex so that it is a
star in a piecewise-linear disc there, and an arc is moved near an inner point so that it is
piecewise linear there. The moves rest outside given neighbourhoods of the points.

## Main results

* `Links5.StringNet.isPLBetween_of_affine`: straight paths of a piecewise-linear disc.
* `Links5.StringNet.isStar_of_presents`: the picture of one vertex is a star with straight legs.
* `Links5.StringNet.exists_isMoveFamily_star`: the moves near a vertex.
* `Links5.StringNet.exists_isMoveFamily_point`: the moves near an inner point of an arc.
* `Links5.StringNet.HasPLStar.isPLBetween`: half-edges begin piecewise linear at such vertices.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc GraphData unitSquare
  openUnitSquare)
open BordismPresentation.StringNets (squareCentre squareCentre_mem squareCentre_mem_interior mapData
  bottomPoint_mem_frontier isPLMap_comp_affine isPLMap_congr isPiece_unitSquare
  isOpen_openUnitSquare openUnitSquare_subset IsStar.shrink IsStar.mapData)
open Canon.StringNet (IsEmbeddedSquare IsMoveFamily SlicedNet)

universe s v u

section Halve

/-- The map of the square onto its lower half. -/
def halve (z : ℂ) : ℂ :=
  ⟨z.re, z.im / 2⟩

theorem continuous_halve : Continuous halve := by
  have h : halve = fun z : ℂ => (z.re : ℂ) + ((z.im / 2 : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [halve]
  rw [h]
  fun_prop

theorem injective_halve : Injective halve := fun z w h => by
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
  exact Complex.ext h1 (by simpa [halve] using h2)

theorem mapsTo_halve : MapsTo halve unitSquare unitSquare := fun z hz =>
  ⟨hz.1, by simp only [halve]; linarith [hz.2.1], by simp only [halve]; linarith [hz.2.2]⟩

theorem isPlaneOrientationPreservingAt_halve (p : ℂ) :
    Canon.IsPlaneOrientationPreservingAt halve p := by
  refine Canon.isPlaneOrientationPreservingAt_of_isotopy (fun t z => (z.re : ℂ) +
    (((1 - t / 2) * z.im : ℝ) : ℂ) * Complex.I) (by fun_prop) (fun t ht z w h => ?_) ?_ ?_ p
  · have h' := Complex.ext_iff.1 h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add] at h'
    exact Complex.ext h'.1 (mul_left_cancel₀ (by linarith [ht.2]) h'.2)
  · funext z
    apply Complex.ext <;> simp
  · funext z
    apply Complex.ext <;> simp [halve]
    ring

theorem isEmbeddedSquare_halve {S : Type s} [TopologicalSpace S] {o : Canon.SurfaceOrientation S}
    {U : Set S} {h : ℂ → S} (hh : IsEmbeddedSquare o U h) : IsEmbeddedSquare o U (h ∘ halve) :=
  isEmbeddedSquare_comp hh continuous_halve injective_halve mapsTo_halve
    (fun z hz => ⟨hz.1, by simp only [halve]; linarith [hz.2.1],
      by simp only [halve]; linarith [hz.2.2]⟩) isPlaneOrientationPreservingAt_halve

/-- The straight legs of a star go to the segments of the picture of a vertex. -/
theorem halve_path {n i : ℕ} (t : ℝ) :
    halve ((1 - t : ℝ) * (⟨1 / 2, 1 / 2⟩ : ℂ) + (t : ℝ) * (⟨(i + 1 : ℝ) / (n + 1), 0⟩ : ℂ)) =
      (1 - t : ℝ) * SlicedNet.eventPoint 0 0 0 n + (t : ℝ) * SlicedNet.bottomPoint n i := by
  rw [Canon.StringNet.eventPoint_single]
  apply Complex.ext
  · simp [halve, SlicedNet.bottomPoint, SlicedNet.abscissa]
  · simp [halve, SlicedNet.bottomPoint]
    ring

end Halve

section Star

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- **The picture of one vertex is a star with straight legs.** -/
theorem isStar_of_presents [TopologicalSpace S] {D : GraphData C S} (hD : Injective D.vertex)
    {h : ℂ → S} {v : Fin D.numVertices} (hv : D.vertex v ∈ h '' unitSquare)
    (hp : (topData D).Presents h
      (.vertex [] [] .empty ((topData D).ends v) ((topData D).vertexColour v))) :
    D.IsStar (h ∘ halve) unitSquare v ⟨1 / 2, 1 / 2⟩
      ((List.range (D.halfEdges v).length).map fun i : ℕ =>
        ⟨((i : ℝ) + 1) / ((D.halfEdges v).length + 1), 0⟩) := by
  have hlen : ((topData D).ends v).length = (D.halfEdges v).length := List.length_map _
  have hsub : (h ∘ halve) '' unitSquare ⊆ h '' unitSquare := by
    rw [image_comp]
    exact image_mono mapsTo_halve.image_subset
  have hpath : ∀ (i : ℕ) (r : ℝ), h ((1 - r : ℝ) *
      SlicedNet.eventPoint 0 0 0 ((topData D).ends v).length +
        (r : ℝ) * SlicedNet.bottomPoint ((topData D).ends v).length i) =
      (h ∘ halve) ((1 - r : ℝ) * (⟨1 / 2, 1 / 2⟩ : ℂ) +
        (r : ℝ) * (⟨((i : ℝ) + 1) / ((D.halfEdges v).length + 1), 0⟩ : ℂ)) := fun i r => by
    rw [comp_apply, halve_path, hlen]
  obtain ⟨w, hw, hvw⟩ := hp.vertex_mem v hv
  obtain ⟨v', hv', -, -, hlegs⟩ := hp.vertex w hw
  obtain rfl := hD (hvw.trans hv'.symm)
  obtain rfl := List.mem_singleton.1 (show w ∈ [_] from hw)
  refine ⟨squareCentre_mem_interior, ?_, by simp, hvw.trans ?_, fun i a z hi hz => ?_,
    fun w hw => ?_, fun e t ht het => ?_⟩
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    exact bottomPoint_mem_frontier hi
  · simpa using hpath 0 0
  · obtain ⟨hi', hia⟩ := List.getElem?_eq_some_iff.1 hi
    obtain rfl : z = ⟨((i : ℝ) + 1) / ((D.halfEdges v).length + 1), 0⟩ := by
      simpa [hi'] using hz.symm
    obtain ⟨a', φ, ha', ⟨-, hm, hc, hI, hφ⟩, h0⟩ := hlegs ⟨i, hlen.symm ▸ hi'⟩
    obtain rfl : a = a' := Option.some_injective _ (hi.symm.trans ha')
    have hget : ((topData D).ends v).get ⟨i, hlen.symm ▸ hi'⟩ = (D.colour a.1, a.2) := by
      subst hia
      exact List.getElem_map _
    have hg : ∀ t ∈ Icc (0 : ℝ) 1, D.edge a.1 (φ t) = (h ∘ halve)
        ((1 - cond a.2 t (1 - t) : ℝ) * (⟨1 / 2, 1 / 2⟩ : ℂ) + (cond a.2 t (1 - t) : ℝ) *
          (⟨((i : ℝ) + 1) / ((D.halfEdges v).length + 1), 0⟩ : ℂ)) := fun t ht => by
      refine (hφ t ht).trans ?_
      rw [← hpath]
      refine (congrArg (fun s => h (SlicedNet.Segment.path s t)) (outgoing_nil _ _)).trans ?_
      rw [endSegment_path, hget]
    obtain ⟨e, b⟩ := a
    cases b with
    | true => exact ⟨φ, h0, hm, hc, hI, fun t ht => by simpa [GraphData.germ] using hg t ht⟩
    | false =>
      have hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨fun t => 1 - φ (1 - t), by simpa [sub_eq_zero] using h0.symm, fun x hx y hy hxy => ?_,
        continuousOn_const.sub (hc.comp (by fun_prop) hs), fun t ht => hs _ (hI (hs t ht)),
        fun t ht => ?_⟩
      · have := hm (hs y hy) (hs x hx) (by linarith)
        linarith
      · simpa [GraphData.germ] using hg (1 - t) (hs t ht)
  · obtain ⟨w', hw', e⟩ := hp.vertex_mem w (hsub hw)
    obtain rfl := List.mem_singleton.1 (show w' ∈ [_] from hw')
    exact hD (e.trans hvw.symm)
  · obtain ⟨s, hs, r, hr, e⟩ := hp.edge_mem e t ht (hsub het)
    rw [segments_singleVertex] at hs
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hs
    rw [outgoing_nil, endSegment_path, hpath] at e
    refine ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 (hlen ▸ i.2), rfl⟩, _, ?_, e.symm⟩
    have hr' : cond (((topData D).ends v).get i).2 r (1 - r) ∈ Icc (0 : ℝ) 1 := by
      cases (((topData D).ends v).get i).2
      · exact ⟨by simpa using hr.2, by simpa using hr.1⟩
      · exact hr
    exact ⟨_, _, sub_nonneg.2 hr'.2, hr'.1, sub_add_cancel _ _, by simp [Complex.real_smul]⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- A disc depends only on the values on the square. -/
theorem isEmbeddedDisc_congr {g' : ℂ → S} (hg : IsEmbeddedDisc σ U g) (e : EqOn g' g unitSquare) :
    IsEmbeddedDisc σ U g' where
  isPLMap := isPLMap_congr hg.isPLMap e
  injOn := hg.injOn.congr e.symm
  mapsTo := hg.mapsTo.congr e.symm
  positive z hz c hc hzc := by
    obtain ⟨u, hu, A, hA, hsel⟩ := hg.positive z hz c hc (e (openUnitSquare_subset hz) ▸ hzc)
    exact ⟨u ∩ openUnitSquare, inter_mem hu (isOpen_openUnitSquare.mem_nhds hz), A, hA,
      fun y hy => (hsel y hy.1).imp fun a ha =>
        ⟨ha.1, (congrArg c (e (openUnitSquare_subset hy.2))).trans ha.2⟩⟩

/-- **Near a vertex a topological graph is moved to a star in a piecewise-linear disc.** -/
theorem exists_isMoveFamily_star (hU : IsOpen U)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    {D : GraphData C S} (hD : G.toGraphData = topData D) (v : Fin D.numVertices) {O : Set S}
    (hO : O ∈ 𝓝 (D.vertex v)) :
    ∃ H : ℝ → S → S, IsMoveFamily (topOrientation σ) U ∅ H ∧ (∀ t, ∀ x ∉ O, H t x = x) ∧
      HasPLStar σ U (mapData (H 1) D) v := by
  have hinj := G.vertex_injective
  have hstar := G.star
  rw [hD] at hinj hstar
  obtain ⟨h, hh, hv, hp⟩ := hstar v
  have hs := isStar_of_presents hinj hv hp
  have hh' := isEmbeddedSquare_halve ⟨hh.isEmbedding, fun z hz => (hh.mapsTo hz).1, hh.positive⟩
  obtain ⟨H, g, r, hr, hH, hf, hg, hHg⟩ := exists_isMoveFamily_disc hU hh' (hs.2.2.2.1 ▸ hO)
  refine ⟨H, hH, hf, H 1 ∘ fun w => (h ∘ halve) (squareCentre + r • (w - squareCentre)),
    isEmbeddedDisc_congr (hg.mono inter_subset_right) fun z hz => ?_, ?_⟩
  · exact hHg z hz
  · simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
      comp_def] using IsStar.mapData (hH.isMove 1).injective (IsStar.shrink hh'.injOn hs
        (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) ⟨hr.1, hr.2.le⟩)

/-- A path that runs along a straight path of a piecewise-linear disc is piecewise linear. -/
theorem isPLBetween_of_affine (hg : IsEmbeddedDisc σ U g) (A : ℝ →ᵃ[ℝ] ℂ)
    (hA : MapsTo A (Icc 0 1) unitSquare) {γ : ℝ → S} {φ : ℝ → ℝ} (hm : StrictMonoOn φ (Icc 0 1))
    (hc : ContinuousOn φ (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, γ (φ t) = g (A t)) :
    IsPLBetween γ (φ 0) (φ 1) :=
  ⟨φ, rfl, rfl, hm, hc, isPLMap_congr (isPLMap_comp_affine hg.isPLMap A hA) h⟩

/-- **Half-edges are piecewise linear near a vertex with a star.** -/
theorem HasPLStar.isPLBetween {D : GraphData C S} {v : Fin D.numVertices} (h : HasPLStar σ U D v)
    {a : Fin D.numEdges × Bool} (ha : a ∈ D.halfEdges v) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, IsPLBetween (D.edge a.1) (cond a.2 0 (1 - ε)) (cond a.2 ε 1) := by
  obtain ⟨g, hg, hm, hq, hl, -, hlegs, -⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨z, hz⟩ : ∃ z, _ = some z :=
    ⟨_, List.getElem?_eq_getElem (hl.symm ▸ (List.getElem?_eq_some_iff.1 hi).1)⟩
  obtain ⟨ψ, h0, hψ, hc, hI, hgerm⟩ := hlegs i a z hi hz
  have hzm := isPiece_unitSquare.frontier_subset (hq z (List.mem_of_getElem? hz))
  -- the first half of the leg
  have hA : ∀ B : ℝ →ᵃ[ℝ] ℝ, MapsTo B (Icc 0 1) (Icc 0 1) →
      MapsTo ((AffineMap.lineMap ⟨1 / 2, 1 / 2⟩ z).comp B : ℝ →ᵃ[ℝ] ℂ) (Icc 0 1) unitSquare :=
    fun B hB t ht => isPiece_unitSquare.convex.lineMap_mem (interior_subset hm) hzm (hB ht)
  have hε : ψ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨h0 ▸ hψ (by simp) (by norm_num) (by norm_num),
      (hψ (by norm_num) (by simp) (by norm_num)).trans_le (hI (right_mem_Icc.2 zero_le_one)).2⟩
  refine ⟨ψ (1 / 2), hε, ?_⟩
  obtain ⟨e, b⟩ := a
  cases b with
  | true =>
    let B : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap 0 (1 / 2)
    have hB : ∀ t, B t = t / 2 := fun t => by
      simp [B, AffineMap.lineMap_apply, div_eq_mul_inv]
    have hBI : MapsTo B (Icc 0 1) (Icc 0 1) := fun t ht => by
      rw [hB]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := isPLBetween_of_affine hg _ (hA B hBI) (γ := D.edge e) (φ := ψ ∘ B)
      (hψ.comp (fun x _ y _ h => by rw [hB, hB]; linarith) hBI)
      (hc.comp B.continuous_of_finiteDimensional.continuousOn hBI) fun t ht => by
        have := hgerm _ (hBI ht)
        simpa [GraphData.germ, AffineMap.lineMap_apply_module, Complex.real_smul] using this
    simpa [hB, h0] using this
  | false =>
    let B : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (1 / 2) 0
    have hB : ∀ t, B t = (1 - t) / 2 := fun t => by
      simp [B, AffineMap.lineMap_apply]
      ring
    have hBI : MapsTo B (Icc 0 1) (Icc 0 1) := fun t ht => by
      rw [hB]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := isPLBetween_of_affine hg _ (hA B hBI) (γ := D.edge e) (φ := fun t => 1 - ψ (B t))
      (fun x hx y hy h => sub_lt_sub_left (hψ (hBI hy) (hBI hx) (by rw [hB, hB]; linarith)) 1)
      (continuousOn_const.sub (hc.comp B.continuous_of_finiteDimensional.continuousOn hBI))
      fun t ht => by
        have := hgerm _ (hBI ht)
        simpa [GraphData.germ, AffineMap.lineMap_apply_module, Complex.real_smul] using this
    simpa [hB, h0] using this

/-- **Near an inner point an arc is moved to a piecewise-linear one.** -/
theorem exists_isMoveFamily_point (hU : IsOpen U) {γ : ℝ → S} {a t b : ℝ} (ht : t ∈ Ioo a b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) {O : Set S} (hO : O ∈ 𝓝 (γ t))
    (hγ : γ t ∈ U) :
    ∃ H : ℝ → S → S, IsMoveFamily (topOrientation σ) U ∅ H ∧ (∀ t, ∀ x ∉ O, H t x = x) ∧
      ∃ a' ∈ Ico a t, ∃ b' ∈ Ioc t b, IsPLBetween (H 1 ∘ γ) a' b' := by
  have := σ.t2Space
  have hV : IsOpen (interior O ∩ U) := isOpen_interior.inter hU
  have hI : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  obtain ⟨a₀, b₀, -, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hI
    (hc.continuousAt hI (hV.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hO, hγ⟩)))
  have h₀ : t ∈ Ioo a₀ b₀ := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.2 hn
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between h₀.1
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_between h₀.2
  have h01 := ht₀'.trans ht₁
  have hsub : Icc t₀ t₁ ⊆ Icc a b := fun r hr => (hs ⟨ht₀.le.trans hr.1, hr.2.trans ht₁'.le⟩).1
  -- the arc near the point is a segment of a plane
  obtain ⟨f, hf, hpos, hfV, hf0, hf1, himg, -⟩ := exists_arcDisc (topOrientation σ) ht₀ h01 ht₁'
    (hc.mono fun r hr => (hs hr).1) (hi.mono fun r hr => (hs hr).1) hV fun r hr =>
      (hs (Ioo_subset_Icc_self hr)).2
  let k : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ 2 two_ne_zero).trans (Homeomorph.addRight (-(1 + .I)))
  obtain ⟨H, g, hH, hfix, hg, hHg⟩ := exists_isMoveFamily_plane (U := U)
    (hf.comp k.isOpenEmbedding) (fun z => Canon.SurfaceOrientation.IsPositiveAt.comp (hpos _)
      (Canon.isPlaneOrientationPreservingAt_affine two_ne_zero _ z) k.continuous.continuousAt
      univ_mem hf.continuous.continuousOn hf.injective.injOn)
    ((range_comp_subset_range _ _).trans (hfV.trans inter_subset_right))
  -- the middle of the square runs along it
  let A : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap ⟨0, 1 / 2⟩ ⟨1, 1 / 2⟩
  have hA : ∀ u, A u = ⟨u, 1 / 2⟩ := fun u => by
    apply Complex.ext <;> simp [A, AffineMap.lineMap_apply]
  have hAm : MapsTo A (Icc 0 1) unitSquare := fun u hu => by
    rw [hA]
    exact ⟨hu, by norm_num, by norm_num⟩
  have hkA : ∀ u, k (A u) = AffineMap.lineMap (-1 : ℂ) 1 u := fun u => by
    rw [hA]
    apply Complex.ext <;> simp [k, AffineMap.lineMap_apply]
    ring
  obtain ⟨φ, h0, h1, hm, hφc, -, hφ⟩ := exists_strictMonoOn_comp (c := γ) (c' := f ∘ k ∘ A)
    h01.le zero_le_one (hc.mono hsub) (hi.mono hsub)
    (hf.continuous.comp (k.continuous.comp A.continuous_of_finiteDimensional)).continuousOn
    (hf.injective.comp (k.injective.comp fun u w e => by simpa [hA] using e)).injOn
    (fun u hu => himg ▸ mem_image_of_mem f (by
      rw [comp_apply, hkA, segment_eq_image_lineMap]
      exact mem_image_of_mem _ hu)) (by simp [hkA, hf0]) (by simp [hkA, hf1])
  refine ⟨H, hH, fun s x hx => hfix s x fun hm => hx (interior_subset
    (hfV (range_comp_subset_range _ _ hm)).1), t₀, ⟨(hsub (left_mem_Icc.2 h01.le)).1, ht₀'⟩, t₁,
    ⟨ht₁, (hsub (right_mem_Icc.2 h01.le)).2⟩, ?_⟩
  rw [← h0, ← h1]
  exact isPLBetween_of_affine hg A hAm hm hφc fun u hu =>
    (congrArg (H 1) (hφ u hu)).trans (hHg _ (hAm hu))

end Star

end Links5.StringNet

end
