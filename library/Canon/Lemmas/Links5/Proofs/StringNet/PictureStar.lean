/-
Pictures in piecewise-linear discs are piecewise linear.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.Links5.Proofs.StringNet.Collar
import Canon.Lemmas.Links5.Proofs.StringNet.PLPath

/-!
# Pictures in a piecewise-linear disc

Where a topological graph is a picture in a piecewise-linear disc, it is piecewise linear up to the
parameters of its edges. The segments that leave a vertex of a picture go down to evenly spaced
points of a line, so they are the affine image of a star.

## Main results

* `Links5.StringNet.hasPLStar_of_presents`: the vertices.
* `Links5.StringNet.isPLNear_of_segments`: the edges.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc IsPLPath GraphData unitSquare
  openUnitSquare)
open BordismPresentation.StringNets (squareCentre isEmbeddedDisc_comp_affine isPiece_unitSquare
  interior_unitSquare openUnitSquare_subset isOpen_openUnitSquare squareCentre_mem continuousOn_disc
  isPLMap_congr isPLMap_segment isPLMap_union)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- A vertex has a piecewise-linear star if its half-edges begin along the legs of an affine star in
a piecewise-linear disc. -/
theorem hasPLStar_of_legs {D : GraphData C S} {g : ℂ → S} (hg : IsEmbeddedDisc σ U g)
    (hinj : Injective D.vertex) (hc : ∀ e, ContinuousOn (D.edge e) (Icc 0 1))
    (h0 : ∀ e, D.edge e 0 = D.vertex (D.source e)) (h1 : ∀ e, D.edge e 1 = D.vertex (D.target e))
    (hin : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, D.edge e t ∉ range D.vertex) {v : Fin D.numVertices}
    (hmem : ∀ a, a ∈ D.halfEdges v ↔ cond a.2 (D.source a.1 = v) (D.target a.1 = v))
    {A : ℂ →ᵃ[ℝ] ℂ} (hA : 0 < LinearMap.det A.linear) (hm : A squareCentre ∈ openUnitSquare)
    (hv : D.vertex v = g (A squareCentre)) {q : ℕ → ℂ}
    (hq : ∀ i, q i = ⟨(i + 1 : ℝ) / ((D.halfEdges v).length + 1), 0⟩)
    (hqA : ∀ i < (D.halfEdges v).length, A (q i) ∈ unitSquare)
    (hleg : ∀ (i : ℕ) a, (D.halfEdges v)[i]? = some a → ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧
      StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, D.germ a (ψ t) = g (A ((1 - t : ℝ) * squareCentre + (t : ℝ) * q i))) :
    HasPLStar σ U D v := by
  have := σ.t2Space
  set n := (D.halfEdges v).length with hn
  have hcU : squareCentre ∈ unitSquare := openUnitSquare_subset squareCentre_mem
  have hmU := openUnitSquare_subset hm
  have hA' : Injective A := by
    obtain ⟨E, hE, -⟩ := BordismPresentation.StringNets.exists_affineEquiv A hA
    rw [← hE]
    exact E.injective
  -- the half-edges begin on the legs
  have hε : ∀ a : Fin D.numEdges × Bool, ∃ ε : ℝ, (ε ≤ 0 → a ∉ D.halfEdges v) ∧
      ∀ s ∈ Ico 0 ε, ∃ i < n, ∃ u ∈ Icc (0 : ℝ) 1,
        D.germ a s = g (A ((1 - u : ℝ) * squareCentre + (u : ℝ) * q i)) := by
    intro a
    by_cases ha : a ∈ D.halfEdges v
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨ψ, ψ0, ψm, ψc, -, hψ⟩ := hleg i a hi
      refine ⟨ψ 1, fun h => absurd (ψm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        zero_lt_one) (by rw [ψ0]; exact not_lt.2 h), fun s hs => ?_⟩
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one ψc
        (ψ0.symm ▸ Ico_subset_Icc_self hs)
      exact ⟨i, (List.getElem?_eq_some_iff.1 hi).1, u, hu, hψ u hu⟩
    · exact ⟨0, fun _ => ha, fun s hs => absurd (hs.1.trans_lt hs.2) (lt_irrefl 0)⟩
  choose ε hε0 hεl using hε
  -- the rest of the graph is away from the vertex
  let R : Set S := (⋃ e, D.edge e '' (Icc (ε (e, true)) (1 - ε (e, false)) ∩ Icc 0 1)) ∪
    D.vertex '' {v}ᶜ
  have hR : IsClosed R := (isClosed_iUnion_of_finite fun e => ((isCompact_Icc.inter_left
    isClosed_Icc).image_of_continuousOn ((hc e).mono inter_subset_right)).isClosed).union
    (toFinite _).isClosed
  have hvR : g (A squareCentre) ∉ R := by
    rw [← hv]
    rintro (h | ⟨w, hw, h⟩)
    · obtain ⟨e, t, ⟨⟨ht0, ht1⟩, ht⟩, h⟩ := mem_iUnion.1 h
      rcases eq_or_lt_of_le ht.1 with rfl | h0'
      · exact hε0 _ ht0 ((hmem _).2 (hinj ((h0 e).symm.trans h)))
      rcases eq_or_lt_of_le ht.2 with rfl | h1'
      · exact hε0 (e, false) (by linarith) ((hmem _).2 (hinj ((h1 e).symm.trans h)))
      · exact hin e t ⟨h0', h1'⟩ ⟨v, h.symm⟩
    · exact hw (hinj h)
  -- a small affine square around the vertex
  obtain ⟨δ, hδ, hδR⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_openUnitSquare.mem_nhds hm)
    (((continuousOn_disc hg).continuousAt (mem_of_superset (isOpen_openUnitSquare.mem_nhds hm)
      openUnitSquare_subset)).preimage_mem_nhds (hR.isOpen_compl.mem_nhds hvR)))
  obtain ⟨M, hM⟩ := (BordismPresentation.StringNets.isCompact_unitSquare.image
    A.continuous_of_finiteDimensional).isBounded.subset_closedBall (A squareCentre)
  have hM0 : 0 ≤ M := dist_nonneg.trans (hM (mem_image_of_mem A hcU))
  set r : ℝ := min 1 (δ / (M + 1)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  let B : ℂ →ᵃ[ℝ] ℂ := (AffineMap.homothety (A squareCentre) r).comp A
  have hB (z : ℂ) : B z = A squareCentre + r • (A z - A squareCentre) := by
    simp [B, AffineMap.homothety_apply, add_comm]
  have hBR : ∀ z ∈ unitSquare, B z ∈ openUnitSquare ∧ g (B z) ∉ R := fun z hz => by
    refine hδR (Metric.mem_ball.2 ?_)
    rw [hB, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
    have h2 : ‖A z - A squareCentre‖ ≤ M := by
      rw [← dist_eq_norm]
      exact hM (mem_image_of_mem A hz)
    calc r * ‖A z - A squareCentre‖ ≤ δ / (M + 1) * M :=
          mul_le_mul (min_le_right _ _) h2 (norm_nonneg _) (by positivity)
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hdet : 0 < LinearMap.det B.linear := by
    rw [AffineMap.comp_linear, LinearMap.det_comp, AffineMap.homothety_linear, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    positivity
  have hAcomb (u : ℝ) (z : ℂ) : A ((1 - u : ℝ) * squareCentre + (u : ℝ) * z) =
      A squareCentre + u • (A z - A squareCentre) := by
    have h : ((1 - u : ℝ) * squareCentre + (u : ℝ) * z : ℂ) =
        AffineMap.lineMap squareCentre z u := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
      push_cast
      ring
    rw [h, AffineMap.apply_lineMap, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hBcomb (u : ℝ) (z : ℂ) : B ((1 - u : ℝ) * squareCentre + (u : ℝ) * z) =
      A ((1 - r * u : ℝ) * squareCentre + (r * u : ℝ) * z) := by
    rw [hB, hAcomb, hAcomb, add_sub_cancel_left, smul_smul]
  have hlist : ∀ z ∈ (List.range n).map fun i : ℕ => (⟨(i + 1 : ℝ) / (n + 1), 0⟩ : ℂ),
      ∃ i < n, z = q i := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    exact ⟨i, List.mem_range.1 hi, (hq i).symm⟩
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrI : MapsTo (fun t => r * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨mul_nonneg hr0.le ht.1, mul_le_one₀ hr1 ht.1 ht.2⟩
  refine ⟨g ∘ B, isEmbeddedDisc_comp_affine hg B hdet fun z hz => openUnitSquare_subset
    (hBR z hz).1, ?_⟩
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map, comp_def]
  refine ⟨BordismPresentation.StringNets.squareCentre_mem_interior, fun z hz => ?_, by simp,
    hv.trans (congrArg g (by rw [hB, sub_self, smul_zero, add_zero])), fun i a z ha hz => ?_,
    fun w hw => ?_, fun e t ht he => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hlist z hz
    rw [BordismPresentation.StringNets.isCompact_unitSquare.isClosed.frontier_eq,
      interior_unitSquare, hq]
    have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    exact ⟨⟨⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, le_rfl, zero_le_one⟩,
      fun h => lt_irrefl _ h.2.1⟩
  · obtain ⟨ψ, ψ0, ψm, ψc, ψI, hψ⟩ := hleg i a ha
    have hi := (List.getElem?_eq_some_iff.1 ha).1
    obtain rfl : q i = z := by
      rw [List.getElem?_map, List.getElem?_range hi] at hz
      exact (hq i).trans (Option.some_inj.1 hz)
    refine ⟨fun t => ψ (r * t), by simp [ψ0], fun x hx y hy hxy => ψm (hrI hx) (hrI hy)
      (mul_lt_mul_of_pos_left hxy hr0), ψc.comp (by fun_prop) hrI, ψI.comp hrI, fun t ht => ?_⟩
    exact (hψ _ (hrI ht)).trans (congrArg g (hBcomb t (q i)).symm)
  · obtain ⟨z, hz, hzw⟩ := hw
    by_contra hne
    exact (hBR z hz).2 (.inr ⟨w, hne, hzw.symm⟩)
  · obtain ⟨y, hy, hye⟩ := he
    obtain ⟨i, hi, u, hu, hei⟩ : ∃ i < n, ∃ u ∈ Icc (0 : ℝ) 1,
        D.edge e t = g (A ((1 - u : ℝ) * squareCentre + (u : ℝ) * q i)) := by
      by_cases h2 : t < ε (e, true)
      · exact hεl (e, true) t ⟨ht.1, h2⟩
      by_cases h3 : 1 - t < ε (e, false)
      · obtain ⟨i, hi, u, hu, h4⟩ := hεl (e, false) (1 - t) ⟨by linarith [ht.2], h3⟩
        refine ⟨i, hi, u, hu, h4 ▸ ?_⟩
        simp [GraphData.germ]
      · exact absurd (.inl (mem_iUnion.2 ⟨e, t, ⟨⟨not_lt.1 h2, by linarith⟩, ht⟩, hye.symm⟩))
          (hBR y hy).2
    have hy' := hg.injOn (openUnitSquare_subset (hBR y hy).1) (by
      rw [hAcomb]
      exact isPiece_unitSquare.convex.add_smul_sub_mem hmU (hqA i hi) hu) (hye.trans hei)
    obtain rfl : y = (1 - u / r : ℝ) * squareCentre + (u / r : ℝ) * q i := by
      refine hA' ?_
      rw [hB, hAcomb, add_right_inj] at hy'
      rw [hAcomb, div_eq_inv_mul, mul_smul, ← hy', smul_smul, inv_mul_cancel₀ hr0.ne', one_smul,
        add_sub_cancel]
    have hur : u / r ≤ 1 := by
      have h2 := hy.2.1
      simp only [hq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at h2
      linarith
    refine ⟨q i, List.mem_map.2 ⟨i, List.mem_range.2 hi, (hq i).symm⟩, _, ?_, hye⟩
    rw [segment_eq_image]
    exact ⟨u / r, ⟨div_nonneg hu.1 hr0.le, hur⟩, by simp [Complex.real_smul]⟩

section Picture

open Canon.StringNet (SlicedNet)
open Canon.StringNet.SlicedNet

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- The half-edges at the vertex `w` of a picture go down to evenly spaced points of a line. -/
def IsStarVertex (w : PictureVertex C) : Prop :=
  ∃ α β κ c d : ℝ, 0 < α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ 0 < c ∧ 0 ≤ d ∧ d ≤ 1 ∧
    w.point = ⟨α / 2 + β + κ / 2, c / 2 + d⟩ ∧ w.point ∈ openUnitSquare ∧
    ∀ i : Fin w.ends.length, w.segment i = endSegment w.point
      ⟨α * ((i + 1 : ℝ) / (w.ends.length + 1)) + β, d⟩ (w.ends.get i)

theorem IsStarVertex.squeeze {w : PictureVertex C} (h : IsStarVertex w) :
    IsStarVertex w.squeeze := by
  obtain ⟨α, β, κ, c, d, hα, hβ, hαβ, hc, hd, hd1, hp, hpU, hs⟩ := h
  refine ⟨α, β, κ, c / 2, (1 + d) / 2, hα, hβ, hαβ, half_pos hc, by linarith, by linarith, ?_,
    ⟨hpU.1, ?_, ?_⟩, fun i => ?_⟩
  · change SlicedNet.squeeze w.point = _
    rw [hp]
    refine Complex.ext rfl ?_
    simp only [SlicedNet.squeeze]
    ring
  · change 0 < (1 + w.point.im) / 2
    linarith [hpU.2.1]
  · change (1 + w.point.im) / 2 < 1
    linarith [hpU.2.2]
  · change (w.segment i).squeeze = _
    rw [hs i]
    change _ = endSegment (SlicedNet.squeeze w.point)
      (SlicedNet.squeeze ⟨α * ((i + 1 : ℝ) / (w.ends.length + 1)) + β, d⟩) (w.ends.get i)
    unfold endSegment
    cases (w.ends.get i).2 <;> rfl

theorem isStarVertex_outgoing (l r ends : List (C × Bool)) (φ : 𝟙_ C ⟶ Canon.endsObject id ends) :
    IsStarVertex (C := C)
      ⟨eventPoint l.length r.length 0 ends.length, ends, φ, outgoing l r ends⟩ := by
  have hM : (0 : ℝ) < l.length + ends.length + r.length + 1 := by positivity
  set α : ℝ := (ends.length + 1) / (l.length + ends.length + r.length + 1) with hα
  set β : ℝ := l.length / (l.length + ends.length + r.length + 1) with hβ
  refine ⟨α, β, 2 * ((eventPoint l.length r.length 0 ends.length).re - α / 2 - β), 1 / 2, 0,
    by positivity, by positivity, ?_, by norm_num, le_rfl, zero_le_one, ?_, ?_, fun i => ?_⟩
  · rw [hα, hβ, ← add_div, div_le_one hM]
    linarith [(r.length.cast_nonneg : (0 : ℝ) ≤ r.length)]
  · apply Complex.ext
    · ring
    · norm_num [eventPoint]
  · have h := Collar.eventPoint_mem l.length r.length 0 ends.length
    exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
  · change endSegment _ (bottomPoint _ _) _ = _
    congr 1
    apply Complex.ext
    · simp only [bottomPoint, abscissa, hα, hβ]
      push_cast
      field_simp
      ring
    · rfl

/-- The vertices of a picture. -/
theorem isStarVertex {L : List (C × Bool)} (N : SlicedNet C L) {w : PictureVertex C}
    (hw : w ∈ N.vertices) : IsStarVertex w := by
  have hsq {N : List (PictureVertex C)} {w} (hN : ∀ w ∈ N, IsStarVertex w)
      (hw : w ∈ N.map PictureVertex.squeeze) : IsStarVertex w := by
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    exact (hN w hw').squeeze
  induction N generalizing w with
  | empty => simp [vertices] at hw
  | vertex l r N ends φ ih =>
    rcases List.mem_append.1 hw with hw | hw
    · exact hsq (fun w hw => ih hw) hw
    · rw [List.mem_singleton.1 hw]
      exact isStarVertex_outgoing l r ends φ
  | birth l r N a ih => exact hsq (fun w hw => ih hw) hw
  | death l r a N ih => exact hsq (fun w hw => ih hw) hw

end Picture

/-- The affine map with the given coefficients. -/
theorem exists_affineMap (α β κ c d : ℝ) : ∃ A : ℂ →ᵃ[ℝ] ℂ, LinearMap.det A.linear = α * c ∧
    ∀ z, A z = ⟨α * z.re + β + κ * z.im, c * z.im + d⟩ := by
  let f : ℂ →ₗ[ℝ] ℂ :=
    { toFun z := ⟨α * z.re + κ * z.im, c * z.im⟩
      map_add' z w := Complex.ext (by simp; ring) (by simp; ring)
      map_smul' r z := Complex.ext (by simp; ring) (by simp; ring) }
  refine ⟨f.toAffineMap + AffineMap.const ℝ ℂ ⟨β, d⟩, ?_, fun z => Complex.ext ?_ ?_⟩
  · rw [AffineMap.add_linear, AffineMap.const_linear, add_zero, LinearMap.toAffineMap_linear,
      ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [f, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
  · simp [f]
    ring
  · simp [f]

/-- A vertex of a picture in a piecewise-linear disc has a piecewise-linear star. -/
theorem hasPLStar_of_presents
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    {D : GraphData C S} (hD : G.toGraphData = topData D) {g : ℂ → S} (hg : IsEmbeddedDisc σ U g)
    {L : List (C × Bool)} {N : Canon.StringNet.SlicedNet C L} (hp : G.Presents g N)
    {v : Fin D.numVertices} (hv : D.vertex v ∈ g '' unitSquare) : HasPLStar σ U D v := by
  obtain ⟨_, hvi, hce, he0, he1, _, hem, _, _, _, _, hmh, _⟩ := G
  subst hD
  obtain ⟨w, hw, hvw⟩ := hp.vertex_mem v hv
  obtain ⟨v', hv', he, -, hleg⟩ := hp.vertex w hw
  obtain rfl : v' = v := hvi (hv'.trans hvw.symm)
  obtain ⟨α, β, κ, c, d, hα, hβ, hαβ, hc, hd, hd1, hwp, hwU, hseg⟩ := isStarVertex N hw
  obtain ⟨A, hdet, hA⟩ := exists_affineMap α β κ c d
  have hn : w.ends.length = (D.halfEdges v').length :=
    (congrArg List.length he).symm.trans (List.length_map _)
  have hAc : A squareCentre = w.point := by
    rw [hA, hwp]
    exact Complex.ext (by simp; ring) (by simp; ring)
  refine hasPLStar_of_legs hg hvi hce he0 he1 (fun e t ht h => (hem e t ht).2 (.inl h))
    (fun a => ?_) (hdet ▸ mul_pos hα hc) (hAc ▸ hwU) (hAc ▸ hvw)
    (q := fun i => ⟨(i + 1 : ℝ) / ((D.halfEdges v').length + 1), 0⟩) (fun i => rfl)
    (fun i hi => ?_) fun i a ha => ?_
  · refine (hmh v' a).trans ?_
    obtain ⟨e, _ | _⟩ := a
    · exact Sum.inl_injective.eq_iff
    · exact Iff.rfl
  · have h0 : 0 ≤ (i + 1 : ℝ) / ((D.halfEdges v').length + 1) := by positivity
    have h1 : (i + 1 : ℝ) / ((D.halfEdges v').length + 1) ≤ 1 := (div_le_one (by positivity)).2 (by
      have : (i + 1 : ℝ) ≤ (D.halfEdges v').length := by exact_mod_cast hi
      linarith)
    rw [hA]
    simp only [mul_zero, add_zero, zero_add]
    exact ⟨⟨by positivity, (by nlinarith : α * _ + β ≤ 1)⟩, hd, hd1⟩
  · have hi : i < w.ends.length := hn ▸ (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨a', φ, ha', ⟨-, hφm, hφc, hφI, hφ⟩, hφ0⟩ := hleg ⟨i, hi⟩
    obtain rfl : a = a' := Option.some_inj.1 (ha.symm.trans ha')
    have hend : (w.ends.get ⟨i, hi⟩).2 = a.2 :=
      congrArg Prod.snd (List.getElem?_eq_some_iff.1 ((congrArg (·[i]?) he).symm.trans
        (List.getElem?_map.trans (congrArg (Option.map _) ha)))).2
    have hn' : (w.ends.length : ℝ) = (D.halfEdges v').length := congrArg _ hn
    have hpath (t : ℝ) : (w.segment ⟨i, hi⟩).path t =
        A ((1 - cond a.2 t (1 - t) : ℝ) * squareCentre + (cond a.2 t (1 - t) : ℝ) *
          ⟨(i + 1 : ℝ) / ((D.halfEdges v').length + 1), 0⟩) := by
      rw [hseg, endSegment_path, hend, hn', hA, hwp]
      exact Complex.ext (by simp; ring) (by simp; ring)
    obtain ⟨e, _ | _⟩ := a
    · have hI : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨fun t => 1 - φ (1 - t), by simpa [sub_eq_zero] using hφ0.symm,
        fun x hx y hy hxy => ?_, continuousOn_const.sub (hφc.comp (by fun_prop) hI),
        fun t ht => hI (hφI (hI ht)), fun t ht => ?_⟩
      · have := hφm (hI hy) (hI hx) (by linarith)
        linarith
      · change D.edge e (1 - (1 - φ (1 - t))) = _
        rw [sub_sub_cancel]
        refine (hφ (1 - t) (hI ht)).trans (congrArg g ((hpath _).trans ?_))
        simp
    · exact ⟨φ, hφ0, hφm, hφc, hφI, fun t ht => (hφ t ht).trans (congrArg g (hpath t))⟩

/-- Two piecewise-linear stretches of a path in turn. -/
theorem IsPLBetween.trans {γ : ℝ → S} {a b c : ℝ} (h : IsPLBetween γ a b)
    (h' : IsPLBetween γ b c) : IsPLBetween γ a c := by
  obtain ⟨φ, h0, h1, hm, hc, hp⟩ := h.rescale (p := 0) (q := 1 / 2) (by norm_num)
  obtain ⟨ψ, h0', h1', hm', hc', hp'⟩ := h'.rescale (p := 1 / 2) (q := 1) (by norm_num)
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = fun t => if t ≤ 1 / 2 then φ t else ψ t := ⟨_, rfl⟩
  have e1 : EqOn χ φ (Icc 0 (1 / 2)) := fun t ht => hχ ▸ if_pos ht.2
  have e2 : EqOn χ ψ (Icc (1 / 2) 1) := fun t ht => by
    rw [hχ]
    rcases ht.1.eq_or_lt with rfl | h4
    · exact (if_pos le_rfl).trans (h1.trans h0'.symm)
    · exact if_neg h4.not_ge
  have hI : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  refine ⟨χ, (e1 (by norm_num)).trans h0, (e2 (by norm_num)).trans h1', ?_, ?_, ?_⟩
  · rw [hI]
    exact (hm.congr e1.symm).union (hm'.congr e2.symm) (isGreatest_Icc (by norm_num))
      (isLeast_Icc (by norm_num))
  · rw [hI]
    exact (hc.congr e1).union_of_isClosed (hc'.congr e2) isClosed_Icc isClosed_Icc
  · rw [IsPLPath, hI]
    exact isPLMap_union isClosed_Icc isClosed_Icc (isPLMap_congr hp fun t ht =>
      congrArg γ (e1 ht)) (isPLMap_congr hp' fun t ht => congrArg γ (e2 ht))

/-- Where an edge runs in a disc along finitely many straight segments, it is piecewise linear. -/
theorem isPLNear_of_segments
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    {D : GraphData C S} (hD : G.toGraphData = topData D) {g : ℂ → S} (hg : IsEmbeddedDisc σ U g)
    {l : List (Canon.StringNet.SlicedNet.Segment C)}
    (hl : ∀ s ∈ l, segment ℝ s.start s.finish ⊆ unitSquare)
    (hrun : ∀ s ∈ l, ∃ e φ, (topData D).RunsAlong g s e φ) {e : Fin D.numEdges} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hnear : ∀ᶠ r in 𝓝[Icc 0 1] t, ∃ s ∈ l, ∃ u ∈ Icc (0 : ℝ) 1,
      D.edge e r = g (s.path u)) : IsPLNear (D.edge e) t := by
  obtain ⟨_, _, _, he0, he1, hinj, hem, hdis, _, _, _, _, _⟩ := G
  subst hD
  have : Nonempty (Fin (topData D).numEdges) := ⟨e⟩
  choose! e' φ _ hm hc hI hφ using hrun
  have hpl : ∀ s ∈ l, IsPLBetween (D.edge (e' s)) (φ s 0) (φ s 1) := fun s hs =>
    ⟨φ s, rfl, rfl, hm s hs, hc s hs, isPLMap_congr
      (isPLMap_segment hg (hl s hs) (AffineMap.id ℝ ℝ) (mapsTo_id _)) (hφ s hs)⟩
  -- inside the edge only the pieces of the edge matter
  have hin : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ l, ∀ u ∈ Icc (0 : ℝ) 1, D.edge e r = g (s.path u) →
      e' s = e ∧ r ∈ Icc (φ s 0) (φ s 1) := fun r hr s hs u hu h => by
    replace h : (topData D).edge e r = (topData D).edge (e' s) (φ s u) :=
      h.trans (hφ s hs u hu).symm
    have hu0 : φ s u ≠ 0 := fun h0 =>
      (hem e r hr).2 (.inl ⟨_, (he0 (e' s)).symm.trans (by rw [h, h0])⟩)
    have hu1 : φ s u ≠ 1 := fun h1 =>
      (hem e r hr).2 (.inl ⟨_, (he1 (e' s)).symm.trans (by rw [h, h1])⟩)
    have huI : φ s u ∈ Ioo 0 1 := ⟨(hI s hs hu).1.lt_of_ne' hu0, (hI s hs hu).2.lt_of_ne hu1⟩
    obtain rfl : e' s = e := by_contra fun he => hdis _ _ (Ne.symm he) r hr _ huI h
    obtain rfl := hinj _ hr huI h
    exact ⟨rfl, (hm s hs).monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1,
      (hm s hs).monotoneOn hu (right_mem_Icc.2 zero_le_one) hu.2⟩
  have key : ∀ O ⊆ Ioo (0 : ℝ) 1, (𝓝[O] t).NeBot → ∃ r ∈ O, ∃ a b, t ∈ Icc a b ∧ r ∈ Icc a b ∧
      IsPLBetween (D.edge e) a b := fun O hO _ => by
    obtain ⟨s, hs, hf⟩ : ∃ s ∈ l, ∃ᶠ r in 𝓝[O] t, e' s = e ∧ r ∈ Icc (φ s 0) (φ s 1) := by
      by_contra h
      simp only [not_exists, not_and, not_frequently] at h
      obtain ⟨r, h1, ⟨s, hs, u, hu, h2⟩, hr⟩ := (((eventually_all_finite l.finite_toSet).2 h).and
        ((hnear.filter_mono (nhdsWithin_mono t (hO.trans Ioo_subset_Icc_self))).and
          self_mem_nhdsWithin)).exists
      have h3 := hin r (hO hr) s hs u hu h2
      exact h1 s hs h3.1 h3.2
    have hcl := mem_closure_of_frequently_of_tendsto (hf.mono fun r h => h.2)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [isClosed_Icc.closure_eq] at hcl
    obtain ⟨r, ⟨rfl, hr⟩, hrO⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
    exact ⟨r, hrO, φ s 0, φ s 1, hcl, hr, hpl s hs⟩
  have hright (h : t < 1) : ∃ b ∈ Ioc t 1, IsPLBetween (D.edge e) t b := by
    obtain ⟨r, hr, a, b, ht', hr', hp⟩ := key (Ioo t 1) (Ioo_subset_Ioo_left ht.1)
      (left_nhdsWithin_Ioo_neBot h)
    exact ⟨r, ⟨hr.1, hr.2.le⟩, hp.mono ht'.1 hr.1 hr'.2⟩
  have hleft (h : 0 < t) : ∃ a ∈ Ico 0 t, IsPLBetween (D.edge e) a t := by
    obtain ⟨r, hr, a, b, ht', hr', hp⟩ := key (Ioo 0 t) (Ioo_subset_Ioo_right ht.2)
      (right_nhdsWithin_Ioo_neBot h)
    exact ⟨r, ⟨hr.1.le, hr.2⟩, hp.mono hr'.1 hr.2 ht'.2⟩
  rcases ht.1.eq_or_lt with rfl | h0
  · obtain ⟨b, hb, hp⟩ := hright zero_lt_one
    exact ⟨0, b, hb.1, mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds hb.1))) fun r hr => ⟨hr.1.1, hr.2⟩, Icc_subset_Icc le_rfl hb.2, hp⟩
  obtain ⟨a, ha, hp⟩ := hleft h0
  rcases ht.2.eq_or_lt with rfl | h1
  · exact ⟨a, 1, ha.2, mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Ici_mem_nhds ha.2))) fun r hr => ⟨hr.2, hr.1.2⟩, Icc_subset_Icc ha.1 le_rfl, hp⟩
  · obtain ⟨b, hb, hp'⟩ := hright h1
    exact ⟨a, b, ha.2.trans hb.1, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ha.2 hb.1),
      Icc_subset_Icc ha.1 hb.2, hp.trans hp'⟩

end Links5.StringNet
