/-
Graphs with legs get vertices at the ends of the legs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.Links5.Proofs.StringNet.ClosePart
import Canon.Lemmas.Links5.Proofs.StringNet.Extend
import Canon.Lemmas.Links5.Proofs.StringNet.PictureStar

/-!
# Graphs with vertices at the ends of their legs

A topological graph with legs becomes a graph without legs when a vertex is put at the end of every
leg. If a leg is a piecewise-linear arc near its end, the new vertex has a piecewise-linear star. So
a graph that is pushed back along given strands, with its legs continued along them, becomes a graph
that is piecewise linear near the ends of the strands.

## Main definitions

* `Links5.StringNet.partMapCloseData`: the graph with legs is a part of the new graph.

## Main results

* `Links5.StringNet.exists_straightEnd`: a piecewise-linear arc ends along a straight leg of a disc.
* `Links5.StringNet.exists_close`: **a graph with continued legs and vertices at their ends.**
* `Links5.StringNet.isPLIn_close`: it is piecewise linear near the ends of the strands.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc IsPLPath unitSquare)
open BordismPresentation.StringNets (squareCentre isEmbeddedDisc_symm_comp exists_segment_germ_left
  squareCentre_mem similarity similarity_apply det_similarity_linear_pos isPLMap_comp_affine
  isPLMap_congr)
open Published5.StringNet (LegFamily)

universe s v u

/-- **A piecewise-linear arc reaches its end along a straight leg** of a piecewise-linear disc. -/
theorem exists_straightEnd {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] (σ : SurfaceOrientation S) {γ : ℝ → S}
    (hγ : IsPLPath γ) (hi : InjOn γ (Icc 0 1)) :
    ∃ g, IsEmbeddedDisc σ univ g ∧ g squareCentre = γ 1 ∧ ∃ η ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1,
        γ (1 - η * t) = g ((1 - t : ℝ) * squareCentre + (t : ℝ) * ⟨1 / 2, 0⟩) := by
  obtain ⟨e, he, h1⟩ := σ.exists_chart (γ 1)
  obtain ⟨δ, hδ, hδ1, u, hu⟩ := exists_segment_germ_left hγ (σ.subset_maximalAtlas he)
    (right_mem_Ioc.2 one_pos) h1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have h := hu δ (right_mem_Icc.2 hδ.le)
    have := hi ⟨by linarith, by linarith⟩ (right_mem_Icc.2 zero_le_one)
      (e.injOn h.1 h1 (by rw [h.2, smul_zero, add_zero]))
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source h1)
  -- the square turned and shrunk onto the end
  obtain ⟨η, hη, hη1, hηr⟩ : ∃ η > 0, η ≤ δ ∧ 2 * η * ‖u‖ < r := by
    refine ⟨min δ (r / (4 * ‖u‖)), lt_min hδ (by positivity), min_le_left _ _, ?_⟩
    have h : min δ (r / (4 * ‖u‖)) ≤ r / (4 * ‖u‖) := min_le_right _ _
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  set w : ℂ := 2 * (η : ℂ) * u * Complex.I with hw
  have hw0 : w ≠ 0 := by simp [hw, hη.ne', hu0]
  let a : ℂ →ᵃ[ℝ] ℂ := similarity w (e (γ 1) - w * squareCentre)
  have ha : ∀ z, a z = e (γ 1) + w * (z - squareCentre) := fun z => by
    simp only [a, similarity_apply]
    ring
  have hsq : ∀ z ∈ unitSquare, a z ∈ e.target := fun z hz => by
    have hz' : ‖z - squareCentre‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 : |(z - squareCentre).re| ≤ 1 / 2 := abs_le.2
        ⟨by simp; linarith [hz.1.1], by simp; linarith [hz.1.2]⟩
      have h2 : |(z - squareCentre).im| ≤ 1 / 2 := abs_le.2
        ⟨by simp; linarith [hz.2.1], by simp; linarith [hz.2.2]⟩
      linarith
    refine hball ?_
    rw [ha, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hz').trans_lt ?_
    simpa [hw, abs_of_pos hη] using hηr
  refine ⟨e.symm ∘ a, isEmbeddedDisc_symm_comp he a (det_similarity_linear_pos hw0 _) hsq
    (mapsTo_univ _ _), ?_, η, ⟨hη, hη1.trans (by linarith)⟩, fun t ht => ?_⟩
  · rw [comp_apply, ha, sub_self, mul_zero, add_zero, e.left_inv h1]
  · have h := hu (η * t) ⟨mul_nonneg hη.le ht.1, (mul_le_of_le_one_right hη.le ht.2).trans hη1⟩
    rw [comp_apply, ha, ← e.left_inv h.1, h.2]
    congr 2
    apply Complex.ext <;> simp [hw] <;> ring

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U} {R F F' O : Set S} {φ : ℝ → S → S}

section Laws

variable {o : Canon.SurfaceOrientation S} {B : Canon.StringNet.BoundaryValue S C}
  (H : Canon.StringNet.ColouredGraph o R B)

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

theorem vertex_injective_closeData : Injective (closeData H.toGraphData).vertex :=
  Fin.append_injective_iff.2 ⟨H.vertex_injective, B.point_injective, fun v b h =>
    (vertex_mem H v).2 ⟨b, h.symm⟩⟩

theorem edge_zero_closeData (e : Fin H.numEdges) : (closeData H.toGraphData).edge e 0 =
    (closeData H.toGraphData).vertex ((closeData H.toGraphData).source e) :=
  (H.edge_zero e).trans (Fin.append_left _ _ _).symm

theorem edge_one_closeData (e : Fin H.numEdges) : (closeData H.toGraphData).edge e 1 =
    (closeData H.toGraphData).vertex ((closeData H.toGraphData).target e) := by
  refine (H.edge_one e).trans ?_
  change _ = Fin.append H.vertex B.point (finSumFinEquiv (H.target e))
  cases H.target e <;> simp

theorem edge_notMem_closeData (e : Fin H.numEdges) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (closeData H.toGraphData).edge e t ∉ range (closeData H.toGraphData).vertex := by
  rintro ⟨v, hv⟩
  refine (H.edge_mem e t ht).2 ?_
  revert hv
  change Fin.append H.vertex B.point v = H.edge e t → _
  refine Fin.addCases (fun v hv => .inl ⟨v, by simpa using hv⟩)
    (fun b hb => .inr ⟨b, by simpa using hb⟩) v

theorem mem_halfEdges_closeData (v : Fin (closeData H.toGraphData).numVertices)
    (a : Fin H.numEdges × Bool) : a ∈ (closeData H.toGraphData).halfEdges v ↔
      cond a.2 ((closeData H.toGraphData).source a.1 = v)
        ((closeData H.toGraphData).target a.1 = v) := by
  obtain ⟨e, c⟩ := a
  refine Fin.addCases (fun v => ?_) (fun b => ?_) v
  · rw [closeData_halfEdges_left, H.mem_halfEdges v (e, c)]
    cases c
    · exact finSumFinEquiv.injective.eq_iff.symm
    · exact (Fin.castAdd_injective _ _).eq_iff.symm
  · rw [closeData_halfEdges_right]
    cases c
    · simp [← finSumFinEquiv_apply_right]
    · simpa [Fin.ext_iff] using ((H.source e).2.trans_le (Nat.le_add_right _ _)).ne

/-- The half-edge at the end of a leg. -/
theorem halfEdges_closeData {b : Fin B.size} {e : Fin H.numEdges}
    (he : H.target e = .inr b) :
    (closeData H.toGraphData).halfEdges (Fin.natAdd _ b) = [(e, false)] := by
  rw [closeData_halfEdges_right, List.filter_congr (q := fun x => x = e) fun x _ =>
    decide_eq_decide.2 ⟨fun hx => (H.existsUnique_leg b).unique hx he, fun h => h ▸ he⟩,
    List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange e)]
  rfl

/-- The graph with legs is a part of the graph with vertices at their ends. -/
def partMapCloseData : H.toGraphData.PartMap (topData (closeData H.toGraphData)) id
    (R \ range B.point) where
  vertexMap := Fin.castAdd _
  edgeMap := id
  scale _ := 1
  scale_mem _ := ⟨one_pos, le_rfl⟩
  scale_end _ _ _ := rfl
  vertex_eq v := Fin.append_left _ _ _
  edge_eq e t _ := congrArg (H.edge e) (one_mul t)
  colour_eq _ := rfl
  halfEdges_eq v := (closeData_halfEdges_left _ v).trans (List.map_id _).symm
  vertexColour_eq := closeData_vertexColour_left H.toGraphData
  vertex_cover v' hv := by
    rw [image_id] at hv
    revert hv
    refine Fin.addCases (fun v _ => ⟨v, rfl⟩) (fun b hb => ?_) v'
    exact (hb.2 ⟨b, (Fin.append_right _ _ b).symm⟩).elim
  edge_cover e t ht _ := ⟨e, t, ht, rfl⟩

end Laws

/-- The ends of the strands have piecewise-linear stars. -/
theorem hasPLStar_close (h : IsSqueeze σ V R F F' O φ)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)) (b : Fin V.1.length) :
    HasPLStar σ univ (closeData (extendData G.toGraphData φ 1)) (Fin.natAdd _ b) := by
  have := σ.t2Space
  obtain ⟨H, hH⟩ := exists_extend h G (right_mem_Icc.2 zero_le_one)
  have hV := V.2.2.2 V.1[b] (List.getElem_mem _)
  have key : ∀ e, H.target e = .inr b → ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      H.edge e t = V.1[b].1 (2 * t - 1) := by
    rw [hH]
    exact fun e he t ht => h.extendData_edge_leg G he ht.1
  rw [← hH]
  obtain ⟨e, he, -⟩ := H.existsUnique_leg b
  obtain ⟨g, hg, hg1, η, hη, hgη⟩ := exists_straightEnd σ hV.1 hV.2.1
  have hlist := halfEdges_closeData H he
  refine hasPLStar_of_legs hg (vertex_injective_closeData H) H.continuousOn_edge
    (edge_zero_closeData H) (edge_one_closeData H) (fun e t ht => edge_notMem_closeData H e ht)
    (mem_halfEdges_closeData H _) (A := AffineMap.id ℝ ℂ) (by simp) squareCentre_mem
    ((Fin.append_right _ _ _).trans hg1.symm) (fun i => rfl) (fun i hi => ?_) fun i a ha => ?_
  · rw [hlist] at hi ⊢
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    norm_num [unitSquare, Complex.mem_reProdIm]
  · rw [hlist] at ha ⊢
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi'
    refine ⟨fun t => η / 2 * t, by simp, fun x _ y _ h => mul_lt_mul_of_pos_left h (half_pos hη.1),
      by fun_prop, fun t ht => ⟨?_, ?_⟩, fun t ht => ?_⟩
    · exact mul_nonneg (half_pos hη.1).le ht.1
    · nlinarith [ht.1, ht.2, hη.2, hη.1]
    · have h := key e he (1 - η / 2 * t) ⟨by nlinarith [ht.1, ht.2, hη.1, hη.2],
        by nlinarith [ht.1, hη.1]⟩
      refine (h.trans (congrArg _ (by ring))).trans ((hgη t ht).trans (congrArg g ?_))
      norm_num

/-- **The graph with continued legs and vertices at their ends** is a coloured graph. -/
theorem exists_close (h : IsSqueeze σ V R F F' O φ)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)) :
    ∃ Γ : Canon.StringNet.ColouredGraph (topOrientation σ) univ
        (∅ : Canon.StringNet.BoundaryValue S C),
      Γ.toGraphData = topData (closeData (extendData G.toGraphData φ 1)) := by
  have := σ.t2Space
  obtain ⟨H, hH⟩ := exists_extend h G (right_mem_Icc.2 zero_le_one)
  have hs := hasPLStar_close h G
  rw [← hH] at hs ⊢
  refine ⟨{ toGraphData := topData (closeData H.toGraphData)
            vertex_injective := vertex_injective_closeData H
            continuousOn_edge := H.continuousOn_edge
            edge_zero := edge_zero_closeData H
            edge_one := edge_one_closeData H
            edge_injOn := H.edge_injOn
            edge_mem := fun e t ht => ⟨⟨mem_univ _, (H.edge_mem e t ht).1.2⟩, fun h =>
              h.elim (edge_notMem_closeData H e ht) fun ⟨b, _⟩ => b.elim0⟩
            edge_disjoint := H.edge_disjoint
            existsUnique_leg := fun b => b.elim0
            leg_colour := fun _ b => b.elim0
            nodup_halfEdges := fun v => ?_
            mem_halfEdges := fun v a => ?_
            star := fun v => ?_ }, rfl⟩
  · refine Fin.addCases (fun v => ?_) (fun b => ?_) v
    · exact (congrArg List.Nodup (closeData_halfEdges_left _ v)).mpr (H.nodup_halfEdges v)
    · obtain ⟨e, he, -⟩ := H.existsUnique_leg b
      exact (congrArg List.Nodup (halfEdges_closeData H he)).mpr (List.nodup_singleton _)
  · refine (mem_halfEdges_closeData H v a).trans ?_
    obtain ⟨e, _ | _⟩ := a
    · exact Sum.inl_injective.eq_iff.symm
    · exact Iff.rfl
  · refine Fin.addCases (fun v => ?_) (fun b => ?_) v
    · obtain ⟨h, hh, hv, hp⟩ := H.star v
      obtain ⟨he, hc⟩ := (partMapCloseData H).vertexColour_eq v
      have hv' := (partMapCloseData H).vertex_eq v
      refine ⟨h, ⟨hh.isEmbedding, fun z hz => ⟨mem_univ _, fun ⟨b, _⟩ => b.elim0⟩, hh.positive⟩,
        hv'.symm ▸ hv, Canon.StringNet.GraphData.presents_vertex_congr he hc
          ((partMapCloseData H).presents injective_id (fun v a ha h => ?_) hh.mapsTo hp)⟩
      have := (H.mem_halfEdges v a).1 ha
      rwa [h] at this
    · obtain ⟨h, hh, hs⟩ := hs b
      exact exists_presents_star hh hs

/-- **It is piecewise linear near the ends of the strands.** -/
theorem isPLIn_close (h : IsSqueeze σ V R F F' O φ)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)) :
    IsPLIn σ univ O (closeData (extendData G.toGraphData φ 1)) := by
  have hR : ∀ x ∈ R, φ 1 x ∉ O := fun x hx =>
    disjoint_left.1 h.disjoint_image (mem_image_of_mem _ hx)
  have hv : ∀ v, (closeData (extendData G.toGraphData φ 1)).vertex (Fin.castAdd _ v) =
      φ 1 (G.vertex v) := fun v => Fin.append_left _ _ _
  -- the edges of the graph lie in the part of the surface, except the ends of the legs
  have hE : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (t = 1 → ∃ w, G.target e = .inl w) → G.edge e t ∈ R := by
    intro e t ht h1
    rcases ht.1.eq_or_lt with rfl | h0
    · exact G.edge_zero e ▸ (vertex_mem G _).1
    rcases ht.2.eq_or_lt with rfl | h1'
    · obtain ⟨w, hw⟩ := h1 rfl
      rw [G.edge_one, hw]
      exact (vertex_mem G w).1
    · exact (G.edge_mem e t ⟨h0, h1'⟩).1.1
  refine ⟨fun v => ?_, fun e a b hab hO => ?_⟩
  · refine Fin.addCases (fun v hvO => ?_) (fun b _ => hasPLStar_close h G b) v
    exact (hR _ (vertex_mem G v).1 (hv v ▸ hvO)).elim
  · rcases lt_or_ge b a with hba | hba
    · have : IsEmpty (Icc a b) := isEmpty_coe_sort.2 (Icc_eq_empty hba.not_ge)
      exact ⟨continuous_of_discreteTopology, fun _ _ t => isEmptyElim t⟩
    have ha := hO (left_mem_Icc.2 hba)
    have ha' := hab (left_mem_Icc.2 hba)
    rcases he : G.target e with w | i
    · refine (hR _ (hE e a ha' fun _ => ⟨w, he⟩) ?_).elim
      simpa [he] using ha
    have ha2 : 1 / 2 ≤ a := by
      by_contra! h2
      have h3 : (closeData (extendData G.toGraphData φ 1)).edge e a = φ 1 (G.edge e (2 * a)) := by
        simp only [he]
        rw [Sum.elim_inr, if_pos (by linarith), (by ring : a / (1 - 1 / 2) = 2 * a)]
      exact hR _ (hE e (2 * a) ⟨by linarith [ha'.1], by linarith⟩ fun h1 => by linarith) (h3 ▸ ha)
    let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (-1) 1
    have hA : ∀ t, A t = 2 * t - 1 := fun t => by
      simp only [A, AffineMap.lineMap_apply_ring']
      ring
    have hb := hab (right_mem_Icc.2 hba)
    refine isPLMap_congr (isPLMap_comp_affine (V.2.2.2 V.1[i] (List.getElem_mem _)).1 A
      fun t ht => ?_) fun t ht => ?_
    · rw [hA]
      exact ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩
    · exact (h.extendData_edge_leg G he (ha2.trans ht.1)).trans (congrArg _ (hA t).symm)

end Links5.StringNet

end
