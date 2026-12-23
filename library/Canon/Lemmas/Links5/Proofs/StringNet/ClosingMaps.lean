/-
Isotopies, pictures and agreement of graphs with legs pass to the closed graphs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Closing
import Canon.Lemmas.Links5.Proofs.StringNet.Frozen

/-!
# From graphs with legs to closed graphs

Graphs with legs are pushed back along given strands, continued along them and closed by vertices at
the ends of the strands. The pictures that they present, their agreement outside a set and their
isotopies pass to the closed graphs.

## Main results

* `Links5.StringNet.isIsotopicRel_close`: isotopies, which change nothing near the strands.
* `Links5.StringNet.presents_close`: pictures.
* `Links5.StringNet.agreeOutside_close`: agreement outside a set.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation)
open Canon.StringNet (BoundaryValue ColouredGraph IsEmbeddedSquare SlicedNet)
open Published5.StringNet (LegFamily)

universe s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U} {R F F' O : Set S} {φ : ℝ → S → S}

/-- The closed graph presents the moved pictures. -/
theorem presents_close (h : IsSqueeze σ V R F F' O φ)
    (G : ColouredGraph (topOrientation σ) R (endValue V)) {g : ℂ → S}
    (hg : IsEmbeddedSquare (topOrientation σ) (R \ range (endValue V).point) g)
    {L : List (C × Bool)} {N : SlicedNet C L} (hN : G.Presents g N) :
    (topData (closeData (extendData G.toGraphData φ 1))).Presents (φ 1 ∘ g) N :=
  (h.closePart G).presents (h.isMoveFamily.isMove 1).injective
    (fun v a ha hd => by have := (G.mem_halfEdges v a).1 ha; rwa [hd] at this)
    (fun _ hz => (hg.mapsTo hz).1) hN

/-- At the end of a leg the closed graph has the end of the leg as its only half-edge. -/
theorem halfEdges_close (h : IsSqueeze σ V R F F' O φ)
    (G : ColouredGraph (topOrientation σ) R (endValue V)) {e : Fin G.numEdges}
    {b : Fin (endValue V).size} (he : G.target e = .inr b) :
    (closeData (extendData G.toGraphData φ 1)).halfEdges (Fin.natAdd _ b) = [(e, false)] := by
  have := σ.t2Space
  obtain ⟨H, hH⟩ := exists_extend h G (right_mem_Icc.2 zero_le_one)
  have key : ∀ {D : Canon.StringNet.GraphData (endValue V)}, H.toGraphData = D →
      ∀ {e : Fin D.numEdges}, D.target e = .inr b →
        (closeData D).halfEdges (Fin.natAdd _ b) = [(e, false)] := by
    rintro _ rfl e he
    exact halfEdges_closeData H he
  exact key hH he

/-- What occurs outside a set occurs in the closed graph outside its image. -/
theorem occursOutside_close (h : IsSqueeze σ V R F F' O φ)
    (G G' : ColouredGraph (topOrientation σ) R (endValue V)) {K : Set S}
    (ha : G.OccursOutside G'.toGraphData K) :
    (topData (closeData (extendData G.toGraphData φ 1))).OccursOutside
      (topData (closeData (extendData G'.toGraphData φ 1))) (φ 1 '' K) := by
  refine (h.closePart G).occursOutside (h.closePart G') ha (fun e b he e₂ he₂ => ⟨?_, ?_⟩)
    (fun e he => (he ⟨e, rfl⟩).elim) fun v' hv => ?_
  · simp [he, he₂]
  · intro t ht
    have ht' : 1 / 2 ≤ t := by simpa [he] using ht.1
    exact (h.extendData_edge_leg G' he₂ ht').trans (h.extendData_edge_leg G he ht').symm
  · induction v' using Fin.addCases with
    | left v => exact (hv ⟨v, rfl⟩).elim
    | right b =>
      obtain ⟨e, he, -⟩ := G.existsUnique_leg b
      obtain ⟨e₂, he₂, -⟩ := G'.existsUnique_leg b
      have h1 := halfEdges_close h G he
      have h2 := halfEdges_close h G' he₂
      refine ⟨Fin.natAdd _ b, (Fin.append_right _ _ b).trans (Fin.append_right _ _ b).symm, ?_, ?_,
        fun i a hi => ?_⟩
      · show ((closeData (extendData G.toGraphData φ 1)).halfEdges (Fin.natAdd _ b)).map _ =
          ((closeData (extendData G'.toGraphData φ 1)).halfEdges (Fin.natAdd _ b)).map _
        rw [h1, h2]
        exact congrArg (fun X => [(X, false)]) ((G.leg_colour e b he).trans
          (G'.leg_colour e₂ b he₂).symm)
      · simp only [topData, closeData, Fin.addCases_right, Limits.zero_comp]
      · have hi' : ([(e, false)] : List (Fin G.numEdges × Bool))[i]? = some a := h1 ▸ hi
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ a = (e, false) := by
          rcases i with _ | i
          · exact ⟨rfl, (Option.some_inj.1 hi').symm⟩
          · simp at hi'
        refine ⟨(e₂, false), ?_, 1 / 4, by norm_num, fun t ht => ?_⟩
        · exact (congrArg (fun l => l[0]?) h2).trans rfl
        · have ht' : 1 / 2 ≤ 1 - t := by linarith [ht.2]
          exact (h.extendData_edge_leg G' he₂ ht').trans (h.extendData_edge_leg G he ht').symm

/-- Graphs that agree outside a set give closed graphs that agree outside its image. -/
theorem agreeOutside_close (h : IsSqueeze σ V R F F' O φ)
    (G G' : ColouredGraph (topOrientation σ) R (endValue V)) {K : Set S}
    (ha : G.AgreeOutside G'.toGraphData K) :
    (topData (closeData (extendData G.toGraphData φ 1))).AgreeOutside
      (topData (closeData (extendData G'.toGraphData φ 1))) (φ 1 '' K) :=
  ⟨occursOutside_close h G G' ha.1, occursOutside_close h G' G ha.2⟩

omit [Preadditive C] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- An isotopy relative to a set, given by the data of its start. -/
theorem isIsotopicRel_of_data {o : Canon.SurfaceOrientation S} {B : BoundaryValue S C}
    {Γ Γ' : ColouredGraph o U B} {D : Canon.StringNet.GraphData B} (hD : Γ.toGraphData = D)
    (p : ℝ → Fin D.numVertices → S) (γ : ℝ → Fin D.numEdges → ℝ → S)
    (hp : ∀ v, ContinuousOn (fun t => p t v) (Icc 0 1))
    (hγ : ∀ e, ContinuousOn (fun x : ℝ × ℝ => γ x.1 e x.2) (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : p 0 = D.vertex ∧ γ 0 = D.edge)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, SameIn F (D.vertex, D.edge) (p t, γ t) ∧ ∃ H : ColouredGraph o U B,
      H.toGraphData = { D with vertex := p t, edge := γ t })
    (h1 : Γ'.toGraphData = { D with vertex := p 1, edge := γ 1 }) : IsIsotopicRel F Γ Γ' := by
  subst hD
  exact ⟨p, γ, hp, hγ, h0, h, h1⟩

omit [Preadditive C] in
/-- The moved points of a graph lie in the moved surface, the points of the strands excepted. -/
theorem extendData_edge_mem_image (G : ColouredGraph (topOrientation σ) R (endValue V))
    {e : Fin G.numEdges} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (extendData G.toGraphData φ 1).edge e t ∈ φ 1 '' R ∨
      ∃ b, G.target e = .inr b ∧ 1 / 2 ≤ t := by
  have hR : ∀ u ∈ Ico (0 : ℝ) 1, G.edge e u ∈ R := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h0
    · exact G.edge_zero e ▸ (vertex_mem G _).1
    · exact (G.edge_mem e u ⟨h0, hu.2⟩).1.1
  rcases he : G.target e with v | b
  · refine .inl ⟨_, ?_, (extendData_edge_of_inl _ he 1 t).symm⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [G.edge_one, he]
      exact (vertex_mem G v).1
    · exact hR t ⟨ht.1, h1⟩
  · refine (lt_or_ge t (1 / 2)).imp (fun h1 => ?_) fun h1 => ⟨b, rfl, h1⟩
    have h2 := extendData_edge_half (φ := φ) G.toGraphData he (t := 2 * t) (by linarith)
    rw [show 1 / 2 * (2 * t) = t by ring] at h2
    exact h2 ▸ mem_image_of_mem _ (hR _ ⟨by linarith [ht.1], by linarith⟩)

/-- Isotopic graphs have isotopic closed graphs, the isotopy changing nothing near the strands. -/
theorem isIsotopicRel_close (h : IsSqueeze σ V R F F' O φ)
    {G G' : ColouredGraph (topOrientation σ) R (endValue V)} (hG : G.IsIsotopic G')
    {Γ Γ' : ColouredGraph (topOrientation σ) univ (∅ : BoundaryValue S C)}
    (hΓ : Γ.toGraphData = topData (closeData (extendData G.toGraphData φ 1)))
    (hΓ' : Γ'.toGraphData = topData (closeData (extendData G'.toGraphData φ 1))) :
    IsIsotopicRel O Γ Γ' := by
  obtain ⟨p, γ, hp, hγ, ⟨hp0, hγ0⟩, hH, h1⟩ := hG
  let E : ℝ → Canon.StringNet.GraphData (endValue V) := fun t =>
    extendData { G.toGraphData with vertex := p t, edge := γ t } φ 1
  have hφ : Continuous (φ 1) := (h.isMoveFamily.isMove 1).continuous
  -- the graphs of the isotopy
  have key : ∀ {D : Canon.StringNet.GraphData (endValue V)}
      (H : ColouredGraph (topOrientation σ) R (endValue V)), H.toGraphData = D →
      (∀ v, φ 1 (D.vertex v) ∉ O) ∧ ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ b, D.target e = .inr b → 1 / 2 ≤ s →
          (extendData D φ 1).edge e s = V.1[b].1 (2 * s - 1)) ∧
        ((extendData D φ 1).edge e s ∈ O → ∃ b, D.target e = .inr b ∧ 1 / 2 ≤ s) := by
    rintro _ H rfl
    exact ⟨fun v => disjoint_left.1 h.disjoint_image (mem_image_of_mem _ (vertex_mem H v).1),
      fun e s hs => ⟨fun b hb => h.extendData_edge_leg H hb, fun hO =>
        (extendData_edge_mem_image H hs).resolve_left (disjoint_right.1 h.disjoint_image hO)⟩⟩
  refine isIsotopicRel_of_data hΓ (fun t => (closeData (E t)).vertex)
    (fun t => (closeData (E t)).edge) (fun v => ?_) (fun e => ?_) ⟨?_, ?_⟩
    (fun t ht => ⟨⟨fun v hv => ?_, fun e s hs he => ?_⟩, ?_⟩) ?_
  · induction v using Fin.addCases with
    | left v => exact (hφ.comp_continuousOn (hp v)).congr fun t _ => Fin.append_left _ _ v
    | right b => exact continuousOn_const.congr fun t _ => Fin.append_right _ _ b
  · rcases he : G.target e with v | b
    · exact (hφ.comp_continuousOn (hγ e)).congr fun x _ => extendData_edge_of_inl
        { G.toGraphData with vertex := p x.1, edge := γ x.1 } he 1 x.2
    have hcl : IsClosed (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) := isClosed_Icc.prod isClosed_Icc
    rw [← inter_eq_left.2 (show Icc 0 1 ×ˢ Icc 0 1 ⊆ {x : ℝ × ℝ | x.2 ≤ 1 / 2} ∪ {x | 1 / 2 ≤ x.2}
      from fun x _ => le_total x.2 (1 / 2)), inter_union_distrib_left]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr (hφ.comp_continuousOn
      ((hγ e).comp (f := fun x : ℝ × ℝ => (x.1, 2 * x.2)) (by fun_prop) fun x hx => ⟨hx.1.1,
        by linarith [hx.1.2.1], by linarith [hx.2.out]⟩)) fun x hx => ?_)
      (ContinuousOn.congr ((continuousOn_iff_continuous_domRestrict.2
        (V.2.2.2 _ (List.getElem_mem (l := V.1) b.2)).1.1).comp
          (f := fun x : ℝ × ℝ => 2 * x.2 - 1) (by fun_prop) fun x hx =>
            ⟨by linarith [hx.2.out], by linarith [hx.1.2.2]⟩) fun x hx => ?_)
      (hcl.inter (isClosed_le (by fun_prop) (by fun_prop)))
      (hcl.inter (isClosed_le (by fun_prop) (by fun_prop)))
    · have h2 := extendData_edge_half (φ := φ)
        { G.toGraphData with vertex := p x.1, edge := γ x.1 } he (t := 2 * x.2)
        (by linarith [hx.2.out])
      rwa [show 1 / 2 * (2 * x.2) = x.2 by ring] at h2
    · obtain ⟨H, hH⟩ := hH x.1 hx.1.1
      exact ((key H hH).2 e x.2 hx.1.2).1 b he hx.2
  · show Fin.append (φ 1 ∘ p 0) _ = _
    rw [hp0]
    rfl
  · show (extendData { G.toGraphData with vertex := p 0, edge := γ 0 } φ 1).edge = _
    rw [hγ0]
    rfl
  · obtain ⟨H, hH⟩ := hH t ht
    induction v using Fin.addCases with
    | left v =>
      exact (hv.elim
        (fun hv => (key G rfl).1 v
          (mem_of_eq_of_mem (Fin.append_left (φ 1 ∘ G.vertex) _ v).symm hv))
        fun hv => (key H hH).1 v (mem_of_eq_of_mem (Fin.append_left (φ 1 ∘ p t) _ v).symm hv)).elim
    | right b => exact (Fin.append_right _ _ b).trans (Fin.append_right _ _ b).symm
  · obtain ⟨H, hH⟩ := hH t ht
    obtain ⟨b, hb, hs'⟩ := he.elim ((key G rfl).2 e s hs).2 ((key H hH).2 e s hs).2
    exact (((key H hH).2 e s hs).1 b hb hs').trans (((key G rfl).2 e s hs).1 b hb hs').symm
  · obtain ⟨H, hH⟩ := hH t ht
    obtain ⟨K, hK⟩ := exists_close h H
    exact ⟨K, hK.trans (congrArg (fun D => topData (closeData (extendData D φ 1))) hH)⟩
  · exact hΓ'.trans (congrArg (fun D => topData (closeData (extendData D φ 1))) h1)

end Links5.StringNet

end
