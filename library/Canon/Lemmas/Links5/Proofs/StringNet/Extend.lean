/-
Graphs whose legs are continued along strands.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Ends

/-!
# Graphs with continued legs

When a surface is pushed back along the legs of a boundary value, a graph moves along and its legs
are continued along the given strands. The result is a coloured graph again and isotopic to the old
one.

## Main results

* `Links5.StringNet.exists_extend`: the moved graph with continued legs is a coloured graph.
* `Links5.StringNet.exists_isIsotopic_extend`: it is isotopic to the graph.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation)
open Canon.StringNet (IsEmbeddedSquare unitSquare)
open Published5.StringNet (LegFamily)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {V : LegFamily C U} {R F F' O : Set S} {φ : ℝ → S → S}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the legs lies on one leg, once. -/
theorem eq_of_leg_eq {i j : Fin V.1.length} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : V.1[i].1 t = V.1[j].1 t') : i = j ∧ t = t' := by
  have key : ∀ i j : Fin V.1.length, i < j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      V.1[i].1 t ≠ V.1[j].1 t' := fun i j hij t ht t' ht' e =>
    disjoint_left.1 (List.pairwise_iff_getElem.1 V.2.2.1 i j i.2 j.2 hij) ⟨t, ht, rfl⟩
      ⟨t', ht', e.symm⟩
  rcases lt_trichotomy i j with h' | rfl | h'
  · exact (key i j h' t ht t' ht' h).elim
  · exact ⟨rfl, (V.2.2.2 _ (List.getElem_mem _)).2.1 ht ht' h⟩
  · exact (key j i h' t' ht' t ht h.symm).elim

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A vertex of a graph is no end of a leg and lies in the surface. -/
theorem vertex_mem {o : Canon.SurfaceOrientation S} {B : Canon.StringNet.BoundaryValue S C}
    (G : Canon.StringNet.ColouredGraph o R B) (v : Fin G.numVertices) :
    G.vertex v ∈ R \ range B.point := by
  obtain ⟨h, hh, ⟨z, hz, hze⟩, -⟩ := G.star v
  exact hze ▸ hh.mapsTo hz

/-- Two points of the edges agree only at the same parameter of the same edge, where the parameter
`1` is allowed for legs. -/
theorem eq_of_leg_edge_eq (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V))
    {e e' : Fin G.numEdges} {t t' : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (h1 : t = 1 → ∃ b, G.target e = .inr b) (h1' : t' = 1 → ∃ b, G.target e' = .inr b)
    (h : G.edge e t = G.edge e' t') : e = e' ∧ t = t' := by
  have hend : ∀ {e b}, G.target e = .inr b → G.edge e 1 = (endValue V).point b := fun {e b} hb => by
    rw [G.edge_one, hb, Sum.elim_inr]
  have hne : ∀ {e e' : Fin G.numEdges} {b t}, G.target e = .inr b → t ∈ Ioo (0 : ℝ) 1 →
      G.edge e 1 ≠ G.edge e' t := fun {e e' b t} hb ht h =>
    (G.edge_mem e' t ht).2 (.inr ⟨b, (hend hb).symm.trans h⟩)
  rcases ht.2.eq_or_lt with rfl | hlt <;> rcases ht'.2.eq_or_lt with rfl | hlt'
  · obtain ⟨b, hb⟩ := h1 rfl
    obtain ⟨b', hb'⟩ := h1' rfl
    obtain rfl := (endValue V).point_injective ((hend hb).symm.trans (h.trans (hend hb')))
    exact ⟨(G.existsUnique_leg b).unique hb hb', rfl⟩
  · obtain ⟨b, hb⟩ := h1 rfl
    exact (hne hb ⟨ht'.1, hlt'⟩ h).elim
  · obtain ⟨b, hb⟩ := h1' rfl
    exact (hne hb ⟨ht.1, hlt⟩ h.symm).elim
  · by_cases he : e = e'
    · subst he
      exact ⟨rfl, G.edge_injOn e ⟨ht.1, hlt⟩ ⟨ht'.1, hlt'⟩ h⟩
    · exact (G.edge_disjoint e e' he t ⟨ht.1, hlt⟩ t' ⟨ht'.1, hlt'⟩ h).elim

/-- The part of a continued edge that comes from the edge. -/
def extendScale (G : Canon.StringNet.GraphData (endValue V)) (s : ℝ) (e : Fin G.numEdges) : ℝ :=
  (G.target e).elim (fun _ => 1) fun _ => 1 - s / 2

section Scale

variable (G : Canon.StringNet.GraphData (endValue V)) {s : ℝ}

theorem extendScale_mem (hs : s ∈ Icc (0 : ℝ) 1) (e : Fin G.numEdges) :
    extendScale G s e ∈ Ioc (0 : ℝ) 1 := by
  rcases h : G.target e with v | b
  · simp [extendScale, h]
  · simp only [extendScale, h, Sum.elim_inr]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- The first part of a continued edge is the moved edge. -/
theorem extendData_edge_of_le {e : Fin G.numEdges} {t : ℝ} (ht : t ≤ extendScale G s e) :
    (extendData G φ s).edge e t = φ s (G.edge e (t / extendScale G s e)) := by
  rcases h : G.target e with v | b
  · simp [extendScale, h]
  · simp only [extendScale, h, Sum.elim_inr] at ht ⊢
    simp [ht]

/-- The rest of a continued edge runs along the strand. -/
theorem extendData_edge_of_lt {e : Fin G.numEdges} {t : ℝ} (ht : extendScale G s e < t)
    (h1 : t ≤ 1) : ∃ b, G.target e = .inr b ∧ 2 * t - 1 ∈ Ioc (1 - s) 1 ∧
      (extendData G φ s).edge e t = V.1[b].1 (2 * t - 1) := by
  rcases h : G.target e with v | b
  · simp only [extendScale, h, Sum.elim_inl] at ht
    exact (ht.not_ge h1).elim
  · simp only [extendScale, h, Sum.elim_inr] at ht
    exact ⟨b, rfl, ⟨by linarith, by linarith⟩, by simp [h, ht.not_ge]⟩

end Scale

namespace IsSqueeze

variable (h : IsSqueeze σ V R F F' O φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
  (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V))
include h hs

/-- The end of a leg is pushed back along its strand. -/
theorem apply_edge_one {e : Fin G.numEdges} {b : Fin (endValue V).size}
    (hb : G.target e = .inr b) : φ s (G.edge e 1) = V.1[b].1 (1 - s) := by
  rw [G.edge_one, hb]
  exact h.apply_end _ (List.getElem_mem _) s hs

/-- The rest of a strand does not meet the moved edges. -/
theorem apply_edge_ne {e : Fin G.numEdges} {b : Fin V.1.length} {t u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (h1 : t = 1 → ∃ b, G.target e = .inr b) (hu : u ∈ Ioc (1 - s) 1) :
    φ s (G.edge e t) ≠ V.1[b].1 u := fun heq => by
  rcases ht.2.eq_or_lt with rfl | hlt
  · obtain ⟨b', hb'⟩ := h1 rfl
    rw [h.apply_edge_one hs G hb'] at heq
    exact hu.1.ne (eq_of_leg_eq ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [hs.2, hu.1], hu.2⟩ heq).2
  · exact h.leg_notMem _ (List.getElem_mem _) s hs u hu
      ⟨_, (G.edge_mem e t ⟨ht.1, hlt⟩).1.1, heq⟩

omit G [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- No other point is pushed to an end of a leg. -/
theorem apply_ne_point {x : S} (hx : x ∈ R \ range (endValue V).point)
    (b : Fin (endValue V).size) : φ s x ≠ (endValue V).point b := fun heq => by
  rcases hs.1.eq_or_lt with rfl | h0
  · exact hx.2 ⟨b, heq.symm.trans (h.isMoveFamily.zero x)⟩
  · exact h.leg_notMem _ (List.getElem_mem (l := V.1) b.2) s hs 1 ⟨by linarith, le_rfl⟩
      ⟨x, hx.1, heq⟩

omit h in
/-- The parameter on an edge of a point of the first part. -/
theorem div_extendScale_mem {e : Fin G.numEdges} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hle : t ≤ extendScale G.toGraphData s e) :
    t / extendScale G.toGraphData s e ∈ Ioc (0 : ℝ) 1 ∧
      (t / extendScale G.toGraphData s e = 1 → ∃ b, G.target e = .inr b) := by
  have h0 := (extendScale_mem G.toGraphData hs e).1
  refine ⟨⟨div_pos ht.1 h0, (div_le_one h0).2 hle⟩, fun h1 => ?_⟩
  rcases hv : G.target e with v | b
  · rw [div_eq_one_iff_eq h0.ne'] at h1
    simp only [extendScale, hv, Sum.elim_inl] at h1
    exact (ht.2.ne h1).elim
  · exact ⟨b, rfl⟩

/-- Continued edges do not meet themselves or one another. -/
theorem eq_of_extendData_edge_eq {e e' : Fin G.numEdges} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (heq : (extendData G.toGraphData φ s).edge e t =
      (extendData G.toGraphData φ s).edge e' t') : e = e' ∧ t = t' := by
  rcases le_or_gt t (extendScale G.toGraphData s e) with hle | hlt <;>
    rcases le_or_gt t' (extendScale G.toGraphData s e') with hle' | hlt'
  · rw [extendData_edge_of_le _ hle, extendData_edge_of_le _ hle'] at heq
    obtain ⟨hm, h1⟩ := div_extendScale_mem hs G ht hle
    obtain ⟨hm', h1'⟩ := div_extendScale_mem hs G ht' hle'
    obtain ⟨rfl, hd⟩ := eq_of_leg_edge_eq G hm hm' h1 h1' ((h.isMoveFamily.isMove s).injective heq)
    exact ⟨rfl, (div_left_inj' (extendScale_mem G.toGraphData hs e).1.ne').1 hd⟩
  · obtain ⟨b, -, hu, hb⟩ := extendData_edge_of_lt (φ := φ) _ hlt' ht'.2.le
    rw [extendData_edge_of_le _ hle, hb] at heq
    obtain ⟨hm, h1⟩ := div_extendScale_mem hs G ht hle
    exact (h.apply_edge_ne hs G hm h1 hu heq).elim
  · obtain ⟨b, -, hu, hb⟩ := extendData_edge_of_lt (φ := φ) _ hlt ht.2.le
    rw [extendData_edge_of_le _ hle', hb] at heq
    obtain ⟨hm, h1⟩ := div_extendScale_mem hs G ht' hle'
    exact (h.apply_edge_ne hs G hm h1 hu heq.symm).elim
  · obtain ⟨b, hb, hu, hbe⟩ := extendData_edge_of_lt (φ := φ) _ hlt ht.2.le
    obtain ⟨b', hb', hu', hbe'⟩ := extendData_edge_of_lt (φ := φ) _ hlt' ht'.2.le
    rw [hbe, hbe'] at heq
    obtain ⟨rfl, ht2⟩ := eq_of_leg_eq ⟨by linarith [hs.2, hu.1], hu.2⟩
      ⟨by linarith [hs.2, hu'.1], hu'.2⟩ heq
    exact ⟨(G.existsUnique_leg b).unique hb hb', by linarith⟩

/-- Continued edges stay in the surface, away from the vertices and the ends of the legs. -/
theorem extendData_edge_mem {e : Fin G.numEdges} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (extendData G.toGraphData φ s).edge e t ∈ (R ∩ Canon.manifoldInterior 2 S) \
      (range (φ s ∘ G.vertex) ∪ range (endValue V).point) := by
  have hinj := (h.isMoveFamily.isMove s).injective
  -- points of a strand before its end
  have strand : ∀ {b : Fin V.1.length} {u : ℝ}, u ∈ Ico (0 : ℝ) 1 →
      (∀ v, V.1[b].1 u ≠ φ s (G.vertex v)) → V.1[b].1 u ∈ (R ∩ Canon.manifoldInterior 2 S) \
        (range (φ s ∘ G.vertex) ∪ range (endValue V).point) := fun {b u} hu hv =>
    ⟨⟨h.leg_mem _ (List.getElem_mem _) hu, mem_manifoldInterior _⟩, by
      rintro (⟨v, hve⟩ | ⟨b', hb'⟩)
      · exact hv v hve.symm
      · exact hu.2.ne' (eq_of_leg_eq (i := b') (right_mem_Icc.2 zero_le_one) ⟨hu.1, hu.2.le⟩ hb').2⟩
  rcases le_or_gt t (extendScale G.toGraphData s e) with hle | hlt
  · rw [extendData_edge_of_le _ hle]
    obtain ⟨hm, h1⟩ := div_extendScale_mem hs G ht hle
    rcases hm.2.eq_or_lt with h1t | hlt
    · obtain ⟨b, hb⟩ := h1 h1t
      have hs0 : 0 < s := by
        rw [div_eq_one_iff_eq (extendScale_mem G.toGraphData hs e).1.ne'] at h1t
        simp only [extendScale, hb, Sum.elim_inr] at h1t
        linarith [ht.2]
      rw [h1t, h.apply_edge_one hs G hb]
      refine strand ⟨by linarith [hs.2], by linarith⟩ fun v hv => ?_
      refine (vertex_mem G v).2 ⟨b, ?_⟩
      rw [← hinj ((h.apply_edge_one hs G hb).trans hv), G.edge_one, hb, Sum.elim_inr]
    · have hx := G.edge_mem e _ ⟨hm.1, hlt⟩
      refine ⟨⟨(h.isMoveFamily.isMove s).mapsTo hx.1.1, mem_manifoldInterior _⟩, ?_⟩
      rintro (⟨v, hv⟩ | ⟨b, hb⟩)
      · exact hx.2 (.inl ⟨v, hinj hv⟩)
      · exact h.apply_ne_point hs ⟨hx.1.1, fun hp => hx.2 (.inr hp)⟩ b hb.symm
  · obtain ⟨b, -, hu, hb⟩ := extendData_edge_of_lt (φ := φ) _ hlt ht.2.le
    rw [hb]
    exact strand ⟨by linarith [hs.2, hu.1], by linarith [ht.2]⟩ fun v hv =>
      h.leg_notMem _ (List.getElem_mem _) s hs _ hu ⟨_, (vertex_mem G v).1, hv.symm⟩

omit hs in
/-- Continued edges depend continuously on the time. -/
theorem continuousOn_extendData (e : Fin G.numEdges) :
    ContinuousOn (fun x : ℝ × ℝ => (extendData G.toGraphData φ x.1).edge e x.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hφ := h.isMoveFamily.continuous
  rcases hb : G.target e with v | b
  · simp only [hb, Sum.elim_inl]
    exact hφ.comp_continuousOn (f := fun x : ℝ × ℝ => (x.1, G.edge e x.2))
      (continuous_fst.continuousOn.prodMk
        ((G.continuousOn_edge e).comp continuous_snd.continuousOn fun x hx => hx.2))
  simp only [hb, Sum.elim_inr]
  have hpos : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 0 < 1 - s / 2 := fun hs => by linarith [hs.2]
  have hcov : (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) =
      Icc 0 1 ×ˢ Icc 0 1 ∩ {x | x.2 ≤ 1 - x.1 / 2} ∪
        Icc 0 1 ×ˢ Icc 0 1 ∩ {x | 1 - x.1 / 2 ≤ x.2} := by
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.2 fun x _ => le_total x.2 (1 - x.1 / 2)).symm
  have hcl : IsClosed (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) := isClosed_Icc.prod isClosed_Icc
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (hcl.inter (isClosed_le (by fun_prop) (by fun_prop)))
    (hcl.inter (isClosed_le (by fun_prop) (by fun_prop)))
  · refine ContinuousOn.congr (f := fun x : ℝ × ℝ => φ x.1 (G.edge e (x.2 / (1 - x.1 / 2)))) ?_
      fun x hx => if_pos hx.2
    refine hφ.comp_continuousOn (f := fun x : ℝ × ℝ => (x.1, G.edge e (x.2 / (1 - x.1 / 2))))
      (continuous_fst.continuousOn.prodMk ((G.continuousOn_edge e).comp
        (continuous_snd.continuousOn.div (by fun_prop) fun x hx => (hpos hx.1.1).ne')
        fun x hx => ⟨div_nonneg hx.1.2.1 (hpos hx.1.1).le, (div_le_one (hpos hx.1.1)).2 hx.2⟩))
  · refine ContinuousOn.congr (f := fun x : ℝ × ℝ => V.1[b].1 (2 * x.2 - 1)) ?_ fun x hx => ?_
    · exact (continuousOn_iff_continuous_domRestrict.2
        (V.2.2.2 _ (List.getElem_mem _)).1.1).comp (by fun_prop) fun x hx =>
          ⟨by linarith [hx.2.out, hx.1.1.2], by linarith [hx.1.2.2]⟩
    · by_cases hx' : x.2 ≤ 1 - x.1 / 2
      · have hxe : x.2 = 1 - x.1 / 2 := le_antisymm hx' hx.2
        simp only [hx', if_true]
        rw [hxe, div_self (hpos hx.1.1).ne', h.apply_edge_one hx.1.1 G hb]
        exact congrArg V.1[b].1 (by ring)
      · simp only [hx', if_false]

end IsSqueeze

/-- **The graph with continued legs.** A graph moved back along the strands of its legs, which are
continued along the strands, is a coloured graph. -/
theorem exists_extend [T2Space S] (h : IsSqueeze σ V R F F' O φ)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ H : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V),
      H.toGraphData = extendData G.toGraphData φ s := by
  have hm := h.isMoveFamily.isMove s
  have hsc := extendScale_mem G.toGraphData hs
  refine ⟨{
    toGraphData := extendData G.toGraphData φ s
    vertex_injective := hm.injective.comp G.vertex_injective
    continuousOn_edge := fun e => (h.continuousOn_extendData G e).comp (f := fun t => (s, t))
      (by fun_prop) fun t ht => ⟨hs, ht⟩
    edge_zero := fun e => ?_
    edge_one := fun e => ?_
    edge_injOn := fun e t ht t' ht' heq => (h.eq_of_extendData_edge_eq hs G ht ht' heq).2
    edge_mem := fun e t ht => h.extendData_edge_mem hs G ht
    edge_disjoint := fun e e' hne t ht t' ht' heq =>
      hne (h.eq_of_extendData_edge_eq hs G ht ht' heq).1
    existsUnique_leg := G.existsUnique_leg
    leg_colour := G.leg_colour
    nodup_halfEdges := G.nodup_halfEdges
    mem_halfEdges := G.mem_halfEdges
    star := fun v => ?_ }, rfl⟩
  · rw [extendData_edge_of_le _ (hsc e).1.le, zero_div]
    exact congrArg (φ s) (G.edge_zero e)
  · rcases hb : G.target e with v | b
    · simp only [hb, Sum.elim_inl]
      rw [G.edge_one, hb]
      rfl
    · have key : (extendData G.toGraphData φ s).edge e 1 = V.1[b].1 1 := by
        rcases (hsc e).2.eq_or_lt with h1 | h1
        · rw [extendData_edge_of_le _ h1.ge, h1, div_one, h.apply_edge_one hs G hb]
          simp only [extendScale, hb, Sum.elim_inr] at h1
          exact congrArg V.1[b].1 (by linarith)
        · obtain ⟨b', hb', -, he⟩ := extendData_edge_of_lt (φ := φ) _ h1 le_rfl
          obtain rfl := Sum.inr_injective (hb.symm.trans hb')
          rw [he]
          norm_num
      exact key
  · obtain ⟨g, hg, ⟨z, hz, hze⟩, hp⟩ := G.star v
    refine ⟨φ s ∘ g, ⟨Canon.StringNet.isEmbedding_domRestrict
      (hm.continuous.comp_continuousOn hg.continuousOn)
      fun a ha b hb e => hg.injOn ha hb (hm.injective e), fun a ha => ⟨hm.mapsTo (hg.mapsTo ha).1,
        fun ⟨b, hb⟩ => h.apply_ne_point hs (hg.mapsTo ha) b hb.symm⟩,
      fun a ha => hm.positive g a (hg.positive a ha)⟩, ⟨z, hz, congrArg (φ s) hze⟩, ?_⟩
    exact ({ vertexMap := id, edgeMap := id, scale := extendScale G.toGraphData s
             scale_mem := hsc
             scale_end := fun e v hv => by simp [extendScale, hv]
             vertex_eq := fun _ => rfl
             edge_eq := fun e t ht => by
               rw [id, extendData_edge_of_le _ (mul_le_of_le_one_right (hsc e).1.le ht.2),
                 mul_div_cancel_left₀ _ (hsc e).1.ne']
             colour_eq := fun _ => rfl
             halfEdges_eq := fun _ => by simp
             vertexColour_eq := fun _ => ⟨rfl, by simp⟩
             vertex_cover := fun v _ => ⟨v, rfl⟩
             edge_cover := fun e t ht hR => by
               rcases le_or_gt t (extendScale G.toGraphData s e) with hle | hlt
               · exact ⟨e, _, ⟨div_nonneg ht.1 (hsc e).1.le, (div_le_one (hsc e).1).2 hle⟩,
                   extendData_edge_of_le _ hle⟩
               · obtain ⟨b, -, hu, hb⟩ := extendData_edge_of_lt (φ := φ) _ hlt ht.2
                 exact (h.leg_notMem _ (List.getElem_mem _) s hs _ hu (hb ▸ hR)).elim } :
      G.toGraphData.PartMap (extendData G.toGraphData φ s) (φ s) R).presents hm.injective
      (fun v a ha hd => by have := (G.mem_halfEdges v a).1 ha; rwa [hd] at this)
      (fun w hw => (hg.mapsTo hw).1) hp

/-- **The graph with continued legs is isotopic to the graph.** -/
theorem exists_isIsotopic_extend [T2Space S] (h : IsSqueeze σ V R F F' O φ)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)) :
    ∃ H : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V),
      H.toGraphData = extendData G.toGraphData φ 1 ∧ G.IsIsotopic H := by
  obtain ⟨H, hH⟩ := exists_extend h G (right_mem_Icc.2 zero_le_one)
  refine ⟨H, hH, fun t v => φ t (G.vertex v), fun t e =>
    if t = 0 then G.edge e else (extendData G.toGraphData φ t).edge e, fun v => ?_, fun e => ?_,
    ⟨funext fun v => h.isMoveFamily.zero _, funext fun e => if_pos rfl⟩, fun t ht => ?_, ?_⟩
  · exact (h.isMoveFamily.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun t : ℝ => φ t (G.vertex v)).continuousOn
  · refine (h.continuousOn_extendData G e).congr fun x hx => ?_
    by_cases h0 : x.1 = 0
    · have hle : x.2 ≤ extendScale G.toGraphData x.1 e := by
        rcases hb : G.target e with v | b <;> simp [extendScale, hb, h0, hx.2.2]
      have h1 : extendScale G.toGraphData x.1 e = 1 := by
        rcases hb : G.target e with v | b <;> simp [extendScale, hb, h0]
      have key : (extendData G.toGraphData φ x.1).edge e x.2 = G.edge e x.2 := by
        rw [extendData_edge_of_le _ hle, h1, div_one, h0, h.isMoveFamily.zero]
      exact (congrFun (if_pos h0) _).trans key.symm
    · exact congrFun (if_neg h0) _
  · by_cases h0 : t = 0
    · subst h0
      refine ⟨G, ?_⟩
      simp [h.isMoveFamily.zero]
    · obtain ⟨H, hH⟩ := exists_extend h G ht
      exact ⟨H, by simp only [h0, if_false]; exact hH⟩
  · simp only [one_ne_zero, if_false]
    exact hH

end Links5.StringNet

end
