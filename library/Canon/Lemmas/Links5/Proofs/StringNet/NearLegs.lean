/-
Graphs near a graph with continued legs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Ends
import Canon.Lemmas.Links5.Proofs.StringNet.Frozen
import Canon.Lemmas.Links5.Proofs.StringNet.LimitClass

/-!
# Graphs near a graph with continued legs

A graph with legs has been pushed back along given strands, and its legs have been continued along
them. Outside a compact part of the interior of the surface it consists of the strands. So does
every piecewise-linear graph that coincides with it near the boundary.

## Main results

* `Links5.StringNet.agreeOutside_strands`: such a graph has the strands as its legs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData ColouredGraph)
open Canon.StringNet (BoundaryValue)
open Published5.StringNet (LegFamily strands)

universe s v u

private theorem eq_of_getElem?_singleton {α : Type*} {x a : α} {i : ℕ} (h : [x][i]? = some a) :
    i = 0 ∧ x = a := by
  rw [List.getElem?_singleton] at h
  split_ifs at h with hi
  exact ⟨hi, Option.some.inj h⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

section Closed

variable [Preadditive C] {B : BoundaryValue S C}

/-- At a boundary point there is one half-edge, the end of the leg. -/
private theorem halfEdges_close {G : Canon.StringNet.GraphData B} {b : Fin B.size}
    {e : Fin G.numEdges} (he : ∀ e', G.target e' = .inr b ↔ e' = e) :
    (closeData G).halfEdges (Fin.natAdd G.numVertices b) = [(e, false)] := by
  simp only [closeData, Fin.append_right, he]
  exact congrArg (List.map fun e => (e, false)) (List.perm_singleton.1
    ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton e)).2
      (by simp)))

/-- The boundary points have the colour zero. -/
private theorem vertexColour_close (G : Canon.StringNet.GraphData B) (b : Fin B.size) :
    (closeData G).vertexColour (Fin.natAdd G.numVertices b) = 0 := by
  unfold closeData
  dsimp only
  rw [Fin.addCases_right]

end Closed

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U} {R F F' O : Set S} {φ : ℝ → S → S}

/-- The edges that have been pushed back avoid the frozen set. -/
private theorem notMem_edge (h : IsSqueeze σ V R F F' O φ)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)) (e : Fin G.numEdges)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ 1 (G.edge e t) ∉ O := by
  have h1 : MapsTo (φ 1 ∘ G.edge e) (Ioo 0 1) Oᶜ := fun t ht =>
    disjoint_left.1 h.disjoint_image (mem_image_of_mem _ (G.edge_mem e t ht).1.1)
  have h2 := h1.closure_of_continuousOn
  rw [closure_Ioo zero_ne_one, h.isOpen_frozen.isClosed_compl.closure_eq] at h2
  exact h2 ((h.isMoveFamily.isMove 1).continuous.comp_continuousOn (G.continuousOn_edge e)) ht

variable [Preadditive C]

/-- The second half of a continued leg is the strand. -/
private theorem edge_close {G : Canon.StringNet.GraphData (endValue V)} {e : Fin G.numEdges}
    {b : Fin V.1.length} (he : G.target e = .inr b) {t : ℝ} (ht : 1 / 2 < t) :
    (closeData (extendData G φ 1)).edge e t = V.1[b].1 (2 * t - 1) :=
  (congrArg (Sum.elim _ _) he).trans (if_neg (by linarith))

/-- In the frozen set the edges are the second halves of the legs. -/
private theorem exists_target (h : IsSqueeze σ V R F F' O φ)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)) {e : Fin G.numEdges}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hO : (closeData (extendData G.toGraphData φ 1)).edge e t ∈ O) :
    1 / 2 < t ∧ ∃ b, G.target e = .inr b := by
  rcases he : G.target e with v | b
  · exact (notMem_edge h G e ht (by simpa only [closeData, he, Sum.elim_inl] using hO)).elim
  · refine ⟨not_le.1 fun h1 => notMem_edge h G e (t := t / (1 - 1 / 2)) ?_ ?_, b, rfl⟩
    · constructor <;> norm_num <;> linarith [ht.1]
    · have : t ≤ 1 - 1 / 2 := by linarith
      simpa only [closeData, he, Sum.elim_inr, this, if_true] using hO

/-- A piecewise-linear graph that coincides, near the boundary of a surface, with a graph whose legs
have been continued along the strands `V` has these strands as its legs. -/
theorem agreeOutside_strands (h : IsSqueeze σ V R F F' O φ)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V))
    {Γ : ColouredGraph C σ univ}
    {p : (Fin (closeData (extendData G.toGraphData φ 1)).numVertices → S) ×
      (Fin (closeData (extendData G.toGraphData φ 1)).numEdges → ℝ → S)}
    (hΓ : Γ.toGraphData = placed _ p)
    (hp : SameIn F ((closeData (extendData G.toGraphData φ 1)).vertex,
      (closeData (extendData G.toGraphData φ 1)).edge) p) :
    ∃ K ⊆ U, IsCompact K ∧ Γ.AgreeOutside (strands V.1) K := by
  have hcont : ∀ b : Fin V.1.length, ContinuousOn V.1[b].1 (Icc 0 1) := fun b =>
    continuousOn_iff_continuous_domRestrict.2 (V.2.2.2 _ (List.getElem_mem b.2)).1.1
  have hK : IsCompact (Γ.support ∪ (strands V.1).support) :=
    ((finite_range _).isCompact.union (isCompact_iUnion fun e => isCompact_Icc.image_of_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 (Γ.isPLPath e).1))).union
    ((finite_range _).isCompact.union (isCompact_iUnion fun b =>
      isCompact_Icc.image_of_continuousOn (hcont b)))
  refine ⟨(Γ.support ∪ (strands V.1).support) \ interior F,
    fun x hx => not_not.1 fun hU => hx.2 (h.compl_subset hU), hK.diff isOpen_interior, ?_⟩
  rw [hΓ]
  have hFO : interior F ⊆ O :=
    interior_subset.trans (h.subset_interior.trans (interior_subset.trans h.subset_frozen))
  have hin : ∀ x ∈ (placed _ p).support ∪ (strands V.1).support,
      x ∉ ((placed _ p).support ∪ (strands V.1).support) \ interior F → x ∈ interior F :=
    fun x hx hK => not_not.1 fun hF => hK ⟨hx, hF⟩
  choose l hl hl' using G.existsUnique_leg
  have hend : ∀ b : Fin V.1.length, V.1[b].1 1 ∈ interior F := fun b =>
    h.compl_subset fun hU => h.end_notMem _ (List.getElem_mem b.2) (h.subset hU)
  have hstart : ∀ b : Fin V.1.length, V.1[b].1 0 ∉ O := fun b => by
    have h1 := notMem_edge h G (l b) (right_mem_Icc.2 zero_le_one)
    rw [(G.edge_one _).trans (congrArg (Sum.elim _ _) (hl b))] at h1
    have h2 := h.apply_end _ (List.getElem_mem b.2) 1 (right_mem_Icc.2 zero_le_one)
    rw [sub_self] at h2
    exact h2 ▸ h1
  have hleg : ∀ b : Fin V.1.length, ∀ t ∈ Ioc (0 : ℝ) 1, V.1[b].1 t ∈ F →
      p.2 (l b) ((t + 1) / 2) = V.1[b].1 t := fun b t ht htF => by
    have h1 := edge_close (φ := φ) (hl b) (t := (t + 1) / 2) (by linarith [ht.1])
    rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right] at h1
    exact (hp.2 _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (.inl (mem_of_eq_of_mem h1 htF))).trans h1
  have hgerm : ∀ b : Fin V.1.length, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 δ,
      p.2 (l b) (1 - t / 2) = V.1[b].1 (1 - t) := fun b => by
    have h1 : ∀ᶠ t in 𝓝[Iic 1] 1, V.1[b].1 t ∈ interior F := by
      rw [← nhdsWithin_Icc_eq_nhdsLE zero_lt_one]
      exact hcont b 1 (right_mem_Icc.2 zero_le_one) (isOpen_interior.mem_nhds (hend b))
    obtain ⟨u, hu, h2⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 h1
    refine ⟨min (1 - u) (1 / 2), ⟨lt_min (sub_pos.2 hu) one_half_pos,
      (min_le_right _ _).trans one_half_lt_one.le⟩, fun t ht => ?_⟩
    have h3 := le_min_iff.1 ht.2
    have h4 := hleg b (1 - t) ⟨by linarith, by linarith [ht.1]⟩
      (interior_subset (h2 ⟨by linarith, by linarith [ht.1]⟩))
    rwa [show (1 - t + 1) / 2 = 1 - t / 2 by ring] at h4
  have hhe : ∀ b, (placed _ p).halfEdges (Fin.natAdd _ b) = [(l b, false)] := fun b =>
    halfEdges_close (G := extendData G.toGraphData φ 1) fun e => ⟨hl' b e, fun he => he ▸ hl b⟩
  have hhe' : ∀ b : Fin V.1.length, (strands V.1).halfEdges (Fin.natAdd _ b) = [(b, false)] :=
    fun b => by simp only [strands, Fin.addCases_right]
  have hvert : ∀ b : Fin V.1.length,
      p.1 (Fin.natAdd _ b) = (strands V.1).vertex (Fin.natAdd _ b) := fun b => by
    simp only [strands, Fin.addCases_right]
    exact (hp.1 _ (.inl (mem_of_eq_of_mem (Fin.append_right _ _ b)
      (interior_subset (hend b))))).trans (Fin.append_right _ _ b)
  have hends : ∀ b : Fin V.1.length, (placed _ p).ends (Fin.natAdd _ b) =
      (strands V.1).ends (Fin.natAdd _ b) := fun b => by
    refine (congrArg (List.map _) (hhe b)).trans (Eq.trans ?_ (congrArg (List.map _) (hhe' b)).symm)
    exact congrArg (fun c => [(c, false)]) (G.leg_colour _ _ (hl b))
  refine ⟨⟨fun e a ha b hb hab hF => ?_, fun v hv => ?_⟩, fun i a ha b hb hab hF => ?_,
    fun v hv => ?_⟩
  · have key : ∀ t ∈ Icc a b, p.2 e t = (closeData (extendData G.toGraphData φ 1)).edge e t ∧
        1 / 2 < t ∧ ∃ b, G.target e = .inr b := fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      have h1 := hin _ (.inl (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht'⟩))) (hF t ht)
      have h2 : p.2 e t = (closeData (extendData G.toGraphData φ 1)).edge e t :=
        hp.2 e t ht' (.inr (interior_subset h1))
      exact ⟨h2, exists_target h G ht' (h2 ▸ hFO h1)⟩
    obtain ⟨-, -, i, hi⟩ := key a (left_mem_Icc.2 hab.le)
    refine ⟨i, fun t => 2 * t - 1, (G.leg_colour e i hi).symm, fun x _ y _ hxy => ?_,
      (by fun_prop : Continuous fun t : ℝ => 2 * t - 1).continuousOn, fun t ht => ?_,
      fun t ht => ((key t ht).1.trans (edge_close hi (key t ht).2.1)).symm⟩
    · dsimp only
      linarith
    · constructor <;> linarith [(key t ht).2.1, ht.2, hb.2]
  · have h1 := hin _ (.inl (.inl (mem_range_self v))) hv
    have h2 : p.1 v = (closeData (extendData G.toGraphData φ 1)).vertex v :=
      hp.1 v (.inr (interior_subset h1))
    obtain ⟨w, rfl⟩ | ⟨b, rfl⟩ : (∃ w, v = Fin.castAdd _ w) ∨ ∃ b, v = Fin.natAdd _ b :=
      Fin.addCases (fun w => .inl ⟨w, rfl⟩) (fun b => .inr ⟨b, rfl⟩) v
    · obtain ⟨g, hg, ⟨z, hz, hzw⟩, -⟩ := G.star w
      exact (disjoint_left.1 h.disjoint_image (mem_image_of_mem (φ 1) (hzw ▸ (hg.mapsTo hz).1))
        (mem_of_eq_of_mem (h2.trans (Fin.append_left _ _ w)).symm (hFO h1))).elim
    refine ⟨Fin.natAdd _ b, (hvert b).symm, hends b, ?_, fun i a hi => ?_⟩
    · exact (congrArg (CategoryStruct.comp · _)
        (vertexColour_close (extendData G.toGraphData φ 1) b)).trans Limits.zero_comp
    · obtain ⟨δ, hδ, hδ'⟩ := hgerm b
      obtain ⟨rfl, rfl⟩ := eq_of_getElem?_singleton ((congrArg (·[i]?) (hhe b)).symm.trans hi)
      refine ⟨(b, false), (congrArg (·[0]?) (hhe' b)), δ / 2, ⟨by linarith [hδ.1],
        by linarith [hδ.2]⟩, fun t => 2 * t, mul_zero _, fun x _ y _ hxy => ?_,
        (by fun_prop : Continuous fun t : ℝ => 2 * t).continuousOn, fun t ht => ?_,
        fun t ht => ?_⟩
      · dsimp only
        linarith
      · constructor <;> linarith [ht.1, ht.2, hδ.2]
      · have h3 := hδ' (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [mul_div_cancel_left₀ _ two_ne_zero] at h3
        exact h3.symm
  · have h0 : ∀ t ∈ Icc a b, V.1[i].1 t ∈ interior F ∧ t ∈ Ioc (0 : ℝ) 1 := fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      have h1 := hin _ (.inr (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht'⟩))) (hF t ht)
      exact ⟨h1, ht'.1.lt_of_ne fun h0 => hstart i (h0 ▸ hFO h1), ht'.2⟩
    refine ⟨l i, fun t => (t + 1) / 2, G.leg_colour _ _ (hl i), fun x _ y _ hxy => ?_,
      (by fun_prop : Continuous fun t : ℝ => (t + 1) / 2).continuousOn, fun t ht => ?_,
      fun t ht => hleg i t (h0 t ht).2 (interior_subset (h0 t ht).1)⟩
    · dsimp only
      linarith
    · constructor <;> linarith [(h0 t ht).2.1, (h0 t ht).2.2]
  · have h1 := hin _ (.inr (.inl (mem_range_self v))) hv
    obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ : (∃ b, v = Fin.castAdd _ b) ∨ ∃ b, v = Fin.natAdd _ b :=
      Fin.addCases (fun b => .inl ⟨b, rfl⟩) (fun b => .inr ⟨b, rfl⟩) v
    · exact (hstart b (mem_of_eq_of_mem (by simp only [strands, Fin.addCases_left]) (hFO h1))).elim
    refine ⟨Fin.natAdd _ b, hvert b, (hends b).symm, ?_, fun i a hi => ?_⟩
    · exact Limits.zero_comp.trans (vertexColour_close (extendData G.toGraphData φ 1) b).symm
    · obtain ⟨δ, hδ, hδ'⟩ := hgerm b
      obtain ⟨rfl, rfl⟩ := eq_of_getElem?_singleton ((congrArg (·[i]?) (hhe' b)).symm.trans hi)
      refine ⟨(l b, false), congrArg (·[0]?) (hhe b), δ, hδ, fun t => t / 2, zero_div _,
        fun x _ y _ hxy => ?_, (by fun_prop : Continuous fun t : ℝ => t / 2).continuousOn,
        fun t ht => ?_, hδ'⟩
      · dsimp only
        linarith
      · constructor <;> linarith [ht.1, ht.2, hδ.2]

end Links5.StringNet
