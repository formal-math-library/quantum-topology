/-
Topological coloured graphs become piecewise linear at finitely many points.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.MarkMove
import Canon.Lemmas.Links5.Proofs.StringNet.PLPath

/-!
# Topological graphs become piecewise linear at finitely many points

A topological coloured graph on an oriented piecewise-linear surface is moved near finitely many of
its points so that it is piecewise linear there. The moves are as small as prescribed and fix a
closed set.

## Main definitions

* `Links5.StringNet.IsDrawnIn`: how the edges of a drawn graph meet one another and the vertices.
* `Links5.StringNet.IsPLAt`: a moved graph is piecewise linear at a point.

## Main results

* `Links5.StringNet.exists_isMoveFamily_union`: finitely many moves in disjoint sets are one move.
* `Links5.StringNet.exists_isMoveFamily_points`: graphs become piecewise linear at finitely many
  points.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData unitSquare)
open BordismPresentation.StringNets (squareCentre mapData exists_isEmbeddedDisc_homothety
  IsStar.shrink isPiece_unitSquare)
open Canon.StringNet (IsMove IsMoveFamily isMoveFamily_id)

universe s v u

section Moves

variable {S : Type s} {ι : Type*}

/-- An injective map that fixes the points off a set keeps the set and its complement. -/
theorem mem_iff_of_fix {Φ : S → S} (hi : Injective Φ) {O : Set S} (hf : ∀ x ∉ O, Φ x = x) (x : S) :
    Φ x ∈ O ↔ x ∈ O := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hx
    exact hx (hf x hx ▸ h)
  · by_contra hx
    exact hx (by rwa [hi (hf _ hx)])

variable [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {U Q : Set S}

/-- Finitely many moves in disjoint sets are one move. -/
theorem exists_isMoveFamily_union (s : Finset ι) {O : ι → Set S} {H : ι → ℝ → S → S}
    (hO : (s : Set ι).PairwiseDisjoint O) (hH : ∀ i ∈ s, IsMoveFamily o U Q (H i))
    (hf : ∀ i ∈ s, ∀ t, ∀ x ∉ O i, H i t x = x) :
    ∃ F : ℝ → S → S, IsMoveFamily o U Q F ∧ (∀ i ∈ s, ∀ t, EqOn (F t) (H i t) (O i)) ∧
      ∀ t x, (∀ i ∈ s, x ∉ O i) → F t x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => id, isMoveFamily_id, by simp, fun _ _ _ => rfl⟩
  | insert i s hi ih =>
    rw [Finset.coe_insert, pairwiseDisjoint_insert_of_notMem (by simpa using hi)] at hO
    simp only [Finset.forall_mem_insert] at hH hf ⊢
    obtain ⟨F, hF, hFO, hFf⟩ := ih hO.1 hH.2 hf.2
    refine ⟨fun t => H i t ∘ F t, hH.1.comp hF, ⟨fun t x hx => ?_, fun j hj t x hx => ?_⟩,
      fun t x hx => ?_⟩
    · exact congrArg (H i t) (hFf t x fun j hj => (hO.2 j hj).notMem_of_mem_left hx)
    · refine (congrArg (H i t) (hFO j hj t hx)).trans (hf.1 t _ ?_)
      exact (hO.2 j hj).notMem_of_mem_right
        ((mem_iff_of_fix ((hH.2 j hj).isMove t).injective (hf.2 j hj t) x).2 hx)
    · exact (congrArg (H i t) (hFf t x hx.2)).trans (hf.1 t x hx.1)

end Moves

section Drawn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {U : Set S}

/-- Data of a graph drawn in the part `U` of a surface: the laws of a topological coloured graph
that say how its edges meet one another and the vertices. -/
structure IsDrawnIn (U : Set S) (D : GraphData C S) : Prop where
  vertex_injective : Injective D.vertex
  continuousOn_edge : ∀ e, ContinuousOn (D.edge e) (Icc 0 1)
  edge_zero : ∀ e, D.edge e 0 = D.vertex (D.source e)
  edge_one : ∀ e, D.edge e 1 = D.vertex (D.target e)
  edge_mem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, D.edge e t ∈ U \ range D.vertex
  edge_inj : ∀ e e', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, D.edge e t = D.edge e' t' →
    e = e' ∧ t = t'
  mem_halfEdges : ∀ v a, a ∈ D.halfEdges v ↔ cond a.2 (D.source a.1 = v) (D.target a.1 = v)

theorem isDrawnIn
    (G : Canon.StringNet.ColouredGraph o U (∅ : Canon.StringNet.BoundaryValue S C))
    {D : GraphData C S} (hD : G.toGraphData = topData D) : IsDrawnIn U D := by
  have h1 := G.vertex_injective
  have h2 := G.continuousOn_edge
  have h3 := G.edge_zero
  have h4 := G.edge_one
  have h5 := G.edge_injOn
  have h6 := G.edge_mem
  have h7 := G.edge_disjoint
  have h8 := G.mem_halfEdges
  rw [hD] at h1 h2 h3 h4 h5 h6 h7 h8
  have hmem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, D.edge e t ∈ U \ range D.vertex := fun e t ht =>
    ⟨(h6 e t ht).1.1, fun h => (h6 e t ht).2 (.inl h)⟩
  refine ⟨h1, h2, h3, h4, hmem, fun e e' t ht t' ht' he => ?_, fun v a => (h8 v a).trans ?_⟩
  · rcases eq_or_lt_of_le ht'.1 with rfl | h0
    · exact absurd ⟨_, (h3 e').symm.trans he.symm⟩ (hmem e t ht).2
    rcases eq_or_lt_of_le ht'.2 with rfl | h1
    · exact absurd ⟨_, (h4 e').symm.trans he.symm⟩ (hmem e t ht).2
    obtain rfl : e = e' := by
      by_contra hne
      exact h7 e e' hne t ht t' ⟨h0, h1⟩ he
    exact ⟨rfl, h5 e ht ⟨h0, h1⟩ he⟩
  · obtain ⟨e, _ | _⟩ := a
    · exact Sum.inl_injective.eq_iff
    · exact Iff.rfl

theorem IsDrawnIn.mapData {Q : Set S} {Φ : S → S}
    (hΦ : IsMove o U Q Φ) {D : GraphData C S} (hg : IsDrawnIn U D) : IsDrawnIn U (mapData Φ D) where
  vertex_injective := hΦ.injective.comp hg.vertex_injective
  continuousOn_edge e := hΦ.continuous.comp_continuousOn (hg.continuousOn_edge e)
  edge_zero e := congrArg Φ (hg.edge_zero e)
  edge_one e := congrArg Φ (hg.edge_one e)
  edge_mem e t ht := ⟨hΦ.mapsTo (hg.edge_mem e t ht).1, fun ⟨v, hv⟩ =>
    (hg.edge_mem e t ht).2 ⟨v, hΦ.injective hv⟩⟩
  edge_inj e e' t ht t' ht' h := hg.edge_inj e e' t ht t' ht' (hΦ.injective h)
  mem_halfEdges := hg.mem_halfEdges

end Drawn

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- Two maps that agree where either of them comes near a vertex have a star there together. -/
theorem HasPLStar.congr {D : GraphData C S} {v : Fin D.numVertices} {Φ Ψ : S → S} {O : Set S}
    (h : HasPLStar σ U (mapData Φ D) v) (hO : O ∈ 𝓝 (Φ (D.vertex v)))
    (he : ∀ x, Φ x ∈ O ∨ Ψ x ∈ O → Ψ x = Φ x) : HasPLStar σ U (mapData Ψ D) v := by
  obtain ⟨h, hh, hs⟩ := h
  have hv : Φ (D.vertex v) = h squareCentre := hs.2.2.2.1
  obtain ⟨ε, hε, hd, hin⟩ := exists_isEmbeddedDisc_homothety hh (hv ▸ hO)
  have hQ : IsClosed unitSquare := isClosed_Icc.reProdIm isClosed_Icc
  obtain ⟨hm, hfr, hl, hv', hlegs, huniq, hedge⟩ := IsStar.shrink hh.injOn hs
    (fun z hz => hQ.frontier_subset (hs.2.1 z hz)) hε
  have hsub : ∀ z ∈ (fun w => h (squareCentre + ε • (w - squareCentre))) '' unitSquare, z ∈ O := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hin w hw).2
  refine ⟨_, hd, hm, hfr, hl, (he _ (.inl (hsub _ ⟨_, interior_subset hm, hv'.symm⟩))).trans hv',
    fun i a z hi hz => ?_, fun w hw => huniq w ?_, fun e t ht het => ?_⟩
  · obtain ⟨ψ, h0, hmono, hc, hmaps, hgerm⟩ := hlegs i a z hi hz
    refine ⟨ψ, h0, hmono, hc, hmaps, fun t ht =>
      (he _ (.inl (hsub _ ⟨_, ?_, (hgerm t ht).symm⟩))).trans (hgerm t ht)⟩
    simp only [← Complex.real_smul]
    exact isPiece_unitSquare.convex (interior_subset hm)
      (hQ.frontier_subset (hfr z (List.mem_of_getElem? hz))) (sub_nonneg.2 ht.2) ht.1 (by ring)
  · exact mem_of_eq_of_mem (he _ (.inr (hsub _ hw))).symm hw
  · have h1 : Ψ (D.edge e t) = Φ (D.edge e t) := he _ (.inr (hsub _ het))
    obtain ⟨z, hz, h2⟩ := hedge e t ht (mem_of_eq_of_mem h1.symm het)
    exact ⟨z, hz, mem_of_eq_of_mem h1 h2⟩

variable (σ U) in
/-- At the point `x` the moved graph is piecewise linear. -/
def IsPLAt (D : GraphData C S) (Φ : S → S) (x : S) : Prop :=
  (∀ v, D.vertex v = x → HasPLStar σ U (mapData Φ D) v) ∧
    ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t = x → IsPLNear (Φ ∘ D.edge e) t

theorem IsPLAt.congr {D : GraphData C S} (hc : ∀ e, ContinuousOn (D.edge e) (Icc 0 1))
    {Φ Ψ : S → S} {x : S} {O : Set S} (h : IsPLAt σ U D Φ x) (hO : IsOpen O) (hx : x ∈ O)
    (hΦ : ∀ y, Φ y ∈ O ↔ y ∈ O) (hΨ : ∀ y, Ψ y ∈ O ↔ y ∈ O) (he : EqOn Ψ Φ O) :
    IsPLAt σ U D Ψ x := by
  refine ⟨fun v hv => (h.1 v hv).congr (hO.mem_nhds ((hΦ _).2 (hv ▸ hx))) fun y hy =>
    he (hy.elim (hΦ y).1 (hΨ y).1), fun e t ht het => (h.2 e t ht het).congr ht ?_⟩
  filter_upwards [hc e t ht (hO.mem_nhds (het ▸ hx))] with r hr using he hr

/-- **A topological graph becomes piecewise linear at finitely many points**, by moves as small as
prescribed that fix a closed set at whose points it is piecewise linear already. -/
theorem exists_isMoveFamily_points (hU : IsOpen U)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    {D : GraphData C S} (hD : G.toGraphData = topData D) {K : Set S} (hK : IsClosed K)
    {P : Set S} (hP : P.Finite) (hPK : ∀ x ∈ P ∩ K, IsPLAt σ U D id x) {κ : Type*} [Finite κ]
    {A B : κ → Set S} (hA : ∀ j, IsClosed (A j)) (hB : ∀ j, ∀ x ∈ A j, B j ∈ 𝓝 x) :
    ∃ H : ℝ → S → S, IsMoveFamily (topOrientation σ) U ∅ H ∧ (∀ t, ∀ x ∈ K, H t x = x) ∧
      (∀ j, MapsTo (H 1) (A j) (B j)) ∧ ∀ x ∈ P, IsPLAt σ U D (H 1) x := by
  classical
  have := σ.t2Space
  have hg := isDrawnIn G hD
  obtain ⟨T, hT, hTd⟩ := hP.t2_separation
  have hO : ∀ x, ∃ O : Set S, IsOpen O ∧ x ∈ O ∧ O ⊆ T x ∧
      ∀ j, (∀ y ∈ O, y ∈ A j → x ∈ A j) ∧ ∀ y ∈ O, x ∈ A j → y ∈ B j := fun x => by
    have h1 : ∀ᶠ y in 𝓝 x, ∀ j, (y ∈ A j → x ∈ A j) ∧ (x ∈ A j → y ∈ B j) :=
      eventually_all.2 fun j => by
        by_cases hx : x ∈ A j
        · filter_upwards [hB j x hx] with y hy using ⟨fun _ => hx, fun _ => hy⟩
        · filter_upwards [(hA j).isOpen_compl.mem_nhds hx] with y hy using
            ⟨fun h => absurd h hy, fun h => absurd h hx⟩
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (h1.and ((hT x).2.mem_nhds (hT x).1))
    exact ⟨O, hOo, hxO, fun y hy => (hO y hy).2, fun j =>
      ⟨fun y hy => ((hO y hy).1 j).1, fun y hy => ((hO y hy).1 j).2⟩⟩
  choose O hOo hxO hOT hOj using hO
  have hH : ∀ x ∈ P, ∃ H : ℝ → S → S, IsMoveFamily (topOrientation σ) U ∅ H ∧
      (∀ t, ∀ y ∉ O x, H t y = y) ∧ (∀ t, ∀ y ∈ K, H t y = y) ∧ IsPLAt σ U D (H 1) x := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact ⟨fun _ => id, isMoveFamily_id, fun _ _ _ => rfl, fun _ _ _ => rfl, hPK x ⟨hx, hxK⟩⟩
    have hn : O x ∩ Kᶜ ∈ 𝓝 x := inter_mem ((hOo x).mem_nhds (hxO x)) (hK.isOpen_compl.mem_nhds hxK)
    by_cases hxv : x ∈ range D.vertex
    · obtain ⟨v, rfl⟩ := hxv
      obtain ⟨H, hH, hf, hs⟩ := exists_isMoveFamily_star hU G hD v hn
      refine ⟨H, hH, fun t y hy => hf t y fun h => hy h.1, fun t y hy => hf t y fun h => h.2 hy,
        fun w hw => hg.vertex_injective hw ▸ hs, fun e t ht het => ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · obtain ⟨ε, hε, h⟩ := hs.isPLBetween (a := (e, true)) ((hg.mem_halfEdges v _).2
          (hg.vertex_injective ((hg.edge_zero e).symm.trans het)))
        refine ⟨0, ε, hε.1, ?_, Icc_subset_Icc_right hε.2.le, h⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hε.1), self_mem_nhdsWithin]
          with r h1 h2 using ⟨h2.1, h1⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · obtain ⟨ε, hε, h⟩ := hs.isPLBetween (a := (e, false)) ((hg.mem_halfEdges v _).2
          (hg.vertex_injective ((hg.edge_one e).symm.trans het)))
        refine ⟨1 - ε, 1, sub_lt_self 1 hε.1, ?_, Icc_subset_Icc_left (sub_nonneg.2 hε.2.le), h⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (sub_lt_self 1 hε.1)),
          self_mem_nhdsWithin] with r h1 h2 using ⟨h1, h2.2⟩
      exact absurd ⟨v, het.symm⟩ (hg.edge_mem e t ⟨h0, h1⟩).2
    by_cases hxe : ∃ e, ∃ t ∈ Icc (0 : ℝ) 1, D.edge e t = x
    · obtain ⟨e, t, ht, rfl⟩ := hxe
      have ht' : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
        · rintro rfl
          exact hxv ⟨_, (hg.edge_zero e).symm⟩
        · rintro rfl
          exact hxv ⟨_, (hg.edge_one e).symm⟩
      have hsub : Icc (t / 2) ((t + 1) / 2) ⊆ Ioo 0 1 := fun r hr =>
        ⟨by linarith [hr.1, ht'.1], by linarith [hr.2, ht'.2]⟩
      obtain ⟨H, hH, hf, a, ha, b, hb, hab⟩ := exists_isMoveFamily_point (σ := σ) hU (γ := D.edge e)
        (a := t / 2) (b := (t + 1) / 2) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
        ((hg.continuousOn_edge e).mono (hsub.trans Ioo_subset_Icc_self))
        (fun r hr r' hr' h => (hg.edge_inj e e r (hsub hr) r' (Ioo_subset_Icc_self (hsub hr')) h).2)
        hn (hg.edge_mem e t ht').1
      refine ⟨H, hH, fun t y hy => hf t y fun h => hy h.1, fun t y hy => hf t y fun h => h.2 hy,
        fun w hw => absurd ⟨w, hw⟩ hxv, fun e' t' ht1 het => ?_⟩
      obtain ⟨rfl, rfl⟩ := hg.edge_inj e e' t ht' t' ht1 het.symm
      exact ⟨a, b, ha.2.trans hb.1, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ha.2 hb.1),
        (Icc_subset_Icc ha.1 hb.2).trans (hsub.trans Ioo_subset_Icc_self), hab⟩
    · exact ⟨fun _ => id, isMoveFamily_id, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun v hv => absurd ⟨v, hv⟩ hxv, fun e t ht het => absurd ⟨e, t, ht, het⟩ hxe⟩
  choose! H hH hHO hHK hHx using hH
  obtain ⟨F, hF, hFO, hFf⟩ := exists_isMoveFamily_union hP.toFinset
    (fun x hx y hy hxy => (hTd (hP.mem_toFinset.1 hx) (hP.mem_toFinset.1 hy) hxy).mono (hOT x)
      (hOT y)) (fun x hx => hH x (hP.mem_toFinset.1 hx)) fun x hx => hHO x (hP.mem_toFinset.1 hx)
  simp only [Finite.mem_toFinset] at hFO hFf
  have hmem : ∀ x ∈ P, ∀ t, ∀ y ∈ O x, F t y ∈ O x := fun x hx t y hy =>
    mem_of_eq_of_mem (hFO x hx t hy)
      ((mem_iff_of_fix ((hH x hx).isMove t).injective (hHO x hx t) y).2 hy)
  refine ⟨F, hF, fun t y hy => ?_, fun j y hy => ?_, fun x hx => ?_⟩
  · by_cases h : ∃ x ∈ P, y ∈ O x
    · obtain ⟨x, hx, hyx⟩ := h
      exact (hFO x hx t hyx).trans (hHK x hx t y hy)
    · exact hFf t y fun x hx hyx => h ⟨x, hx, hyx⟩
  · by_cases h : ∃ x ∈ P, y ∈ O x
    · obtain ⟨x, hx, hyx⟩ := h
      exact (hOj x j).2 _ (hmem x hx 1 y hyx) ((hOj x j).1 y hyx hy)
    · exact mem_of_eq_of_mem (hFf 1 y fun x hx hyx => h ⟨x, hx, hyx⟩) (mem_of_mem_nhds (hB j y hy))
  · refine (hHx x hx).congr hg.continuousOn_edge (hOo x) (hxO x)
      (mem_iff_of_fix ((hH x hx).isMove 1).injective (hHO x hx 1)) (fun y => ⟨fun h => ?_,
        hmem x hx 1 y⟩) (hFO x hx 1)
    by_cases h' : ∃ z ∈ P, y ∈ O z
    · obtain ⟨z, hz, hyz⟩ := h'
      obtain rfl : z = x := by
        by_contra hne
        exact ((hTd hz hx hne).mono (hOT z) (hOT x)).notMem_of_mem_left (hmem z hz 1 y hyz) h
      exact hyz
    · exact mem_of_eq_of_mem (hFf 1 y fun z hz hyz => h' ⟨z, hz, hyz⟩).symm h

end Graphs

end Links5.StringNet
