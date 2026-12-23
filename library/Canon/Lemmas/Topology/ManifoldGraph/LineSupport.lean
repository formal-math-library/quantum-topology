import Canon.Lemmas.Geometry.Manifold.SmoothGraph.Line
import Canon.Topology.ManifoldGraph.Basic

/-!
# Every graph in the line has a parametrisation

A compact subset of the real line with a set of internal vertices that satisfies the conditions of
a graph in a smooth manifold (`SmoothManifoldGraph.IsRep`) is cut by its vertices into finitely
many intervals, and these, parametrised affinely, form a graph with the same vertices and the same
support.
-/

open Set Topology
open scoped Manifold ContDiff

namespace ManifoldGraph.LineSupport

open Manifold Manifold.RealLine

/-- A smooth curve in the line is a neighbourhood of each point that lies inside it. -/
theorem mem_nhds_of_isCurveAt {S : Set ℝ} {x : ℝ}
    (h : IsCurveAt 𝓘(ℝ, ℝ) S x (Ioo (-1) 1)) : S ∈ 𝓝 x := by
  obtain ⟨U, -, γ, h0, hγ, hSU⟩ := h
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hin : γ '' Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ S := fun y hy =>
    (hSU.symm.subset (image_mono hsub hy)).1
  have hm : (-(1 / 2) : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hp : (1 / 2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hoc := (isPreconnected_Icc.image _ (hγ.continuousOn.mono hsub)).ordConnected
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num)
    (hγ.continuousOn.mono hsub) (hγ.injOn.mono hsub) with hmono | hanti
  · refine Filter.mem_of_superset (Icc_mem_nhds ?_ ?_)
      ((hoc.out (mem_image_of_mem γ hm) (mem_image_of_mem γ hp)).trans hin)
    · simpa [h0] using hmono hm hz (by norm_num)
    · simpa [h0] using hmono hz hp (by norm_num)
  · refine Filter.mem_of_superset (Icc_mem_nhds ?_ ?_)
      ((hoc.out (mem_image_of_mem γ hp) (mem_image_of_mem γ hm)).trans hin)
    · simpa [h0] using hanti hz hp (by norm_num)
    · simpa [h0] using hanti hm hz (by norm_num)

variable {S V : Set ℝ}

/-- A closed set which is a neighbourhood of each of its points outside `V` has a point of `V`
between a point off it and a point in it. -/
theorem exists_mem_vertices (hS : IsClosed S) (hnhds : ∀ x ∈ S, x ∉ V → S ∈ 𝓝 x) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∉ S) :
    (y < x → ∃ v ∈ V, y < v ∧ v ≤ x) ∧ (x < y → ∃ v ∈ V, x ≤ v ∧ v < y) := by
  constructor <;> intro hxy
  · have hK : IsCompact (S ∩ Icc y x) := isCompact_Icc.inter_left hS
    obtain ⟨m, ⟨hmS, hm⟩, hmin⟩ := hK.exists_isMinOn ⟨x, hx, hxy.le, le_rfl⟩ continuousOn_id
    have hym : y < m := lt_of_le_of_ne hm.1 (by rintro rfl; exact hy hmS)
    refine ⟨m, ?_, hym, hm.2⟩
    by_contra hmV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hnhds m hmS hmV)
    have hz : max y (m - ε / 2) < m := max_lt hym (by linarith)
    have hzS : max y (m - ε / 2) ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right y (m - ε / 2)])
    exact absurd (isMinOn_iff.1 hmin _ ⟨hzS, le_max_left _ _, by linarith [hm.2]⟩) (not_le.2 hz)
  · have hK : IsCompact (S ∩ Icc x y) := isCompact_Icc.inter_left hS
    obtain ⟨m, ⟨hmS, hm⟩, hmax⟩ := hK.exists_isMaxOn ⟨x, hx, le_rfl, hxy.le⟩ continuousOn_id
    have hym : m < y := lt_of_le_of_ne hm.2 (by rintro rfl; exact hy hmS)
    refine ⟨m, ?_, hm.1, hym⟩
    by_contra hmV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hnhds m hmS hmV)
    have hz : m < min y (m + ε / 2) := lt_min hym (by linarith)
    have hzS : min y (m + ε / 2) ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right y (m + ε / 2)])
    exact absurd (isMaxOn_iff.1 hmax _ ⟨hzS, by linarith [hm.1], min_le_left _ _⟩) (not_le.2 hz)

/-- The open intervals into which `V` cuts `S`. -/
abbrev Gap (S V : Set ℝ) : Type :=
  {p : V × V // (p.1 : ℝ) < p.2 ∧ Ioo (p.1 : ℝ) p.2 ⊆ S \ V}

/-- Two gaps with a common point are equal. -/
theorem gap_eq {p q : Gap S V} {x : ℝ} (hp : x ∈ Ioo (p.1.1 : ℝ) p.1.2)
    (hq : x ∈ Ioo (q.1.1 : ℝ) q.1.2) : p = q := by
  have hnot : ∀ (r : Gap S V) (v : V), (v : ℝ) ∉ Ioo (r.1.1 : ℝ) r.1.2 := fun r v hv =>
    (r.2.2 hv).2 v.2
  have h1 : (p.1.1 : ℝ) = q.1.1 := by
    rcases lt_trichotomy (p.1.1 : ℝ) q.1.1 with h | h | h
    · exact absurd ⟨h, hq.1.trans hp.2⟩ (hnot p q.1.1)
    · exact h
    · exact absurd ⟨h, hp.1.trans hq.2⟩ (hnot q p.1.1)
  have h2 : (p.1.2 : ℝ) = q.1.2 := by
    rcases lt_trichotomy (p.1.2 : ℝ) q.1.2 with h | h | h
    · exact absurd ⟨hq.1.trans hp.2, h⟩ (hnot q p.1.2)
    · exact h
    · exact absurd ⟨hp.1.trans hq.2, h⟩ (hnot p q.1.2)
  exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

/-- Every graph in the line is the support of a graph given by parametrised pieces, with the same
vertices. -/
theorem exists_support_eq_of_isRep (h : SmoothManifoldGraph.IsRep 𝓘(ℝ, ℝ) S V) :
    ∃ Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ, Γ.V = V ∧ Γ.support = S := by
  classical
  obtain ⟨hS, hVS, hcurve, -, hVcl, hVd, -, h2⟩ := h
  have hbd : ∀ x : ℝ, x ∉ (𝓘(ℝ, ℝ)).boundary ℝ := fun x => by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  have hVfin : V.Finite :=
    (hS.of_isClosed_subset hVcl (hVS.trans sdiff_subset)).finite hVd
  have := hVfin.to_subtype
  have hopen : ∀ x ∈ S, x ∉ V → S ∈ 𝓝 x := fun x hx hxV =>
    Filter.mem_of_superset (mem_nhds_of_isCurveAt (hcurve x ⟨hx, hxV⟩ (hbd x))) sdiff_subset
  have hclosed : IsClosed S := hS.isClosed
  have hgap : ∀ x ∈ S, x ∉ V → ∃ p : Gap S V, x ∈ Ioo (p.1.1 : ℝ) p.1.2 := by
    intro x hx hxV
    obtain ⟨lo, hlo⟩ := hS.bddBelow
    obtain ⟨hi, hhi⟩ := hS.bddAbove
    have hlo' : lo - 1 ∉ S := fun hm => by linarith [hlo hm]
    have hhi' : hi + 1 ∉ S := fun hm => by linarith [hhi hm]
    obtain ⟨v, hv, -, hvx⟩ :=
      (exists_mem_vertices hclosed hopen hx hlo').1 (by linarith [hlo hx])
    obtain ⟨w, hw, hwx, -⟩ :=
      (exists_mem_vertices hclosed hopen hx hhi').2 (by linarith [hhi hx])
    obtain ⟨a, ⟨ha, hax⟩, hamax⟩ := Set.exists_max_image (V ∩ Iic x) id
      (hVfin.subset inter_subset_left) ⟨v, hv, hvx⟩
    obtain ⟨b, ⟨hb, hxb⟩, hbmin⟩ := Set.exists_min_image (V ∩ Ici x) id
      (hVfin.subset inter_subset_left) ⟨w, hw, hwx⟩
    have hax' : a < x := lt_of_le_of_ne hax (by rintro rfl; exact hxV ha)
    have hxb' : x < b := lt_of_le_of_ne hxb (by rintro rfl; exact hxV hb)
    have hnoV : ∀ y ∈ Ioo a b, y ∉ V := fun y hy hyV => by
      rcases le_total y x with hle | hle
      · exact absurd (hamax y ⟨hyV, hle⟩) (not_le.2 hy.1)
      · exact absurd (hbmin y ⟨hyV, hle⟩) (not_le.2 hy.2)
    refine ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), hax'.trans hxb', fun y hy => ⟨?_, hnoV y hy⟩⟩, hax', hxb'⟩
    by_contra hyS
    rcases lt_trichotomy y x with hlt | heq | hlt
    · obtain ⟨u, hu, h1, h2⟩ := (exists_mem_vertices hclosed hopen hx hyS).1 hlt
      exact hnoV u ⟨hy.1.trans h1, h2.trans_lt hxb'⟩ hu
    · exact hyS (heq ▸ hx)
    · obtain ⟨u, hu, h1, h2⟩ := (exists_mem_vertices hclosed hopen hx hyS).2 hlt
      exact hnoV u ⟨hax'.trans_le h1, h2.trans hy.2⟩ hu
  let e : Fin (Nat.card (Gap S V)) ≃ Gap S V := (Finite.equivFin _).symm
  let a : Fin (Nat.card (Gap S V)) → ℝ := fun i => (e i).1.1
  let b : Fin (Nat.card (Gap S V)) → ℝ := fun i => (e i).1.2
  let edge : Fin (Nat.card (Gap S V)) → ℝ → ℝ := fun i t => (b i - a i) * t + a i
  have hab : ∀ i, a i < b i := fun i => (e i).2.1
  have hin : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, edge i t ∈ Ioo (a i) (b i) := fun i t ht =>
    ⟨by nlinarith [hab i, ht.1], by nlinarith [hab i, ht.2]⟩
  have hab' : ∀ i, Ioo (a i) (b i) ⊆ S \ V := fun i => (e i).2.2
  have hsame : ∀ i j, a i = a j → i = j := fun i j h => e.injective <| gap_eq
    (x := (a i + min (b i) (b j)) / 2)
    (show (a i + min (b i) (b j)) / 2 ∈ Ioo (a i) (b i) from
      ⟨by linarith [lt_min (hab i) (h ▸ hab j)], by linarith [min_le_left (b i) (b j), hab i]⟩)
    (show (a i + min (b i) (b j)) / 2 ∈ Ioo (a j) (b j) from
      ⟨by linarith [lt_min (hab i) (h ▸ hab j)], by linarith [min_le_right (b i) (b j), hab j]⟩)
  have hsame' : ∀ i j, b i = b j → i = j := fun i j h => e.injective <| gap_eq
    (x := (b i + max (a i) (a j)) / 2)
    (show (b i + max (a i) (a j)) / 2 ∈ Ioo (a i) (b i) from
      ⟨by linarith [le_max_left (a i) (a j), hab i], by linarith [max_lt (hab i) (h ▸ hab j)]⟩)
    (show (b i + max (a i) (a j)) / 2 ∈ Ioo (a j) (b j) from
      ⟨by linarith [le_max_right (a i) (a j), hab j], by linarith [max_lt (hab i) (h ▸ hab j)]⟩)
  let Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ :=
    { V := V
      finite_V := hVfin
      nE := Nat.card (Gap S V)
      nC := 0
      edge := edge
      loop := Fin.elim0
      contMDiffOn_edge := fun i =>
        (isSmoothArcOn_affine (sub_ne_zero.2 (hab i).ne') (uniqueDiffOn_Icc zero_lt_one)).1
      mfderivWithin_edge_ne_zero := fun i =>
        (isSmoothArcOn_affine (sub_ne_zero.2 (hab i).ne') (uniqueDiffOn_Icc zero_lt_one)).2.1
      contMDiff_loop := fun j => j.elim0
      mfderiv_loop_ne_zero := fun j => j.elim0
      periodic_loop := fun j => j.elim0
      edge_end_mem := fun i q => by
        cases q
        · simp [edge, a]
        · simp [edge, b]
      cell_notMem := by
        rintro (i | j) s hs (hm | hm)
        · exact (hab' i (hin i s hs)).2 hm
        · exact hbd _ hm
        all_goals exact j.elim0
      cell_inj := by
        rintro (i | j) (i' | j') s s' hs hs' heq
        · have hii : i = i' := e.injective
            (gap_eq (hin i s hs) (by simp only [Sum.elim_inl] at heq; rw [heq]; exact hin i' s' hs'))
          subst hii
          exact ⟨rfl, mul_left_cancel₀ (sub_ne_zero.2 (hab i).ne')
            (add_right_cancel (show (b i - a i) * s + a i = (b i - a i) * s' + a i from heq))⟩
        all_goals first | exact j.elim0 | exact j'.elim0
      valence_ne_two := fun v hv hcard => by
        obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq, -⟩ := Nat.card_eq_two_iff.1 hcard
        have key : ∀ i (c : Bool), edge i (if c then 1 else 0) = if c then b i else a i := by
          intro i c
          cases c <;> simp [edge]
        rw [key] at hp hq
        have hne : p ≠ q := fun h => hpq (Subtype.ext h)
        have hmix : ∃ i j, b i = v ∧ a j = v := by
          rcases p with ⟨i, _ | _⟩ <;> rcases q with ⟨j, _ | _⟩ <;> simp at hp hq
          · exact absurd (by rw [hsame i j (hp.trans hq.symm)]) hne
          · exact ⟨j, i, hq, hp⟩
          · exact ⟨i, j, hp, hq⟩
          · exact absurd (by rw [hsame' i j (hp.trans hq.symm)]) hne
        obtain ⟨i, j, hi, hj⟩ := hmix
        set c := min (v - a i) (b j - v) / 2 with hc
        have hc0 : 0 < c := half_pos (lt_min (by linarith [hab i]) (by linarith [hab j]))
        have hc1 : c < v - a i := by
          rw [hc]; linarith [min_le_left (v - a i) (b j - v), hab i]
        have hc2 : c < b j - v := by
          rw [hc]; linarith [min_le_right (v - a i) (b j - v), hab j]
        have hsub : Icc (v - c) (v + c) \ {v} ⊆ S \ V := fun y hy => by
          rcases lt_or_gt_of_ne (show y ≠ v from hy.2) with hlt | hlt
          · exact hab' i ⟨by linarith [hy.1.1], hi.symm ▸ hlt⟩
          · exact hab' j ⟨hj.symm ▸ hlt, by linarith [hy.1.2]⟩
        exact h2 v hv (hasStarAt_two_line hc0
          (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))) hsub)
      valence_ext := fun v _ hb => absurd hb (hbd v) }
  refine ⟨Γ, rfl, Subset.antisymm ?_ ?_⟩
  · rintro x (hx | hx)
    · exact (hVS hx).1
    · obtain ⟨(i | j), t, ht, rfl⟩ := mem_iUnion.1 hx
      · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
        change edge i t ∈ S
        rcases eq_or_lt_of_le ht'.1 with rfl | h0
        · simpa [edge, a] using (hVS (e i).1.1.2).1
        rcases eq_or_lt_of_le ht'.2 with rfl | h1
        · simpa [edge, b] using (hVS (e i).1.2.2).1
        · exact (hab' i (hin i t ⟨h0, h1⟩)).1
      · exact j.elim0
  · intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · obtain ⟨p, hp⟩ := hgap x hx hxV
      obtain ⟨i, rfl⟩ := e.surjective p
      have hpos : (0 : ℝ) < b i - a i := sub_pos.2 (hab i)
      refine Or.inr (mem_iUnion.2 ⟨Sum.inl i, (x - a i) / (b i - a i), ⟨?_, ?_⟩, ?_⟩)
      · exact div_nonneg (by linarith [hp.1]) hpos.le
      · rw [div_le_one hpos]; linarith [hp.2]
      · change (b i - a i) * ((x - a i) / (b i - a i)) + a i = x
        field_simp
        ring

end ManifoldGraph.LineSupport
