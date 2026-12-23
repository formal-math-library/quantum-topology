/-
Drawings of a web made up of two stacked parts.
-/
import Canon.Lemmas.Skein.SLnCounit.Approximation
import Canon.Lemmas.Skein.SLnCounit.Choices
import Canon.Lemmas.Skein.SLnCounit.PreparedReadings
import Canon.Lemmas.Skein.SLnCounit.StackedPlacement

/-!
# Stacked drawings

Let a reading of a web consist of two parts, of which the first has the larger first coordinate
wherever the two have the same second coordinate and level, and whose end points come in front of
those of the second or before them in both orders.  A close enough drawing at a small enough size
restricts to two stacked drawings, and its value is that of their pair.

## Main results

* `Skein.SLnCounit.Net.Part.Cover.exists_stacked_drawing`: the drawing.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein Placement

variable {n : ℕ} [NeZero n] {N N' M : Net n}

/-- Small resolved drawings are near the drawing below the middle level. -/
theorem eventually_lowSet_near {D : Drawing N} {C : Choice N} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ δ r, Fits D C η δ r → ∀ p ∈ lowSet D C η,
      ∃ q ∈ Prod.fst '' D.reading.framedPoints, dist p q < ε := by
  filter_upwards [eventually_pieces_mem (C := C) (fun x => Metric.ball_mem_nhds _ hε)
    (fun c => Metric.ball_mem_nhds _ hε)] with η hn δ r h p hp
  obtain ⟨hpiece, hsquare⟩ := hn δ r h
  have hedge : ∀ (j : Fin N.edges), ∀ s ∈ Icc (0 : ℝ) 1,
      D.edge j s ∈ Prod.fst '' D.reading.framedPoints := fun j s hs =>
    ⟨_, D.reading.edge_mem_framedPoints j hs (SameFrame.refl _ _), rfl⟩
  rcases hp with (hp | ⟨j, σ, hσ, rfl, hz⟩) | hp
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, ⟨_, D.reading.loop_mem_framedPoints i hs (SameFrame.refl _ _), rfl⟩,
      by simpa [Drawing.reading] using hε⟩
  · rcases h.edge_cases j (Fits.edgeTime_mem h.good.toIsShaped j hσ) with
      ⟨b, i, -, -, -, hle⟩ | ⟨b, c, -, hu, he, -⟩ | ⟨h01, -, he, -⟩
    · linarith
    · refine ⟨_, hedge j _ (endTime_mem_unit b), ?_⟩
      rw [he]
      exact (hpiece (j, b) _ ⟨hu.1, hu.2.trans (by linarith [h.pos])⟩).1
    · exact ⟨_, hedge j _ (Ioo_subset_Icc_self h01), by rw [he]; simpa using hε⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, hedge (N.legEquiv c 0).1.1 _ (endTime_mem_unit (N.legEquiv c 0).1.2),
      hsquare c q hq⟩

omit [NeZero n] in
/-- The points of a drawing restricted to a part are near those of the restricted reading. -/
theorem Net.Part.exists_dist_lt (ι : N.Part M) {γ : Reading M} {m : ℝ} {D : Drawing M}
    (hn : γ.Near m D) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Prod.fst '' (ι.pullDrawing D).reading.framedPoints) :
    ∃ p ∈ Prod.fst '' (ι.pull γ).framedPoints, dist q p < m := by
  obtain ⟨z, hz | hz, rfl⟩ := hq <;> obtain ⟨i, t, ht, hp, -⟩ := mem_iUnion.1 hz <;> rw [hp]
  · exact ⟨_, ⟨_, (ι.pull γ).loop_mem_framedPoints i ht (SameFrame.refl _ _), rfl⟩,
      (hn.1 (ι.loops i) t ht).1⟩
  · exact ⟨_, ⟨_, (ι.pull γ).edge_mem_framedPoints i ht (SameFrame.refl _ _), rfl⟩,
      (hn.2 (ι.edges i) t ht).1⟩

namespace Net.Part.Cover

variable {R : Type u} [CommRing R] (v : Rˣ) {ι : N.Part M} {κ : N'.Part M} {γ : Reading M}

/-- **A close drawing at a small size restricts to stacked drawings**, and has the value of their
pair. -/
theorem exists_stacked_drawing (hc : ι.Cover κ) (hγ : γ.IsWeb) (hι : (ι.pull γ).IsWeb)
    (hκ : (κ.pull γ).IsWeb)
    (habove : ∀ z ∈ (ι.pull γ).framedPoints, ∀ z' ∈ (κ.pull γ).framedPoints,
      z.1.2 = z'.1.2 → z'.1.1 < z.1.1)
    (hends : ∀ i k, (γ.pos (M.freeEnd (κ.ends k))).1 < (γ.pos (M.freeEnd (ι.ends i))).1 ∨
      (γ.pos (M.freeEnd (ι.ends i))).2.1 < (γ.pos (M.freeEnd (κ.ends k))).2.1)
    {m : ℝ} (hm : 0 < m) :
    ∃ (D : Drawing M) (C : Choice M) (η δ δ' : ℝ) (r : Fin N.vertices → ℝ)
      (r' : Fin N'.vertices → ℝ)
      (T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v M))
      (T₁ : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N))
      (T₂ : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N')),
      (γ.Near m D ∧ D.IsGood ∧ C.IsAdapted D) ∧
      SLnCounit.Fits (ι.pullDrawing D) (ι.pullChoice C) η δ r ∧
      SLnCounit.Fits (κ.pullDrawing D) (κ.pullChoice C) η δ' r' ∧
      IsStacked (ι.pullDrawing D) (ι.pullChoice C) η (slot M.ends ∘ ι.ends)
        (κ.pullDrawing D) (κ.pullChoice C) η (slot M.ends ∘ κ.ends) ∧
      (topBoundary (R := R) v M).pts =
        (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends)).targetPts v ∪
          (stage₀ (κ.pullDrawing D) η (slot M.ends ∘ κ.ends)).targetPts v ∧
      T.shape = pairShape v (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends))
        (stage₀ (κ.pullDrawing D) η (slot M.ends ∘ κ.ends)) (ι.pullDrawing D) (ι.pullChoice C) η
        (κ.pullDrawing D) (κ.pullChoice C) η ∧
      T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
        (isCentred_topBoundary v M) = drawingVal v D C ∧
      (T₁.shape = resolvedShape v (ι.pullDrawing D) (ι.pullChoice C) η ∧
        T₁.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
          (isCentred_topBoundary v N) = drawingVal v (ι.pullDrawing D) (ι.pullChoice C)) ∧
      T₂.shape = resolvedShape v (κ.pullDrawing D) (κ.pullChoice C) η ∧
        T₂.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
          (isCentred_topBoundary v N') = drawingVal v (κ.pullDrawing D) (κ.pullChoice C) := by
  -- margins
  obtain ⟨g, hg, hgap⟩ := (hι.isCompact_fst_image.prod hκ.isCompact_fst_image).exists_forall_le'
    (f := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => max (dist p.1.2 p.2.2) (p.1.1 - p.2.1)) (a := 0)
    (by fun_prop) fun p ⟨⟨z, hz, hz1⟩, z', hz', hz2⟩ => by
      by_cases he : p.1.2 = p.2.2
      · refine lt_max_of_lt_right (sub_pos.2 ?_)
        rw [← hz1, ← hz2] at he ⊢
        exact habove z hz z' hz' he
      · exact lt_max_of_lt_left (dist_pos.2 he)
  have hdist : ∀ i k, ι.ends i < κ.ends k →
      0 < (γ.pos (M.freeEnd (κ.ends k))).2.1 - (γ.pos (M.freeEnd (ι.ends i))).2.1 := fun i k hik =>
    sub_pos.2 ((hends i k).resolve_left (hγ.end_order hik).le.not_gt)
  have hg' : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i k, ι.ends i < κ.ends k →
      4 * e < (γ.pos (M.freeEnd (κ.ends k))).2.1 - (γ.pos (M.freeEnd (ι.ends i))).2.1 := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    by_cases hik : ι.ends i < κ.ends k
    · exact (((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using hdist i k hik)).filter_mono nhdsWithin_le_nhds).mono fun e he _ => he
    · exact .of_forall fun _ h => absurd h hik
  obtain ⟨e, hge, he0⟩ := (hg'.and self_mem_nhdsWithin).exists
  obtain ⟨m₀, hm₀, hgood⟩ := hγ.exists_pos_forall_isGood
  set m' := min (min m m₀) (min (g / 8) e)
  obtain ⟨D, hn, hDs⟩ := hγ.exists_near_isShaped (m := m')
    (lt_min (lt_min hm hm₀) (lt_min (by linarith) he0))
  have hmono : ∀ {a : ℝ}, m' ≤ a → γ.Near a D := fun ha =>
    ⟨fun i s hs => ⟨(hn.1 i s hs).1.trans_le ha, (hn.1 i s hs).2.1.trans_le ha,
        (hn.1 i s hs).2.2.trans_le ha⟩,
      fun j s hs => ⟨(hn.2 j s hs).1.trans_le ha, (hn.2 j s hs).2.1.trans_le ha,
        (hn.2 j s hs).2.2.trans_le ha⟩⟩
  have hD : D.IsGood := hgood D (hmono ((min_le_left _ _).trans (min_le_right _ _))) hDs
  obtain ⟨up, hup⟩ := IsUp.exists_isUp hD
  obtain ⟨C, hC, -⟩ := hup.exists_isAdapted hD
  have hpos : ∀ x : Fin M.edges × Bool, dist (D.reading.pos x) (γ.pos x) < m' := fun x =>
    (hn.2 x.1 _ (endTime_mem_unit x.2)).1
  -- the size
  obtain ⟨δM, rM, hM⟩ := drawingVal_eq v hD hC
  obtain ⟨δ, r, h₁⟩ := drawingVal_eq v (ι.isGood_pullDrawing hD) (ι.isAdapted_pullChoice hC)
  obtain ⟨δ', r', h₂⟩ := drawingVal_eq v (κ.isGood_pullDrawing hD) (κ.isAdapted_pullChoice hC)
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i : Fin M.ends,
      η * |(D.away (M.freeEnd i)).2.1| < e := eventually_all.2 fun i =>
    ((continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using he0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, ⟨⟨hfM, hvM⟩, ⟨hf, hv₁⟩, hf', hv₂⟩, ⟨hnear, hnear'⟩, hη⟩ :=
    ((hM.and (h₁.and h₂)).and (((eventually_lowSet_near (D := ι.pullDrawing D)
      (C := ι.pullChoice C) (show 0 < g / 8 by linarith)).and
      (eventually_lowSet_near (D := κ.pullDrawing D) (C := κ.pullChoice C)
        (show 0 < g / 8 by linarith))).and hsmall)).exists
  have hst : IsStacked (ι.pullDrawing D) (ι.pullChoice C) η (slot M.ends ∘ ι.ends)
      (κ.pullDrawing D) (κ.pullChoice C) η (slot M.ends ∘ κ.ends) := by
    refine ⟨fun p hp p' hp' hpp => ?_, fun i k => ?_,
      (strictMono_slot _).comp ι.ends.strictMono, (strictMono_slot _).comp κ.ends.strictMono,
      fun i => slot_mem _ _, fun k => slot_mem _ _, fun i k he => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := hnear δ r hf p hp
      obtain ⟨a, ha, hqa⟩ := ι.exists_dist_lt hn hq
      obtain ⟨q', hq', hpq'⟩ := hnear' δ' r' hf' p' hp'
      obtain ⟨a', ha', hqa'⟩ := κ.exists_dist_lt hn hq'
      have hm8 : m' ≤ g / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have d1 : dist p a < g / 4 := by linarith [dist_triangle p q a]
      have d2 : dist p' a' < g / 4 := by linarith [dist_triangle p' q' a']
      have key : g ≤ max (dist a.2 a'.2) (a.1 - a'.1) := hgap (a, a') ⟨ha, ha'⟩
      rw [Prod.dist_eq, max_lt_iff] at d1 d2
      rcases le_max_iff.1 key with h1 | h1
      · linarith [dist_triangle a.2 p.2 a'.2, dist_comm a.2 p.2,
          show dist p.2 a'.2 = dist p'.2 a'.2 by rw [hpp]]
      · obtain ⟨e1, -⟩ := d1
        obtain ⟨e2, -⟩ := d2
        rw [Real.dist_eq, abs_lt] at e1 e2
        linarith [e1.1, e1.2, e2.1, e2.2]
    · rcases lt_trichotomy (ι.ends i) (κ.ends k) with hik | hik | hik
      · refine Or.inr (Or.inl fun t ht => ⟨?_, strictMono_slot _ hik⟩)
        have b1 := (abs_le.1 (hf.collarBase_spec i ht).2.2).2
        have b2 := (abs_le.1 (hf'.collarBase_spec k ht).2.2).1
        have d1 := hpos (M.freeEnd (ι.ends i))
        have d2 := hpos (M.freeEnd (κ.ends k))
        have hgi := hge i k hik
        have hi := hη (ι.ends i)
        have hk := hη (κ.ends k)
        have hme : m' ≤ e := (min_le_right _ _).trans (min_le_right _ _)
        simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at d1 d2
        simp only [ι.freeEnd_eq, κ.freeEnd_eq] at d1 d2 hgi hi hk
        simp only [Net.Part.pullDrawing, Drawing.away, Drawing.reading, Reading.pos,
          Reading.vel] at b1 b2 d1 d2 hgi hi hk ⊢
        linarith [d1.2.1.2, d2.2.1.1]
      · exact absurd ⟨i, rfl⟩ ((Set.disjoint_right.1 hc.ends.disjoint) ⟨k, hik.symm⟩)
      · refine Or.inl fun t ht => ?_
        have b1 := (abs_le.1 (hf.collarBase_spec i ht).2.1).1
        have b2 := (abs_le.1 (hf'.collarBase_spec k ht).2.1).2
        have hcg := hfM.collar_gap (ι.ends i) (κ.ends k) hik.ne'
        have hord := hD.embedded.end_order hik
        simp only [ι.freeEnd_eq, κ.freeEnd_eq] at hcg hord
        simp only [Net.Part.pullDrawing, Drawing.away, Drawing.reading, Reading.pos,
          Reading.vel] at b1 b2 hcg hord ⊢
        rw [abs_of_pos (sub_pos.2 hord), mul_add] at hcg
        linarith
    · exact Set.disjoint_left.1 hc.ends.disjoint (mem_range_self i)
        ⟨k, ((strictMono_slot M.ends).injective he).symm⟩
  -- the pair
  obtain ⟨a0, -⟩ := isAdmissible_stage hf hst.strictMono hst.slot_mem true
  obtain ⟨b0, -⟩ := isAdmissible_stage hf' hst.strictMono' hst.slot_mem' false
  have hpts := topBoundary_pts (R := R) v hc D η η
  obtain ⟨T, hT⟩ := exists_pair_diagram v hf hf' a0 b0
    (by simpa using IsStacked.apart₀₁ hst (left_mem_Icc.2 (zero_le_one' ℝ))) hpts
  obtain ⟨TM, hTM⟩ := hfM.exists_diagram v
  obtain ⟨T₁, hT₁⟩ := hf.exists_diagram v
  obtain ⟨T₂, hT₂⟩ := hf'.exists_diagram v
  refine ⟨D, C, η, δ, δ', r, r', T, T₁, T₂,
    ⟨hmono ((min_le_left _ _).trans (min_le_left _ _)), hD, hC⟩, hf, hf', hst, hpts, hT, ?_,
    ⟨hT₁, by rw [← hv₁, shapeVal_eq v hT₁]⟩, hT₂, by rw [← hv₂, shapeVal_eq v hT₂]⟩
  rw [← hvM, shapeVal_eq v hTM]
  exact Diagram.presentedVal_eq_of_figure_eq _ _ _
    (figure_eq v hc hDs hC hf hf' a0 b0 hT hTM)

end Net.Part.Cover

end Skein.SLnCounit

end
