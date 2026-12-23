import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Separation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LoopLift

/-!
# A chord determines its edge

On the sheets developed from a dart of a triangulation, lifts of edges of another triangulation
with the same chord are lifts of the same edge: a path through the two lifted faces at the first
lift, between their opposite corners, has to meet the second lift on the first one. Only boundary
edges have chords turned round by a deck transformation, and the chord along a side of a lifted
face, with its direction, determines the side.

## Main results

* `Canon.IdealTriangulation.edge_eq_of_chord_eq`
* `Canon.IdealTriangulation.IsFaceLift.dart_eq_of_chord_eq`
* `Canon.IdealTriangulation.isBoundary_of_smul_swap`
* `Canon.IdealTriangulation.exists_deck_swap`
-/

noncomputable section

open scoped Manifold Topology
open Set Filter Metric

namespace Canon.IdealTriangulation

open ModularWord FareyCusp

variable {S : MarkedSurface} {T T' : IdealTriangulation S}

/-- The other dart of an interior edge is another one. -/
lemma oppDart_ne_of_isInterior {f : Fin T.numFaces} {k : Fin 3}
    (h : (T.edge (T.side f k)).IsInterior) : T.gluing.oppDart (f, k) ≠ (f, k) := fun hself => by
  obtain ⟨x, hx⟩ := (T.edge (T.side f k)).inner_nonempty
  exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h hx)
    ((T.gluing_isBoundaryEdge_iff _).1 ((T.gluing.oppDart_eq_self_iff (f, k)).1 hself) hx)

/-- A boundary edge has one dart only. -/
lemma oppDart_eq_of_isBoundary {f : Fin T.numFaces} {k : Fin 3}
    (h : (T.edge (T.side f k)).IsBoundary) : T.gluing.oppDart (f, k) = (f, k) :=
  (T.gluing.oppDart_eq_self_iff (f, k)).2 ((T.gluing_isBoundaryEdge_iff _).2 h)

section Along

variable {A : Type*} {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} [TopologicalSpace A]
  [DiscreteTopology A]

/-- Along any dart of the edge of a lift runs a lifted face, whose corners at the ends of the side
are the cusps of the lift. -/
theorem exists_faceLift_along {f' : Fin T'.numFaces} {k : Fin 3} {L : ℝ → T.CrossingSpace w}
    {c c' : T.Cusp w} (h : T.LiftJoins w (T'.edge (T'.side f' k)) L c c') {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ G cs, T.IsFaceLift T' w f' G cs ∧ G (sidePath k s) = L (T'.sideParam f' k s) ∧
      (T'.sideEnd f' k k = 0 ∧ c = cs k ∧ c' = cs (k + 1) ∨
        T'.sideEnd f' k k = 1 ∧ c = cs (k + 1) ∧ c' = cs k) := by
  obtain ⟨G, cs, hG, hGs⟩ := T.exists_face_lift T' w f'
    (stdTriangleSide_subset_truncatedTriangle k (sidePath_image k ▸ mem_image_of_mem _ hs))
    ((h.2.1 _ ((T'.sideParam_bijOn_and_ends f' k).1.mapsTo hs)).trans
      (T'.edge_sideParam f' k (Ioo_subset_Icc_self hs)))
  exact ⟨G, cs, hG, hGs, hG.liftJoins_edge h hs hGs.symm⟩

end Along

variable [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]
  {d : Fin T.numFaces × Fin 3}

/-- The corners of a lifted face on developed sheets, read from any side. -/
lemma IsFaceLift.sbtw_side {f' : Fin T'.numFaces}
    {G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace T.fareyCocycle}
    {c : Fin 3 → T.Cusp T.fareyCocycle} (h : T.IsFaceLift T' T.fareyCocycle f' G c)
    (hN : ∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d)) (k : Fin 3) :
    sbtw (T.cuspFarey (c k)) (T.cuspFarey (c (k + 1))) (T.cuspFarey (c (k + 2))) := by
  have h₀ := h.sbtw_corners hN
  fin_cases k
  exacts [h₀, sbtw_cyclic_left h₀, sbtw_cyclic_left (sbtw_cyclic_left h₀)]

/-- Inside a lifted face a path runs from the point of the corner opposite a side to any point of
the side. -/
lemma IsFaceLift.exists_median {f' : Fin T'.numFaces}
    {G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace T.fareyCocycle}
    {c : Fin 3 → T.Cusp T.fareyCocycle} (h : T.IsFaceLift T' T.fareyCocycle f' G c)
    (k : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Icc 0 1) ∧
      v 0 = circlePoint (T.cuspFarey (c (k + 2))) ∧
      v 1 = devMap T.fareyPos 0 (G (sidePath k s)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z ∈ stdTriangleInterior, v t = devMap T.fareyPos 0 (G z) := by
  obtain ⟨g, hgc, hgv, hgX⟩ := h.exists_devExtension 0
  set V := stdTriangleVertex (k + 2)
  set y := sidePath k s
  have hy : y ∈ stdTriangleSide k := sidePath_image k ▸ mem_image_of_mem _ hs
  have hm : MapsTo (fun t : ℝ => (1 - t) • V + t • y) (Icc 0 1) stdTriangle := fun t ht =>
    convex_stdTriangle (stdTriangleVertex_mem _) (stdTriangleSide_subset k hy)
      (by linarith [ht.2]) ht.1 (by ring)
  refine ⟨fun t => g ((1 - t) • V + t • y), hgc.comp (by fun_prop) hm, by simp [hgv, V],
    by simpa [y] using hgX y (stdTriangleSide_subset_truncatedTriangle k hy), fun t ht => ?_⟩
  have hin : (1 - t) • V + t • y ∈ stdTriangleInterior := by
    refine mem_stdTriangleInterior_iff_coord.2 fun j => ?_
    have e : stdTriangleCoord j ((1 - t) • V + t • y) =
        (1 - t) * stdTriangleCoord j V + t * stdTriangleCoord j y := by
      fin_cases j <;> simp [stdTriangleCoord]; ring
    rw [e, stdTriangleCoord_vertex, stdTriangleCoord_sidePath]
    have h₁ : 0 < t * s := mul_pos ht.1 hs.1
    have h₂ : 0 < t * (1 - s) := mul_pos ht.1 (by linarith [hs.2])
    fin_cases k <;> fin_cases j <;> simp at h₁ h₂ ⊢ <;> linarith [ht.2]
  exact ⟨_, hin, hgX _ (stdTriangleInterior_subset_truncatedTriangle hin)⟩

variable {j j' : Fin T'.numEdges} {L L' : ℝ → T.CrossingSpace T.fareyCocycle}
  {c c' e e' : T.Cusp T.fareyCocycle}

/-- **One lift per chord**: two lifts of interior edges on developed sheets with the same ends are
lifts of one edge and join the same cusps in the same order. -/
theorem edge_eq_of_chord_eq_of_isInterior (hj : (T'.edge j).IsInterior)
    (hj' : (T'.edge j').IsInterior) (h : T.LiftJoins T.fareyCocycle (T'.edge j) L c c')
    (h' : T.LiftJoins T.fareyCocycle (T'.edge j') L' e e')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d))
    (hN' : ∃ s ∈ Ioo (0 : ℝ) 1, L' s ∈ devDomain (T.IsNode d))
    (he : s(T.cuspFarey e, T.cuspFarey e') = s(T.cuspFarey c, T.cuspFarey c')) :
    j = j' ∧ c = e ∧ c' = e' := by
  have hdev := T.forall_mem_devDomain_of_liftJoins d h hN
  have hdev' := T.forall_mem_devDomain_of_liftJoins d h' hN'
  have hne := cuspFarey_ne_of_liftJoins h hN
  have hne' := cuspFarey_ne_of_liftJoins h' hN'
  set a := T.cuspFarey c
  set b := T.cuspFarey c'
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  -- a lifted face on each side
  have face : ∀ {f : Fin T'.numFaces} {k : Fin 3}, T'.side f k = j →
      ∃ G cs, ∃ s ∈ Ioo (0 : ℝ) 1, T.IsFaceLift T' T.fareyCocycle f G cs ∧
        G (sidePath k s) = L (1 / 2) ∧
        (∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d)) ∧
        (T'.sideEnd f k k = 0 ∧ c = cs k ∧ c' = cs (k + 1) ∨
          T'.sideEnd f k k = 1 ∧ c = cs (k + 1) ∧ c' = cs k) := by
    rintro f k rfl
    obtain ⟨s, hs, hφ⟩ := (T'.sideParam_bijOn_and_ends f k).1.surjOn hm
    obtain ⟨G, cs, hG, hGs, hc⟩ := exists_faceLift_along h hs
    exact ⟨G, cs, s, hs, hG, hφ ▸ hGs, ⟨_, stdTriangleSide_subset_truncatedTriangle k
      (sidePath_image k ▸ mem_image_of_mem _ hs), hGs ▸ hφ.symm ▸ hdev _ hm⟩, hc⟩
  obtain ⟨p, q, hp, hq, hp₀, hq₁⟩ : ∃ p q : Fin T'.numFaces × Fin 3,
      T'.side p.1 p.2 = j ∧ T'.side q.1 q.2 = j ∧
      T'.sideEnd p.1 p.2 p.2 = 0 ∧ T'.sideEnd q.1 q.2 q.2 = 1 := by
    obtain ⟨⟨f, k⟩, rfl⟩ := T'.exists_side_eq j
    have hne := oppDart_ne_of_isInterior hj
    set q := T'.gluing.oppDart (f, k)
    have hq : T'.side q.1 q.2 = T'.side f k := T'.gluing.side_oppDart (f, k)
    have e₁ : T'.sideEnd f k k = 1 - T'.sideEnd q.1 q.2 q.2 :=
      (T'.sideEnd_eq_of_side_eq (p := (f, k)) (q := q) hne.symm hq.symm).trans
        (T'.sideEnd_succ q.1 q.2)
    rcases T'.sideEnd_eq_zero_or_one f k k with h₀ | h₀
    · exact ⟨(f, k), q, rfl, hq, h₀, by linarith⟩
    · exact ⟨q, (f, k), hq, rfl, by linarith, h₀⟩
  obtain ⟨G, cs, s, hs, hG, hGs, hGN, hc⟩ := face hp
  obtain ⟨G₂, cs₂, s₂, hs₂, hG₂, hG₂s, hG₂N, hc₂⟩ := face hq
  obtain ⟨hca, hcb⟩ : c = cs p.2 ∧ c' = cs (p.2 + 1) := by
    rcases hc with ⟨-, r⟩ | ⟨r, -⟩
    exacts [r, absurd (hp₀.symm.trans r) zero_ne_one]
  obtain ⟨hca₂, hcb₂⟩ : c = cs₂ (q.2 + 1) ∧ c' = cs₂ q.2 := by
    rcases hc₂ with ⟨r, -⟩ | ⟨-, r⟩
    exacts [absurd (r.symm.trans hq₁) zero_ne_one, r]
  set x₁ := T.cuspFarey (cs (p.2 + 2))
  set x₂ := T.cuspFarey (cs₂ (q.2 + 2))
  have hs₁ : sbtw a b x₁ := by simpa [a, b, hca, hcb] using hG.sbtw_side hGN p.2
  have hs₂' : sbtw b a x₂ := by simpa [a, b, hca₂, hcb₂] using hG₂.sbtw_side hG₂N q.2
  -- the path between the two opposite corners
  obtain ⟨v₁, hv₁c, hv₁0, hv₁1, hv₁I⟩ := hG.exists_median p.2 hs
  obtain ⟨v₂, hv₂c, hv₂0, hv₂1, hv₂I⟩ := hG₂.exists_median q.2 hs₂
  set m := devMap T.fareyPos 0 (L (1 / 2))
  rw [hGs] at hv₁1
  rw [hG₂s] at hv₂1
  let v : ℝ → ℂ := fun t => if t ≤ 1 / 2 then v₁ (2 * t) else v₂ (2 - 2 * t)
  have hvc : ContinuousOn v (Icc 0 1) := by
    have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (hv₁c.comp (f := fun t : ℝ => 2 * t) (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => ?_
      simp only [v, Function.comp_apply, if_pos ht.2]
    · refine (hv₂c.comp (f := fun t : ℝ => 2 - 2 * t) (by fun_prop)
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr fun t ht => ?_
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp only [v, le_refl, if_true, Function.comp_apply]
        norm_num [hv₁1, hv₂1]
      · simp only [v, Function.comp_apply, if_neg (not_le.2 hlt)]
  let Good : ℂ → Prop := fun z => z = circlePoint x₁ ∨ z = circlePoint x₂ ∨
    ∃ y, y ∈ devDomain (T.IsNode d) ∧ z = devMap T.fareyPos 0 y ∧
      (y = L (1 / 2) ∨ ∃ f, (T.crossingProj T.fareyCocycle y).1 ∈ T'.openFace f)
  have good : ∀ t ∈ Icc (0 : ℝ) 1, Good (v t) := by
    have hhalf : ∀ (f : Fin T'.numFaces) G cs, T.IsFaceLift T' T.fareyCocycle f G cs →
        (∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d)) →
        ∀ (u : ℝ → ℂ) (x : FareyCusp), (x = x₁ ∨ x = x₂) → u 0 = circlePoint x → u 1 = m →
          (∀ t ∈ Ioo (0 : ℝ) 1, ∃ z ∈ stdTriangleInterior, u t = devMap T.fareyPos 0 (G z)) →
          ∀ t ∈ Icc (0 : ℝ) 1, Good (u t) := by
      intro f G cs hG hGN u x hx hu0 hu1 huI t ht
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      · rcases hx with rfl | rfl
        exacts [.inl hu0, .inr (.inl hu0)]
      · exact .inr (.inr ⟨_, hdev _ hm, hu1, .inl rfl⟩)
      · obtain ⟨z, hz, hzt⟩ := huI t ht'
        have hzX := stdTriangleInterior_subset_truncatedTriangle hz
        exact .inr (.inr ⟨_, hG.forall_mem_devDomain hGN z hzX, hzt,
          .inr ⟨f, z, hz, (hG.proj_eq z hzX).symm⟩⟩)
    intro t ht
    simp only [v]
    split_ifs with hle
    · exact hhalf _ G cs hG hGN v₁ x₁ (.inl rfl) hv₁0 hv₁1 hv₁I _
        ⟨by linarith [ht.1], by linarith⟩
    · exact hhalf _ G₂ cs₂ hG₂ hG₂N v₂ x₂ (.inr rfl) hv₂0 hv₂1 hv₂I _
        ⟨by linarith [ht.2], by linarith [not_le.1 hle]⟩
  have hball := fun (y : T.CrossingSpace T.fareyCocycle) (hy : y ∈ devDomain (T.IsNode d)) =>
    mem_ball_zero_iff.1 (devMap_mem_ball_of_mem_devDomain (e₀ := 0) hy)
  have hvm : MapsTo v (Icc 0 1) (closedBall 0 1) := fun t ht => by
    rw [mem_closedBall_zero_iff]
    rcases good t ht with r | r | ⟨y, hy, r, -⟩ <;> rw [r]
    exacts [(norm_circlePoint _).le, (norm_circlePoint _).le, (hball y hy).le]
  have hv0 : v 0 = circlePoint x₁ := by
    simp only [v, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero]; exact hv₁0
  have hv1 : v 1 = circlePoint x₂ := by
    simp only [v, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num), mul_one, sub_self]; exact hv₂0
  obtain ⟨u, hu, hu₀, hu₁, huI⟩ := T.exists_isDiscArc d hj' h' hN' hne'
  obtain ⟨t, ht, r, hr, hrt⟩ := exists_mem_discArc_of_area_neg hu hvc hvm
    (hv0 ▸ norm_circlePoint _) (hv1 ▸ norm_circlePoint _) (by
      have hturn : ∀ x y z, turn y x z = -turn x y z := fun x y z => by
        simp only [turn, det]; ring
      have t₁ : turn a x₁ b < 0 := by
        have := sbtw_iff.1 (sbtw_cyclic_left hs₁)
        rw [← turn_cyclic, hturn]; linarith [this, turn_cyclic a b x₁]
      have t₂ : 0 < turn a x₂ b := by
        have := sbtw_iff.1 hs₂'
        linarith [turn_cyclic b a x₂]
      have hlt : (turn (T.cuspFarey e) x₁ (T.cuspFarey e') : ℝ) *
          turn (T.cuspFarey e) x₂ (T.cuspFarey e') < 0 := by
        rcases Sym2.eq_iff.1 he with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ <;> rw [r₁, r₂]
        · exact mul_neg_of_neg_of_pos (by exact_mod_cast t₁) (by exact_mod_cast t₂)
        · rw [turn_reverse a x₁ b, turn_reverse a x₂ b, Int.cast_neg, Int.cast_neg, neg_mul_neg]
          exact mul_neg_of_neg_of_pos (by exact_mod_cast t₁) (by exact_mod_cast t₂)
      rw [hu₀, hu₁, hv0, hv1, area_circlePoint, area_circlePoint, div_mul_div_comm]
      refine div_neg_of_neg_of_pos (by linarith) ?_
      have hn := fun x : FareyCusp => normSq_pos x
      have := hn (T.cuspFarey e); have := hn (T.cuspFarey e')
      have := hn x₁; have := hn x₂
      positivity)
  have hx : ∀ x, x = x₁ ∨ x = x₂ → x ≠ T.cuspFarey e ∧ x ≠ T.cuspFarey e' := by
    have n₁ := ne_of_sbtw hs₁
    have n₂ := ne_of_sbtw hs₂'
    rcases Sym2.eq_iff.1 he with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ <;> rw [r₁, r₂] <;> rintro x (rfl | rfl)
    exacts [⟨n₁.2.2, n₁.2.1.symm⟩, ⟨n₂.2.1.symm, n₂.2.2⟩, ⟨n₁.2.1.symm, n₁.2.2⟩,
      ⟨n₂.2.2, n₂.2.1.symm⟩]
  obtain ⟨y, hy, hyv, hyK⟩ : ∃ y, y ∈ devDomain (T.IsNode d) ∧ v t = devMap T.fareyPos 0 y ∧
      (y = L (1 / 2) ∨ ∃ f, (T.crossingProj T.fareyCocycle y).1 ∈ T'.openFace f) := by
    have out : ∀ x, x = x₁ ∨ x = x₂ → v t ≠ circlePoint x := fun x hxx hvx => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr'
      · exact (hx x hxx).1 (circlePoint_injective (hvx.symm.trans (hrt.symm.trans hu₀)))
      · exact (hx x hxx).2 (circlePoint_injective (hvx.symm.trans (hrt.symm.trans hu₁)))
      · have := mem_ball_zero_iff.1 (hu.mapsTo hr')
        rw [hrt, hvx, norm_circlePoint] at this
        exact lt_irrefl _ this
    rcases good t ht with r | r | r
    exacts [absurd r (out _ (.inl rfl)), absurd r (out _ (.inr rfl)), r]
  obtain hr' : r ∈ Ioo (0 : ℝ) 1 := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr'
    · exact absurd (hball y hy) (by rw [← hyv, ← hrt, hu₀, norm_circlePoint]; exact lt_irrefl _)
    · exact absurd (hball y hy) (by rw [← hyv, ← hrt, hu₁, norm_circlePoint]; exact lt_irrefl _)
    · exact hr'
  have hLy : L' r = y := T.eq_of_devMap_eq (e₀ := 0) d (hdev' r hr') hy
    ((h'.2.1 r hr').symm ▸ hj' (mem_image_of_mem _ hr')) (by rw [← huI r hr', hrt, hyv])
  rcases hyK with rfl | ⟨f, hf⟩
  · have hpt : T'.edge j' r = T'.edge j (1 / 2) :=
      (h'.2.1 r hr').symm.trans (hLy ▸ h.2.1 _ hm)
    obtain rfl : j = j' := by
      by_contra hjj
      exact (T'.edge_disjoint hjj).notMem_of_mem_left (mem_image_of_mem _ hm) ⟨r, hr', hpt⟩
    obtain rfl := (T'.edge j).injOn hr' hm hpt
    exact ⟨rfl, (h.eq_of_apply_eq h' hr' hLy.symm).2⟩
  · exact absurd hf ((T'.edge_face_disjoint j' f).notMem_of_mem_left
      ⟨r, hr', (h'.2.1 r hr').symm.trans (hLy ▸ rfl)⟩)

/-- The chord of a lift of a boundary edge on developed sheets is an edge of a developed dart on
the boundary. -/
theorem exists_word_of_isBoundary (hj : (T'.edge j).IsBoundary)
    (h : T.LiftJoins T.fareyCocycle (T'.edge j) L c c')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d)) :
    ∃ w : ModularWord, (T'.edge j).inner =
        (T.edge (T.gluing.side (T.gluing.develop d w).1 (T.gluing.develop d w).2)).inner ∧
      T.gluing.oppDart (T.gluing.develop d w) = T.gluing.develop d w ∧
      s(T.cuspFarey c, T.cuspFarey c') =
        s(w • FareyCusp.infty, (w * flipGen) • FareyCusp.infty) := by
  obtain ⟨i, hi⟩ := T.exists_edge_inner_eq T' hj
  obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
  have hb : (T.edge (T.side f k)).IsBoundary := by
    intro x hx
    exact hj (hi ▸ hx)
  set a := T'.edge j
  set b := T.edge (T.side f k)
  obtain ⟨g, hg, -, hgI, -, hends, hgq⟩ := IdealArc.exists_reparam a.continuousOn a.injOn a.zero_mem
    a.one_mem b.continuousOn b.injOn (fun s hs => a.notMem_marked s hs) hi
  have hgm : MapsTo g (Ioo 0 1) (Ioo 0 1) := fun s hs => hgI ▸ mem_image_of_mem g hs
  have he : EqOn (a ∘ g) b (Ioo 0 1) := fun s hs => hgq s (Ioo_subset_Icc_self hs)
  obtain ⟨G, e, e', hG, hz, hGN⟩ : ∃ G e e', T.LiftJoins T.fareyCocycle b G e e' ∧
      s(c, c') = s(e, e') ∧ G (1 / 2) ∈ devDomain (T.IsNode d) := by
    have hN' := T.forall_mem_devDomain_of_liftJoins d h hN _
      (hgm (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num))
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact ⟨_, _, _, ((h.reparam hg hgm).1 e₀ e₁).congr he, rfl, hN'⟩
    · exact ⟨_, _, _, ((h.reparam hg hgm).2 e₀ e₁).congr he, Sym2.eq_swap, hN'⟩
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨σ, hσ⟩ : ∃ σ, T.sheet T.fareyCocycle (.inr (T.side f k)) (G (1 / 2)) =
      T.fareyCocycle f k σ := ⟨_, ((T.fareyCocycle f k).apply_symm_apply _).symm⟩
  have hc := T.liftJoins_edge_eq T.fareyCocycle hG hm hσ
  obtain ⟨z, hz', hzx⟩ := (T.face_side f k).surjOn (mem_image_of_mem b hm)
  have hpiece : InPiece (G (1 / 2)) f z σ := ⟨stdTriangleSide_subset k hz',
    hzx.trans (hG.2.1 _ hm).symm, .inr ⟨k, hz', hσ⟩⟩
  have hnode : T.gluing.develop d (σ * rotGen ^ (k : ℕ)) = (f, k) := by
    rw [TriangleGluing.develop_mul, T.isNode_of_inPiece d hGN hpiece,
      TriangleGluing.develop_rotGen_pow]
    simp
  have hopp := oppDart_eq_of_isBoundary hb
  refine ⟨σ * rotGen ^ (k : ℕ), by rw [hnode]; exact hi, by rw [hnode]; exact hopp, ?_⟩
  have hcor : corner σ (k + 1) = (σ * rotGen ^ (k : ℕ) * flipGen) • FareyCusp.infty := by
    refine (corner_of_turn (b := σ * rotGen ^ (k : ℕ) * flipGen) (l := 0) ?_).1.symm.trans ?_
    · simp
    · simp [corner]
  have := congrArg (Sym2.map T.cuspFarey) (hz.trans hc)
  rw [Sym2.map_mk, Sym2.map_mk, cuspFarey_cuspMk, cuspFarey_cuspMk, hcor] at this
  exact this

/-- A deck transformation turns the chord of a lift of a boundary edge round. -/
theorem exists_deck_swap (hj : (T'.edge j).IsBoundary)
    (h : T.LiftJoins T.fareyCocycle (T'.edge j) L c c')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d)) :
    ∃ γ ∈ T.gluing.deck d, γ • T.cuspFarey c = T.cuspFarey c' ∧
      γ • T.cuspFarey c' = T.cuspFarey c := by
  obtain ⟨w, -, hw, hc⟩ := exists_word_of_isBoundary hj h hN
  have hmem : w * flipGen * w⁻¹ ∈ T.gluing.deck d := by
    rw [← TriangleGluing.develop_eq_iff, TriangleGluing.develop_mul,
      TriangleGluing.develop_flipGen, hw]
  have e₁ : (w * flipGen * w⁻¹) • w • FareyCusp.infty = (w * flipGen) • FareyCusp.infty := by
    rw [← mul_smul, inv_mul_cancel_right]
  have e₂ : (w * flipGen * w⁻¹) • (w * flipGen) • FareyCusp.infty = w • FareyCusp.infty := by
    rw [← mul_smul, ← mul_assoc, inv_mul_cancel_right, mul_assoc, flipGen_mul_self, mul_one]
  refine ⟨_, hmem, ?_⟩
  rcases Sym2.eq_iff.1 hc with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ <;> rw [r₁, r₂]
  exacts [⟨e₁, e₂⟩, ⟨e₂, e₁⟩]

/-- Only chords of boundary edges are turned round by deck transformations. -/
theorem isBoundary_of_smul_swap (h : T.LiftJoins T.fareyCocycle (T'.edge j) L c c')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d)) {γ : ModularWord}
    (hγ : γ ∈ T.gluing.deck d) (h₁ : γ • T.cuspFarey c = T.cuspFarey c')
    (h₂ : γ • T.cuspFarey c' = T.cuspFarey c) : (T'.edge j).IsBoundary := by
  refine (T'.edge j).isInterior_or_isBoundary.resolve_left fun hj => ?_
  obtain ⟨s, hs, hsN⟩ := id hN
  obtain ⟨-, r, -⟩ := edge_eq_of_chord_eq_of_isInterior (d := d) hj hj h
    (h.deck (T.commute_mulLeft γ)) hN ⟨s, hs, T.deckMap_mem_devDomain d hγ hsN⟩ (by
      rw [cuspFarey_cuspMap, cuspFarey_cuspMap, h₁, h₂]; exact Sym2.eq_swap)
  refine cuspFarey_ne_of_liftJoins h hN ?_
  rw [← h₁]
  conv_lhs => rw [r, cuspFarey_cuspMap]

/-- **A chord determines its edge**: lifts of edges on developed sheets with the same ends are lifts
of the same edge. -/
theorem edge_eq_of_chord_eq (h : T.LiftJoins T.fareyCocycle (T'.edge j) L c c')
    (h' : T.LiftJoins T.fareyCocycle (T'.edge j') L' e e')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d))
    (hN' : ∃ s ∈ Ioo (0 : ℝ) 1, L' s ∈ devDomain (T.IsNode d))
    (he : s(T.cuspFarey e, T.cuspFarey e') = s(T.cuspFarey c, T.cuspFarey c')) : j = j' := by
  rcases (T'.edge j).isInterior_or_isBoundary with hj | hj <;>
    rcases (T'.edge j').isInterior_or_isBoundary with hj' | hj'
  · exact (edge_eq_of_chord_eq_of_isInterior hj hj' h h' hN hN' he).1
  · obtain ⟨γ, hγ, r₁, r₂⟩ := exists_deck_swap hj' h' hN'
    obtain ⟨x, hx⟩ := (T'.edge j).inner_nonempty
    refine absurd (isBoundary_of_smul_swap h hN hγ ?_ ?_ hx)
      ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hj hx))
    all_goals rcases Sym2.eq_iff.1 he with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩
    exacts [by rw [← q₁, ← q₂, r₁], by rw [← q₁, ← q₂, r₂], by rw [← q₁, ← q₂, r₂],
      by rw [← q₁, ← q₂, r₁]]
  · obtain ⟨γ, hγ, r₁, r₂⟩ := exists_deck_swap hj h hN
    obtain ⟨x, hx⟩ := (T'.edge j').inner_nonempty
    refine absurd (isBoundary_of_smul_swap h' hN' hγ ?_ ?_ hx)
      ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hj' hx))
    all_goals rcases Sym2.eq_iff.1 he with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩
    exacts [by rw [q₁, q₂, r₁], by rw [q₁, q₂, r₂], by rw [q₁, q₂, r₂], by rw [q₁, q₂, r₁]]
  · obtain ⟨w, hi, hw, hc⟩ := exists_word_of_isBoundary hj h hN
    obtain ⟨w', hi', -, hc'⟩ := exists_word_of_isBoundary hj' h' hN'
    have hdart : T.gluing.develop d w' = T.gluing.develop d w := by
      rcases Sym2.eq_iff.1 ((hc'.symm.trans he).trans hc) with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩
      · rw [mul_smul, mul_smul, flipGen_smul_infty] at q₂
        rw [eq_of_smul_eq q₁ q₂]
      · have : w' = w * flipGen := eq_of_smul_eq q₁ (by
          rw [mul_smul w, flipGen_smul_zero]
          rwa [mul_smul, flipGen_smul_infty] at q₂)
        rw [this, TriangleGluing.develop_mul, TriangleGluing.develop_flipGen, hw]
    rw [hdart, ← hi] at hi'
    by_contra hjj
    obtain ⟨x, hx⟩ := (T'.edge j).inner_nonempty
    exact (T'.edge_disjoint hjj).notMem_of_mem_left hx (hi' ▸ hx)

/-- **A directed chord determines its side**: lifted faces on developed sheets with a side along the
same chord in the same direction have it on the same dart. -/
theorem IsFaceLift.dart_eq_of_chord_eq {f f₂ : Fin T'.numFaces}
    {G G₂ : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace T.fareyCocycle}
    {cs cs₂ : Fin 3 → T.Cusp T.fareyCocycle} (hG : T.IsFaceLift T' T.fareyCocycle f G cs)
    (hG₂ : T.IsFaceLift T' T.fareyCocycle f₂ G₂ cs₂)
    (hN : ∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d))
    (hN₂ : ∃ z ∈ truncatedTriangle, G₂ z ∈ devDomain (T.IsNode d)) {k k₂ : Fin 3}
    (h₁ : T.cuspFarey (cs k) = T.cuspFarey (cs₂ k₂))
    (h₂ : T.cuspFarey (cs (k + 1)) = T.cuspFarey (cs₂ (k₂ + 1))) : (f, k) = (f₂, k₂) := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hX : ∀ k, sidePath k (1 / 2) ∈ truncatedTriangle := fun k =>
    stdTriangleSide_subset_truncatedTriangle k (sidePath_image k ▸ mem_image_of_mem _ hm)
  obtain ⟨L, e, e', hL, ht, hLs, hc⟩ := hG.exists_liftJoins k hm
  obtain ⟨L₂, e₂, e₂', hL₂, ht₂, hL₂s, hc₂⟩ := hG₂.exists_liftJoins k₂ hm
  have hLN : ∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d) :=
    ⟨_, ht, hLs ▸ hG.forall_mem_devDomain hN _ (hX k)⟩
  have hL₂N : ∃ s ∈ Ioo (0 : ℝ) 1, L₂ s ∈ devDomain (T.IsNode d) :=
    ⟨_, ht₂, hL₂s ▸ hG₂.forall_mem_devDomain hN₂ _ (hX k₂)⟩
  have he : s(T.cuspFarey e₂, T.cuspFarey e₂') = s(T.cuspFarey e, T.cuspFarey e') := by
    rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      rcases hc₂ with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [h₁, h₂]
  have hj := edge_eq_of_chord_eq hL hL₂ hLN hL₂N he
  by_contra hne
  have hopp : T'.gluing.oppDart (f, k) = (f₂, k₂) :=
    T'.gluing.oppDart_eq hj.symm (Ne.symm hne)
  rcases (T'.edge (T'.side f k)).isInterior_or_isBoundary with hi | hi
  swap
  · exact hne ((oppDart_eq_of_isBoundary hi).symm.trans hopp)
  obtain ⟨-, r₁, r₂⟩ := edge_eq_of_chord_eq_of_isInterior hi (hj ▸ hi) hL hL₂ hLN hL₂N he
  have hd : T'.sideEnd f k k = 1 - T'.sideEnd f₂ k₂ k₂ :=
    (T'.sideEnd_eq_of_side_eq (p := (f, k)) (q := (f₂, k₂)) hne hj).trans
      (T'.sideEnd_succ f₂ k₂)
  have hab := (ne_of_sbtw (hG.sbtw_side hN k)).1
  rcases hc with ⟨s₁, rfl, rfl⟩ | ⟨s₁, rfl, rfl⟩ <;>
    rcases hc₂ with ⟨s₂, rfl, rfl⟩ | ⟨s₂, rfl, rfl⟩
  · rw [s₁, s₂] at hd; norm_num at hd
  · exact hab (h₁.trans (congrArg T.cuspFarey r₂.symm))
  · exact hab.symm (h₂.trans (congrArg T.cuspFarey r₂.symm))
  · rw [s₁, s₂] at hd; norm_num at hd

end Canon.IdealTriangulation

end
