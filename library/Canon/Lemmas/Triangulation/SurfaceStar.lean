import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The stars of edges and vertices in a triangulated surface

In a triangulation of a surface without boundary every edge lies on exactly two triangles, by
invariance of domain, and any two triangles at a vertex are joined by a chain of triangles at that
vertex in which consecutive ones share an edge, because a punctured disk is connected. The second
fact is stated for functions on triangles: one that does not change across the edges at a vertex is
constant on the triangles at the vertex.

## Main results

* `TriangulationB.exists_two_cofaces`: the two triangles at an edge.
* `TriangulationB.eq_of_forall_edge_eq`: constancy on the triangles at a vertex.
-/

open Set Filter Topology

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  (T : TriangulationB X)

/-- A chart of the realisation of a triangulated surface at a point. -/
theorem exists_chart_realization (y : T.complex.stdRealization) :
    ∃ χ : OpenPartialHomeomorph T.complex.stdRealization (EuclideanSpace ℝ (Fin 2)), y ∈ χ.source :=
  ⟨T.toHomeomorph.toOpenPartialHomeomorph.trans
    (chartAt (EuclideanSpace ℝ (Fin 2)) (T.toHomeomorph y)),
    ⟨mem_univ _, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (T.toHomeomorph y)⟩⟩

/-- Near an inner point of an edge the coordinates at the two ends are positive, and a point
there lies on the edge or on a triangle with a third vertex at the edge. -/
theorem exists_face_of_pos {v w : Fin T.numVertices} (hvw : v ≠ w)
    {y : T.complex.stdRealization} (hv : 0 < (y : Fin T.numVertices → ℝ) v)
    (hw : 0 < (y : Fin T.numVertices → ℝ) w) :
    (∀ i, i ≠ v → i ≠ w → (y : Fin T.numVertices → ℝ) i = 0) ∨
      ∃ u, u ≠ v ∧ u ≠ w ∧ ({u, v, w} : Finset (Fin T.numVertices)) ∈ T.faces ∧
        ∀ i, i ≠ v → i ≠ w → i ≠ u → (y : Fin T.numVertices → ℝ) i = 0 := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp y.2
  have hvs := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys hv.ne'
  have hws := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys hw.ne'
  by_cases h : ∃ u ∈ s, u ≠ v ∧ u ≠ w
  · obtain ⟨u, hus, huv, huw⟩ := h
    have hsub : ({u, v, w} : Finset (Fin T.numVertices)) ⊆ s := by
      simp [Finset.insert_subset_iff, hus, hvs, hws]
    have heq : ({u, v, w} : Finset (Fin T.numVertices)) = s :=
      Finset.eq_of_subset_of_card_le hsub ((T.card_le_of_chartedSpace hs).trans
        (le_of_eq (Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩).symm))
    refine Or.inr ⟨u, huv, huw, heq ▸ hs, fun i hiv hiw hiu => hys.2 i ?_⟩
    rw [← heq]
    simp [hiv, hiw, hiu]
  · push Not at h
    exact Or.inl fun i hiv hiw => hys.2 i fun hi => hiw (h i hi hiv)

/-- In a triangulated surface every edge lies on exactly two triangles. -/
theorem exists_two_cofaces {v w : Fin T.numVertices} (hvw : v ≠ w)
    (he : ({v, w} : Finset (Fin T.numVertices)) ∈ T.faces) :
    ∃ a b, a ≠ b ∧ ∀ u, (u ≠ v ∧ u ≠ w ∧ ({u, v, w} : Finset (Fin T.numVertices)) ∈ T.faces) ↔
      (u = a ∨ u = b) := by
  classical
  set N := Finset.univ.filter fun u : Fin T.numVertices =>
    u ≠ v ∧ u ≠ w ∧ ({u, v, w} : Finset (Fin T.numVertices)) ∈ T.faces with hN
  suffices h : N.card = 2 by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp h
    refine ⟨a, b, hab, fun u => ?_⟩
    have := Finset.ext_iff.mp h u
    simpa [hN] using this
  let e (t : ℝ) : Fin T.numVertices → ℝ := (1 - t) • Pi.single v 1 + t • Pi.single w 1
  have hmem : e (1 / 2) ∈ T.complex.stdRealization :=
    AbstractSimplicialComplex.closedFace_subset_realization _ he
      (AbstractSimplicialComplex.convex_closedFace _
        (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self v _))
        (AbstractSimplicialComplex.single_mem_closedFace
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        (by norm_num) (by norm_num) (by norm_num))
  set m : T.complex.stdRealization := ⟨e (1 / 2), hmem⟩ with hm
  have hmv : (m : Fin T.numVertices → ℝ) v = 1 / 2 := by simp [hm, e, hvw]; norm_num
  have hmw : (m : Fin T.numVertices → ℝ) w = 1 / 2 := by simp [hm, e, hvw.symm]
  obtain ⟨χ, hχ⟩ := T.exists_chart_realization m
  set O : Set T.complex.stdRealization := χ.source ∩
    {y | 0 < (y : Fin T.numVertices → ℝ) v ∧ 0 < (y : Fin T.numVertices → ℝ) w} with hO
  have hOo : IsOpen O := χ.open_source.inter
    ((isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((continuous_apply w).comp continuous_subtype_val)))
  have hmO : m ∈ O := ⟨hχ, by rw [hmv]; norm_num, by rw [hmw]; norm_num⟩
  have hV : IsOpen (χ '' O) := χ.isOpen_image_of_subset_source hOo inter_subset_left
  have hVO : ∀ z ∈ χ '' O, χ.symm z ∈ O := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [χ.left_inv hy.1]
  have hVt : χ '' O ⊆ χ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact χ.map_source hy.1
  have hsum : ∀ y : T.complex.stdRealization, ∑ i, (y : Fin T.numVertices → ℝ) i = 1 := fun y =>
    (T.complex.realization_subset_stdSimplex y.2).2
  -- no triangle at the edge: the edge would be open
  have h0 : N.Nonempty := by
    by_contra hne
    have hcarrier : ∀ y ∈ O, ∀ i, i ≠ v → i ≠ w → (y : Fin T.numVertices → ℝ) i = 0 :=
      fun y hy => (T.exists_face_of_pos hvw hy.2.1 hy.2.2).resolve_right fun ⟨u, hu, hu', hf, _⟩ =>
        hne ⟨u, by simp [hN, hu, hu', hf]⟩
    have hinj : InjOn (fun z => (χ.symm z : Fin T.numVertices → ℝ) v) (χ '' O) := by
      intro z hz z' hz' h
      refine χ.symm.injOn (hVt hz) (hVt hz') (Subtype.ext (funext fun i => ?_))
      have hw' : ∀ y ∈ O, (y : Fin T.numVertices → ℝ) v + (y : Fin T.numVertices → ℝ) w = 1 :=
        fun y hy => by
          rw [← Fintype.sum_eq_add v w hvw fun i hi => hcarrier y hy i hi.1 hi.2]
          exact hsum y
      by_cases hiv : i = v
      · exact hiv ▸ h
      by_cases hiw : i = w
      · subst hiw
        have h1 := hw' _ (hVO z hz)
        have h2 := hw' _ (hVO z' hz')
        simp only at h
        linarith
      · rw [hcarrier _ (hVO z hz) i hiv hiw, hcarrier _ (hVO z' hz') i hiv hiw]
    have h := Brouwer.finrank_le_of_continuousOn_injOn hV ⟨_, mem_image_of_mem χ hmO⟩
      (((continuous_apply v).comp continuous_subtype_val).comp_continuousOn
        (χ.continuousOn_symm.mono hVt)) hinj
    simp at h
  -- one triangle at the edge: the surface would have a boundary
  have h1 : N.card ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have ha' : a ≠ v ∧ a ≠ w := by
      have : a ∈ N := ha ▸ Finset.mem_singleton_self a
      simp only [hN, Finset.mem_filter] at this
      exact ⟨this.2.1, this.2.2.1⟩
    have hcarrier : ∀ y ∈ O, ∀ i, i ≠ v → i ≠ w → i ≠ a →
        (y : Fin T.numVertices → ℝ) i = 0 := by
      intro y hy i hiv hiw hia
      rcases T.exists_face_of_pos hvw hy.2.1 hy.2.2 with h' | ⟨u, hu, hu', hf, h'⟩
      · exact h' i hiv hiw
      · have : u = a := Finset.mem_singleton.mp (ha ▸ (by simp [hN, hu, hu', hf] : u ∈ N))
        exact h' i hiv hiw (this ▸ hia)
    let p : (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ := fun z =>
      ((χ.symm z : Fin T.numVertices → ℝ) v, (χ.symm z : Fin T.numVertices → ℝ) a)
    have hinj : InjOn p (χ '' O) := by
      intro z hz z' hz' h
      obtain ⟨hv', hab⟩ := Prod.ext_iff.mp h
      have hother : ∀ i, i ≠ w → (χ.symm z : Fin T.numVertices → ℝ) i =
          (χ.symm z' : Fin T.numVertices → ℝ) i := by
        intro i hiw
        by_cases hiv : i = v
        · exact hiv ▸ hv'
        by_cases hia : i = a
        · exact hia ▸ hab
        · rw [hcarrier _ (hVO z hz) i hiv hiw hia, hcarrier _ (hVO z' hz') i hiv hiw hia]
      refine χ.symm.injOn (hVt hz) (hVt hz') (Subtype.ext (funext fun i => ?_))
      by_cases hiw : i = w
      · subst hiw
        have h1 := hsum (χ.symm z)
        have h2 := hsum (χ.symm z')
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 h2
        rw [Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)] at h1
        linarith
      · exact hother i hiw
    have hcont : ContinuousOn p (χ '' O) :=
      (((continuous_apply v).prodMk (continuous_apply a)).comp continuous_subtype_val)
        |>.comp_continuousOn (χ.continuousOn_symm.mono hVt)
    have hint := Brouwer.mem_interior_image_of_injOn (by simp) hcont hinj
      (hV.interior_eq.symm ▸ mem_image_of_mem χ hmO)
    have hp : p (χ m) = (1 / 2, 0) := by
      simp only [p, χ.left_inv hχ]
      refine Prod.ext hmv ?_
      simp [hm, e, ha'.1, ha'.2]
    rw [hp] at hint
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨z, hz, hzp⟩ := hball (show ((1 / 2 : ℝ), -(δ / 2)) ∈ Metric.ball (1 / 2, 0) δ by
      simp [Prod.dist_eq, abs_of_pos hδ]; exact hδ)
    have := (T.complex.realization_subset_stdSimplex (χ.symm z).2).1 a
    rw [show (χ.symm z : Fin T.numVertices → ℝ) a = -(δ / 2) from congrArg Prod.snd hzp] at this
    linarith
  -- two triangles already fill a neighbourhood of an inner point of the edge
  have h2 : N.card ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    let G : ℝ × ℝ → Fin T.numVertices → ℝ := fun q =>
      (1 / 2 + q.1 - |q.2| / 2) • Pi.single v 1 + (1 / 2 - q.1 - |q.2| / 2) • Pi.single w 1 +
        max q.2 0 • Pi.single a 1 + max (-q.2) 0 • Pi.single b 1
    set Q : Set (ℝ × ℝ) := Metric.ball (0, 0) (1 / 4) with hQ
    have hGc : Continuous G := by fun_prop
    have hGmem : ∀ q ∈ Q, G q ∈ T.complex.stdRealization := by
      intro q hq
      rw [hQ, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        sub_zero, abs_lt, abs_lt] at hq
      have hab' : |q.2| ≤ 1 / 4 := abs_le.mpr ⟨hq.2.1.le, hq.2.2.le⟩
      obtain ⟨u, hu, hGu⟩ : ∃ u, (u ≠ v ∧ u ≠ w ∧
          ({u, v, w} : Finset (Fin T.numVertices)) ∈ T.faces) ∧
          G q = (1 / 2 + q.1 - |q.2| / 2) • Pi.single v 1 +
            (1 / 2 - q.1 - |q.2| / 2) • Pi.single w 1 + |q.2| • Pi.single u 1 := by
        rcases le_total 0 q.2 with h | h
        · exact ⟨a, ha,
            by simp [G, max_eq_left h, abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]⟩
        · exact ⟨b, hb,
            by simp [G, max_eq_right h, abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]⟩
      refine AbstractSimplicialComplex.closedFace_subset_realization _ hu.2.2 ⟨⟨fun i => ?_, ?_⟩,
        fun i hi => ?_⟩
      · rw [hGu]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        have := abs_nonneg q.2
        split_ifs <;> linarith
      · rw [hGu]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true]
        ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hGu]
        simp [hi.1, hi.2.1, hi.2.2]
    classical
    let G' : ℝ × ℝ → T.complex.stdRealization := fun q =>
      if hq : q ∈ Q then ⟨G q, hGmem q hq⟩ else m
    have hG' : ∀ q ∈ Q, (G' q : Fin T.numVertices → ℝ) = G q := fun q hq => by simp [G', hq]
    have hG'c : ContinuousOn G' Q :=
      IsInducing.subtypeVal.continuousOn_iff.mpr (hGc.continuousOn.congr hG')
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Q := Metric.mem_ball_self (by norm_num)
    have hG'0 : G' (0, 0) = m := by
      refine Subtype.ext ((hG' _ h00).trans ?_)
      simp [G, hm, e]
      norm_num
    set V : Set (ℝ × ℝ) := Q ∩ G' ⁻¹' χ.source with hVdef
    have hVo : IsOpen V := hG'c.isOpen_inter_preimage Metric.isOpen_ball χ.open_source
    have hVinj : InjOn (χ ∘ G') V := by
      intro q hq q' hq' h
      have h' := congrArg Subtype.val (χ.injOn hq.2 hq'.2 h)
      rw [hG' q hq.1, hG' q' hq'.1] at h'
      have ev := congrFun h' v
      have ea := congrFun h' a
      have eb := congrFun h' b
      simp [G, hvw, ha.1, ha.1.symm, ha.2.1, hb.1, hb.1.symm, hb.2.1, hab, hab.symm] at ev ea eb
      have hd : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
        rcases le_total 0 x with h | h
        · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      have e2 : q.2 = q'.2 := by rw [← hd q.2, ← hd q'.2, ea, eb]
      rw [e2] at ev
      exact Prod.ext (by linarith) e2
    have h00V : ((0 : ℝ), (0 : ℝ)) ∈ interior V := by
      rw [hVo.interior_eq]
      exact ⟨h00, by show G' (0, 0) ∈ χ.source; rw [hG'0]; exact hχ⟩
    have hint := Brouwer.mem_interior_image_of_injOn (by simp)
      (χ.continuousOn.comp (hG'c.mono inter_subset_left) fun _ hq => hq.2) hVinj h00V
    rw [Function.comp_apply, hG'0] at hint
    -- a point of the third triangle near the middle of the edge
    let γ : ℝ → Fin T.numVertices → ℝ := fun t =>
      (1 - t) • (m : Fin T.numVertices → ℝ) + t • Pi.single c 1
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ T.complex.stdRealization := fun t ht =>
      AbstractSimplicialComplex.closedFace_subset_realization _ hc.2.2
        (AbstractSimplicialComplex.convex_closedFace _
          (AbstractSimplicialComplex.closedFace_mono (Finset.subset_insert c _)
            (AbstractSimplicialComplex.convex_closedFace _
              (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self v _))
              (AbstractSimplicialComplex.single_mem_closedFace
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
              (by norm_num) (by norm_num) (by norm_num)))
          (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self c _))
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
    let γ' : ℝ → T.complex.stdRealization := fun t =>
      if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hγ t ht⟩ else m
    have hγc : ContinuousWithinAt γ' (Icc 0 1) 0 :=
      (IsInducing.subtypeVal.continuousOn_iff.mpr
        ((by fun_prop : Continuous γ).continuousOn.congr fun t ht => by
          simp only [γ', dif_pos ht, Function.comp_apply])) 0
        (by norm_num)
    have hγ0 : γ' 0 = m := by simp [γ', γ]
    have hnear : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, γ' t ∈ χ.source ∧ χ (γ' t) ∈ (χ ∘ G') '' V := by
      refine hγc.eventually (show ∀ᶠ y in 𝓝 (γ' 0), y ∈ χ.source ∧ χ y ∈ (χ ∘ G') '' V from ?_)
      rw [hγ0]
      exact Filter.Eventually.and (χ.open_source.mem_nhds hχ)
        ((χ.continuousAt hχ).eventually (mem_interior_iff_mem_nhds.mp hint))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    set t := min (δ / 2) 1
    have ht0 : 0 < t := lt_min (by linarith) one_pos
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, min_le_right _ _⟩
    obtain ⟨hsrc, q, hq, hqe⟩ := hδ' ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (by linarith), ht⟩
    have hc' := congrFun (congrArg Subtype.val (χ.injOn hq.2 hsrc hqe)) c
    rw [hG' q hq.1] at hc'
    simp only [γ', dif_pos ht] at hc'
    simp [G, γ, hm, e, hc.1, hc.2.1, hac.symm, hbc.symm] at hc'
    linarith
  have := h0.card_pos
  omega

/-- A function on the triangles of a triangulated surface that takes equal values on two
triangles with a common edge at the vertex `w` is constant on the triangles at `w`. -/
theorem eq_of_forall_edge_eq (w : Fin T.numVertices) {α : Type*}
    (F : Finset (Fin T.numVertices) → α)
    (hF : ∀ v, v ≠ w → ∀ a b, ({a, v, w} : Finset (Fin T.numVertices)) ∈ T.faces →
      a ≠ v → a ≠ w → ({b, v, w} : Finset (Fin T.numVertices)) ∈ T.faces → b ≠ v → b ≠ w →
      F {a, v, w} = F {b, v, w})
    {s t : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (hs3 : s.card = 3) (hws : w ∈ s)
    (ht : t ∈ T.faces) (ht3 : t.card = 3) (hwt : w ∈ t) : F s = F t := by
  classical
  have hpair : ∀ {v : Fin T.numVertices} {r : Finset (Fin T.numVertices)}, r.card = 3 → v ∈ r →
      w ∈ r → v ≠ w → ∃ a, a ≠ v ∧ a ≠ w ∧ r = {a, v, w} := by
    intro v r hr hv hw hvw
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (r \ {v, w}).card = 1 by
      rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hv, hw]), hr,
        Finset.card_pair hvw])
    have hmem : a ∈ r \ {v, w} := ha ▸ Finset.mem_singleton_self a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    refine ⟨a, hmem.2.1, hmem.2.2, ?_⟩
    ext x
    have hx := Finset.ext_iff.mp ha x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
    by_cases hxv : x = v <;> by_cases hxw : x = w <;> simp_all
  have hwell : ∀ (s t : Finset (Fin T.numVertices)), s ∈ T.faces → t ∈ T.faces → s.card = 3 →
      t.card = 3 → w ∈ s → w ∈ t → ∀ v, v ≠ w → v ∈ s → v ∈ t → F s = F t := by
    intro s t hs ht hs3 ht3 hws hwt v hvw hvs hvt
    obtain ⟨a, ha, ha', rfl⟩ := hpair hs3 hvs hws hvw
    obtain ⟨b, hb, hb', rfl⟩ := hpair ht3 hvt hwt hvw
    exact hF v hvw a b hs ha ha' ht hb hb'
  set p := T.complex.vertex w
  obtain ⟨χ, hχ⟩ := T.exists_chart_realization p
  -- the triangle of a point of the punctured star
  have htri : ∀ y ∈ T.complex.openStarB w, y ≠ p →
      ∃ r ∈ T.faces, r.card = 3 ∧ w ∈ r ∧ (∀ i, (y : Fin T.numVertices → ℝ) i ≠ 0 → i ∈ r) ∧
        ∃ v, v ≠ w ∧ (y : Fin T.numVertices → ℝ) v ≠ 0 := by
    intro y hy hyp
    obtain ⟨v, hvw, hv⟩ : ∃ v, v ≠ w ∧ (y : Fin T.numVertices → ℝ) v ≠ 0 := by
      by_contra h
      push Not at h
      refine hyp (Subtype.ext (funext fun i => ?_))
      rw [AbstractSimplicialComplex.vertex_apply]
      split_ifs with hi
      · have h1 := (T.complex.realization_subset_stdSimplex y.2).2
        rwa [Finset.sum_eq_single w (fun j _ hj => h j hj) (by simp), ← hi] at h1
      · exact h i hi
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.mp y.2
    have hwr : w ∈ r := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyr (ne_of_gt hy)
    have hvr := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyr hv
    obtain ⟨a, b, -, hab⟩ := T.exists_two_cofaces hvw
      (T.down_closed r hr {v, w} (by simp [Finset.insert_subset_iff, hvr, hwr]) (by simp))
    obtain ⟨hav, haw, haf⟩ := (hab a).mpr (Or.inl rfl)
    by_cases hr3 : r.card = 3
    · exact ⟨r, hr, hr3, hwr, fun i hi =>
        AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyr hi, v, hvw, hv⟩
    · have hr2 : ({v, w} : Finset (Fin T.numVertices)) = r :=
        Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hvr, hwr]) (by
          have : r.card ≤ 2 + 1 := T.card_le_of_chartedSpace hr
          rw [Finset.card_pair hvw]
          omega)
      refine ⟨{a, v, w}, haf, Finset.card_eq_three.mpr ⟨a, v, w, hav, haw, hvw, rfl⟩, by simp,
        fun i hi => ?_, v, hvw, hv⟩
      have := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyr hi
      rw [← hr2] at this
      exact Finset.mem_insert_of_mem this
  choose! tri htri using htri
  let Φ : T.complex.stdRealization → α := fun y => F (tri y)
  -- a point in the open triangle near the vertex
  let ρ (r : Finset (Fin T.numVertices)) (δ : ℝ) : Fin T.numVertices → ℝ := fun i =>
    (1 - δ) * (if i = w then 1 else 0) + δ * (if i ∈ r then 1 / 3 else 0)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (χ.isOpen_image_of_subset_source (χ.open_source.inter (T.complex.isOpen_openStar w))
      inter_subset_left) (χ p) ⟨p, ⟨hχ, T.complex.vertex_mem_openStar_iff.mpr rfl⟩, rfl⟩
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (χ p) ε \ {χ p} with hB
  have hBy : ∀ z ∈ B, χ.symm z ∈ T.complex.openStarB w ∧ χ.symm z ≠ p ∧ z ∈ χ.target := by
    rintro z ⟨hz, hzp⟩
    obtain ⟨y, hy, rfl⟩ := hball hz
    rw [χ.left_inv hy.1]
    exact ⟨hy.2, fun h => hzp (h ▸ rfl), χ.map_source hy.1⟩
  have hpre : IsPreconnected B := by
    have himg : B = (fun q : (EuclideanSpace ℝ (Fin 2)) × ℝ => χ p + q.2 • q.1) ''
        (Metric.sphere 0 1 ×ˢ Ioo 0 ε) := by
      ext z
      simp only [hB, Set.mem_sdiff, Metric.mem_ball, mem_singleton_iff, mem_image, mem_prod,
        mem_sphere_zero_iff_norm, mem_Ioo, Prod.exists, dist_eq_norm]
      constructor
      · rintro ⟨hz, hne⟩
        have hpos : 0 < ‖z - χ p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        refine ⟨‖z - χ p‖⁻¹ • (z - χ p), ‖z - χ p‖, ⟨?_, hpos, hz⟩, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
        · rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]
      · rintro ⟨u, r, ⟨hu, hr0, hr⟩, rfl⟩
        refine ⟨by rwa [add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_eq_abs, abs_of_pos hr0], fun h => ?_⟩
        rw [add_eq_left, smul_eq_zero] at h
        rcases h with h | h
        · exact hr0.ne' h
        · simp [h] at hu
    rw [himg]
    exact ((isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one).isConnected.isPreconnected.prod isPreconnected_Ioo).image _ (by fun_prop)
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  have hcont : ContinuousOn (Φ ∘ χ.symm) B := by
    intro z hz
    obtain ⟨hy, hyp, hzt⟩ := hBy z hz
    obtain ⟨hr, hr3, hwr, -, v, hvw, hv⟩ := htri _ hy hyp
    refine (continuousWithinAt_const (b := (Φ ∘ χ.symm) z)).congr_of_eventuallyEq ?_ rfl
    have hv' : ∀ᶠ z' in 𝓝 z, (χ.symm z' : Fin T.numVertices → ℝ) v ≠ 0 :=
      (((continuous_apply v).comp continuous_subtype_val).continuousAt.comp
        (χ.continuousAt_symm hzt)).eventually (isOpen_ne.mem_nhds hv)
    filter_upwards [self_mem_nhdsWithin, hv'.filter_mono nhdsWithin_le_nhds] with z' hz' hne
    obtain ⟨hy', hyp', -⟩ := hBy z' hz'
    obtain ⟨hr', hr'3, hwr', hmem', -⟩ := htri _ hy' hyp'
    exact hwell _ _ hr' hr hr'3 hr3 hwr' hwr v hvw (hmem' v hne)
      ((htri _ hy hyp).2.2.2.1 v hv)
  have hpt : ∀ r ∈ T.faces, r.card = 3 → w ∈ r → ∃ z ∈ B, (Φ ∘ χ.symm) z = F r := by
    intro r hr hr3 hwr
    have hρ : ∀ δ ∈ Icc (0 : ℝ) 1, ρ r δ ∈ T.complex.stdRealization := fun δ hδ =>
      AbstractSimplicialComplex.closedFace_subset_realization _ hr ⟨⟨fun i => by
        simp only [ρ]
        split_ifs <;> linarith [hδ.1, hδ.2], by
        simp only [ρ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hr3]
        norm_num⟩, fun i hi => by
        simp only [ρ, if_neg hi, if_neg fun h : i = w => hi (h ▸ hwr)]
        ring⟩
    let σ : ℝ → T.complex.stdRealization := fun δ =>
      if hδ : δ ∈ Icc (0 : ℝ) 1 then ⟨ρ r δ, hρ δ hδ⟩ else p
    have hσc : ContinuousWithinAt σ (Icc 0 1) 0 :=
      (IsInducing.subtypeVal.continuousOn_iff.mpr
        ((by fun_prop : Continuous (ρ r)).continuousOn.congr
        fun δ hδ => by simp only [σ, dif_pos hδ, Function.comp_apply])) 0 (by norm_num)
    have hσ0 : σ 0 = p := by
      refine Subtype.ext (funext fun i => ?_)
      rw [AbstractSimplicialComplex.vertex_apply]
      simp [σ, ρ]
    have hnear : ∀ᶠ δ in 𝓝[Icc (0 : ℝ) 1] 0, σ δ ∈ χ.source ∧ χ (σ δ) ∈ Metric.ball (χ p) ε := by
      refine hσc.eventually
        (show ∀ᶠ y in 𝓝 (σ 0), y ∈ χ.source ∧ χ y ∈ Metric.ball (χ p) ε from ?_)
      rw [hσ0]
      exact Filter.Eventually.and (χ.open_source.mem_nhds hχ)
        ((χ.continuousAt hχ).eventually (Metric.ball_mem_nhds _ hε))
    obtain ⟨η, hη, hη'⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    set δ := min (η / 2) 1
    have hδ0 : 0 < δ := lt_min (by linarith) one_pos
    have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ0.le, min_le_right _ _⟩
    obtain ⟨hsrc, hin⟩ := hη' ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (by linarith), hδ⟩
    obtain ⟨v, hvr, hvw⟩ : ∃ v ∈ r, v ≠ w :=
      Finset.exists_mem_ne (by omega) w
    have hpos : ∀ i ∈ r, (σ δ : Fin T.numVertices → ℝ) i ≠ 0 := by
      intro i hi
      simp only [σ, dif_pos hδ, ρ, if_pos hi]
      split_ifs <;> linarith [min_le_right (η / 2) 1]
    have hne : χ (σ δ) ≠ χ p := fun h => by
      have h' := congrFun (congrArg Subtype.val (χ.injOn hsrc hχ h)) v
      rw [AbstractSimplicialComplex.vertex_apply, if_neg hvw] at h'
      exact hpos v hvr h'
    obtain ⟨hy, hyp, -⟩ := hBy _ ⟨hin, hne⟩
    refine ⟨_, ⟨hin, hne⟩, ?_⟩
    obtain ⟨hr', hr'3, -, hmem', -⟩ := htri _ hy hyp
    rw [χ.left_inv hsrc] at hr' hr'3 hmem'
    show F (tri (χ.symm (χ (σ δ)))) = F r
    rw [χ.left_inv hsrc, ← Finset.eq_of_subset_of_card_le (fun i hi => hmem' i (hpos i hi))
      (le_of_eq (hr'3.trans hr3.symm))]
  obtain ⟨z, hz, hzs⟩ := hpt s hs hs3 hws
  obtain ⟨z', hz', hzt⟩ := hpt t ht ht3 hwt
  rw [← hzs, ← hzt]
  exact hpre.constant hcont hz hz'

end TriangulationB
