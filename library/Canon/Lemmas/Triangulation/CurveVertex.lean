/-
The two edges at a vertex of a triangulated curve.
-/
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# The vertices of a triangulated curve

If the realisation of a finite complex is a one-dimensional manifold, each vertex lies on exactly
two edges and no other simplices; the coordinate along these edges is a chart.

Route: near the vertex the rays to the points of its link run to both sides of it in a chart of the
line, and on each side there is only one.

## Main results

* `AbstractSimplicialComplex.exists_neighbours`: the two edges.
* `AbstractSimplicialComplex.exists_edgeChart`: the chart.
-/

open Set Filter Topology

noncomputable section

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι}

/-- A point of the link of the vertex `v`: a point that spans with `v` a segment of the complex. -/
def IsLinkPoint (K : AbstractSimplicialComplex ι) (v : ι) (q : ι → ℝ) : Prop :=
  q v = 0 ∧ ∃ s ∈ K.faces, v ∈ s ∧ q ∈ closedFace s

open Classical in
/-- The segment from a vertex to a point of its link. -/
theorem IsLinkPoint.ray_mem {v : ι} {q : ι → ℝ} (hq : K.IsLinkPoint v q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • Pi.single v (1 : ℝ) + t • q ∈ K.stdRealization := by
  obtain ⟨-, s, hs, hv, hqs⟩ := hq
  exact closedFace_subset_realization K hs (convex_closedFace s (single_mem_closedFace hv) hqs
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _))

/-- Near a vertex all coordinates but its own are small. -/
theorem abs_apply_le {x : K.stdRealization} {v i : ι} (hi : i ≠ v) :
    |(x : ι → ℝ) i| ≤ 1 - (x : ι → ℝ) v := by
  classical
  have hx := K.realization_subset_stdSimplex x.2
  rw [abs_of_nonneg (hx.1 i)]
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := (x : ι → ℝ)) (Finset.subset_univ {i, v})
    fun j _ _ => hx.1 j
  rw [hx.2, Finset.sum_pair hi] at this
  linarith

/-- The points with `v`-th coordinate near one are near the vertex `v`. -/
theorem exists_forall_lt_mem {v : ι} {U : Set K.stdRealization} (hU : U ∈ 𝓝 (K.vertex v)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x : K.stdRealization, 1 - δ < (x : ι → ℝ) v → x ∈ U := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min (ε / 2) (1 / 2), ⟨by positivity, by
    linarith [min_le_right (ε / 2) ((1 : ℝ) / 2)]⟩, fun x hx => hball ?_⟩
  have hx1 : 1 - (x : ι → ℝ) v < ε / 2 := by linarith [min_le_left (ε / 2) ((1 : ℝ) / 2)]
  have h0 := K.realization_subset_stdSimplex x.2
  rw [Metric.mem_ball, Subtype.dist_eq]
  refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith : (0 : ℝ) ≤ ε / 2)).2 fun i => ?_)
    (by linarith)
  rw [vertex_apply, Real.dist_eq]
  split_ifs with h
  · subst h
    rw [abs_sub_comm, abs_of_nonneg]
    · exact hx1.le
    · have := Finset.single_le_sum (f := (x : ι → ℝ)) (fun j _ => h0.1 j) (Finset.mem_univ i)
      rw [h0.2] at this
      linarith
  · rw [sub_zero]
    exact (abs_apply_le h).trans hx1.le

/-- **The two edges at a vertex of a triangulated curve.** If the realisation is a one-dimensional
manifold, each vertex lies on two edges and no other simplices. -/
theorem exists_neighbours
    (hK : ∀ x : K.stdRealization, ∃ e : OpenPartialHomeomorph K.stdRealization ℝ, x ∈ e.source)
    (v : ι) :
    ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
      (∀ s ∈ K.faces, v ∈ s → (∀ i ∈ s, i = v ∨ i = a) ∨ ∀ i ∈ s, i = v ∨ i = b) ∧
      (∃ s ∈ K.faces, v ∈ s ∧ a ∈ s) ∧ ∃ s ∈ K.faces, v ∈ s ∧ b ∈ s := by
  classical
  obtain ⟨e, he⟩ := hK (K.vertex v)
  obtain ⟨δ, ⟨hδ, hδ1⟩, hU⟩ := exists_forall_lt_mem (e.open_source.mem_nhds he)
  set c := e (K.vertex v) with hc
  have : Nonempty K.stdRealization := ⟨K.vertex v⟩
  -- the rays in the chart
  have hray : ∀ q, K.IsLinkPoint v q → ∀ t : ℝ, ∃ x : K.stdRealization, t ∈ Icc (0 : ℝ) 1 →
      (x : ι → ℝ) = (1 - t) • Pi.single v (1 : ℝ) + t • q := fun q hq t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact ⟨⟨_, hq.ray_mem ht⟩, fun _ => rfl⟩
    · exact ⟨K.vertex v, fun h => absurd h ht⟩
  choose! r hr using hray
  have hrv : ∀ q, K.IsLinkPoint v q → ∀ t ∈ Icc (0 : ℝ) 1, (r q t : ι → ℝ) v = 1 - t :=
    fun q hq t ht => by simp [hr q hq t ht, hq.1]
  have hr0 : ∀ q, K.IsLinkPoint v q → r q 0 = K.vertex v := fun q hq => Subtype.ext (by
    rw [hr q hq 0 ⟨le_rfl, zero_le_one⟩, coe_vertex]; simp)
  have hmem : ∀ q, K.IsLinkPoint v q → ∀ t ∈ Icc (0 : ℝ) (δ / 2), r q t ∈ e.source :=
    fun q hq t ht => hU _ (by
      rw [hrv q hq t ⟨ht.1, ht.2.trans (by linarith)⟩]
      linarith [ht.2])
  have hsub : Icc (0 : ℝ) (δ / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by linarith)
  have hcont : ∀ q, K.IsLinkPoint v q → ContinuousOn (fun t => e (r q t)) (Icc 0 (δ / 2)) := by
    intro q hq
    refine e.continuousOn.comp (IsInducing.subtypeVal.continuousOn_iff.2 ?_) (hmem q hq)
    have h : Continuous fun t : ℝ => (1 - t) • (Pi.single v 1 : ι → ℝ) + t • q := by fun_prop
    exact h.continuousOn.congr fun t ht => hr q hq t (hsub ht)
  have hinj : ∀ q, K.IsLinkPoint v q → ∀ q', K.IsLinkPoint v q' → ∀ t ∈ Icc (0 : ℝ) (δ / 2),
      ∀ t' ∈ Icc (0 : ℝ) (δ / 2), e (r q t) = e (r q' t') → t = t' ∧ (t ≠ 0 → q = q') := by
    intro q hq q' hq' t ht t' ht' h
    have h1 := e.injOn (hmem q hq t ht) (hmem q' hq' t' ht') h
    have h2 : 1 - t = 1 - t' := by
      rw [← hrv q hq t (hsub ht), ← hrv q' hq' t' (hsub ht'), h1]
    have h3 : t = t' := by linarith
    subst h3
    refine ⟨rfl, fun h0 => ?_⟩
    have h4 := congrArg Subtype.val h1
    rw [hr q hq t (hsub ht), hr q' hq' t (hsub ht)] at h4
    exact smul_right_injective _ h0 (add_left_cancel h4)
  have h0δ : (0 : ℝ) ≤ δ / 2 := by linarith
  have hmono : ∀ q, K.IsLinkPoint v q → StrictMonoOn (fun t => e (r q t)) (Icc 0 (δ / 2)) ∨
      StrictAntiOn (fun t => e (r q t)) (Icc 0 (δ / 2)) := fun q hq =>
    (hcont q hq).strictMonoOn_of_injOn_Icc' h0δ fun t ht t' ht' h =>
      (hinj q hq q hq t ht t' ht' h).1
  -- on each side there is at most one ray
  have hup : ∀ q, K.IsLinkPoint v q → ∀ q', K.IsLinkPoint v q' →
      c < e (r q (δ / 2)) → c < e (r q' (δ / 2)) → q = q' := by
    intro q hq q' hq' h h'
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h0δ (hcont q hq)
      (show min (e (r q (δ / 2))) (e (r q' (δ / 2))) ∈ Icc (e (r q 0)) (e (r q (δ / 2))) from
        ⟨by rw [hr0 q hq]; exact (lt_min h h').le, min_le_left _ _⟩)
    obtain ⟨t', ht', hte'⟩ := intermediate_value_Icc h0δ (hcont q' hq')
      (show min (e (r q (δ / 2))) (e (r q' (δ / 2))) ∈ Icc (e (r q' 0)) (e (r q' (δ / 2))) from
        ⟨by rw [hr0 q' hq']; exact (lt_min h h').le, min_le_right _ _⟩)
    refine (hinj q hq q' hq' t ht t' ht' (hte.trans hte'.symm)).2 fun h0 => ?_
    subst h0
    simp only [hr0 q hq] at hte
    exact (lt_min h h').ne hte
  have hdown : ∀ q, K.IsLinkPoint v q → ∀ q', K.IsLinkPoint v q' →
      e (r q (δ / 2)) < c → e (r q' (δ / 2)) < c → q = q' := by
    intro q hq q' hq' h h'
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' h0δ (hcont q hq)
      (show max (e (r q (δ / 2))) (e (r q' (δ / 2))) ∈ Icc (e (r q (δ / 2))) (e (r q 0)) from
        ⟨le_max_left _ _, by rw [hr0 q hq]; exact (max_lt h h').le⟩)
    obtain ⟨t', ht', hte'⟩ := intermediate_value_Icc' h0δ (hcont q' hq')
      (show max (e (r q (δ / 2))) (e (r q' (δ / 2))) ∈ Icc (e (r q' (δ / 2))) (e (r q' 0)) from
        ⟨le_max_right _ _, by rw [hr0 q' hq']; exact (max_lt h h').le⟩)
    refine (hinj q hq q' hq' t ht t' ht' (hte.trans hte'.symm)).2 fun h0 => ?_
    subst h0
    simp only [hr0 q hq] at hte
    exact (max_lt h h').ne hte.symm
  -- the points near the vertex lie on rays
  have hnear : ∀ᶠ u in 𝓝 c, u ≠ c → ∃ q, K.IsLinkPoint v q ∧ ∃ t ∈ Ioc (0 : ℝ) (δ / 2),
      e (r q t) = u := by
    have h1 : ∀ᶠ u in 𝓝 c, 1 - δ / 2 < (e.symm u : ι → ℝ) v := by
      refine (((continuous_apply v).comp continuous_subtype_val).continuousAt.comp
        (e.continuousAt_symm (e.map_source he))).eventually (lt_mem_nhds ?_)
      show 1 - δ / 2 < (e.symm c : ι → ℝ) v
      rw [hc, e.left_inv he, vertex_apply, if_pos rfl]
      linarith
    filter_upwards [h1, e.open_target.mem_nhds (e.map_source he)] with u hu hut huc
    set y := e.symm u
    have hey : e y = u := e.right_inv hut
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    have hvs : v ∈ s := mem_of_mem_closedFace_of_ne_zero hys (by linarith)
    have hle : (y : ι → ℝ) v ≤ 1 := by
      have := Finset.single_le_sum (f := (y : ι → ℝ)) (fun j _ => hys.1.1 j) (Finset.mem_univ v)
      rwa [hys.1.2] at this
    have hlt : (y : ι → ℝ) v < 1 := hle.lt_of_ne fun h => huc (by
      rw [← hey, hc]
      refine congrArg e (Subtype.ext (funext fun i => ?_))
      rw [vertex_apply]
      split_ifs with hi
      · rw [hi, h]
      · exact abs_nonpos_iff.1 ((abs_apply_le hi).trans (by rw [h, sub_self])))
    set t := 1 - (y : ι → ℝ) v with ht
    have ht0 : 0 < t := sub_pos.2 hlt
    set q : ι → ℝ := t⁻¹ • ((y : ι → ℝ) - (y : ι → ℝ) v • Pi.single v (1 : ℝ)) with hq
    have hql : K.IsLinkPoint v q := by
      refine ⟨by simp [hq], s, hs, hvs, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
      · by_cases hi : i = v
        · subst hi; simp [hq]
        · have := hys.1.1 i
          simp only [hq, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hi, smul_eq_mul, mul_zero,
            sub_zero]
          positivity
      · simp only [hq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hys.1.2, Finset.sum_pi_single', Finset.mem_univ, if_true, mul_one]
        exact inv_mul_cancel₀ ht0.ne'
      · have hi' : i ≠ v := fun h => hi (h ▸ hvs)
        simp [hq, hys.2 i hi, hi']
    have htI : t ∈ Ioc (0 : ℝ) (δ / 2) := ⟨ht0, by linarith⟩
    refine ⟨q, hql, t, htI, ?_⟩
    rw [← hey]
    refine congrArg e (Subtype.ext ?_)
    rw [hr q hql t ⟨ht0.le, htI.2.trans (by linarith)⟩, hq, smul_smul, mul_inv_cancel₀ ht0.ne',
      one_smul, ht]
    simp
  have hex : ∀ {P : ℝ → Prop}, (∃ᶠ u in 𝓝 c, P u ∧ u ≠ c) → ∃ u, P u ∧ ∃ q, K.IsLinkPoint v q ∧
      ∃ t ∈ Ioc (0 : ℝ) (δ / 2), e (r q t) = u := fun h => by
    obtain ⟨u, ⟨hu, hne⟩, hq⟩ := (h.and_eventually hnear).exists
    exact ⟨u, hu, hq hne⟩
  obtain ⟨u, hu, q₁, hq₁, t₁, ht₁, hut₁⟩ := hex (P := (c < ·))
    (((frequently_gt_nhds c).mono fun u hu => ⟨hu, ne_of_gt hu⟩))
  obtain ⟨w, hw, q₂, hq₂, t₂, ht₂, hut₂⟩ := hex (P := (· < c))
    (((frequently_lt_nhds c).mono fun u hu => ⟨hu, ne_of_lt hu⟩))
  have hz : (0 : ℝ) ∈ Icc 0 (δ / 2) := ⟨le_rfl, h0δ⟩
  have hd : δ / 2 ∈ Icc (0 : ℝ) (δ / 2) := ⟨h0δ, le_rfl⟩
  have hd0 : (0 : ℝ) < δ / 2 := by linarith
  have hside : ∀ q, K.IsLinkPoint v q → c < e (r q (δ / 2)) ∨ e (r q (δ / 2)) < c := fun q hq => by
    rw [hc, ← hr0 q hq]
    exact (hmono q hq).imp (fun h => h hz hd hd0) fun h => h hz hd hd0
  have h₁ : c < e (r q₁ (δ / 2)) := (hside q₁ hq₁).resolve_right fun h => by
    rcases hmono q₁ hq₁ with hm | hm
    · have := hm hz hd hd0
      simp only [hr0 q₁ hq₁] at this
      exact lt_asymm h this
    · have := hm hz ⟨ht₁.1.le, ht₁.2⟩ ht₁.1
      simp only [hr0 q₁ hq₁, hut₁] at this
      exact lt_asymm hu this
  have h₂ : e (r q₂ (δ / 2)) < c := (hside q₂ hq₂).resolve_left fun h => by
    rcases hmono q₂ hq₂ with hm | hm
    · have := hm hz ⟨ht₂.1.le, ht₂.2⟩ ht₂.1
      simp only [hr0 q₂ hq₂, hut₂] at this
      exact lt_asymm hw this
    · have := hm hz hd hd0
      simp only [hr0 q₂ hq₂] at this
      exact lt_asymm h this
  have hall : ∀ q, K.IsLinkPoint v q → q = q₁ ∨ q = q₂ := fun q hq =>
    (hside q hq).imp (fun h => hup q hq q₁ hq₁ h h₁) fun h => hdown q hq q₂ hq₂ h h₂
  -- in one simplex there is only one point of the link
  have hone : ∀ s ∈ K.faces, v ∈ s → ∀ q ∈ closedFace s, ∀ q' ∈ closedFace s, q v = 0 → q' v = 0 →
      q = q' := by
    intro s hs hv q hq q' hq' h0 h0'
    by_contra hne
    have hm := hall ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • q') ⟨by simp [h0, h0'], s, hs, hv,
      convex_closedFace s hq hq' (by norm_num) (by norm_num) (by norm_num)⟩
    have key : ∀ p p' : ι → ℝ, (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • p' = p → p = p' := fun p p' h =>
      funext fun i => by
        have := congrFun h i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linarith
    have h1 := hall q ⟨h0, s, hs, hv, hq⟩
    have h2 := hall q' ⟨h0', s, hs, hv, hq'⟩
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hne rfl
    · rcases hm with hm | hm
      · exact hne (key _ _ hm)
      · exact hne (key _ _ ((add_comm _ _).trans hm)).symm
    · rcases hm with hm | hm
      · exact hne (key _ _ ((add_comm _ _).trans hm)).symm
      · exact hne (key _ _ hm)
    · exact hne rfl
  have hvert : ∀ q, K.IsLinkPoint v q → ∃ a, a ≠ v ∧ q = Pi.single a (1 : ℝ) ∧
      ∃ s ∈ K.faces, v ∈ s ∧ a ∈ s := by
    rintro q ⟨h0, s, hs, hv, hqs⟩
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hqs.1.2.trans_ne one_ne_zero)
    have hav : a ≠ v := fun h => ha (h ▸ h0)
    have has := mem_of_mem_closedFace_of_ne_zero hqs ha
    exact ⟨a, hav, hone s hs hv q hqs _ (single_mem_closedFace has) h0
      (Pi.single_eq_of_ne hav.symm 1), s, hs, hv, has⟩
  obtain ⟨a, hav, hqa, hsa⟩ := hvert q₁ hq₁
  obtain ⟨b, hbv, hqb, hsb⟩ := hvert q₂ hq₂
  have hsing : ∀ {i j : ι}, (Pi.single i 1 : ι → ℝ) = Pi.single j 1 → i = j := fun {i j} h => by
    have := congrFun h i
    rw [Pi.single_eq_same, Pi.single_apply] at this
    by_contra hij
    simp [hij] at this
  refine ⟨a, b, hav, hbv, fun hab => ?_, fun s hs hv => ?_, hsa, hsb⟩
  · subst hab
    rw [hqa.trans hqb.symm] at h₁
    exact lt_asymm h₁ h₂
  · by_cases h : ∀ i ∈ s, i = v
    · exact Or.inl fun i hi => Or.inl (h i hi)
    · push Not at h
      obtain ⟨i, hi, hiv⟩ := h
      have hji : ∀ j ∈ s, j = v ∨ j = i := fun j hj => or_iff_not_imp_left.2 fun hjv =>
        hsing (hone s hs hv _ (single_mem_closedFace hj) _ (single_mem_closedFace hi)
          (Pi.single_eq_of_ne (Ne.symm hjv) 1) (Pi.single_eq_of_ne hiv.symm 1))
      rcases hall _ ⟨Pi.single_eq_of_ne hiv.symm 1, s, hs, hv, single_mem_closedFace hi⟩ with h | h
      · rw [hsing (h.trans hqa)] at hji
        exact Or.inl hji
      · rw [hsing (h.trans hqb)] at hji
        exact Or.inr hji

open Classical in
/-- The point at distance `|t| ≤ 1` from the vertex `v` on its edge to `b` or, for negative `t`, on
that to `a`. -/
private def edgePt (v a b : ι) (t : ℝ) : ι → ℝ :=
  (1 - |t|) • Pi.single v 1 + max t 0 • Pi.single b 1 + max (-t) 0 • Pi.single a 1

/-- **The chart along the edges at a vertex of a triangulated curve.** -/
theorem exists_edgeChart
    (hK : ∀ x : K.stdRealization, ∃ e : OpenPartialHomeomorph K.stdRealization ℝ, x ∈ e.source)
    (v : ι) :
    ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
      (∀ s ∈ K.faces, v ∈ s → (∀ i ∈ s, i = v ∨ i = a) ∨ ∀ i ∈ s, i = v ∨ i = b) ∧
      ∃ c : OpenPartialHomeomorph K.stdRealization ℝ, c.source = K.openStarB v ∧
        ∀ x : K.stdRealization, c x = (x : ι → ℝ) b - (x : ι → ℝ) a := by
  classical
  obtain ⟨a, b, hav, hbv, hab, hs, ⟨sa, hsa, hva, haa⟩, sb, hsb, hvb, hbb⟩ := exists_neighbours hK v
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, edgePt v a b t ∈ K.stdRealization := by
    intro t ht
    have h1 : (0 : ℝ) ≤ 1 - |t| := sub_nonneg.2 (abs_le.2 ht)
    rcases le_total 0 t with h | h
    · refine closedFace_subset_realization K hsb ?_
      rw [edgePt, max_eq_left h, max_eq_right (by linarith), zero_smul, add_zero, abs_of_nonneg h]
      exact convex_closedFace sb (single_mem_closedFace hvb) (single_mem_closedFace hbb)
        (by linarith [ht.2]) h (by ring)
    · refine closedFace_subset_realization K hsa ?_
      rw [edgePt, max_eq_right h, max_eq_left (by linarith), zero_smul, add_zero, abs_of_nonpos h,
        sub_neg_eq_add]
      exact convex_closedFace sa (single_mem_closedFace hva) (single_mem_closedFace haa)
        (by linarith [ht.1]) (by linarith) (by ring)
  have hpt : ∀ x ∈ K.openStarB v, edgePt v a b ((x : ι → ℝ) b - (x : ι → ℝ) a) = x := by
    intro x hx
    obtain ⟨s, hsf, hxs⟩ := mem_iUnion₂.1 x.2
    have hv : v ∈ s := mem_of_mem_closedFace_of_ne_zero hxs (ne_of_gt hx)
    have key : ∀ c, c ≠ v → (∀ i ∈ s, i = v ∨ i = c) →
        (x : ι → ℝ) = (1 - (x : ι → ℝ) c) • Pi.single v 1 + (x : ι → ℝ) c • Pi.single c 1 := by
      intro c hc h
      have hsum : (x : ι → ℝ) v + (x : ι → ℝ) c = 1 := by
        rw [← hxs.1.2, ← Finset.sum_pair hc.symm]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hxs.2 i fun his => hi ?_
        simpa using h i his
      funext i
      by_cases hiv : i = v
      · subst hiv
        simp [hc.symm]
        linarith
      · by_cases hic : i = c
        · subst hic
          simp [hc]
        · have : (x : ι → ℝ) i = 0 := hxs.2 i fun his => (h i his).elim hiv hic
          simp [this, hiv, hic]
    rcases hs s hsf hv with h | h
    · have hb0 : (x : ι → ℝ) b = 0 := hxs.2 b fun hb => (h b hb).elim hbv hab.symm
      have ha0 := hxs.1.1 a
      rw [hb0, zero_sub, edgePt, abs_neg, abs_of_nonneg ha0, max_eq_right (by linarith), neg_neg,
        max_eq_left ha0, zero_smul, add_zero]
      exact (key a hav h).symm
    · have ha0 : (x : ι → ℝ) a = 0 := hxs.2 a fun ha => (h a ha).elim hav hab
      have hb0 := hxs.1.1 b
      rw [ha0, sub_zero, edgePt, abs_of_nonneg hb0, max_eq_left hb0, max_eq_right (by linarith),
        zero_smul, add_zero]
      exact (key b hbv h).symm
  have hcont : Continuous fun t : ℝ => edgePt v a b t := by
    unfold edgePt
    fun_prop
  have hclamp : ∀ t : ℝ, max (-1) (min t 1) ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hclamp' : ∀ t ∈ Ioo (-1 : ℝ) 1, max (-1) (min t 1) = t := fun t ht => by
    rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
  have hv0 : ∀ t, edgePt v a b t v = 1 - |t| := fun t => by simp [edgePt, hav.symm, hbv.symm]
  refine ⟨a, b, hav, hbv, hab, hs,
    { toFun := fun x => (x : ι → ℝ) b - (x : ι → ℝ) a
      invFun := fun t => ⟨edgePt v a b (max (-1) (min t 1)), hmem _ (hclamp t)⟩
      source := K.openStarB v
      target := Ioo (-1) 1
      map_source' := fun x hx => ?_
      map_target' := fun t ht => ?_
      left_inv' := fun x hx => ?_
      right_inv' := fun t ht => ?_
      open_source := K.isOpen_openStar v
      open_target := isOpen_Ioo
      continuousOn_toFun := (((continuous_apply b).comp continuous_subtype_val).sub
        ((continuous_apply a).comp continuous_subtype_val)).continuousOn
      continuousOn_invFun := ((hcont.comp (by fun_prop)).subtype_mk _).continuousOn }, rfl,
    fun x => rfl⟩
  · have h := hv0 ((x : ι → ℝ) b - (x : ι → ℝ) a)
    rw [hpt x hx] at h
    have hx' : 0 < (x : ι → ℝ) v := hx
    exact abs_lt.1 (by linarith)
  · show 0 < edgePt v a b _ v
    rw [hv0, hclamp' t ht]
    exact sub_pos.2 (abs_lt.2 ht)
  · have h := hv0 ((x : ι → ℝ) b - (x : ι → ℝ) a)
    rw [hpt x hx] at h
    have hx' : 0 < (x : ι → ℝ) v := hx
    refine Subtype.ext ?_
    show edgePt v a b _ = _
    rw [hclamp' _ (abs_lt.1 (by linarith)), hpt x hx]
  · show edgePt v a b _ b - edgePt v a b _ a = t
    rw [hclamp' t ht]
    simp only [edgePt, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Pi.single_eq_of_ne hbv, Pi.single_eq_of_ne hav, Pi.single_eq_of_ne hab,
      Pi.single_eq_of_ne hab.symm, mul_zero, zero_add, add_zero]
    rcases le_total 0 t with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

end AbstractSimplicialComplex
