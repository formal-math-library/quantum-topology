import Canon.Lemmas.PL.SimplexSign

/-!
# A piecewise-linear manifold with oriented simplices is orientable

An orientation of the simplices of a piecewise-linear manifold, `PL.IsSimplexOrientation`, gives
signs to its charts, and so the manifold is orientable in the atlas form `PL.IsOrientableB`.
Together with `PL.IsOrientableB.exists_isSimplexOrientation` the two notions of orientability
agree (`PL.isOrientable_iff_exists_isSimplexOrientation`).

In a convex open part of a chart, the product of the sign of an ordered simplex with the sign of
the determinant of its frame is the same for all simplices
(`PL.IsSimplexOrientation.mul_unitSign_eq`): it does not change when a vertex is moved, through
a third simplex on the other side of the opposite facet, and any two simplices are joined by
replacing the vertices one after the other by points in general position.  This common value
near a point is the sign of the chart there (`PL.chartSign`).  A coordinate change is near a
point a selection among finitely many affine maps; on a small simplex it is one of them, and the
same simplex seen in the two charts shows that the determinant of this affine map has the product
of the two signs.

## Main statements

* `PL.IsSimplexOrientation.mul_unitSign_eq`: the simplices in a convex open part of a chart are
  oriented alike.
* `PL.IsSimplexOrientation.isOrientable`: oriented simplices give an orientation.
* `PL.isOrientable_iff_exists_isSimplexOrientation`: the two notions agree.
-/

open Set Filter Topology Module
open scoped Manifold

namespace PL

section Moves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  {o : OpenPartialHomeomorph M H → (Fin (finrank ℝ E + 1) → E) → ℤˣ}

/-- A nonempty open set is not contained in the union of two proper affine subspaces. -/
theorem exists_mem_notMem_affineSubspace {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    {S₁ S₂ : AffineSubspace ℝ E} (h₁ : S₁ ≠ ⊤) (h₂ : S₂ ≠ ⊤) : ∃ z ∈ U, z ∉ S₁ ∧ z ∉ S₂ := by
  have hint : ∀ S : AffineSubspace ℝ E, S ≠ ⊤ → interior (S : Set E) = ∅ := by
    intro S hS
    by_contra hne'
    have h := (interior_convexHull_nonempty_iff_affineSpan_eq_top (s := (S : Set E))).1 (by
      rw [S.convex.convexHull_eq]
      exact nonempty_iff_ne_empty.2 hne')
    rw [AffineSubspace.affineSpan_coe] at h
    exact hS h
  by_contra hcon
  have hsub : U ⊆ (S₁ : Set E) ∪ S₂ := fun z hz => by
    by_cases hz1 : z ∈ S₁
    · exact Or.inl hz1
    · exact Or.inr (by_contra fun hz2 => hcon ⟨z, hz, hz1, hz2⟩)
  have h := interior_maximal hsub hU
  rw [interior_union_isClosed_of_interior_empty (AffineSubspace.closed_of_finiteDimensional S₁)
    (hint S₂ h₂), hint S₁ h₁] at h
  exact hne.ne_empty (subset_empty_iff.1 h)

/-- The product of the sign of an ordered simplex with the sign of the determinant of its frame
does not change when the vertices are permuted. -/
theorem IsSimplexOrientation.mul_unitSign_comp_perm (ho : IsSimplexOrientation I M o)
    {e : OpenPartialHomeomorph M H} (he : e ∈ (plGroupoid I).maximalAtlas M)
    {v : Fin (finrank ℝ E + 1) → E} (hv : AffineIndependent ℝ v)
    (hve : convexHull ℝ (range v) ⊆ I '' e.target) (π : Equiv.Perm (Fin (finrank ℝ E + 1))) :
    o e (v ∘ π) * unitSign ((finBasis ℝ E).det (simplexFrame (v ∘ π))) =
      o e v * unitSign ((finBasis ℝ E).det (simplexFrame v)) := by
  have hD := (det_simplexFrame_ne_zero_iff (finBasis ℝ E) v).2 hv
  rw [ho.1 e he v hv hve π, det_simplexFrame_comp_perm, unitSign_units_smul _ hD,
    mul_mul_mul_comm, Int.units_mul_self, one_mul]

/-- Two simplices in a convex open part of a chart with the same first facet: the products of
their signs with the signs of the determinants of their frames agree. -/
theorem IsSimplexOrientation.mul_unitSign_eq_of_castSucc (ho : IsSimplexOrientation I M o)
    {e : OpenPartialHomeomorph M H} (he : e ∈ (plGroupoid I).maximalAtlas M) {U : Set E}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hUe : U ⊆ I '' e.target)
    {v w : Fin (finrank ℝ E + 1) → E} (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (hvU : range v ⊆ U) (hwU : range w ⊆ U)
    (hvw : ∀ i : Fin (finrank ℝ E), v i.castSucc = w i.castSucc) :
    o e v * unitSign ((finBasis ℝ E).det (simplexFrame v)) =
      o e w * unitSign ((finBasis ℝ E).det (simplexFrame w)) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos
  · have hsub : Subsingleton E := finrank_zero_iff.1 h0
    have hvw' : v = w := funext fun i => Subsingleton.elim _ _
    rw [hvw']
  have hDv := (det_simplexFrame_ne_zero_iff (finBasis ℝ E) v).2 hv
  have hDw := (det_simplexFrame_ne_zero_iff (finBasis ℝ E) w).2 hw
  have hve : convexHull ℝ (range v) ⊆ I '' e.target := (convexHull_min hvU hUc).trans hUe
  have hwe : convexHull ℝ (range w) ⊆ I '' e.target := (convexHull_min hwU hUc).trans hUe
  rcases lt_or_gt_of_ne (mul_ne_zero hDv hDw) with hneg | hpos'
  · rw [ho.2.2 e he v w hv hw hve hwe hvw
      ((sOppSide_last_iff_det_simplexFrame_mul_neg _ hv hw hvw).2 hneg),
      unitSign_eq_neg_of_mul_neg hneg, neg_mul_neg]
  · -- a third simplex on the other side of the common facet
    have hcont : Continuous fun δ : ℝ =>
        v 0 + δ • (v 0 - v (Fin.last (finrank ℝ E))) := by fun_prop
    have hmem : ∀ᶠ δ in 𝓝 (0 : ℝ), v 0 + δ • (v 0 - v (Fin.last (finrank ℝ E))) ∈ U :=
      hcont.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hvU ⟨0, rfl⟩))
    obtain ⟨δ, hδU, hδ⟩ := ((hmem.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
    have hδ' : (0 : ℝ) < δ := hδ
    have hDu := det_simplexFrame_update_last_reflect (finBasis ℝ E) hpos v δ
    have hu : AffineIndependent ℝ (Function.update v (Fin.last (finrank ℝ E))
        (v 0 + δ • (v 0 - v (Fin.last (finrank ℝ E))))) := by
      rw [← det_simplexFrame_ne_zero_iff (finBasis ℝ E), hDu]
      exact mul_ne_zero (neg_ne_zero.2 hδ'.ne') hDv
    have huU : range (Function.update v (Fin.last (finrank ℝ E))
        (v 0 + δ • (v 0 - v (Fin.last (finrank ℝ E))))) ⊆ U := by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = Fin.last (finrank ℝ E)
      · rw [hi, Function.update_self]
        exact hδU
      · rw [Function.update_of_ne hi]
        exact hvU ⟨i, rfl⟩
    have hue := (convexHull_min huU hUc).trans hUe
    have hvu : ∀ i : Fin (finrank ℝ E), v i.castSucc =
        Function.update v (Fin.last (finrank ℝ E))
          (v 0 + δ • (v 0 - v (Fin.last (finrank ℝ E)))) i.castSucc := fun i => by
      rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
    have hwu : ∀ i : Fin (finrank ℝ E), w i.castSucc =
        Function.update v (Fin.last (finrank ℝ E))
          (v 0 + δ • (v 0 - v (Fin.last (finrank ℝ E)))) i.castSucc := fun i => by
      rw [← hvw i]
      exact hvu i
    have h1 := ho.2.2 e he v _ hv hu hve hue hvu
      ((sOppSide_last_iff_det_simplexFrame_mul_neg _ hv hu hvu).2 (by
        rw [hDu]
        nlinarith [sq_pos_of_ne_zero hDv]))
    have h2 := ho.2.2 e he w _ hw hu hwe hue hwu
      ((sOppSide_last_iff_det_simplexFrame_mul_neg _ hw hu hwu).2 (by
        rw [hDu]
        nlinarith))
    rw [neg_injective (h1.symm.trans h2), unitSign_eq_of_mul_pos' hpos']

/-- Replacing one vertex of a simplex in a convex open part of a chart does not change the
product of its sign with the sign of the determinant of its frame. -/
theorem IsSimplexOrientation.mul_unitSign_update (ho : IsSimplexOrientation I M o)
    {e : OpenPartialHomeomorph M H} (he : e ∈ (plGroupoid I).maximalAtlas M) {U : Set E}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hUe : U ⊆ I '' e.target)
    {v : Fin (finrank ℝ E + 1) → E} (hv : AffineIndependent ℝ v) (hvU : range v ⊆ U)
    (k : Fin (finrank ℝ E + 1)) {z : E} (hzU : z ∈ U)
    (hz : AffineIndependent ℝ (Function.update v k z)) :
    o e (Function.update v k z) *
        unitSign ((finBasis ℝ E).det (simplexFrame (Function.update v k z))) =
      o e v * unitSign ((finBasis ℝ E).det (simplexFrame v)) := by
  have hzU' : range (Function.update v k z) ⊆ U := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = k
    · rw [hi, Function.update_self]
      exact hzU
    · rw [Function.update_of_ne hi]
      exact hvU ⟨i, rfl⟩
  have hve : convexHull ℝ (range v) ⊆ I '' e.target := (convexHull_min hvU hUc).trans hUe
  have hze := (convexHull_min hzU' hUc).trans hUe
  rw [← ho.mul_unitSign_comp_perm he hz hze (Equiv.swap k (Fin.last (finrank ℝ E))),
    ← ho.mul_unitSign_comp_perm he hv hve (Equiv.swap k (Fin.last (finrank ℝ E)))]
  refine ho.mul_unitSign_eq_of_castSucc he hU hUc hUe
    (hz.comp_embedding (Equiv.swap k (Fin.last (finrank ℝ E))).toEmbedding)
    (hv.comp_embedding (Equiv.swap k (Fin.last (finrank ℝ E))).toEmbedding)
    (by rw [EquivLike.range_comp]; exact hzU') (by rw [EquivLike.range_comp]; exact hvU)
    fun i => ?_
  have hne : Equiv.swap k (Fin.last (finrank ℝ E)) i.castSucc ≠ k := fun h => by
    have h' := congrArg (Equiv.swap k (Fin.last (finrank ℝ E))) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
    exact Fin.castSucc_ne_last i h'
  simp only [Function.comp_apply]
  rw [Function.update_of_ne hne]

/-- In a convex open part of a chart, the product of the sign of an ordered simplex with the
sign of the determinant of its frame is the same for all simplices. -/
theorem IsSimplexOrientation.mul_unitSign_eq (ho : IsSimplexOrientation I M o)
    {e : OpenPartialHomeomorph M H} (he : e ∈ (plGroupoid I).maximalAtlas M) {U : Set E}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hUe : U ⊆ I '' e.target)
    {v w : Fin (finrank ℝ E + 1) → E} (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (hvU : range v ⊆ U) (hwU : range w ⊆ U) :
    o e v * unitSign ((finBasis ℝ E).det (simplexFrame v)) =
      o e w * unitSign ((finBasis ℝ E).det (simplexFrame w)) := by
  have key : ∀ k : ℕ, k ≤ finrank ℝ E + 1 → ∀ v w : Fin (finrank ℝ E + 1) → E,
      AffineIndependent ℝ v → AffineIndependent ℝ w → range v ⊆ U → range w ⊆ U →
      (∀ i : Fin (finrank ℝ E + 1), k ≤ i.val → v i = w i) →
      o e v * unitSign ((finBasis ℝ E).det (simplexFrame v)) =
        o e w * unitSign ((finBasis ℝ E).det (simplexFrame w)) := by
    intro k
    induction k with
    | zero =>
      intro _ v w _ _ _ _ h
      have hvw : v = w := funext fun i => h i (Nat.zero_le _)
      rw [hvw]
    | succ k ih =>
      intro hk v w hv hw hvU hwU h
      have hspan : ∀ u : Fin (finrank ℝ E + 1) → E, AffineIndependent ℝ u →
          affineSpan ℝ (u '' {x | x ≠ (⟨k, hk⟩ : Fin (finrank ℝ E + 1))}) ≠ ⊤ := by
        intro u hu htop
        have hnot := hu.notMem_affineSpan_sdiff ⟨k, hk⟩ univ
        rw [show (univ : Set (Fin (finrank ℝ E + 1))) \ {⟨k, hk⟩} = {x | x ≠ ⟨k, hk⟩} from by
          ext x; simp, htop] at hnot
        exact hnot (AffineSubspace.mem_top ℝ E _)
      obtain ⟨z, hzU, hzv, hzw⟩ := exists_mem_notMem_affineSubspace hU ⟨v 0, hvU ⟨0, rfl⟩⟩
        (hspan v hv) (hspan w hw)
      have hv' := affineIndependent_update_of_notMem hv _ hzv
      have hw' := affineIndependent_update_of_notMem hw _ hzw
      have hrange : ∀ u : Fin (finrank ℝ E + 1) → E, range u ⊆ U →
          range (Function.update u (⟨k, hk⟩ : Fin (finrank ℝ E + 1)) z) ⊆ U := by
        rintro u huU _ ⟨i, rfl⟩
        by_cases hi : i = ⟨k, hk⟩
        · rw [hi, Function.update_self]
          exact hzU
        · rw [Function.update_of_ne hi]
          exact huU ⟨i, rfl⟩
      rw [← ho.mul_unitSign_update he hU hUc hUe hv hvU ⟨k, hk⟩ hzU hv',
        ← ho.mul_unitSign_update he hU hUc hUe hw hwU ⟨k, hk⟩ hzU hw']
      refine ih (Nat.le_of_succ_le hk) _ _ hv' hw' (hrange v hvU) (hrange w hwU) fun i hi => ?_
      by_cases hik : i = ⟨k, hk⟩
      · rw [hik, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hik, Function.update_of_ne hik]
        exact h i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun h' => hik (Fin.ext h'.symm)))
  exact key (finrank ℝ E + 1) le_rfl v w hv hw hvU hwU fun i hi => absurd i.2 (not_lt.2 hi)

/-- A nonempty open set contains the vertices of a simplex whose number of vertices is one more
than the dimension. -/
theorem exists_affineIndependent_range_subset {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v : Fin (finrank ℝ E + 1) → E, AffineIndependent ℝ v ∧ range v ⊆ U := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU p hp
  have hC : ∀ i, ‖finBasis ℝ E i‖ ≤ 1 + ∑ j, ‖finBasis ℝ E j‖ := fun i =>
    (Finset.single_le_sum (f := fun j => ‖finBasis ℝ E j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (by linarith)
  have hCpos : 0 < 1 + ∑ j, ‖finBasis ℝ E j‖ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => norm_nonneg _)
  have hc : 0 < ρ / (2 * (1 + ∑ j, ‖finBasis ℝ E j‖)) := by positivity
  refine ⟨Fin.cons p fun i => p + (ρ / (2 * (1 + ∑ j, ‖finBasis ℝ E j‖))) • finBasis ℝ E i,
    ?_, ?_⟩
  · rw [← det_simplexFrame_ne_zero_iff (finBasis ℝ E)]
    have hframe : simplexFrame (Fin.cons p fun i =>
        p + (ρ / (2 * (1 + ∑ j, ‖finBasis ℝ E j‖))) • finBasis ℝ E i) =
        fun i => (ρ / (2 * (1 + ∑ j, ‖finBasis ℝ E j‖))) • finBasis ℝ E i := by
      funext i
      simp [simplexFrame]
    rw [hframe, AlternatingMap.map_smul_univ, Basis.det_self, Finset.prod_const]
    exact smul_ne_zero (pow_ne_zero _ hc.ne') one_ne_zero
  · rintro _ ⟨i, rfl⟩
    refine hball ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa using hρ
    · rw [Fin.cons_succ, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hc.le]
      calc ρ / (2 * (1 + ∑ j, ‖finBasis ℝ E j‖)) * ‖finBasis ℝ E j‖
          ≤ ρ / (2 * (1 + ∑ j, ‖finBasis ℝ E j‖)) * (1 + ∑ j, ‖finBasis ℝ E j‖) :=
            mul_le_mul_of_nonneg_left (hC j) hc.le
        _ = ρ / 2 := by field_simp
        _ < ρ := by linarith

end Moves

section Converse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  {o : OpenPartialHomeomorph M H → (Fin (finrank ℝ E + 1) → E) → ℤˣ}

/-- A continuous map on a nonempty open set that is a selection among finitely many affine maps
agrees with one of them on a nonempty open subset. -/
theorem exists_isOpen_eqOn_of_selection {G : E → E} (A : Finset (E →ᵃ[ℝ] E)) {W : Set E}
    (hW : IsOpen W) (hne : W.Nonempty) (hG : ContinuousOn G W)
    (hsel : ∀ p ∈ W, ∃ a ∈ A, G p = a p) :
    ∃ a ∈ A, ∃ W₀ ⊆ W, IsOpen W₀ ∧ W₀.Nonempty ∧ ∀ p ∈ W₀, G p = a p := by
  classical
  induction A using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨p, hp⟩ := hne
    obtain ⟨a, ha, -⟩ := hsel p hp
    exact absurd ha (Finset.notMem_empty a)
  | insert a A' _ ih =>
    have hopen : IsOpen (W ∩ (fun p => G p - a p) ⁻¹' {0}ᶜ) :=
      (hG.sub a.continuous_of_finiteDimensional.continuousOn).isOpen_inter_preimage hW
        isOpen_compl_singleton
    rcases (W ∩ (fun p => G p - a p) ⁻¹' {0}ᶜ).eq_empty_or_nonempty with hemp | hne'
    · refine ⟨a, Finset.mem_insert_self a A', W, Subset.rfl, hW, hne, fun p hp => ?_⟩
      by_contra hpa
      have hmem : p ∈ W ∩ (fun p => G p - a p) ⁻¹' {0}ᶜ := ⟨hp, fun h0 => hpa (sub_eq_zero.1 h0)⟩
      rw [hemp] at hmem
      exact hmem
    · obtain ⟨a', ha', W₀, hW₀, hW₀open, hW₀ne, hW₀eq⟩ := ih hopen hne'
        (hG.mono inter_subset_left) fun p hp => by
          obtain ⟨c, hc, hGc⟩ := hsel p hp.1
          rcases Finset.mem_insert.1 hc with rfl | hc'
          · exact absurd (sub_eq_zero.2 hGc) hp.2
          · exact ⟨c, hc', hGc⟩
      exact ⟨a', Finset.mem_insert_of_mem ha', W₀, hW₀.trans inter_subset_left, hW₀open, hW₀ne,
        hW₀eq⟩

omit [FiniteDimensional ℝ E] [ChartedSpace H M] in
/-- Around the coordinates of a point of a chart there is a ball whose part in the range of the
model lies in the image of the chart. -/
theorem exists_ball_inter_range_subset (I : ModelWithCorners ℝ E H)
    {e : OpenPartialHomeomorph M H} {x : M} (hx : x ∈ e.source) :
    ∃ r > 0, Metric.ball (I (e x)) r ∩ range I ⊆ I '' e.target :=
  Metric.mem_nhdsWithin_iff.1 (I.image_mem_nhdsWithin (e.open_target.mem_nhds (e.map_source hx)))

omit [FiniteDimensional ℝ E] in
/-- A ball around a point of the range of the model meets the interior of the range. -/
theorem ball_inter_interior_range_nonempty (I : ModelWithCorners ℝ E H) (q : H) {r : ℝ}
    (hr : 0 < r) : (Metric.ball (I q) r ∩ interior (range I)).Nonempty := by
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1
    (I.range_subset_closure_interior (mem_range_self q)) r hr
  exact ⟨b, by rwa [Metric.mem_ball, dist_comm], hb⟩

/-- The sign of a chart at a point, from an orientation of the simplices: the product of the sign
of a small simplex near the point with the sign of the determinant of its frame. -/
noncomputable def chartSign (I : ModelWithCorners ℝ E H)
    (o : OpenPartialHomeomorph M H → (Fin (finrank ℝ E + 1) → E) → ℤˣ)
    (e : OpenPartialHomeomorph M H) (x : M) : ℤˣ :=
  Classical.epsilon fun s : ℤˣ => ∃ r > 0, ∀ v : Fin (finrank ℝ E + 1) → E,
    AffineIndependent ℝ v → range v ⊆ Metric.ball (I (e x)) r ∩ interior (range I) →
    o e v * unitSign ((finBasis ℝ E).det (simplexFrame v)) = s

/-- Every simplex in a small ball around the coordinates of a point, inside the interior of the
range of the model, has the sign of the chart at the point. -/
theorem IsSimplexOrientation.mul_unitSign_eq_chartSign (ho : IsSimplexOrientation I M o)
    {e : OpenPartialHomeomorph M H} (he : e ∈ (plGroupoid I).maximalAtlas M) {x : M}
    {r : ℝ} (hr : 0 < r) (hsub : Metric.ball (I (e x)) r ∩ range I ⊆ I '' e.target)
    {v : Fin (finrank ℝ E + 1) → E} (hv : AffineIndependent ℝ v)
    (hvr : range v ⊆ Metric.ball (I (e x)) r ∩ interior (range I)) :
    o e v * unitSign ((finBasis ℝ E).det (simplexFrame v)) = chartSign I o e x := by
  have hopen : ∀ ρ : ℝ, IsOpen (Metric.ball (I (e x)) ρ ∩ interior (range I)) := fun ρ =>
    Metric.isOpen_ball.inter isOpen_interior
  have hconv : ∀ ρ : ℝ, Convex ℝ (Metric.ball (I (e x)) ρ ∩ interior (range I)) := fun ρ =>
    (convex_ball _ _).inter I.convex_range.interior
  have hUe : Metric.ball (I (e x)) r ∩ interior (range I) ⊆ I '' e.target :=
    (inter_subset_inter_right _ interior_subset).trans hsub
  have hex : ∃ s : ℤˣ, ∃ ρ > 0, ∀ v : Fin (finrank ℝ E + 1) → E,
      AffineIndependent ℝ v → range v ⊆ Metric.ball (I (e x)) ρ ∩ interior (range I) →
      o e v * unitSign ((finBasis ℝ E).det (simplexFrame v)) = s :=
    ⟨_, r, hr, fun w hw hwr => ho.mul_unitSign_eq he (hopen r) (hconv r) hUe hw hv hwr hvr⟩
  obtain ⟨ρ, hρ, hρs⟩ := Classical.epsilon_spec hex
  obtain ⟨w, hw, hwr⟩ := exists_affineIndependent_range_subset (hopen (min r ρ))
    (ball_inter_interior_range_nonempty I (e x) (lt_min hr hρ))
  have hwr1 : range w ⊆ Metric.ball (I (e x)) r ∩ interior (range I) :=
    hwr.trans (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _)))
  have hwr2 : range w ⊆ Metric.ball (I (e x)) ρ ∩ interior (range I) :=
    hwr.trans (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_right _ _)))
  rw [ho.mul_unitSign_eq he (hopen r) (hconv r) hUe hv hw hvr hwr1]
  exact hρs w hw hwr2

/-- The sign of a chart from an orientation of the simplices is locally constant on the domain of
the chart. -/
theorem IsSimplexOrientation.eventually_chartSign_eq (ho : IsSimplexOrientation I M o)
    {e : OpenPartialHomeomorph M H} (he : e ∈ (plGroupoid I).maximalAtlas M) {x : M}
    (hx : x ∈ e.source) : ∀ᶠ y in 𝓝 x, chartSign I o e y = chartSign I o e x := by
  obtain ⟨r, hr, hsub⟩ := exists_ball_inter_range_subset I hx
  have hcont : ContinuousAt (fun y => I (e y)) x :=
    I.continuous.continuousAt.comp (e.continuousAt hx)
  filter_upwards [hcont.eventually_mem (Metric.ball_mem_nhds _ (half_pos hr))] with y hy
  have hball : Metric.ball (I (e y)) (r / 2) ⊆ Metric.ball (I (e x)) r :=
    Metric.ball_subset_ball' (by
      rw [Metric.mem_ball] at hy
      linarith)
  obtain ⟨v, hv, hvr⟩ := exists_affineIndependent_range_subset
    (Metric.isOpen_ball.inter isOpen_interior)
    (ball_inter_interior_range_nonempty I (e y) (half_pos hr))
  rw [← ho.mul_unitSign_eq_chartSign he (half_pos hr)
      ((inter_subset_inter_left _ hball).trans hsub) hv hvr,
    ← ho.mul_unitSign_eq_chartSign he hr hsub hv
      (hvr.trans (inter_subset_inter_left _ hball))]

/-- The coordinate change between two charts has, at a common point, the product of the signs
that an orientation of the simplices gives to the two charts. -/
theorem IsSimplexOrientation.isSignedAffineSelectionAt_chartSign
    (ho : IsSimplexOrientation I M o) {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ (plGroupoid I).maximalAtlas M) (he' : e' ∈ (plGroupoid I).maximalAtlas M) {x : M}
    (hx : x ∈ e.source ∩ e'.source) :
    IsSignedAffineSelectionAt (chartSign I o e x * chartSign I o e' x) I
      (I ∘ (e.symm ≫ₕ e')) (e x) := by
  have hφ : e.symm ≫ₕ e' ∈ plGroupoid I := (plGroupoid I).compatible_of_mem_maximalAtlas he he'
  have hxφ : e x ∈ (e.symm ≫ₕ e').source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hx.1, by rw [mem_preimage, e.left_inv hx.1]; exact hx.2⟩
  obtain ⟨ε, u, hu, A, hA, hsel⟩ := exists_signedSelection_of_mem_plGroupoid hφ hxφ
  suffices hε : ε = chartSign I o e x * chartSign I o e' x by
    rw [← hε]
    exact ⟨u, hu, A, hA, hsel⟩
  obtain ⟨r, hr, hsub⟩ := exists_ball_inter_range_subset I hx.1
  obtain ⟨r', hr', hsub'⟩ := exists_ball_inter_range_subset I hx.2
  have hφx : (e.symm ≫ₕ e') (e x) = e' x := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e.left_inv hx.1]
  -- a neighbourhood of the point on which the coordinate change is a selection with small image
  have hN : u ∩ (e.symm ≫ₕ e').source ∩
      (e.symm ≫ₕ e') ⁻¹' (I ⁻¹' Metric.ball (I (e' x)) r') ∈ 𝓝 (e x) := by
    refine inter_mem (inter_mem hu ((e.symm ≫ₕ e').open_source.mem_nhds hxφ)) ?_
    refine ((e.symm ≫ₕ e').continuousAt hxφ).preimage_mem_nhds ?_
    rw [hφx]
    exact (Metric.isOpen_ball.preimage I.continuous).mem_nhds (Metric.mem_ball_self hr')
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1 (I.image_mem_nhdsWithin hN)
  have hWopen : IsOpen (Metric.ball (I (e x)) (min δ r) ∩ interior (range I)) :=
    Metric.isOpen_ball.inter isOpen_interior
  have hWne := ball_inter_interior_range_nonempty I (e x) (lt_min hδ hr)
  have hWN : ∀ p ∈ Metric.ball (I (e x)) (min δ r) ∩ interior (range I),
      I.symm p ∈ u ∩ (e.symm ≫ₕ e').source ∩
        (e.symm ≫ₕ e') ⁻¹' (I ⁻¹' Metric.ball (I (e' x)) r') ∧ I (I.symm p) = p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hδN
      ⟨Metric.ball_subset_ball (min_le_left _ _) hp.1, interior_subset hp.2⟩
    rw [I.left_inv]
    exact ⟨hq, rfl⟩
  have hWr : Metric.ball (I (e x)) (min δ r) ∩ interior (range I) ⊆
      Metric.ball (I (e x)) r ∩ interior (range I) :=
    inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_right _ _))
  have hGcont : ContinuousOn (fun p => I ((e.symm ≫ₕ e') (I.symm p)))
      (Metric.ball (I (e x)) (min δ r) ∩ interior (range I)) :=
    I.continuous.comp_continuousOn ((e.symm ≫ₕ e').continuousOn.comp
      I.continuous_symm.continuousOn fun p hp => (hWN p hp).1.1.2)
  have hGsel : ∀ p ∈ Metric.ball (I (e x)) (min δ r) ∩ interior (range I),
      ∃ a ∈ A, I ((e.symm ≫ₕ e') (I.symm p)) = a p := by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := hsel (I.symm p) (hWN p hp).1.1.1
    rw [(hWN p hp).2] at hpa
    exact ⟨a, ha, hpa⟩
  -- one affine map on a small ball, and a simplex in the ball
  obtain ⟨a, haA, W₀, hW₀W, hW₀open, ⟨p₀, hp₀⟩, hGa⟩ :=
    exists_isOpen_eqOn_of_selection A hWopen hWne hGcont hGsel
  obtain ⟨ρ₀, hρ₀, hB⟩ := Metric.isOpen_iff.1 hW₀open p₀ hp₀
  obtain ⟨v, hv, hvB⟩ := exists_affineIndependent_range_subset Metric.isOpen_ball
    ⟨p₀, Metric.mem_ball_self hρ₀⟩
  have hdet := hA a haA
  have hdetne : LinearMap.det a.linear ≠ 0 := fun h0 => by simp [h0] at hdet
  have hD := (det_simplexFrame_ne_zero_iff (finBasis ℝ E) v).2 hv
  have hvW : range v ⊆ Metric.ball (I (e x)) (min δ r) ∩ interior (range I) :=
    hvB.trans (hB.trans hW₀W)
  have hconvW : convexHull ℝ (range v) ⊆ W₀ := (convexHull_min hvB (convex_ball _ _)).trans hB
  have hve : convexHull ℝ (range v) ⊆ I '' e.target :=
    ((hconvW.trans hW₀W).trans hWr).trans
      ((inter_subset_inter_right _ interior_subset).trans hsub)
  have hb := ho.2.1 e he e' he' v hv hve a fun p hp => by
    have hsrc := (hWN p (hW₀W (hconvW hp))).1.1.2
    rw [OpenPartialHomeomorph.trans_source] at hsrc
    exact ⟨hsrc.2, hGa p (hconvW hp)⟩
  -- the image of the simplex lies in the interior of the range of the model
  have hav : AffineIndependent ℝ (a ∘ v) := by
    rw [← det_simplexFrame_ne_zero_iff (finBasis ℝ E), det_simplexFrame_map]
    exact mul_ne_zero hdetne hD
  have hopenmap : IsOpenMap a := by
    refine AffineMap.isOpenMap_linear_iff.1 (LinearMap.isOpenMap_of_finiteDimensional _ ?_)
    exact ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdetne))).2
  have himg : a '' Metric.ball p₀ ρ₀ ⊆ interior (range I) := by
    refine interior_maximal ?_ (hopenmap _ Metric.isOpen_ball)
    rintro _ ⟨p, hp, rfl⟩
    rw [← hGa p (hB hp)]
    exact mem_range_self _
  have havr : range (a ∘ v) ⊆ Metric.ball (I (e' x)) r' ∩ interior (range I) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, himg (mem_image_of_mem _ (hvB ⟨i, rfl⟩))⟩
    rw [Function.comp_apply, ← hGa (v i) (hB (hvB ⟨i, rfl⟩))]
    exact (hWN (v i) (hvW ⟨i, rfl⟩)).1.2
  have h1 := ho.mul_unitSign_eq_chartSign he hr hsub hv (hvW.trans hWr)
  have h2 := ho.mul_unitSign_eq_chartSign he' hr' hsub' hav havr
  rw [hb, det_simplexFrame_map, unitSign_mul hdetne hD, unitSign_eq_of_mul_pos hdet] at h2
  generalize unitSign ((finBasis ℝ E).det (simplexFrame v)) = t at h1 h2
  generalize o e v = s at h1 h2
  rw [← h1, ← h2]
  calc ε = s * t * (s * t) * ε := by rw [Int.units_mul_self, one_mul]
    _ = s * t * (s * (ε * t)) := by rw [mul_assoc, mul_assoc s t ε, mul_comm t ε]

/-- A piecewise-linear manifold with an orientation of its simplices is orientable. -/
theorem IsSimplexOrientation.isOrientable [HasGroupoid M (plGroupoid I)]
    (ho : IsSimplexOrientation I M o) : IsOrientableB I M :=
  ⟨chartSign I o, fun _ he _ hx => ho.eventually_chartSign_eq he hx,
    fun _ he _ he' _ hx => ho.isSignedAffineSelectionAt_chartSign he he' hx⟩

/-- A piecewise-linear manifold is orientable if and only if its simplices have an
orientation. -/
theorem isOrientable_iff_exists_isSimplexOrientation (I : ModelWithCorners ℝ E H)
    [HasGroupoid M (plGroupoid I)] : IsOrientableB I M ↔ ∃ o, IsSimplexOrientation I M o :=
  ⟨fun h => h.exists_isSimplexOrientation, fun ⟨_, ho⟩ => ho.isOrientable⟩

end Converse

end PL
