import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowSurgery
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleField
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SaddleBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime

/-!
# The orbits crossing the upper level of a handle order

An orbit of a handle order crosses the upper level exactly when it crosses the lower one and does
not end at a saddle of index two, or starts at such a saddle. Read in boxes at the saddles, the
orbits of the surgery on the whole diagram are those crossing the upper level.

## Main results

* `Canon.FlowHandle.IsFlowBox.exists_flow_eq_fst`, `exists_flow_eq_snd`: the orbits into and out
  of the centre of a box;
* `Canon.IsHandleOrder.levelReach_high_eq`, `Canon.IsHandleOrder.surgeryOrbits_high`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A local diffeomorphism sends neighbourhoods to neighbourhoods. -/
private theorem image_mem_nhds_of_isLocalDiffeomorphAt {c : ℂ × ℂ → M} {q : ℂ × ℂ}
    {V : Set (ℂ × ℂ)} (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ c q) (hV : V ∈ 𝓝 q) :
    c '' V ∈ 𝓝 (c q) := by
  obtain ⟨Φ, hΦ, he⟩ := hc
  have h := (Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ).ge
    (image_mem_map (inter_mem hV (Φ.open_source.mem_nhds hΦ)))
  rw [he hΦ]
  refine mem_of_superset h ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.1, he hz.2⟩

namespace FlowHandle.IsFlowBox

variable {c : ℂ × ℂ → M}

/-- An orbit tending to the centre of a box is eventually in it, in the first plane. -/
theorem exists_flow_eq_fst (hc : IsFlowBox φ c) (hφ : IsFlowOf φ X) {x : M}
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 (c 0))) :
    ∃ t u, ‖u‖ < 2 ∧ φ t x = c (u, 0) := by
  set V : Set (ℂ × ℂ) := {q | ‖q.1‖ < 1 ∧ ‖q.2‖ < 1}
  have hVo : IsOpen V := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hVd : V ⊆ boxDomain := fun q hq => ⟨hq.1.trans one_lt_two, hq.2.trans one_lt_two⟩
  have h0 : (0 : ℂ × ℂ) ∈ V := by simp [V]
  have himg : c '' V ∈ 𝓝 (c 0) :=
    image_mem_nhds_of_isLocalDiffeomorphAt (hc.isLocalDiffeomorphAt 0 (hVd h0)) (hVo.mem_nhds h0)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually himg)
  obtain ⟨q, hq, hqx⟩ := hT T le_rfl
  suffices hq2 : q.2 = 0 from
    ⟨T, q.1, hq.1.trans one_lt_two, by rw [← hqx, show q = (q.1, 0) from Prod.ext rfl hq2]⟩
  by_contra hne
  have hy : 0 < ‖q.2‖ := norm_pos_iff.2 hne
  -- in this time the growing coordinate would reach norm one
  set s := -log ‖q.2‖
  have hs : 0 ≤ s := neg_nonneg.2 (log_nonpos hy.le hq.2.le)
  have he : ‖(boxFlow s q).2‖ = 1 := by
    rw [boxFlow_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le, exp_neg, exp_log hy,
      inv_mul_cancel₀ hy.ne']
  have hd : boxFlow s q ∈ boxDomain := by
    refine ⟨?_, he ▸ one_lt_two⟩
    rw [boxFlow_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 hs))).trans_lt
      (hVd hq).1
  obtain ⟨q', hq', hqx'⟩ := hT (s + T) (by linarith)
  rw [hφ.map_add, ← hqx, hc.flow_eq q (hVd hq) s hd] at hqx'
  have h1 := hq'.2
  rw [hc.injOn (hVd hq') hd hqx', he] at h1
  exact lt_irrefl _ h1

/-- An orbit coming from the centre of a box was once in it, in the second plane. -/
theorem exists_flow_eq_snd (hc : IsFlowBox φ c) (hφ : IsFlowOf φ X) {x : M}
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 (c 0))) :
    ∃ t y, ‖y‖ < 2 ∧ φ t x = c (0, y) := by
  set V : Set (ℂ × ℂ) := {q | ‖q.1‖ < 1 ∧ ‖q.2‖ < 1}
  have hVo : IsOpen V := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hVd : V ⊆ boxDomain := fun q hq => ⟨hq.1.trans one_lt_two, hq.2.trans one_lt_two⟩
  have h0 : (0 : ℂ × ℂ) ∈ V := by simp [V]
  have himg : c '' V ∈ 𝓝 (c 0) :=
    image_mem_nhds_of_isLocalDiffeomorphAt (hc.isLocalDiffeomorphAt 0 (hVd h0)) (hVo.mem_nhds h0)
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hlim.eventually himg)
  obtain ⟨q, hq, hqx⟩ := hT T le_rfl
  suffices hq1 : q.1 = 0 from
    ⟨T, q.2, hq.2.trans one_lt_two, by rw [← hqx, show q = (0, q.2) from Prod.ext hq1 rfl]⟩
  by_contra hne
  have hy : 0 < ‖q.1‖ := norm_pos_iff.2 hne
  -- in this time back the coordinate would reach norm one
  set s := log ‖q.1‖
  have hs : s ≤ 0 := log_nonpos hy.le hq.1.le
  have he : ‖(boxFlow s q).1‖ = 1 := by
    rw [boxFlow_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le, exp_neg, exp_log hy,
      inv_mul_cancel₀ hy.ne']
  have hd : boxFlow s q ∈ boxDomain := by
    refine ⟨he ▸ one_lt_two, ?_⟩
    rw [boxFlow_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 hs)).trans_lt (hVd hq).2
  obtain ⟨q', hq', hqx'⟩ := hT (s + T) (by linarith)
  rw [hφ.map_add, ← hqx, hc.flow_eq q (hVd hq) s hd] at hqx'
  have h1 := hq'.1
  rw [hc.injOn (hVd hq') hd hqx', he] at h1
  exact lt_irrefl _ h1

omit [IsManifold (𝓡 4) ∞ M] in
/-- The orbit of a point of the first plane of a box tends to the centre. -/
theorem tendsto_fst (hc : IsFlowBox φ c) {u : ℂ} (hu : ‖u‖ < 2) :
    Tendsto (fun t => φ t (c (u, 0))) atTop (𝓝 (c 0)) := by
  have hcont : ContinuousAt c 0 :=
    (hc.isLocalDiffeomorphAt 0 (by simp [boxDomain])).contMDiffAt.continuousAt
  have hlin : Tendsto (fun t : ℝ => boxFlow t (u, (0 : ℂ))) atTop (𝓝 0) := by
    simp only [boxFlow_apply, smul_zero]
    exact Tendsto.prodMk_nhds (by simpa using tendsto_exp_neg_atTop_nhds_zero.smul_const u)
      tendsto_const_nhds
  refine (hcont.tendsto.comp hlin).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (hc.flow_eq _ (show _ ∈ boxDomain from ⟨hu, by simp⟩) t ⟨?_, by simp⟩).symm
  simp only [boxFlow_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 ht))).trans_lt hu

omit [IsManifold (𝓡 4) ∞ M] in
/-- The orbit of a point of the second plane of a box comes from the centre. -/
theorem tendsto_snd (hc : IsFlowBox φ c) {y : ℂ} (hy : ‖y‖ < 2) :
    Tendsto (fun t => φ t (c (0, y))) atBot (𝓝 (c 0)) := by
  have hcont : ContinuousAt c 0 :=
    (hc.isLocalDiffeomorphAt 0 (by simp [boxDomain])).contMDiffAt.continuousAt
  have hlin : Tendsto (fun t : ℝ => boxFlow t ((0 : ℂ), y)) atBot (𝓝 0) := by
    simp only [boxFlow_apply, smul_zero]
    exact Tendsto.prodMk_nhds tendsto_const_nhds (by simpa using tendsto_exp_atBot.smul_const y)
  refine (hcont.tendsto.comp hlin).congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  refine (hc.flow_eq _ (show _ ∈ boxDomain from ⟨by simp, hy⟩) t ⟨by simp, ?_⟩).symm
  simp only [boxFlow_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 ht)).trans_lt hy

end FlowHandle.IsFlowBox

open FlowHandle

variable [T2Space M] [CompactSpace M] {a b : ℝ}

namespace IsHandleOrder

omit [T2Space M] [CompactSpace M] in
/-- The two levels carry no critical points. -/
theorem not_isCriticalPoint_level (h : IsHandleOrder f X φ a b) {x : M}
    (hx : f x = a ∨ f x = b) : ¬IsCriticalPoint (𝓡 4) f x := fun hc =>
  hx.elim (h.ne_low hc) (h.ne_high hc)

omit [T2Space M] [CompactSpace M] in
/-- An orbit takes every value strictly between its limits. -/
theorem mem_levelReach_of_limits (h : IsHandleOrder f X φ a b) {x p q : M}
    (hbot : Tendsto (fun t => φ t x) atBot (𝓝 p)) (htop : Tendsto (fun t => φ t x) atTop (𝓝 q))
    {r : ℝ} (hp : f p < r) (hq : r < f q) : x ∈ levelReach f φ r := by
  have hfc : Continuous f := h.isMorse.1.continuous
  have hcont : Continuous fun t => f (φ t x) :=
    hfc.comp (h.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨s, hs⟩ := (((hfc.tendsto p).comp hbot).eventually (eventually_lt_nhds hp)).exists
  obtain ⟨t, ht⟩ := (((hfc.tendsto q).comp htop).eventually (eventually_gt_nhds hq)).exists
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hcont.continuousOn
    (Icc_subset_uIcc ⟨le_of_lt hs, le_of_lt ht⟩)
  exact ⟨u, hu⟩

omit [CompactSpace M] in
/-- An orbit meeting a level of the order runs from below it to above it. -/
theorem limits_of_mem_levelReach (h : IsHandleOrder f X φ a b) {x p q : M} {r : ℝ}
    (hr : r = a ∨ r = b) (hx : x ∈ levelReach f φ r)
    (hbot : Tendsto (fun t => φ t x) atBot (𝓝 p)) (htop : Tendsto (fun t => φ t x) atTop (𝓝 q)) :
    f p < r ∧ r < f q := by
  obtain ⟨t, ht⟩ := hx
  have hfc : Continuous f := h.isMorse.1.continuous
  have hm : StrictMono fun s => f (φ s x) := by
    refine h.isGradientLike.strictMono_height h.isFlow h.isMorse.1 fun hc => ?_
    rw [h.isGradientLike.flow_eq_self h.isFlow hc] at ht
    exact h.not_isCriticalPoint_level (ht ▸ hr) hc
  exact ⟨(hm.monotone.le_of_tendsto ((hfc.tendsto p).comp hbot) (t - 1)).trans_lt
      (ht ▸ hm (by linarith : t - 1 < t)),
    (ht ▸ hm (by linarith : t < t + 1) : r < f (φ (t + 1) x)).trans_le
      (hm.monotone.ge_of_tendsto ((hfc.tendsto q).comp htop) (t + 1))⟩

variable {n : ℕ} {c : Fin n → ℂ × ℂ → M}

/-- The orbits crossing the upper level are those crossing the lower one that do not end at a
saddle of index two, and those leaving such a saddle. -/
theorem levelReach_high_eq (h : IsHandleOrder f X φ a b) (hc : ∀ j, IsFlowBox φ (c j))
    (hzero : ∀ j, IsLinearZero X (c j 0) 2) (hall : ∀ p, IsLinearZero X p 2 → ∃ j, c j 0 = p)
    (hdesc : ∀ p x, IsLinearZero X p 2 → x ≠ p → Tendsto (fun t => φ t x) atTop (𝓝 p) →
      ∃ t, f (φ t x) = a) :
    levelReach f φ b =
      (levelReach f φ a \ ⋃ j, orbitSet φ {x | ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ < 2 ∧ c j (u, 0) = x}) ∪
        ⋃ j, orbitSet φ {x | ∃ y : ℂ, y ≠ 0 ∧ ‖y‖ < 2 ∧ c j (0, y) = x} := by
  have hG := h.isGradientLike
  have hF := h.isFlow
  ext x
  obtain ⟨p, hpc, hbot⟩ := hG.exists_tendsto_atBot hF h.isMorse x
  obtain ⟨q, hqc, htop⟩ := hG.exists_tendsto_atTop hF h.isMorse x
  have hfix : ∀ {z : M}, IsCriticalPoint (𝓡 4) f z → ∀ t, φ t z = z :=
    fun hz t => hG.flow_eq_self hF hz t
  have hcrit : ∀ j, IsCriticalPoint (𝓡 4) f (c j 0) := fun j =>
    hG.isCriticalPoint_of_field_eq_zero (hzero j).field_eq_zero
  have hfst : ∀ j, x ∈ orbitSet φ {x | ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ < 2 ∧ c j (u, 0) = x} → q = c j 0 := by
    rintro j ⟨_, ⟨u, -, hu, rfl⟩, t, rfl⟩
    refine tendsto_nhds_unique htop ((((hc j).tendsto_fst hu).comp
      (tendsto_atTop_add_const_right atTop t tendsto_id)).congr fun s => ?_)
    simp [hF.map_add]
  have hsnd : ∀ j, x ∈ orbitSet φ {x | ∃ y : ℂ, y ≠ 0 ∧ ‖y‖ < 2 ∧ c j (0, y) = x} →
      p = c j 0 ∧ ¬IsCriticalPoint (𝓡 4) f x := by
    rintro j ⟨_, ⟨y, hy0, hy, rfl⟩, t, rfl⟩
    have hp : p = c j 0 := by
      refine tendsto_nhds_unique hbot ((((hc j).tendsto_snd hy).comp
        (tendsto_atBot_add_const_right atBot t tendsto_id)).congr fun s => ?_)
      simp [hF.map_add]
    refine ⟨hp, fun hz => hy0 ?_⟩
    have h1 : φ t (c j (0, y)) = c j 0 := (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun s => (hfix hz s).symm) hbot).trans hp
    have h2 := congrArg (φ (-t)) h1
    rw [hF.neg_apply, hfix (hcrit j)] at h2
    exact congrArg Prod.snd ((hc j).injOn (show _ ∈ boxDomain from ⟨by simp, hy⟩)
      (by simp [boxDomain]) h2)
  constructor
  · intro hx
    obtain ⟨hp, hq⟩ := h.limits_of_mem_levelReach (.inr rfl) hx hbot htop
    rcases lt_or_ge (f p) a with hpa | hpa
    · refine .inl ⟨h.mem_levelReach_of_limits hbot htop hpa (h.lt.trans hq), fun hmem => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
      have := (h.index_middle _ (hzero j)).2
      rw [← hfst j hj] at this
      linarith
    · obtain ⟨j, rfl⟩ := hall p (h.isLinearZero_two hpc hpa hp.le)
      obtain ⟨t, y, hy, he⟩ := (hc j).exists_flow_eq_snd hF hbot
      refine .inr (mem_iUnion.2 ⟨j, c j (0, y), ⟨y, fun hy0 => ?_, hy, rfl⟩, -t,
        by rw [← he, hF.neg_apply]⟩)
      subst hy0
      have hxc : x = c j 0 := by
        rw [← hF.neg_apply t x, he, show ((0, 0) : ℂ × ℂ) = 0 from rfl, hfix (hcrit j)]
      have hqc' : q = c j 0 := tendsto_nhds_unique htop
        (tendsto_const_nhds.congr fun s => by rw [hxc, hfix (hcrit j)])
      rw [hqc'] at hq
      exact lt_asymm hp hq
  · rintro (⟨hx, hnot⟩ | hmem)
    · obtain ⟨hp, hq⟩ := h.limits_of_mem_levelReach (.inl rfl) hx hbot htop
      refine h.mem_levelReach_of_limits hbot htop (hp.trans h.lt) ?_
      by_contra hle
      obtain ⟨j, rfl⟩ := hall q (h.isLinearZero_two hqc hq.le (not_lt.1 hle))
      obtain ⟨t, u, hu, he⟩ := (hc j).exists_flow_eq_fst hF htop
      refine hnot (mem_iUnion.2 ⟨j, c j (u, 0), ⟨u, fun hu0 => ?_, hu, rfl⟩, -t,
        by rw [← he, hF.neg_apply]⟩)
      subst hu0
      have hxc : x = c j 0 := by
        rw [← hF.neg_apply t x, he, show ((0, 0) : ℂ × ℂ) = 0 from rfl, hfix (hcrit j)]
      have hpc' : p = c j 0 := tendsto_nhds_unique hbot
        (tendsto_const_nhds.congr fun s => by rw [hxc, hfix (hcrit j)])
      rw [hpc'] at hp
      exact lt_asymm hq hp
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
      obtain ⟨rfl, hnc⟩ := hsnd j hj
      obtain ⟨hja, hjb⟩ := h.index_middle _ (hzero j)
      refine h.mem_levelReach_of_limits hbot htop hjb ?_
      by_contra hle
      have hlt : f (c j 0) < f q := by
        have hm := hG.strictMono_height hF h.isMorse.1 hnc
        have hfc : Continuous f := h.isMorse.1.continuous
        exact ((hm.monotone.le_of_tendsto ((hfc.tendsto _).comp hbot) 0).trans_lt
          (hm zero_lt_one)).trans_le (hm.monotone.ge_of_tendsto ((hfc.tendsto q).comp htop) 1)
      have hxq : x ≠ q := fun e => hnc (e ▸ hqc)
      obtain ⟨t, ht⟩ :=
        hdesc q x (h.isLinearZero_two hqc (hja.trans hlt).le (not_lt.1 hle)) hxq htop
      have := (h.limits_of_mem_levelReach (.inl rfl) ⟨t, ht⟩ hbot htop).1
      linarith

/-- When the orbits of a surgery are those crossing the lower level, those of the surgery on the
diagram with the saddles added are those crossing the upper level. -/
theorem surgeryOrbits_high (h : IsHandleOrder f X φ a b) (hc : ∀ j, IsFlowBox φ (c j))
    (hzero : ∀ j, IsLinearZero X (c j 0) 2) (hall : ∀ p, IsLinearZero X p 2 → ∃ j, c j 0 = p)
    (hdesc : ∀ p x, IsLinearZero X p 2 → x ≠ p → Tendsto (fun t => φ t x) atTop (𝓝 p) →
      ∃ t, f (φ t x) = a)
    {L L' : Link} {κ : SphereThree → M} {s : Fin L.numComponents → ℝ × ℂ → M}
    {s' : Fin L'.numComponents → ℝ × ℂ → M}
    (hreach : surgeryOrbits φ L κ s ⊆ levelReach f φ a)
    (hlevel : f ⁻¹' {a} ⊆ surgeryOrbits φ L κ s)
    (horbits : surgeryOrbits φ L' κ s' = (surgeryOrbits φ L κ s \
        ⋃ j, orbitSet φ {x | ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ < 2 ∧ c j (u, 0) = x}) ∪
      ⋃ j, orbitSet φ {x | ∃ y : ℂ, y ≠ 0 ∧ ‖y‖ < 2 ∧ c j (0, y) = x}) :
    surgeryOrbits φ L' κ s' ⊆ levelReach f φ b ∧ f ⁻¹' {b} ⊆ surgeryOrbits φ L' κ s' := by
  have heq : surgeryOrbits φ L κ s = levelReach f φ a := by
    refine hreach.antisymm fun x ⟨t, ht⟩ => ?_
    obtain ⟨y, hy, u, hu⟩ := hlevel ht
    exact ⟨y, hy, -t + u, by rw [h.isFlow.map_add, hu, h.isFlow.neg_apply]⟩
  rw [horbits, heq, ← h.levelReach_high_eq hc hzero hall hdesc]
  exact ⟨subset_rfl, fun x hx => ⟨0, by rwa [h.isFlow.map_zero]⟩⟩

end IsHandleOrder

end Canon
