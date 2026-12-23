/-
The operator between neighbouring orders of its scale is Fredholm with the smooth kernel.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Completion
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# The Fredholm property on the scale

For every order `m` the extension of a solvable operator `T` from order `m + 1` to order `m` is
the one map `1 + c R` of the completion, with `R` the compact inclusion.  Its kernel consists of
the smooth kernel of `T` and its range is the orthogonal complement of that kernel.

## Main results

* `SpectralFlow.SolvableOperator.isCompactOperator_inclusion`: the inclusion is compact.
* `SpectralFlow.SolvableOperator.ker_baseMap`: the kernel is smooth.
* `SpectralFlow.SolvableOperator.range_baseMap`: the range is the complement of the kernel.
* `SpectralFlow.SolvableOperator.isFredholm_baseMap`: the Fredholm property.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

omit [InnerProductSpace ℝ S] in
/-- A point of the completion is a limit of a Cauchy sequence of the space. -/
theorem exists_seq_tendsto_coe (z : Completion S) :
    ∃ u : ℕ → S, CauchySeq u ∧ Tendsto (fun n => (u n : Completion S)) atTop (𝓝 z) := by
  obtain ⟨x, hx, hxz⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe (α := S) z)
  choose u hu using hx
  refine ⟨u, ?_, by simpa only [hu] using hxz⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hxz.cauchySeq ε hε
  exact ⟨N, fun i hi j hj => by simpa only [← hu, Completion.dist_eq] using hN i hi j hj⟩

/-- The inclusion of order `m + 1` in order `m` is compact. -/
theorem isCompactOperator_inclusion : IsCompactOperator hT.inclusion := by
  rw [show (hT.inclusion : Completion S → Completion S) = hT.inclusion.toLinearMap from rfl,
    isCompactOperator_iff_isCompact_closure_image_ball _ zero_lt_one]
  set s := hT.inclusion '' (((↑) : S → Completion S) '' Metric.ball 0 1) with hs
  have hsub' : ∀ x : ℕ → Completion S, (∀ n, x n ∈ s) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (x ∘ φ) := fun x hx => by
    choose y hy using hx
    choose u hu hux using fun n => (hy n).1
    obtain ⟨C, hC, hCb⟩ := hT.exists_norm_le_shiftEquiv
    have hn1 : ∀ n, ‖u n‖ ≤ 1 := fun n => le_of_lt (by simpa using hu n)
    obtain ⟨φ, hφ, hCau⟩ := hT.exists_cauchySeq_subseq
      (max C (1 + |hT.shiftConst| * C)) (fun n => hT.shiftEquiv.symm (u n)) (fun n => by
        have h := hCb (hT.shiftEquiv.symm (u n))
        rw [LinearEquiv.apply_symm_apply] at h
        exact h.trans ((mul_le_of_le_one_right hC (hn1 n)).trans (le_max_left _ _))) fun n => by
        set v := hT.shiftEquiv.symm (u n) with hv
        have h1 : T v = u n + hT.shiftConst • v := by
          rw [show u n = hT.shiftEquiv v from (LinearEquiv.apply_symm_apply _ _).symm,
            shiftEquiv_apply, sub_add_cancel]
        have h2 : ‖v‖ ≤ C := by
          have h := hCb v
          rw [hv, LinearEquiv.apply_symm_apply] at h
          exact h.trans (mul_le_of_le_one_right hC (hn1 n))
        rw [h1]
        refine (norm_add_le _ _).trans (le_trans (add_le_add (hn1 n) ?_) (le_max_right _ _))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    refine ⟨φ, hφ, ?_⟩
    have he : x ∘ φ = fun n => ((hT.shiftEquiv.symm (u (φ n)) : S) : Completion S) :=
      funext fun n => by rw [Function.comp_apply, ← (hy (φ n)).2, ← hux, inclusion_coe]
    rw [he]
    exact Completion.uniformContinuous_coe S |>.comp_cauchySeq hCau
  have hcs : IsCompact (closure s) := by
    refine IsSeqCompact.isCompact fun x hx => ?_
    choose y hy hxy using fun n : ℕ => Metric.mem_closure_iff.mp (hx n) ((1 : ℝ) / (n + 1))
      (by positivity)
    obtain ⟨φ, hφ, hC⟩ := hsub' y hy
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨a, mem_closure_of_tendsto ha (Eventually.of_forall fun n => hy _), φ, hφ, ?_⟩
    refine (tendsto_iff_of_dist ?_).mpr ha
    refine squeeze_zero (fun n => dist_nonneg) (fun n => (hxy (φ n)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine hcs.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨h, hh, rfl⟩
  have hsub : Metric.ball (0 : Completion S) 1 ⊆
      closure (((↑) : S → Completion S) '' Metric.ball 0 1) := by
    intro z hz
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨w, hw⟩ := Completion.denseRange_coe.exists_mem_open
      (isOpen_interior.inter Metric.isOpen_ball) ⟨z, mem_interior_iff_mem_nhds.mpr hU, hz⟩
    refine ⟨_, interior_subset hw.1, w, ?_, rfl⟩
    simpa [Completion.norm_coe] using hw.2
  exact image_closure_subset_closure_image hT.inclusion.continuous ⟨h, hsub hh, rfl⟩

/-- The extension of the operator from order one to order zero, which is the extension from
order `m + 1` to order `m` for every `m`. -/
def baseMap : Completion S →L[ℝ] Completion S :=
  scaleMap (hT.isScaleBounded_self 0)

/-- The value of the base map on smooth sections of any order. -/
theorem baseMap_embed (m : ℕ) (u : S) :
    hT.baseMap (hT.embed (m + 1) u) = hT.embed m (T u) := by
  have h : hT.embed (m + 1) u = hT.embed 1 ((hT.shiftEquiv ^ m) u) := by
    simp [embed_apply, pow_succ']
  rw [h, baseMap, scaleMap_embed, apply_shiftEquiv_pow]
  rfl

/-- The extension of the operator between any neighbouring orders is the base map. -/
theorem scaleMap_self_eq (m : ℕ) : scaleMap (hT.isScaleBounded_self m) = hT.baseMap :=
  ext_embed (hT := hT) (m := m + 1) fun u => by rw [scaleMap_embed, baseMap_embed]

/-- The base map is the identity plus a multiple of the inclusion. -/
theorem baseMap_eq :
    hT.baseMap = ContinuousLinearMap.id ℝ (Completion S) + hT.shiftConst • hT.inclusion :=
  ext_embed (hT := hT) (m := 1) fun u => by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, baseMap_embed]
    rw [hT.inclusion_embed 0, embed_zero, embed_apply, embed_zero,
      pow_one, ← Completion.coe_smul, ← Completion.coe_add, shiftEquiv_apply, sub_add_cancel]

/-- The base map is symmetric. -/
theorem inner_baseMap (x y : Completion S) : ⟪hT.baseMap x, y⟫ = ⟪x, hT.baseMap y⟫ := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq ((hT.baseMap.continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner (hT.baseMap.continuous.comp continuous_snd))
  | ih u v =>
    simp only [baseMap_eq, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, inclusion_coe,
      Completion.inner_coe, inner_shiftEquiv_symm]

/-- The smooth kernel is the same subspace in every order. -/
theorem map_embed_ker (m : ℕ) :
    (LinearMap.ker T).map (hT.embed m) = (LinearMap.ker T).map (hT.embed 0) := by
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨a, ha, rfl⟩
  · refine ⟨(hT.shiftEquiv ^ m) a, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, apply_shiftEquiv_pow, LinearMap.mem_ker.mp ha, map_zero]
  · obtain ⟨b, rfl⟩ := (hT.shiftEquiv ^ m).surjective a
    refine ⟨b, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, apply_shiftEquiv_pow] at ha
    exact (hT.shiftEquiv ^ m).map_eq_zero_iff.mp ha

/-- The kernel of the base map is the smooth kernel of the operator. -/
theorem ker_baseMap :
    hT.baseMap.ker = (LinearMap.ker T).map (hT.embed 0) := by
  refine le_antisymm (fun z hz => ?_) ?_
  · obtain ⟨u, hu, huz⟩ := exists_seq_tendsto_coe z
    have hweak : ∀ v, Tendsto (fun n => ⟪u n, T v - (0 : ℝ) • v⟫) atTop (𝓝 0) := fun v => by
      have h := huz.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (T v : Completion S)))
      have h0 : ⟪z, (T v : Completion S)⟫ = 0 := by
        rw [← hT.embed_zero, ← baseMap_embed hT 0, ← inner_baseMap]
        exact (congrArg (fun w => ⟪w, _⟫) (LinearMap.mem_ker.mp hz)).trans (inner_zero_left _)
      rw [h0] at h
      simpa using h
    obtain ⟨a, ha⟩ := hT.exists_tendsto 0 u hu hweak
    have hTa : T a = 0 := ext_inner_right ℝ fun v => by
      rw [inner_zero_left, hT.isSymmetric a v]
      simpa using tendsto_nhds_unique (ha.inner tendsto_const_nhds) (hweak v)
    have hz' : z = (a : Completion S) :=
      tendsto_nhds_unique huz ((Completion.continuous_coe S).tendsto a |>.comp ha)
    exact Submodule.mem_map.mpr ⟨a, LinearMap.mem_ker.mpr hTa, hz'.symm⟩
  · rw [← hT.map_embed_ker 1]
    rintro _ ⟨a, ha, rfl⟩
    show hT.baseMap (hT.embed 1 a) = 0
    rw [baseMap_embed hT 0, LinearMap.mem_ker.mp ha, map_zero]

/-- **The range of the base map** is the orthogonal complement of the smooth kernel. -/
theorem range_baseMap :
    hT.baseMap.range = ((LinearMap.ker T).map (hT.embed 0))ᗮ := by
  refine le_antisymm ?_ fun h hh => ?_
  · rintro _ ⟨x, rfl⟩
    refine (Submodule.mem_orthogonal _ _).mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [ContinuousLinearMap.coe_coe, ← inner_baseMap]
    obtain ⟨b, rfl⟩ : ∃ b, hT.shiftEquiv b = a := hT.shiftEquiv.surjective a
    have hb : T b = 0 := hT.shiftEquiv.injective (by
      rw [← apply_shiftEquiv, LinearMap.mem_ker.mp ha, map_zero])
    rw [show hT.embed 0 (hT.shiftEquiv b) = hT.embed 1 b from rfl, baseMap_embed hT 0, hb,
      map_zero, inner_zero_left]
  · obtain ⟨f, hf, hfh⟩ := exists_seq_tendsto_coe h
    set K := LinearMap.ker T with hK
    have : FiniteDimensional ℝ K := by
      have h0 := hT.toRegularOperator.finiteDimensional_ker_sub 0
      rwa [zero_smul, sub_zero] at h0
    choose p hp q hq hpq using fun n => K.exists_add_mem_mem_orthogonal (f n)
    have hCq : CauchySeq q := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
      refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ (hN i hi j hj)⟩
      rw [dist_eq_norm, dist_eq_norm]
      have he : f i - f j = (p i - p j) + (q i - q j) := by rw [hpq i, hpq j]; abel
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p i - p j) (q i - q j)
        (Submodule.inner_right_of_mem_orthogonal (Submodule.sub_mem _ (hp i) (hp j))
          (Submodule.sub_mem _ (hq i) (hq j)))
      rw [he]
      refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
      nlinarith [mul_self_nonneg ‖p i - p j‖, hpy]
    have hsol : ∀ n, ∃ v, T v = q n ∧ v ∈ Kᗮ := fun n => by
      obtain ⟨v, hv, hvo⟩ := hT.exists_apply_sub_eq 0 (f := q n) fun z hz =>
        Submodule.inner_left_of_mem_orthogonal
          (show z ∈ K by rw [hK, LinearMap.mem_ker, hz, zero_smul]) (hq n)
      refine ⟨v, by rw [← hv, zero_smul, sub_zero], (Submodule.mem_orthogonal' _ _).mpr fun z hz =>
        hvo z (by rw [zero_smul]; exact LinearMap.mem_ker.mp hz)⟩
    choose v hv hvo using hsol
    obtain ⟨m, hm, hb⟩ := hT.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
    simp only [zero_smul, sub_zero] at hb
    have hCu : CauchySeq fun n => hT.embed 1 (v n) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hCq (ε / (1 + |hT.shiftConst| / m)) (by positivity)
      refine ⟨N, fun i hi j hj => ?_⟩
      have h1 := hb _ (Submodule.sub_mem _ (hvo i) (hvo j))
      rw [map_sub, hv, hv] at h1
      have h2 := hN i hi j hj
      rw [dist_eq_norm] at h2
      rw [dist_eq_norm, ← map_sub, norm_embed, pow_one, shiftEquiv_apply, map_sub, hv, hv]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h3 : ‖v i - v j‖ ≤ ‖q i - q j‖ / m := by
        rw [le_div_iff₀ hm, mul_comm]
        exact h1
      rw [lt_div_iff₀ (by positivity)] at h2
      calc ‖q i - q j‖ + |hT.shiftConst| * ‖v i - v j‖
          ≤ ‖q i - q j‖ + |hT.shiftConst| * (‖q i - q j‖ / m) := by gcongr
        _ = ‖q i - q j‖ * (1 + |hT.shiftConst| / m) := by ring
        _ < ε := h2
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hCu
    obtain ⟨q₀, hq₀⟩ := cauchySeq_tendsto_of_complete
      ((Completion.uniformContinuous_coe S).comp_cauchySeq hCq)
    refine ⟨u, ?_⟩
    have huq : hT.baseMap u = q₀ := by
      refine tendsto_nhds_unique ((hT.baseMap.continuous.tendsto u).comp hu) ?_
      refine hq₀.congr fun n => ?_
      rw [Function.comp_apply]
      exact ((baseMap_embed hT 0 (v n)).trans (congrArg (hT.embed 0) (hv n))).symm
    refine huq.trans ?_
    have hd : h - q₀ ∈ K.map (hT.embed 0) := by
      refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto (hfh.sub hq₀)
        (Eventually.of_forall fun n => ⟨p n, hp n, ?_⟩)
      rw [Function.comp_apply, embed_zero, ← Completion.coe_sub, hpq n, add_sub_cancel_right]
    have ho : h - q₀ ∈ (K.map (hT.embed 0))ᗮ := by
      refine Submodule.sub_mem _ hh ((Submodule.isClosed_orthogonal _).mem_of_tendsto hq₀
        (Eventually.of_forall fun n => (Submodule.mem_orthogonal _ _).mpr ?_))
      rintro _ ⟨z, hz, rfl⟩
      rw [Function.comp_apply, embed_zero, Completion.inner_coe]
      exact Submodule.inner_right_of_mem_orthogonal hz (hq n)
    have := (Submodule.orthogonal_disjoint _).le_bot ⟨hd, ho⟩
    exact (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp this)).symm

/-- The kernel of the base map has finite dimension. -/
theorem finiteDimensional_ker_baseMap : FiniteDimensional ℝ hT.baseMap.ker := by
  have h := hT.toRegularOperator.finiteDimensional_ker_sub 0
  rw [zero_smul, sub_zero] at h
  rw [ker_baseMap]
  infer_instance

/-- **The operator between neighbouring orders is Fredholm.** -/
theorem isFredholm_baseMap : hT.baseMap.IsFredholm := by
  have := hT.finiteDimensional_ker_baseMap
  set K := hT.baseMap.ker with hK
  have hrange : hT.baseMap.range = Kᗮ := by rw [range_baseMap, hK, ker_baseMap]
  have : Kᗮ.CoFG :=
    (Submodule.quotientEquivOfIsCompl Kᗮ K
      (Submodule.isCompl_orthogonal K).symm).symm.finiteDimensional
  have hmaps : Set.MapsTo hT.baseMap (Kᗮ : Set (Completion S)) (Kᗮ : Set (Completion S)) :=
    fun x _ => by
      rw [SetLike.mem_coe, ← hrange]
      exact ⟨x, rfl⟩
  refine ContinuousLinearMap.IsFredholm.of_isInvertible_restrict
    (Submodule.isClosed_orthogonal K) (Submodule.isClosed_orthogonal K) hmaps ?_
  have : CompleteSpace Kᗮ := (Submodule.isClosed_orthogonal K).completeSpace_coe
  set f := hT.baseMap.restrict hmaps
  have hinj : f.ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => Subtype.ext ?_
    have hxK : (x : Completion S) ∈ K := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    exact (Submodule.mem_bot ℝ).mp ((Submodule.orthogonal_disjoint K).le_bot ⟨hxK, x.2⟩)
  have hsurj : f.range = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun y => ?_
    obtain ⟨x, hx⟩ : (y : Completion S) ∈ hT.baseMap.range := by
      rw [hrange]
      exact y.2
    obtain ⟨p, hp, q, hq, rfl⟩ := K.exists_add_mem_mem_orthogonal x
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    have hp' : hT.baseMap p = 0 := hp
    show hT.baseMap q = y
    rw [← hx]
    simp [hp']
  exact ⟨ContinuousLinearEquiv.ofBijective f hinj hsurj, rfl⟩

end SpectralFlow.SolvableOperator
