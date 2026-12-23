/-
The stratification of the product of a stratified manifold with the closed interval.
-/
import Canon.Lemmas.OrientedStratified.FrontierFinite
import Canon.Lemmas.OrientedStratified.Interior
import Canon.Lemmas.OrientedStratified.Reparam
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.UnitInterval

/-!
# The product with the closed interval

`M × [0, 1]` is the union of `M × [0, 1)` and `M × (0, 1]`, each identified with `M × [0, ∞)`, the
second with all orientations reversed. It satisfies the conditions of a stratified manifold with
boundary, and each end has a collar.

* `OrientedStratified.Cylinder.strat`: the stratification of `M × [0, 1]`.
* `OrientedStratified.Cylinder.collarMap`: the collars of the two ends.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff

noncomputable section

universe u

namespace OrientedStratified

namespace Cylinder

/-- The end point of the half line. -/
def zeroLine : (Ici 0 : Set ℝ) := ⟨0, mem_Ici.2 le_rfl⟩

/-- The identification of `[0, ∞)` with `[0, 1)` by `t ↦ 1 - exp (-t)`. -/
def lineToInterval (t : (Ici 0 : Set ℝ)) : unitInterval :=
  ⟨1 - Real.exp (-t),
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 t.2)), by linarith [Real.exp_pos (-t : ℝ)]⟩

theorem isOpenEmbedding_lineToInterval : IsOpenEmbedding lineToInterval := by
  let h : (Ici 0 : Set ℝ) ≃ₜ {x : unitInterval | (x : ℝ) < 1} :=
    { toFun := fun t => ⟨lineToInterval t, sub_lt_self 1 (Real.exp_pos _)⟩
      invFun := fun x => ⟨-Real.log (1 - x.1), neg_nonneg.2
        (Real.log_nonpos (sub_nonneg.2 x.1.2.2) (sub_le_self 1 x.1.2.1))⟩
      left_inv := fun t => Subtype.ext (by simp [lineToInterval])
      right_inv := fun x => Subtype.ext (Subtype.ext (by
        simp [lineToInterval, Real.exp_log (sub_pos.2 (show (x.1 : ℝ) < 1 from x.2))]))
      continuous_toFun := by unfold lineToInterval; fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.neg ?_) _
        exact Continuous.log (by fun_prop) fun x => (sub_pos.2 x.2).ne' }
  exact (isOpen_lt continuous_subtype_val continuous_const).isOpenEmbedding_subtypeVal.comp
    h.isOpenEmbedding

theorem range_lineToInterval : range lineToInterval = {x : unitInterval | (x : ℝ) < 1} := by
  refine Subset.antisymm (range_subset_iff.2 fun t => sub_lt_self 1 (Real.exp_pos _)) fun x hx => ?_
  exact ⟨⟨-Real.log (1 - x), neg_nonneg.2 (Real.log_nonpos (sub_nonneg.2 x.2.2)
    (sub_le_self 1 x.2.1))⟩, Subtype.ext (by
      simp [lineToInterval, Real.exp_log (sub_pos.2 (show (x : ℝ) < 1 from hx))])⟩

/-- The change `t ↦ -log (1 - exp (-t))` between the two coordinates on the interior of the
cylinder. -/
def overlap : OpenPartialHomeomorph ℝ ℝ where
  toFun t := -Real.log (1 - Real.exp (-t))
  invFun t := -Real.log (1 - Real.exp (-t))
  source := Ioi 0
  target := Ioi 0
  map_source' t ht := neg_pos.2 (Real.log_neg
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))) (sub_lt_self 1 (Real.exp_pos _)))
  map_target' t ht := neg_pos.2 (Real.log_neg
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))) (sub_lt_self 1 (Real.exp_pos _)))
  left_inv' t ht := by
    simp [Real.exp_log (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)))]
  right_inv' t ht := by
    simp [Real.exp_log (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)))]
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := ((continuousOn_const.sub
    (Real.continuous_exp.comp continuous_neg).continuousOn).log fun t ht =>
      (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))).ne').neg
  continuousOn_invFun := ((continuousOn_const.sub
    (Real.continuous_exp.comp continuous_neg).continuousOn).log fun t ht =>
      (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))).ne').neg

theorem contDiffOn_overlap : ContDiffOn ℝ ∞ overlap overlap.source :=
  ((contDiffOn_const.sub (Real.contDiff_exp.comp contDiff_neg).contDiffOn).log fun t ht =>
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))).ne').neg

theorem deriv_overlap_neg {t : ℝ} (ht : t ∈ overlap.source) : deriv overlap t < 0 := by
  have h : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have hd : HasDerivAt overlap (-(Real.exp (-t) / (1 - Real.exp (-t)))) t := by
    have h1 := (((hasDerivAt_neg t).exp.const_sub 1).log h.ne').neg
    simp only [mul_neg, mul_one, neg_neg] at h1
    exact h1
  rw [hd.deriv]
  exact neg_lt_zero.2 (div_pos (Real.exp_pos _) h)

/-- The change `t ↦ -log ((1 + exp (-t)) / 2)` of the collar coordinate. -/
def shrink : OpenPartialHomeomorph ℝ ℝ where
  toFun t := -Real.log ((1 + Real.exp (-t)) / 2)
  invFun t := -Real.log (2 * Real.exp (-t) - 1)
  source := univ
  target := Iio (Real.log 2)
  map_source' t _ := by
    show -Real.log ((1 + Real.exp (-t)) / 2) < Real.log 2
    rw [Real.log_div (by positivity) two_ne_zero, neg_sub, sub_lt_self_iff]
    exact Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos _))
  map_target' _ _ := trivial
  left_inv' t _ := by
    rw [neg_neg, Real.exp_log (by positivity), mul_div_cancel₀ _ two_ne_zero]
    simp
  right_inv' t ht := by
    have h : (1 / 2 : ℝ) < Real.exp (-t) := by
      rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), Real.log_inv]
      exact Real.exp_lt_exp.2 (neg_lt_neg ht)
    rw [neg_neg, Real.exp_log (by linarith)]
    simp
  open_source := isOpen_univ
  open_target := isOpen_Iio
  continuousOn_toFun := ((Continuous.log (by fun_prop) fun t => by positivity).neg).continuousOn
  continuousOn_invFun := by
    refine (ContinuousOn.log (by fun_prop) fun t ht => ?_).neg
    have h : (1 / 2 : ℝ) < Real.exp (-t) := by
      rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), Real.log_inv]
      exact Real.exp_lt_exp.2 (neg_lt_neg ht)
    linarith

theorem contDiffOn_shrink : ContDiffOn ℝ ∞ shrink shrink.source :=
  (ContDiff.log ((contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2)
    fun t => ne_of_gt (div_pos (add_pos one_pos (Real.exp_pos _)) two_pos)).neg.contDiffOn

theorem contDiffOn_shrink_symm : ContDiffOn ℝ ∞ shrink.symm shrink.target := by
  refine (ContDiffOn.log ((contDiff_const.mul
    (Real.contDiff_exp.comp contDiff_neg)).sub contDiff_const).contDiffOn fun t ht => ?_).neg
  have h : (1 / 2 : ℝ) < Real.exp (-t) := by
    rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), Real.log_inv]
    exact Real.exp_lt_exp.2 (neg_lt_neg ht)
  change 2 * Real.exp (-t) - 1 ≠ 0
  linarith

theorem deriv_shrink_pos (t : ℝ) : 0 < deriv shrink t := by
  have h : 0 < (1 + Real.exp (-t)) / 2 := by positivity
  have hd : HasDerivAt shrink (Real.exp (-t) / (1 + Real.exp (-t))) t := by
    have h1 := ((((hasDerivAt_neg t).exp.const_add 1).div_const 2).log h.ne').neg
    rw [div_div_div_cancel_right₀ two_ne_zero, mul_neg_one, neg_div, neg_neg] at h1
    exact h1
  rw [hd.deriv]
  positivity

theorem shrink_pos_iff (t : ℝ) : 0 < shrink t ↔ 0 < t := by
  show 0 < -Real.log ((1 + Real.exp (-t)) / 2) ↔ 0 < t
  rw [neg_pos, Real.log_neg_iff (by positivity), div_lt_one two_pos,
    show (2 : ℝ) = 1 + 1 by norm_num, add_lt_add_iff_left, Real.exp_lt_one_iff, neg_lt_zero]

theorem shrink_eq_zero_iff (t : ℝ) : t = 0 ↔ shrink t = 0 := by
  refine ⟨fun h => by subst h; show -Real.log ((1 + Real.exp (-0)) / 2) = 0; simp, fun h => ?_⟩
  have h0 : shrink (0 : ℝ) = 0 := by show -Real.log ((1 + Real.exp (-0)) / 2) = 0; simp
  exact shrink.injOn (mem_univ t) (mem_univ 0) (h.trans h0.symm)

/-- The collar coordinate on the half line. -/
def shrinkLine (t : (Ici 0 : Set ℝ)) : (Ici 0 : Set ℝ) :=
  ⟨shrink t, by
    rcases (show (0 : ℝ) ≤ t from t.2).lt_or_eq with h | h
    · exact ((shrink_pos_iff t).2 h).le
    · exact ((shrink_eq_zero_iff t).1 h.symm).ge⟩

/-- The coordinate of the second piece in terms of that of the first. -/
def overlapLine (t : (Ici 0 : Set ℝ)) : (Ici 0 : Set ℝ) :=
  ⟨max (overlap t) 0, mem_Ici.2 (le_max_right _ _)⟩

theorem symm_lineToInterval_overlapLine {t : (Ici 0 : Set ℝ)} (ht : 0 < (t : ℝ)) :
    unitInterval.symm (lineToInterval (overlapLine t)) = lineToInterval t := by
  have h : 0 < 1 - Real.exp (-t : ℝ) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have hv : (overlapLine t : ℝ) = -Real.log (1 - Real.exp (-t)) :=
    max_eq_left (show (0 : ℝ) ≤ overlap t from (overlap.map_source ht).le)
  ext
  simp [lineToInterval, hv, Real.exp_log h]

variable {n : ℕ} (M : Mfd.{u} n)

/-- The two pieces of the cylinder. -/
def piece : Bool → Stratification halfSpace (n + 1) (M.carrier × (Ici 0 : Set ℝ))
  | false => M.strat.prodHalf
  | true => M.strat.prodHalf.rev

/-- The inclusions of the two pieces. -/
def incl : Bool → M.carrier × (Ici 0 : Set ℝ) → M.carrier × unitInterval
  | false => Prod.map id lineToInterval
  | true => Prod.map id (unitInterval.symm ∘ lineToInterval)

theorem isOpenEmbedding_incl : ∀ b, IsOpenEmbedding (incl M b)
  | false => IsOpenEmbedding.id.prodMap isOpenEmbedding_lineToInterval
  | true => IsOpenEmbedding.id.prodMap
      (unitInterval.symmHomeomorph.isOpenEmbedding.comp isOpenEmbedding_lineToInterval)

theorem exists_mem_range_incl (x : M.carrier × unitInterval) : ∃ b, x ∈ range (incl M b) := by
  by_cases h : (x.2 : ℝ) < 1
  · obtain ⟨t, ht⟩ := range_lineToInterval.symm ▸
      (show x.2 ∈ {y : unitInterval | (y : ℝ) < 1} from h)
    exact ⟨false, (x.1, t), Prod.ext rfl ht⟩
  · have h' : (unitInterval.symm x.2 : ℝ) < 1 := by
      rw [unitInterval.coe_symm_eq]
      linarith [not_lt.1 h]
    obtain ⟨t, ht⟩ : unitInterval.symm x.2 ∈ range lineToInterval := by
      rw [range_lineToInterval]; exact h'
    exact ⟨true, (x.1, t), Prod.ext rfl (by simp [incl, ht])⟩

theorem pos_of_mem_range {b c : Bool} (hbc : b ≠ c) {p : M.carrier × (Ici 0 : Set ℝ)}
    (h : incl M b p ∈ range (incl M c)) : 0 < (p.2 : ℝ) := by
  obtain ⟨q, hq⟩ := h
  have h2 := congrArg (fun x : M.carrier × unitInterval => (x.2 : ℝ)) hq
  refine lt_of_le_of_ne p.2.2 fun h0 => ?_
  cases b <;> cases c <;> first | exact hbc rfl | skip
  all_goals simp [incl, lineToInterval, ← h0] at h2

theorem incl_comp_overlap {p : M.carrier × (Ici 0 : Set ℝ)} (hp : 0 < (p.2 : ℝ)) :
    incl M true ∘ Prod.map id overlapLine =ᶠ[𝓝 p] incl M false := by
  filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds hp)] with q hq
  exact Prod.ext rfl (symm_lineToInterval_overlapLine hq)

theorem compatible_incl (b c : Bool) (p : M.carrier × (Ici 0 : Set ℝ))
    (h : incl M b p ∈ range (incl M c)) :
    ∃ φ, (piece M b).IsOrientedIsoAt (piece M c) φ p ∧ incl M c ∘ φ =ᶠ[𝓝 p] incl M b := by
  have key : ∀ q : M.carrier × (Ici 0 : Set ℝ), 0 < (q.2 : ℝ) →
      M.strat.prodHalf.IsOrientedIsoAt M.strat.prodHalf.rev (Prod.map id overlapLine) q := by
    intro q hq
    exact M.strat.isOrientedIsoAt_reparam_rev overlap contDiffOn_overlap contDiffOn_overlap
      (fun t ht => ⟨fun _ => overlap.map_source ht, fun _ => ht⟩)
      (fun t ht => iff_of_false (ne_of_gt ht) (overlap.map_source ht).ne') q hq
      (Prod.map id overlapLine)
      (fun r hr => ⟨rfl, max_eq_left (show (0 : ℝ) ≤ overlap r.2 from (overlap.map_source hr).le)⟩)
      fun t ht => deriv_overlap_neg ht
  by_cases hbc : b = c
  · subst hbc
    exact ⟨id, Stratification.isOrientedIsoAt_id _ p, EventuallyEq.rfl⟩
  have hp := pos_of_mem_range M hbc h
  cases b <;> cases c
  · exact absurd rfl hbc
  · exact ⟨_, key p hp, incl_comp_overlap M hp⟩
  · let q : M.carrier × (Ici 0 : Set ℝ) := (p.1, overlapLine p.2)
    have hq : 0 < (q.2 : ℝ) :=
      lt_max_of_lt_left (show (0 : ℝ) < overlap p.2 from overlap.map_source hp)
    have hqp : Prod.map id overlapLine q = p := by
      refine Prod.ext rfl (Subtype.ext ?_)
      show max (overlap (max (overlap p.2) 0)) 0 = (p.2 : ℝ)
      rw [max_eq_left (show (0 : ℝ) ≤ overlap p.2 from (overlap.map_source hp).le)]
      show max (overlap (overlap p.2)) 0 = (p.2 : ℝ)
      rw [show overlap (overlap (p.2 : ℝ)) = p.2 from overlap.left_inv hp, max_eq_left hp.le]
    obtain ⟨ψ, hψ, hψq, hright, -⟩ := (key q hq).exists_inverse
    rw [hqp] at hψ hψq hright
    have ht : Tendsto ψ (𝓝 p) (𝓝 q) := by simpa only [ContinuousAt, hψq] using hψ.1.continuousAt
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [hright, ht.eventually (incl_comp_overlap M hq)] with z hz hz'
    exact hz'.symm.trans (congrArg (incl M true) hz)
  · exact absurd rfl hbc

/-- The stratification of the cylinder. -/
def strat : Stratification halfSpace (n + 1) (M.carrier × unitInterval) :=
  Stratification.glue (piece M) (incl M) (isOpenEmbedding_incl M) (exists_mem_range_incl M)
    (compatible_incl M) (Or.inr rfl)

theorem isOrientedIsoAt_incl (b : Bool) (p : M.carrier × (Ici 0 : Set ℝ)) :
    (piece M b).IsOrientedIsoAt (strat M) (incl M b) p :=
  Stratification.isOrientedIsoAt_glue (piece M) (incl M) (isOpenEmbedding_incl M)
    (exists_mem_range_incl M) (compatible_incl M) (Or.inr rfl) b p

theorem mem_interior_piece : ∀ b (p : M.carrier × (Ici 0 : Set ℝ)),
    p ∈ (piece M b).interior ↔ 0 < (p.2 : ℝ)
  | false, p => Stratification.mem_interior_prodHalf_iff _ p
  | true, p => by
    show p ∈ M.strat.prodHalf.rev.interior ↔ _
    rw [Stratification.interior_rev, Stratification.mem_interior_prodHalf_iff]

theorem mem_interior_iff (x : M.carrier × unitInterval) :
    x ∈ (strat M).interior ↔ 0 < (x.2 : ℝ) ∧ (x.2 : ℝ) < 1 := by
  obtain ⟨b, p, rfl⟩ := exists_mem_range_incl M x
  rw [Stratification.mem_interior_iff_of_isOrientedIsoAt (isOrientedIsoAt_incl M b p),
    mem_interior_piece]
  have h := Real.exp_pos (-(p.2 : ℝ))
  cases b <;> simp [incl, lineToInterval, h, Real.exp_lt_one_iff]

theorem piece_isFrontierFinite (b : Bool) {L : Set (Ici 0 : Set ℝ)} (hL : IsPreconnected L) :
    (piece M b).IsFrontierFinite (univ ×ˢ L) := by
  cases b <;> exact M.isFrontierFinite.prodHalf hL

theorem stratum_incl (b : Bool) (j : ℕ) (p : M.carrier × (Ici 0 : Set ℝ)) :
    incl M b p ∈ (strat M).stratum j ↔ p ∈ (piece M b).stratum j :=
  Stratification.mem_stratum_iff (isOrientedIsoAt_incl M b p).2.1.self_of_nhds j

theorem interior_isFrontierFinite : (strat M).IsFrontierFinite (strat M).interior := by
  refine Stratification.isFrontierFinite_of_cover (piece M) (incl M) (isOpenEmbedding_incl M)
    (fun x _ => exists_mem_range_incl M x) (fun b j p => stratum_incl M b j p) fun b => ?_
  have h : incl M b ⁻¹' (strat M).interior = univ ×ˢ {t : (Ici 0 : Set ℝ) | 0 < (t : ℝ)} := by
    ext p
    rw [mem_preimage, Stratification.mem_interior_iff_of_isOrientedIsoAt
      (isOrientedIsoAt_incl M b p), mem_interior_piece]
    simp
  rw [h]
  refine piece_isFrontierFinite M b ?_
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert isPreconnected_Ioi (a := (0 : ℝ))
  ext t
  exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ hs, fun ht => ⟨⟨t, mem_Ici.2 (le_of_lt ht)⟩, ht, rfl⟩⟩

theorem boundary_isFrontierFinite : (strat M).IsFrontierFinite (strat M).interiorᶜ := by
  refine Stratification.isFrontierFinite_of_cover (piece M) (incl M) (isOpenEmbedding_incl M)
    (fun x _ => exists_mem_range_incl M x) (fun b j p => stratum_incl M b j p) fun b => ?_
  have h : incl M b ⁻¹' (strat M).interiorᶜ = univ ×ˢ {zeroLine} := by
    ext p
    rw [mem_preimage, mem_compl_iff, Stratification.mem_interior_iff_of_isOrientedIsoAt
      (isOrientedIsoAt_incl M b p), mem_interior_piece]
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, not_lt]
    exact ⟨fun h => Subtype.ext (le_antisymm h p.2.2), fun h => h ▸ le_rfl⟩
  rw [h]
  exact piece_isFrontierFinite M b isPreconnected_singleton

theorem neatAt (x : M.carrier × unitInterval) : (strat M).NeatAt x := by
  obtain ⟨b, p, rfl⟩ := exists_mem_range_incl M x
  refine (Stratification.neatAt_iff_of_isOrientedIsoAt (isOrientedIsoAt_incl M b p)).2 ?_
  cases b
  · exact Stratification.neatAt_prodHalf _ p
  · exact (Stratification.neatAt_rev_iff _ p).2 (Stratification.neatAt_prodHalf _ p)

theorem mem_stratum_iff (j : ℕ) (x : M.carrier × unitInterval) :
    x ∈ (strat M).stratum j ↔ ∃ i, j = i + 1 ∧ x.1 ∈ M.strat.stratum i := by
  obtain ⟨b, p, rfl⟩ := exists_mem_range_incl M x
  rw [stratum_incl]
  have hfst : (incl M b p).1 = p.1 := by cases b <;> rfl
  have hstr : p ∈ (piece M b).stratum j ↔ p ∈ M.strat.prodHalf.stratum j := by cases b <;> rfl
  rw [hfst, hstr]
  cases j with
  | zero => exact iff_of_false (fun h => h.1) (by simp)
  | succ i => exact Stratification.mem_stratumOf_prodSkeleton.trans (by simp)

theorem meets_interior (T : Set (M.carrier × unitInterval)) (hT : T ∈ (strat M).strataIn univ) :
    (T ∩ (strat M).interior).Nonempty := by
  obtain ⟨j, x, ⟨hx, -⟩, rfl⟩ := hT
  have hsub : (fun s : unitInterval => (x.1, s)) '' univ ⊆ (strat M).stratum j ∩ univ := by
    rintro _ ⟨s, -, rfl⟩
    exact ⟨(mem_stratum_iff M j _).2 ((mem_stratum_iff M j x).1 hx), trivial⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨(x.1, ⟨1 / 2, hhalf⟩), ?_, (mem_interior_iff M _).2 (by norm_num)⟩
  exact (isPreconnected_univ.image _ (by fun_prop)).subset_connectedComponentIn
    ⟨x.2, trivial, rfl⟩ hsub ⟨_, trivial, rfl⟩

/-- The collar of an end of the cylinder. -/
def collarMap (b : Bool) : M.carrier × (Ici 0 : Set ℝ) → M.carrier × unitInterval :=
  incl M b ∘ Prod.map id shrinkLine

theorem isOrientedIsoAt_collarMap (b : Bool) (p : M.carrier × (Ici 0 : Set ℝ)) :
    (piece M b).IsOrientedIsoAt (strat M) (collarMap M b) p := by
  have h : M.strat.prodHalf.IsOrientedIsoAt M.strat.prodHalf (Prod.map id shrinkLine) p :=
    M.strat.isOrientedIsoAt_reparam shrink contDiffOn_shrink contDiffOn_shrink_symm
      (fun t _ => (shrink_pos_iff t).symm) (fun t _ => shrink_eq_zero_iff t) p (mem_univ _)
      (Prod.map id shrinkLine) (fun q _ => ⟨rfl, rfl⟩) fun t _ => deriv_shrink_pos t
  cases b
  · exact h.comp (isOrientedIsoAt_incl M false _)
  · exact h.rev.comp (isOrientedIsoAt_incl M true _)

theorem injective_collarMap (b : Bool) : Function.Injective (collarMap M b) :=
  (isOpenEmbedding_incl M b).injective.comp (Function.injective_id.prodMap fun s t h =>
    Subtype.ext (shrink.injOn (mem_univ _) (mem_univ _) (congrArg Subtype.val h)))

theorem collarMap_false_lt_half (p : M.carrier × (Ici 0 : Set ℝ)) :
    ((collarMap M false p).2 : ℝ) < 1 / 2 := by
  show 1 - Real.exp (- -Real.log ((1 + Real.exp (-(p.2 : ℝ))) / 2)) < 1 / 2
  rw [neg_neg, Real.exp_log (by positivity)]
  linarith [Real.exp_pos (-(p.2 : ℝ))]

theorem half_lt_collarMap_true (p : M.carrier × (Ici 0 : Set ℝ)) :
    1 / 2 < ((collarMap M true p).2 : ℝ) := by
  show 1 / 2 < 1 - (1 - Real.exp (- -Real.log ((1 + Real.exp (-(p.2 : ℝ))) / 2)))
  rw [neg_neg, Real.exp_log (by positivity)]
  linarith [Real.exp_pos (-(p.2 : ℝ))]

theorem collarMap_zero (b : Bool) (y : M.carrier) :
    collarMap M b (y, zeroLine) = (y, cond b 1 0) := by
  have h : (shrinkLine zeroLine : ℝ) = 0 := (shrink_eq_zero_iff 0).1 rfl
  cases b <;>
    · refine Prod.ext rfl (Subtype.ext ?_)
      simp [collarMap, incl, h, lineToInterval]

end Cylinder

end OrientedStratified
