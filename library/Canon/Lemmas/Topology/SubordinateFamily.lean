/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Families of functions subordinate to a cover

A continuous map to the space `C₀(I, ℝ)` is a family of continuous functions that is uniformly small
near each point, up to finitely many of them.  If each open cover has a subordinate family of this
kind, the space is paracompact; over a compact Hausdorff space such a family extends from a closed
set.

## Main definitions

* `Supplements.IsSubordinateAt`: a family of numbers that is subordinate to a cover at a point.

## Main results

* `Supplements.exists_isSubordinateAt`: the extension of subordinate families.
* `Supplements.exists_locallyFinite_of_subordinate`: a locally finite refinement.
* `Supplements.t2Space_of_subordinate`: a criterion for Hausdorff spaces.
-/

open Filter Set Topology ZeroAtInfty

namespace Supplements

variable {K I : Type*} [TopologicalSpace K] [TopologicalSpace I] [DiscreteTopology I]

omit [DiscreteTopology I] in
/-- The coordinates of `C₀(I, ℝ)` are continuous. -/
theorem continuous_zeroAtInfty_apply (i : I) : Continuous fun φ : C₀(I, ℝ) => φ i :=
  (continuous_eval_const (F := BoundedContinuousFunction I ℝ) i).comp
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous

/-- The coordinates of a map to `C₀(I, ℝ)` are uniformly small near each point. -/
theorem tendsto_zeroAtInfty (F : C(K, C₀(I, ℝ))) (k : K) :
    Tendsto (fun p : K × I => F p.1 p.2) (𝓝 k ×ˢ cofinite) (𝓝 0) := by
  have h1 : Tendsto (fun p : K × I => (F p.1 - F k) p.2) (𝓝 k ×ˢ cofinite) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => ‖F p.1 - F k‖)
      (fun p => (F p.1 - F k).toBCF.norm_coe_le_norm p.2) ?_
    have h := ((F.continuous.tendsto k).sub_const (F k)).norm
    rw [sub_self, norm_zero] at h
    exact h.comp tendsto_fst
  have h2 := (F k).zero_at_infty'
  rw [cocompact_eq_cofinite] at h2
  have h := h1.add (h2.comp tendsto_snd)
  rw [add_zero] at h
  exact h.congr fun p => sub_add_cancel (F p.1 p.2) (F k p.2)

/-- Continuous functions which are uniformly small near each point give a map to `C₀(I, ℝ)`. -/
theorem exists_eq_zeroAtInfty {f : K → I → ℝ} (hf : ∀ i, Continuous fun k => f k i)
    (h : ∀ k, Tendsto (fun p : K × I => f p.1 p.2) (𝓝 k ×ˢ cofinite) (𝓝 0)) :
    ∃ F : C(K, C₀(I, ℝ)), ∀ k i, F k i = f k i := by
  refine ⟨⟨fun k => ⟨⟨f k, continuous_of_discreteTopology⟩, ?_⟩, ?_⟩, fun _ _ => rfl⟩
  · rw [cocompact_eq_cofinite]
    exact (h k).comp ((tendsto_const_nhds (x := k)).prodMk tendsto_id)
  · refine continuous_iff_continuousAt.2 fun k => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1
      (Metric.tendsto_nhds.1 (h k) (ε / 4) (by positivity))
    filter_upwards [hp, (eventually_all_finite (eventually_cofinite.1 hq)).2 fun i _ =>
      Metric.tendsto_nhds.1 (hf i).continuousAt (ε / 2) (by positivity)] with y hy hy'
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist,
      BoundedContinuousFunction.dist_le (by positivity)]
    intro i
    by_cases hi : q i
    · have h1 := hpq hy hi
      have h2 := hpq hp.self_of_nhds hi
      have h3 := dist_triangle_right (f y i) (f k i) 0
      change dist (f y i) (f k i) ≤ _
      dsimp only at h1 h2
      linarith
    · exact (hy' i hi).le

/-- The family `φ` of numbers is **subordinate** to a cover `V` at the point `k`: it is nonnegative,
not zero, and positive only at members of the cover which contain `k`. -/
def IsSubordinateAt (V : I → Set K) (k : K) (φ : C₀(I, ℝ)) : Prop :=
  φ ≠ 0 ∧ ∀ i, 0 ≤ φ i ∧ (φ i ≠ 0 → k ∈ V i)

/-- Over a compact Hausdorff space a family that is subordinate to a cover on the zeros of `ρ` can
be changed elsewhere to one that is subordinate. -/
theorem exists_isSubordinateAt [CompactSpace K] [T2Space K] {V : I → Set K}
    (hV : ∀ i, IsOpen (V i)) (hc : ∀ k, ∃ i, k ∈ V i) (ρ : C(K, ℝ)) (hρ : ∀ k, 0 ≤ ρ k)
    (E : C(K, C₀(I, ℝ))) (hE : ∀ k, ρ k = 0 → IsSubordinateAt V k (E k)) :
    ∃ f : C(K, C₀(I, ℝ)), (∀ k, ρ k = 0 → f k = E k) ∧ ∀ k, IsSubordinateAt V k (f k) := by
  classical
  have hS : IsClosed {k | ρ k = 0} := isClosed_eq ρ.continuous continuous_const
  -- each coordinate, cut down to its member of the cover
  have h1 (i : I) : ∃ g : C(K, ℝ), (∀ k, ρ k = 0 → g k = E k i) ∧ ∀ k, k ∉ V i → g k = 0 := by
    have h0 (k) (hk : k ∉ V i) : (if ρ k = 0 then E k i else 0) = 0 := by
      split_ifs with h
      exacts [not_not.1 fun h' => hk (((hE k h).2 i).2 h'), rfl]
    have hF : ContinuousOn (fun k => if ρ k = 0 then E k i else 0) ({k | ρ k = 0} ∪ (V i)ᶜ) :=
      (((continuous_zeroAtInfty_apply i).comp E.continuous).continuousOn.congr
        fun k hk => if_pos hk).union_of_isClosed (continuousOn_const.congr h0) hS
          (hV i).isClosed_compl
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hS.union (hV i).isClosed_compl)
      ⟨_, continuousOn_iff_continuous_domRestrict.1 hF⟩
    have hg (k) (hk : k ∈ {k | ρ k = 0} ∪ (V i)ᶜ) : g k = if ρ k = 0 then E k i else 0 :=
      congrArg (fun f : C(_, ℝ) => f ⟨k, hk⟩) hg
    exact ⟨g, fun k hk => (hg k (Or.inl hk)).trans (if_pos hk),
      fun k hk => (hg k (Or.inr hk)).trans (h0 k hk)⟩
  choose g hg hgV using h1
  obtain ⟨θ, hθ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV
    fun k _ => mem_iUnion.2 (hc k)
  have hθ (i k) (hk : k ∉ V i) : θ i k = 0 := image_eq_zero_of_notMem_tsupport fun h => hk (hθ i h)
  have hm (i k) : 0 ≤ min (max (g i k) 0) |E k i| := le_min (le_max_right _ _) (abs_nonneg _)
  have hE' (i : I) : Continuous fun k => E k i := (continuous_zeroAtInfty_apply i).comp E.continuous
  obtain ⟨f, hf⟩ := exists_eq_zeroAtInfty
    (f := fun k i => min (max (g i k) 0) |E k i| + ρ k * θ i k)
    (fun i => (((g i).continuous.max continuous_const).min (hE' i).abs).add
      (ρ.continuous.mul (θ i).continuous)) fun k => by
      have h1 := (tendsto_zeroAtInfty E k).abs
      rw [abs_zero] at h1
      have h2 : (fun p : K × I => ρ p.1 * θ p.2 p.1) =ᶠ[𝓝 k ×ˢ cofinite] fun _ => 0 :=
        (tendsto_snd.eventually θ.locallyFinite.finite_nonempty_of_compact.compl_mem_cofinite).mono
          fun p hp => mul_eq_zero_of_right _ (not_not.1 fun h => hp ⟨p.1, h⟩)
      have h := (squeeze_zero (fun p => hm p.2 p.1) (fun p => min_le_right _ _) h1).add
        (tendsto_const_nhds.congr' h2.symm)
      rwa [add_zero] at h
  have h0 (k) (hk : ρ k = 0) : f k = E k := ZeroAtInftyContinuousMap.ext fun i => by
    rw [hf, hk, hg i k hk, max_eq_left ((hE k hk).2 i).1, abs_of_nonneg ((hE k hk).2 i).1, min_self,
      zero_mul, add_zero]
  have hρθ (i k) : 0 ≤ ρ k * θ i k := mul_nonneg (hρ k) (θ.nonneg i k)
  refine ⟨f, h0, fun k => ⟨fun h => ?_, fun i => ⟨hf k i ▸ add_nonneg (hm i k) (hρθ i k), ?_⟩⟩⟩
  · by_cases hk : ρ k = 0
    · exact (hE k hk).1 (h0 k hk ▸ h)
    · obtain ⟨i, hi⟩ := θ.exists_pos (mem_univ k)
      have h1 := hf k i
      rw [h, ZeroAtInftyContinuousMap.zero_apply] at h1
      have h2 := mul_pos ((hρ k).lt_of_ne' hk) hi
      linarith [hm i k]
  · contrapose!
    intro hk
    rw [hf, hgV i k hk, hθ i k hk, max_self, min_eq_left (abs_nonneg _), mul_zero, add_zero]

/-- A cover with a subordinate family of functions has a locally finite refinement. -/
theorem exists_locallyFinite_of_subordinate {U : I → Set K} (φ : C(K, C₀(I, ℝ)))
    (h : ∀ y, IsSubordinateAt U y (φ y)) : ∃ W : I → Set K, (∀ i, IsOpen (W i)) ∧
      ⋃ i, W i = univ ∧ LocallyFinite W ∧ ∀ i, W i ⊆ U i := by
  have hφ (i : I) : Continuous fun y => φ y i := (continuous_zeroAtInfty_apply i).comp φ.continuous
  refine ⟨fun i => {y | ‖φ y‖ < 2 * φ y i}, fun i => isOpen_lt φ.continuous.norm
    (continuous_const.mul (hφ i)), eq_univ_of_forall fun y => mem_iUnion.2 ?_, fun y => ?_,
    fun i y hy => ((h y).2 i).2 fun h0 => ?_⟩
  · by_contra! h'
    have h0 := norm_pos_iff.2 (h y).1
    have h1 : ‖φ y‖ ≤ ‖φ y‖ / 2 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (by positivity)]
      intro i
      have h2 : 2 * φ y i ≤ ‖φ y‖ := not_lt.1 (h' i)
      change |φ y i| ≤ _
      rw [abs_of_nonneg ((h y).2 i).1, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      linarith
    linarith
  · have h0 := norm_pos_iff.2 (h y).1
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1
      ((tendsto_zeroAtInfty φ y).eventually_lt_const (by positivity : 0 < ‖φ y‖ / 4))
    refine ⟨_, hp.and (φ.continuous.norm.continuousAt.eventually_const_lt (half_lt_self h0)),
      (eventually_cofinite.1 hq).subset ?_⟩
    rintro i ⟨x, hx : ‖φ x‖ < 2 * φ x i, hx'⟩ hi
    have h1 : φ x i < ‖φ y‖ / 4 := hpq hx'.1 hi
    have h2 : ‖φ y‖ / 2 < ‖φ x‖ := hx'.2
    linarith
  · rw [mem_ofPred, h0, mul_zero] at hy
    exact (norm_nonneg _).not_gt hy

/-- A space with closed points is Hausdorff if its covers have subordinate families of functions. -/
theorem t2Space_of_subordinate [T1Space K] (h : ∀ U : Bool → Set K, (∀ i, IsOpen (U i)) →
    (∀ y, ∃ i, y ∈ U i) → ∃ φ : C(K, C₀(Bool, ℝ)), ∀ y, IsSubordinateAt U y (φ y)) : T2Space K := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨φ, hφ⟩ := h (fun i => {bif i then a else b}ᶜ) (fun i => isClosed_singleton.isOpen_compl)
    fun y => (eq_or_ne y a).elim (fun h => ⟨false, fun h' => hab (h.symm.trans h')⟩)
      fun h => ⟨true, h⟩
  have h1 : φ b false = 0 := not_not.1 fun h => ((hφ b).2 false).2 h rfl
  have h2 : φ a true = 0 := not_not.1 fun h => ((hφ a).2 true).2 h rfl
  refine separated_by_continuous ((continuous_zeroAtInfty_apply false).comp φ.continuous) fun h =>
    (hφ a).1 (ZeroAtInftyContinuousMap.ext fun i => ?_)
  cases i
  exacts [h.trans h1, h2]

end Supplements
