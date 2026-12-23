/-
Squashed forms regular along strata have base parts as flat limits.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BasePart
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SquashVelocity
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Strata

/-!
# Squashed readings at a stratum

A form regular along strata, read by coordinates continuous near the stratum and squashed linear
heights, some of which vanish on it and are among its scales and the others not on it, tends to
its value on the stratum, on velocities which respect the scales, when its parts grow of orders
below half the number of normal vectors.  The value at width and radius `r` of each part with a
height vanishing on the stratum then is small like a power of `r`, as width and height move at
most like their square roots.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.squashedReading`: the pull-back by point and heights.
* `QuantisationTheory.BVBFV.ClusterLimit.baseReading`: the pull-back by the heights not vanishing.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_isFlatLimit_squashedReading`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Metric Function BVBFV
open scoped Topology ContDiff
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Parts

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {q : ℕ} {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

/-- The sign of a height. -/
def heightSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else -1

theorem heightSign_mul_self (t : ℝ) : heightSign t * heightSign t = 1 := by
  unfold heightSign; split <;> norm_num

theorem heightSign_mul_abs (t : ℝ) : heightSign t * |t| = t := by
  rcases lt_or_ge 0 t with h | h
  · rw [heightSign, if_pos h, abs_of_pos h, one_mul]
  · rw [heightSign, if_neg h.not_gt, abs_of_nonpos h, neg_one_mul, neg_neg]

omit [NormedSpace ℝ X] in
theorem heightSign_eventuallyEq {f : X → ℝ} {s : Set X} {x : X} (hf : ContinuousWithinAt f s x)
    (hx : f x ≠ 0) : ∀ᶠ y in 𝓝[s] x, heightSign (f y) = heightSign (f x) := by
  rcases hx.lt_or_gt with h | h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with y hy
    simp [heightSign, hy.not_gt, h.not_gt]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with y hy
    simp [heightSign, hy, h]

/-- A stratum sum only sees its own heights. -/
theorem stratumSum_keepHeights (S : Finset ι) (z : X × (ι → ℝ)) (v : Fin q → X × (ι → ℝ)) :
    stratumSum S F (keepHeights S z) (keepHeights S ∘ v) = stratumSum S F z v := by
  simp only [stratumSum, linearPullback, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp only [keepHeights_keepHeights (Finset.mem_powerset.1 hT), comp_def]

/-- A stratum sum is the part with the signs of its heights. -/
theorem stratumSum_apply_eq_strataPart (S : Finset ι) (z : X × (ι → ℝ)) (v : Fin q → X × (ι → ℝ)) :
    stratumSum S F z v = strataPart S (fun j => decide (0 < z.2 j)) F
      (z.1, fun j : S => |z.2 j|) fun s => ((v s).1, fun j : S => heightSign (z.2 j) * (v s).2 j) := by
  have hc : ∀ j : S, (if decide (0 < z.2 j) then (1 : ℝ) else -1) = heightSign (z.2 j) := fun j => by
    simp [heightSign]
  have hpt : signedHeights S (fun j => decide (0 < z.2 j)) (z.1, fun j : S => |z.2 j|) =
      keepHeights S z := by
    rw [signedHeights_apply, keepHeights_apply]
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i ∈ S <;> simp only [hi, dif_pos, dif_neg, not_false_iff, if_true, if_false]
    exact (congrArg (· * |z.2 i|) (hc ⟨i, hi⟩)).trans (heightSign_mul_abs _)
  rw [← stratumSum_keepHeights, strataPart, linearPullback,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hpt]
  refine congrArg _ (funext fun s => ?_)
  rw [comp_apply, comp_apply, signedHeights_apply, keepHeights_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i ∈ S <;> simp only [hi, dif_pos, dif_neg, not_false_iff, if_true, if_false]
  rw [hc ⟨i, hi⟩, ← mul_assoc, heightSign_mul_self, one_mul]

/-- A form is the sum of the stratum sums of the heights which do not vanish. -/
theorem apply_eq_sum_stratumSum (s : Finset ι) (z : X × (ι → ℝ)) (v : Fin q → X × (ι → ℝ))
    (hz : ∀ i ∉ s, z.2 i = 0) (hv : ∀ l, ∀ i ∉ s, (v l).2 i = 0) :
    F z v = ∑ S ∈ s.powerset, stratumSum S F z v := by
  have hkeep : ∀ x : X × (ι → ℝ), (∀ i ∉ s, x.2 i = 0) → keepHeights s x = x := fun x hx => by
    rw [keepHeights_apply]
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, hx i hi]
  have h := sum_powerset_alternating s fun T => linearPullback (keepHeights T) F z v
  simp only [stratumSum, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    h]
  simp [linearPullback, comp_def, hkeep z hz, fun l => hkeep (v l) (hv l)]

omit [DecidableEq ι] [Fintype ι] in
/-- Velocities of the coordinate vectors multiply to powers of their number. -/
theorem prod_elim_eq_prod_rpow {κ σ : Type*} [Fintype σ] [DecidableEq σ] (ρ : σ → ℝ)
    (hρ : ∀ j, 0 < ρ j) (w : Fin q → κ ⊕ σ) :
    ∏ l, Sum.elim (fun _ => 1) ρ (w l) = ∏ j, ρ j ^ normalCount w j := by
  simp only [normalCount, Finset.sum_apply, Real.rpow_sum_of_pos (hρ _)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rcases w l with a | j
  · simp [normalOrder]
  · rw [Finset.prod_eq_single j (fun i _ hi => by simp [normalOrder, hi]) (by simp)]
    simp [normalOrder]

variable {κ : Type*} [Fintype κ] {b : Basis κ ℝ X} {U : Set X}

/-- **The bound of a part** on vectors whose heights move at most by `ρ`, over a compact set. -/
theorem exists_strataPart_le [FiniteDimensional ℝ X] (S : Finset ι) (c : S → Bool)
    (k : (Fin q → κ ⊕ S) → S → ℝ)
    (hk : ∀ w, HasOrder U 0 (k w) fun z => strataPart S c F z fun l => heightVector b (w l))
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (T A : ℝ) :
    ∃ C : (Fin q → κ ⊕ S) → ℝ, (∀ w, 0 ≤ C w) ∧ ∀ u ∈ K, ∀ t : S → ℝ, (∀ j, t j ∈ Ioc 0 T) →
      ∀ ρ : S → ℝ, (∀ j, 0 < ρ j) → ∀ v : Fin q → X × (S → ℝ),
        (∀ l, ‖(v l).1‖ ≤ A ∧ ∀ j, |(v l).2 j| ≤ ρ j) →
          |strataPart S c F (u, t) v| ≤ ∑ w, C w * ∏ j, ρ j ^ normalCount w j * t j ^ (-k w j) := by
  classical
  choose! C hC using fun (w : Fin q → κ ⊕ S) x (hx : x ∈ U) => hasOrder_zero.1 (hk w) x hx T
  choose s hsK hcov using fun w => hK.elim_nhds_subcover (fun x => {u | ∀ t : S → ℝ,
    (∀ j, t j ∈ Ioc 0 T) → ‖strataPart S c F (u, t) fun l => heightVector b (w l)‖ ≤
      C w x * ∏ j, t j ^ (-k w j)}) fun x hx => hC w x (hKU hx)
  set K₁ := 1 + |A| * ∑ a, ‖(b.coord a).toContinuousLinearMap‖
  have hK₁ : 1 ≤ K₁ := le_add_of_nonneg_right
    (mul_nonneg (abs_nonneg A) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  refine ⟨fun w => K₁ ^ q * ∑ x ∈ s w, |C w x|, fun w => by positivity,
    fun u hu t ht ρ hρ v hv => ?_⟩
  have hdec : ∀ l, v l = ∑ o, Sum.elim (fun a => b.repr (v l).1 a) (v l).2 o • heightVector b o :=
    fun l => by
    rw [Fintype.sum_sum_type]
    refine Prod.ext ?_ ?_
    · simp [heightVector, Prod.fst_sum, b.sum_repr]
    · funext i
      simp [heightVector, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [funext hdec, ← ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    ContinuousMultilinearMap.map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod,
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap, Finset.prod_mul_distrib,
    ← prod_elim_eq_prod_rpow ρ hρ w]
  have hslot : ∀ l, |Sum.elim (fun a => b.repr (v l).1 a) (v l).2 (w l)| ≤
      K₁ * Sum.elim (fun _ => 1) ρ (w l) := fun l => by
    rcases w l with a | j
    · simp only [Sum.elim_inl, mul_one]
      refine (((b.coord a).toContinuousLinearMap.le_opNorm (v l).1).trans ?_).trans
        (le_add_of_nonneg_left zero_le_one)
      rw [mul_comm |A|]
      exact mul_le_mul (Finset.single_le_sum (f := fun a => ‖(b.coord a).toContinuousLinearMap‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ a)) ((hv l).1.trans (le_abs_self A))
        (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    · exact ((hv l).2 j).trans (le_mul_of_one_le_left (hρ j).le hK₁)
  have hel : ∀ l, 0 ≤ Sum.elim (fun _ => 1) ρ (w l) := fun l => by
    rcases w l with a | j
    · exact zero_le_one
    · exact (hρ j).le
  obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (hcov w hu)
  have hP : 0 ≤ ∏ j, t j ^ (-k w j) :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (ht j).1.le _
  refine (mul_le_mul (Finset.prod_le_prod (fun l _ => abs_nonneg _) fun l _ => hslot l)
    (((Real.norm_eq_abs _).symm.le.trans (hux t ht)).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun x => |C w x|)
        (fun _ _ => abs_nonneg _) hx)) hP))
    (abs_nonneg _) (Finset.prod_nonneg fun l _ => mul_nonneg (zero_le_one.trans hK₁) (hel l))
    ).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

variable [FiniteDimensional ℝ X]

/-- **A part with a small height is small**, on velocities moving heights like their square roots,
when it grows of orders below half the numbers of normal vectors. -/
theorem exists_stratumSum_le
    (hord : ∀ (T : Finset ι) (c : T → Bool) (w : Fin q → κ ⊕ T), ∃ k : T → ℝ,
      (∀ j, k j < normalCount w j / 2) ∧
        HasOrder U 0 k fun z => strataPart T c F z fun l => heightVector b (w l))
    (B S : Finset ι) (hSB : ¬S ⊆ B) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) {T A : ℝ}
    (hT : 0 ≤ T) (hA : 0 < A) (ξ : ℝ) :
    ∃ κ' : ℝ → ℝ, Tendsto κ' (𝓝[>] 0) (𝓝 0) ∧ (∀ r, 0 ≤ r → 0 ≤ κ' r) ∧
      ∀ r, 0 ≤ r → ∀ u ∈ K, ∀ t : ι → ℝ, (∀ j ∈ S, t j ≠ 0) → (∀ i, |t i| ≤ T) →
        (∀ i ∉ B, |t i| ≤ r * T) → ∀ v : Fin q → X × (ι → ℝ),
          (∀ l, ‖(v l).1‖ ≤ ξ ∧ ∀ i, |(v l).2 i| ≤ A * √|t i|) →
            |stratumSum S F (u, t) v| ≤ κ' r := by
  classical
  obtain ⟨i₀, hi₀, hi₀B⟩ := Finset.not_subset.1 hSB
  let j₀ : S := ⟨i₀, hi₀⟩
  choose k hk hkord using hord S
  choose C hC0 hC using fun c : S → Bool =>
    exists_strataPart_le (b := b) S c (k c) (hkord c) hK hKU T ξ
  let e : (S → Bool) → (Fin q → κ ⊕ S) → S → ℝ := fun c w j => normalCount w j / 2 - k c w j
  have he : ∀ c w j, 0 < e c w j := fun c w j => sub_pos.2 (hk c w j)
  let M : (S → Bool) → (Fin q → κ ⊕ S) → ℝ := fun c w =>
    C c w * ∏ j : S, A ^ normalCount w j * max 1 (T ^ e c w j)
  have hM : ∀ c w, 0 ≤ M c w := fun c w => mul_nonneg (hC0 c w) (Finset.prod_nonneg fun j _ =>
    mul_nonneg (Real.rpow_nonneg hA.le _) (zero_le_one.trans (le_max_left _ _)))
  refine ⟨fun r => ∑ c, ∑ w, M c w * (r * T) ^ e c w j₀, ?_, fun r hr => Finset.sum_nonneg
    fun c _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (hM c w) (Real.rpow_nonneg (mul_nonneg hr hT) _),
    fun r hr u hu t ht htT htr v hv => ?_⟩
  · rw [show (0 : ℝ) = ∑ _c : S → Bool, ∑ _w : Fin q → κ ⊕ S, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun w _ => ?_
    have h1 : Tendsto (fun r : ℝ => (r * T) ^ e c w j₀) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (he c w j₀).ne'] using
        ((continuous_id.mul (continuous_const (y := T))).rpow_const
          fun _ => Or.inr (he c w j₀).le).tendsto 0
    simpa using (h1.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (M c w)
  set c : S → Bool := fun j => decide (0 < t j)
  have htp : ∀ j : S, 0 < |t j| := fun j => abs_pos.2 (ht j j.2)
  rw [stratumSum_apply_eq_strataPart]
  refine (hC c u hu (fun j => |t j|) (fun j => ⟨htp j, htT j⟩) (fun j : S => A * √|t j|)
    (fun j => mul_pos hA (Real.sqrt_pos.2 (htp j)))
    (fun l => ((v l).1, fun j : S => heightSign (t j) * (v l).2 j))
    fun l => ⟨(hv l).1, fun j => ?_⟩).trans ?_
  · have h1 : |heightSign (t j)| = 1 := by unfold heightSign; split <;> simp
    rw [abs_mul, h1, one_mul]
    exact (hv l).2 j
  refine le_trans ?_ (Finset.single_le_sum (fun c' _ => Finset.sum_nonneg fun w _ =>
    mul_nonneg (hM c' w) (Real.rpow_nonneg (mul_nonneg hr hT) _)) (Finset.mem_univ c))
  refine Finset.sum_le_sum fun w _ => ?_
  have hterm : ∀ j : S, (A * √|t j|) ^ normalCount w j * |t j| ^ (-k c w j) =
      A ^ normalCount w j * |t j| ^ e c w j := fun j => by
    rw [Real.mul_rpow hA.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (htp j).le,
      mul_assoc, ← Real.rpow_add (htp j)]
    congr 2
    simp only [e]
    ring
  simp only [hterm, M, Finset.prod_mul_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ =>
    Real.rpow_nonneg hA.le _)) (hC0 c w)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), mul_comm]
  refine mul_le_mul ?_ (Real.rpow_le_rpow (htp j₀).le (htr i₀ hi₀B) (he c w j₀).le)
    (Real.rpow_nonneg (htp j₀).le _)
    (Finset.prod_nonneg fun j _ => zero_le_one.trans (le_max_left _ _))
  refine (Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (htp j).le _) fun j _ =>
    (Real.rpow_le_rpow (htp j).le (htT j) (he c w j).le).trans (le_max_right 1 _)).trans ?_
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset _ _)
    (fun j _ => zero_le_one.trans (le_max_left _ _)) fun j _ _ => le_max_left _ _

/-- **The rest of the strata sums is small**: those with a height outside `B`. -/
theorem exists_restStrata_le
    (hord : ∀ (T : Finset ι) (c : T → Bool) (w : Fin q → κ ⊕ T), ∃ k : T → ℝ,
      (∀ j, k j < normalCount w j / 2) ∧
        HasOrder U 0 k fun z => strataPart T c F z fun l => heightVector b (w l))
    (B : Finset ι) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) {T A : ℝ} (hT : 0 ≤ T)
    (hA : 0 < A) (ξ : ℝ) :
    ∃ κ' : ℝ → ℝ, Tendsto κ' (𝓝[>] 0) (𝓝 0) ∧
      ∀ r, 0 ≤ r → ∀ u ∈ K, ∀ t : ι → ℝ, (∀ i ∈ B, t i ≠ 0) → (∀ i, |t i| ≤ T) →
        (∀ i ∉ B, |t i| ≤ r * T) → ∀ v : Fin q → X × (ι → ℝ),
          (∀ l, ‖(v l).1‖ ≤ ξ ∧ ∀ i, |(v l).2 i| ≤ A * √|t i|) →
            |F (u, t) v - ∑ S ∈ B.powerset, stratumSum S F (u, t) v| ≤ κ' r := by
  classical
  have key : ∀ S : Finset ι, ∃ κ' : ℝ → ℝ, Tendsto κ' (𝓝[>] 0) (𝓝 0) ∧
      (∀ r, 0 ≤ r → 0 ≤ κ' r) ∧ (¬S ⊆ B → ∀ r, 0 ≤ r → ∀ u ∈ K, ∀ t : ι → ℝ,
        (∀ j ∈ S, t j ≠ 0) → (∀ i, |t i| ≤ T) → (∀ i ∉ B, |t i| ≤ r * T) →
          ∀ v : Fin q → X × (ι → ℝ), (∀ l, ‖(v l).1‖ ≤ ξ ∧ ∀ i, |(v l).2 i| ≤ A * √|t i|) →
            |stratumSum S F (u, t) v| ≤ κ' r) := fun S => by
    by_cases hS : S ⊆ B
    · exact ⟨0, tendsto_const_nhds, fun _ _ => le_rfl, fun h => absurd hS h⟩
    · obtain ⟨κ', h1, h2, h3⟩ := exists_stratumSum_le hord B S hS hK hKU hT hA ξ
      exact ⟨κ', h1, h2, fun _ => h3⟩
  choose κ' hκ' hκ'0 hκ'le using key
  refine ⟨fun r => ∑ S, κ' S r, by simpa using tendsto_finsetSum _ fun S _ => hκ' S,
    fun r hr u hu t hB htT htr v hv => ?_⟩
  set s : Finset ι := Finset.univ.filter fun i => t i ≠ 0
  have hts : ∀ i ∉ s, t i = 0 := fun i hi => by simpa [s] using hi
  have hBs : B ⊆ s := fun i hi => by simp [s, hB i hi]
  have hvs : ∀ l, ∀ i ∉ s, (v l).2 i = 0 := fun l i hi =>
    abs_nonpos_iff.1 (by simpa [hts i hi] using (hv l).2 i)
  rw [apply_eq_sum_stratumSum s (u, t) v hts hvs, ← Finset.sum_sdiff (Finset.powerset_mono.2 hBs),
    add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun S hS => hκ'le S (fun h => (Finset.mem_sdiff.1 hS).2
    (Finset.mem_powerset.2 h)) r hr u hu t (fun j hj => ?_) htT htr v hv).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => hκ'0 S r hr)
  simpa [s] using Finset.mem_powerset.1 (Finset.mem_sdiff.1 hS).1 hj

end Parts

variable {n : ℕ} {J K : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {R : Z →L[ℝ] Z} {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {S : Set Z} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} {q : ℕ}

/-- The pull-back of `F` by the point `φ`, moved by `φ'`, and the heights squashed with the
width. -/
def squashedReading (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ) (φ : Z → X)
    (φ' : Z → Z →L[ℝ] X) (a : ι → Z →L[ℝ] ℝ) (h : ℝ) (w : Z) : (Z × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  (F (φ w, fun i => signedSquash h (a i w))).compContinuousLinearMap
    (((φ' w).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod (ContinuousLinearMap.pi fun i =>
      fderiv ℝ (fun v : Z × ℝ => signedSquash v.2 (a i v.1)) (w, h)))

variable [Fintype ι] [DecidableEq ι]

/-- The pull-back of `F` by the point and the heights in `B`, the others put zero. -/
def baseReading (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ) (φ : Z → X)
    (φ' : Z → Z →L[ℝ] X) (a : ι → Z →L[ℝ] ℝ) (B : Finset ι) (w : Z) : Z [⋀^Fin q]→L[ℝ] ℝ :=
  (linearPullback (keepHeights B) F (φ w, fun i => a i w)).compContinuousLinearMap
    ((φ' w).prod (ContinuousLinearMap.pi a))

variable {κ : Type*} {b : Basis κ ℝ X} {U : Set X}
  {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ} {φ : Z → X} {φ' : Z → Z →L[ℝ] X}
  {a : ι → Z →L[ℝ] ℝ} {B : Finset ι} {O : Set Z}

/-- The base reading is the sum of the stratum sums of its heights. -/
theorem baseReading_apply (w : Z) (v : Fin q → Z) :
    baseReading F φ φ' a B w v = ∑ T ∈ B.powerset, stratumSum T F (φ w, fun i => a i w)
      fun l => (φ' w (v l), fun i => a i (v l)) := by
  have h := sum_powerset_alternating B fun T =>
    linearPullback (keepHeights T) F (φ w, fun i => a i w) fun l => (φ' w (v l), fun i => a i (v l))
  simp only [stratumSum, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, h]
  rfl

/-- **The base reading is continuous** where its heights do not vanish. -/
theorem continuousOn_baseReading [FiniteDimensional ℝ Z] [FiniteDimensional ℝ X]
    (hF : IsStrataRegular b U F) (hφ : ContinuousOn φ O) (hφ' : ContinuousOn φ' O)
    (hmap : MapsTo φ O U) :
    ContinuousOn (baseReading F φ φ' a B) (O ∩ {w | ∀ i ∈ B, a i w ≠ 0}) := by
  intro w hw
  set W : Set Z := O ∩ {w | ∀ i ∈ B, a i w ≠ 0}
  let L : (T : Finset ι) → Z → Z →L[ℝ] X × (T → ℝ) := fun T p =>
    (φ' p).prod (ContinuousLinearMap.pi fun j : T => heightSign (a j w) • a j)
  let G : Finset ι → Z → Z [⋀^Fin q]→L[ℝ] ℝ := fun T p =>
    (strataPart T (fun j => decide (0 < a j w)) F (φ p, fun j : T => |a j p|)
      ).compContinuousLinearMap (L T p)
  have hG : ContinuousWithinAt (fun p => ∑ T ∈ B.powerset, G T p) W w := by
    refine tendsto_finsetSum _ fun T hT => ?_
    have hT' := Finset.mem_powerset.1 hT
    have h1 : ContinuousWithinAt (fun p => (φ p, fun j : T => |a j p|)) W w :=
      ((hφ w hw.1).mono inter_subset_left).prodMk
        (continuous_pi fun j : T => (a j).continuous.abs).continuousWithinAt
    have h2 : ContinuousWithinAt (L T) W w := by
      have hL : L T = fun p => (ContinuousLinearMap.inl ℝ X (T → ℝ)).comp (φ' p) +
          (ContinuousLinearMap.inr ℝ X (T → ℝ)).comp
            (ContinuousLinearMap.pi fun j : T => heightSign (a j w) • a j) :=
        funext fun p => ContinuousLinearMap.ext fun v => by simp [L]
      rw [hL]
      exact ((continuous_const.clm_comp continuous_id).continuousAt.comp_continuousWithinAt
        ((hφ' w hw.1).mono inter_subset_left)).add continuousWithinAt_const
    have h3 : ContinuousWithinAt (fun p => strataPart T (fun j => decide (0 < a j w)) F
        (φ p, fun j : T => |a j p|)) W w :=
      ((hF.contDiffOn T (fun j => decide (0 < a j w))).continuousOn.continuousWithinAt
        (x := (φ w, fun j : T => |a j w|))
        ⟨hmap hw.1, fun j _ => abs_pos.2 (hw.2 _ (hT' j.2))⟩).comp
          (f := fun p => (φ p, fun j : T => |a j p|)) (x := w) h1
          fun p hp => ⟨hmap hp.1, fun j _ => abs_pos.2 (hp.2 _ (hT' j.2))⟩
    exact (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt
      |>.comp_continuousWithinAt h2).clm_apply h3
  refine hG.congr_of_eventuallyEq_of_mem ?_ hw
  filter_upwards [(Finset.finite_toSet B).eventually_all.2 fun i hi =>
    heightSign_eventuallyEq (s := W) (a i).continuous.continuousWithinAt (hw.2 i hi)] with p hp
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [baseReading_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hs : ∀ j : T, heightSign (a j p) = heightSign (a j w) := fun j =>
    hp j (Finset.mem_coe.2 (Finset.mem_powerset.1 hT j.2))
  have hd : (fun j : T => decide (0 < a j p)) = fun j : T => decide (0 < a j w) :=
    funext fun j => by
      have h := hs j
      unfold heightSign at h
      split_ifs at h with h1 h2 h2 <;> norm_num at h <;> simp [h1, h2]
  simp [stratumSum_apply_eq_strataPart, G, L, hs, hd, comp_def]

variable [Fintype κ] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ X] [MeasurableSpace Z]
  [BorelSpace Z]

omit [DecidableEq ι] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- **The squashed heights** at small radius, and their velocities, which move at most like their
square roots. -/
theorem exists_height_bounds (hR : ∀ w, R (R w) = R w) (hS : IsCompact S) (a : ι → Z →L[ℝ] ℝ)
    (B : Finset ι) (hA : ∀ i ∉ B, (∀ x, R x = 0 → a i x = 0) ∧ ∃ j, H j = a i)
    (hB : ∀ i ∈ B, (a i).comp R = 0 ∧ ∀ x ∈ S, a i x ≠ 0) (C : ℝ) :
    ∃ r₁, 0 < r₁ ∧ r₁ ≤ 1 ∧ ∃ T A, 0 ≤ T ∧ 0 < A ∧
      ∀ w, w - R w ∈ S → ‖R w‖ ≤ 1 → ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) r₁, ∀ i,
        |signedSquash (r * σ) (a i (radiusScale R r w))| ≤ T ∧
        (i ∈ B → a i (radiusScale R r w) ≠ 0 ∧
          signedSquash (r * σ) (a i (radiusScale R r w)) = a i (radiusScale R r w)) ∧
        (i ∉ B → |signedSquash (r * σ) (a i (radiusScale R r w))| ≤ r * T) ∧
        ∀ u : Z × ℝ, IsSeamTame H D C w σ u →
          |fderiv ℝ (fun p : Z × ℝ => signedSquash p.2 (a i p.1)) (radiusScale R r w, r * σ)
              (scaleVelocity R r u)| ≤
            A * √|signedSquash (r * σ) (a i (radiusScale R r w))| ∧
          (i ∈ B → fderiv ℝ (fun p : Z × ℝ => signedSquash p.2 (a i p.1))
              (radiusScale R r w, r * σ) (scaleVelocity R r u) =
            a i (scaleVelocity R r u).1) := by
  classical
  have hc : ∀ i, ∃ c : ℝ, 0 < c ∧ (i ∈ B → ∀ x ∈ S, c ≤ |a i x|) := fun i => by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun _ x hx => absurd hx (h ▸ notMem_empty x)⟩
    by_cases hi : i ∈ B
    · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn h (a i).continuous.abs.continuousOn
      exact ⟨|a i x|, abs_pos.2 ((hB i hi).2 x hx), fun _ y hy => hmin hy⟩
    · exact ⟨1, one_pos, fun hi' => absurd hi' hi⟩
  choose c hc0 hc using hc
  choose Mi hMi using fun i => hS.exists_bound_of_continuousOn (a i).continuous.continuousOn
  set T := 9 + ∑ i, (‖a i‖ + |Mi i|)
  have hTi : ∀ i, 9 + (‖a i‖ + |Mi i|) ≤ T := fun i => add_le_add le_rfl
    (Finset.single_le_sum (f := fun i => ‖a i‖ + |Mi i|) (fun i _ => by positivity)
      (Finset.mem_univ i))
  have hT9 : 9 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
  obtain ⟨A₀, hA0, hsqrt⟩ := IsSeamTame.exists_sqrt_bound (H := H) (D := D) (C := C) (B := T)
  obtain ⟨K₂, hK₂, hvel⟩ := exists_squashVelocity_le
  set A' := A₀ + ∑ i, |C| * ‖a i‖ / √(c i)
  have hA1 : A₀ ≤ A' := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
  set r₁ := Finset.univ.fold min (1 : ℝ) fun i => c i / 8
  have hr₁ := (Finset.le_fold_min (b := (1 : ℝ)) (f := fun i => c i / 8)
    (s := Finset.univ) r₁).1 le_rfl
  refine ⟨r₁, (Finset.lt_fold_min _).2 ⟨one_pos, fun i _ => div_pos (hc0 i) (by norm_num)⟩, hr₁.1,
    T, K₂ * A' + 1, by linarith, by nlinarith [hA0.trans hA1],
    fun w hw hw1 σ hσ r hr i => ?_⟩
  have hh : 0 < r * σ := mul_pos hr.1 hσ.1
  have hr1 : r ≤ 1 := hr.2.trans hr₁.1
  have hroot : r ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith [hr.1])
  have hvB : i ∈ B → ∀ z, a i (radiusScale R r z) = a i z ∧ a i (R z) = 0 := fun hi z => by
    have h0 : a i (R z) = 0 := DFunLike.congr_fun (hB i hi).1 z
    exact ⟨by simp [radiusScale_apply, h0], h0⟩
  have hvA : i ∉ B → ∀ z, a i (radiusScale R r z) = r * a i z ∧ a i (R z) = a i z := fun hi z => by
    have h0 : a i (z - R z) = 0 := (hA i hi).1 _ (by rw [map_sub, hR, sub_self])
    rw [map_sub, sub_eq_zero] at h0
    exact ⟨by simp [radiusScale_apply, h0], h0.symm⟩
  have hAw : i ∉ B → |a i w| ≤ ‖a i‖ := fun hi => by
    rw [← (hvA hi w).2, ← Real.norm_eq_abs]
    exact ((a i).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hw1)
  have hBw : i ∈ B → c i ≤ |a i w| ∧ |a i w| ≤ T := fun hi => by
    have h1 : a i w = a i (w - R w) := by rw [map_sub, (hvB hi w).2, sub_zero]
    rw [h1]
    exact ⟨hc i hi _ hw, ((hMi i _ hw).trans (le_abs_self _)).trans
      (by linarith [hTi i, norm_nonneg (a i)])⟩
  have hbig : i ∈ B → 4 * (r * σ) < |a i (radiusScale R r w)| := fun hi => by
    rw [(hvB hi w).1]
    linarith [(hBw hi).1, hr.2.trans (hr₁.2 i (Finset.mem_univ i)),
      mul_le_of_le_one_right hr.1.le hσ.2, hc0 i]
  have htB : i ∈ B → a i (radiusScale R r w) ≠ 0 ∧
      signedSquash (r * σ) (a i (radiusScale R r w)) = a i (radiusScale R r w) := fun hi =>
    ⟨fun h0 => by have h := hbig hi; rw [h0, abs_zero] at h; linarith,
      signedSquash_of_le_abs hh (by linarith [hbig hi])⟩
  have htA : i ∉ B → |signedSquash (r * σ) (a i (radiusScale R r w))| ≤ r * T := fun hi => by
    rw [(hvA hi w).1, signedSquash_eq_mul, mul_div_mul_left _ _ hr.1.ne', mul_assoc,
      ← signedSquash_eq_mul, abs_mul, abs_of_pos hr.1]
    exact mul_le_mul_of_nonneg_left (abs_signedSquash_lt hσ.1 (by linarith [hσ.2])
      (by linarith [hAw hi, hTi i, abs_nonneg (Mi i)])).le hr.1.le
  refine ⟨?_, htB, htA, fun u hu => ⟨?_, fun hi => ?_⟩⟩
  · by_cases hi : i ∈ B
    · rw [(htB hi).2, (hvB hi w).1]
      exact (hBw hi).2
    · exact (htA hi).trans (mul_le_of_le_one_left (by linarith) hr1)
  · obtain ⟨hσu, hHu⟩ := hsqrt w σ u hu hσ.1.le (by linarith [hσ.2])
    have hv2 : |(scaleVelocity R r u).2| ≤ A' * √(r * σ) := by
      rw [show (scaleVelocity R r u).2 = r * u.2 by simp [scaleVelocity], abs_mul,
        abs_of_pos hr.1, Real.sqrt_mul hr.1.le]
      exact (mul_le_mul hroot hσu (abs_nonneg _) (Real.sqrt_nonneg _)).trans
        (by nlinarith [mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg σ)])
    refine (hvel (a i) _ _ A' _ hh (hA0.trans hA1) hv2 ?_).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))
    show |a i (radiusScale R r u.1)| ≤ _
    by_cases hi : i ∈ B
    · rw [(hvB hi _).1, (hvB hi _).1]
      have h1 : |a i u.1| ≤ |C| * ‖a i‖ := by
        rw [mul_comm, ← Real.norm_eq_abs]
        exact ((a i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hu.1.trans (le_abs_self C)) (norm_nonneg _))
      have h2 : |C| * ‖a i‖ / √(c i) ≤ A' :=
        (Finset.single_le_sum (f := fun i => |C| * ‖a i‖ / √(c i))
          (fun i _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left hA0)
      refine h1.trans ?_
      rw [← div_mul_cancel₀ (|C| * ‖a i‖) (Real.sqrt_pos.2 (hc0 i)).ne']
      exact mul_le_mul h2 (Real.sqrt_le_sqrt (hBw hi).1) (Real.sqrt_nonneg _) (hA0.trans hA1)
    · obtain ⟨j, hj⟩ := (hA i hi).2
      have hju := hHu j (by rw [hj]; linarith [hAw hi, hTi i, abs_nonneg (Mi i)])
      rw [hj] at hju
      rw [(hvA hi _).1, (hvA hi _).1, abs_mul, abs_mul, abs_of_pos hr.1, Real.sqrt_mul hr.1.le]
      exact (mul_le_mul hroot hju (abs_nonneg _) (Real.sqrt_nonneg _)).trans
        (by nlinarith [mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg |a i w|)])
  · have hev : (fun p : Z × ℝ => signedSquash p.2 (a i p.1)) =ᶠ[𝓝 (radiusScale R r w, r * σ)]
        ⇑((a i).comp (ContinuousLinearMap.fst ℝ Z ℝ)) := by
      filter_upwards [(isOpen_lt (continuous_const.mul continuous_snd)
        ((a i).continuous.comp continuous_fst).abs).mem_nhds
          (show 4 * (r * σ) < |a i (radiusScale R r w)| from hbig hi),
        continuous_snd.continuousAt.eventually (lt_mem_nhds hh)] with p hp hp0
      exact signedSquash_of_le_abs hp0
        (by linarith [show 4 * p.2 < |a i p.1| from hp, show (0 : ℝ) < p.2 from hp0])
    rw [hev.fderiv_eq, ContinuousLinearMap.fderiv]
    rfl

/-- **Squashed readings have base parts as limits.**  The heights in `B` do not vanish on the
stratum and do not see the relative coordinates, the others vanish on it and are scales. -/
theorem exists_isFlatLimit_squashedReading (hR : ∀ w, R (R w) = R w) (hS : IsCompact S)
    (hF : IsStrataRegular b U F)
    (hord : ∀ (T : Finset ι) (c : T → Bool) (w : Fin q → κ ⊕ T), ∃ k : T → ℝ,
      (∀ j, k j < normalCount w j / 2) ∧
        HasOrder U 0 k fun z => strataPart T c F z fun l => heightVector b (w l))
    (hφ : ContinuousOn φ O) (hφ' : ContinuousOn φ' O) (hmap : MapsTo φ O U) {ρ : ℝ} (hρ : 0 < ρ)
    (hSO : ∀ x ∈ S, ∀ y, R y = y → ‖y‖ ≤ ρ → x + y ∈ O) (a : ι → Z →L[ℝ] ℝ) (B : Finset ι)
    (hA : ∀ i ∉ B, (∀ x, R x = 0 → a i x = 0) ∧ ∃ j, H j = a i)
    (hB : ∀ i ∈ B, (a i).comp R = 0 ∧ ∀ x ∈ S, a i x ≠ 0) :
    ∃ a₀ : Z → Z [⋀^Fin q]→L[ℝ] ℝ, (∀ v, Measurable fun x => a₀ x v) ∧
      (∃ M, ∀ x ∈ S, ‖a₀ x‖ ≤ M) ∧
      IsFlatLimit R H D S (squashedReading F φ φ' a) (baseFamily R a₀) := by
  classical
  set W : Set Z := O ∩ {w | ∀ i ∈ B, a i w ≠ 0}
  obtain ⟨G, hG⟩ : ∃ G, G = baseReading F φ φ' a B := ⟨_, rfl⟩
  have hGc : ContinuousOn G W := hG ▸ continuousOn_baseReading hF hφ hφ' hmap
  have hmove : ∀ x ∈ S, ∀ y, R y = y → ‖y‖ ≤ ρ → x + y ∈ W := fun x hx y hy hyρ =>
    ⟨hSO x hx y hy hyρ, fun i hi => by
      have h0 : a i (R y) = 0 := DFunLike.congr_fun (hB i hi).1 y
      rw [map_add, ← hy, h0, add_zero]
      exact (hB i hi).2 x hx⟩
  have hSW : S ⊆ W := fun x hx => by simpa using hmove x hx 0 (map_zero R) (by simpa using hρ.le)
  refine ⟨S.indicator G, fun v => ?_, ?_, fun C => ?_⟩
  · have heq : (fun x => S.indicator G x v) = S.piecewise (fun x => G x v) 0 := funext fun x => by
      by_cases hx : x ∈ S <;> simp [hx]
    rw [heq]
    exact ((continuous_eval_const v).comp_continuousOn (hGc.mono hSW)).measurable_piecewise
      continuousOn_const hS.measurableSet
  · obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hGc.mono hSW)
    exact ⟨M, fun x hx => by rw [indicator_of_mem hx]; exact hM x hx⟩
  obtain ⟨r₁, hr₁, hr₁1, T, A, hT, hA', hheight⟩ :=
    exists_height_bounds (D := D) hR hS a B hA hB C
  set Q : Set Z := closedBall 0 1 ∩ {y | R y = y}
  have hQ : IsCompact Q :=
    (isCompact_closedBall 0 1).inter_right (isClosed_eq R.continuous continuous_id)
  set r₀ := min ρ r₁
  have hr₀ : 0 < r₀ := lt_min hρ hr₁
  have hmaps : MapsTo (fun p : ℝ × (Z × Z) => p.2.1 + p.1 • p.2.2)
      (Icc 0 r₀ ×ˢ (S ×ˢ Q)) W := fun p hp => hmove _ hp.2.1 _ (by rw [map_smul, hp.2.2.2]) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_right hp.1.1 (mem_closedBall_zero_iff.1 hp.2.2.1)).trans
      (hp.1.2.trans (min_le_left _ _)))
  set KZ := (fun p : ℝ × (Z × Z) => p.2.1 + p.1 • p.2.2) '' (Icc 0 r₀ ×ˢ (S ×ˢ Q))
  have hKZ : IsCompact KZ := (isCompact_Icc.prod (hS.prod hQ)).image (by fun_prop)
  have hKZO : KZ ⊆ O := (image_subset_iff.2 hmaps).trans inter_subset_left
  obtain ⟨Mφ, hMφ⟩ := hKZ.exists_bound_of_continuousOn (hφ'.mono hKZO)
  set ξ := |Mφ| * ((1 + ‖R‖ + ‖R‖) * |C|)
  obtain ⟨κ', hκ', hrest⟩ := exists_restStrata_le hord B
    (hKZ.image_of_continuousOn (hφ.mono hKZO)) (image_subset_iff.2 fun p hp => hmap (hKZO hp))
    hT hA' ξ
  have hcont : ContinuousOn (fun p : ℝ × (Z × Z) × (Fin q → Z) =>
      G (p.2.1.1 + p.1 • p.2.1.2) fun i => p.2.2 i - R (p.2.2 i) + p.1 • R (p.2.2 i))
      (Icc 0 r₀ ×ˢ ((S ×ˢ Q) ×ˢ univ.pi fun _ => closedBall 0 C)) :=
    continuous_eval.comp_continuousOn ((hGc.comp
      (f := fun p : ℝ × (Z × Z) × (Fin q → Z) => p.2.1.1 + p.1 • p.2.1.2)
      (Continuous.continuousOn (by fun_prop)) fun p hp => hmaps (x := (p.1, p.2.1))
        ⟨hp.1, hp.2.1⟩).prodMk (g := fun p : ℝ × (Z × Z) × (Fin q → Z) =>
          fun i => p.2.2 i - R (p.2.2 i) + p.1 • R (p.2.2 i))
      (Continuous.continuousOn (by fun_prop)))
  obtain ⟨μ, hμ, -, hd⟩ := exists_modulus
    (isCompact_Icc.prod ((hS.prod hQ).prod (isCompact_univ_pi fun _ => isCompact_closedBall 0 C)))
    hcont
  refine ⟨r₀, hr₀, fun r => κ' r + μ r, by simpa using hκ'.add hμ,
    fun w hw hw1 σ hσ u hu r hr => ?_⟩
  have hr' : r ∈ Ioc (0 : ℝ) r₁ := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  have hmemQ : R w ∈ Q := ⟨mem_closedBall_zero_iff.2 hw1, hR w⟩
  have hrIcc : r ∈ Icc 0 r₀ := ⟨hr.1.le, hr.2⟩
  set w' := radiusScale R r w
  set v : Fin q → Z × ℝ := scaleVelocity R r ∘ u
  have hwK : w' ∈ KZ :=
    ⟨(r, (w - R w, R w)), ⟨hrIcc, hw, hmemQ⟩, (radiusScale_apply R r w).symm⟩
  set t : ι → ℝ := fun i => signedSquash (r * σ) (a i w') with ht
  set Lv : Fin q → X × (ι → ℝ) := fun l => (φ' w' (v l).1, fun i =>
    fderiv ℝ (fun p : Z × ℝ => signedSquash p.2 (a i p.1)) (w', r * σ) (v l)) with hLv
  have hfacts : ∀ i, _ := fun i => hheight w hw hw1 σ hσ r hr' i
  have hbase : G w' (fun l => (v l).1) = ∑ S' ∈ B.powerset, stratumSum S' F (φ w', t) Lv := by
    rw [hG, baseReading_apply]
    refine Finset.sum_congr rfl fun S' hS' => ?_
    rw [← stratumSum_keepHeights, ← stratumSum_keepHeights S' (φ w', t) Lv]
    refine congrArg₂ (fun p u => stratumSum S' F p u) ?_ (funext fun l => ?_)
    · simp only [keepHeights_apply, ht]
      refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : i ∈ S'
      · simp [hi, w', ((hfacts i).2.1 (Finset.mem_powerset.1 hS' hi)).2]
      · simp [hi]
    · simp only [comp_apply, keepHeights_apply, hLv]
      refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : i ∈ S'
      · simp [hi, v, w', ((hfacts i).2.2.2 (u l) (hu l)).2 (Finset.mem_powerset.1 hS' hi)]
      · simp [hi]
  have hsplit : |F (φ w', t) Lv - G w' fun l => (v l).1| ≤ κ' r := by
    rw [hbase]
    refine hrest r hr.1.le (φ w') (mem_image_of_mem φ hwK) t (fun i hi => ?_)
      (fun i => (hfacts i).1) (fun i hi => (hfacts i).2.2.1 hi) Lv
      fun l => ⟨?_, fun i => ((hfacts i).2.2.2 (u l) (hu l)).1⟩
    · show signedSquash (r * σ) (a i w') ≠ 0
      rw [((hfacts i).2.1 hi).2]
      exact ((hfacts i).2.1 hi).1
    · show ‖φ' w' (radiusScale R r (u l).1)‖ ≤ ξ
      refine ((φ' w').le_opNorm _).trans (mul_le_mul ((hMφ _ hwK).trans (le_abs_self _)) ?_
        (norm_nonneg _) (abs_nonneg _))
      have h1 : ‖(u l).1‖ ≤ |C| := (hu l).1.trans (le_abs_self C)
      have h2 : ‖R (u l).1‖ ≤ ‖R‖ * |C| :=
        (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      rw [radiusScale_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, add_mul, add_mul, one_mul]
      exact add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2))
        ((mul_le_of_le_one_left (norm_nonneg _) (hr'.2.trans hr₁1)).trans h2)
  have hmod : |G w' (fun l => (v l).1) - baseFamily R (S.indicator G) σ w u| ≤ μ r := by
    have hp : ((w - R w, R w), fun i => (u i).1) ∈
        (S ×ˢ Q) ×ˢ univ.pi fun _ => closedBall (0 : Z) C :=
      ⟨⟨hw, hmemQ⟩, fun i _ => mem_closedBall_zero_iff.2 (hu i).1⟩
    have key := hd r (r, (w - R w, R w), fun i => (u i).1) ⟨hrIcc, hp⟩
      (0, (w - R w, R w), fun i => (u i).1) ⟨⟨le_rfl, hr₀.le⟩, hp⟩
      (by simp [Prod.dist_eq, abs_of_pos hr.1, hr.1.le])
    simpa [Real.dist_eq, baseFamily_apply, indicator_of_mem hw, v, w', scaleVelocity,
      radiusScale_apply] using key
  exact (abs_sub_le _ (G w' fun l => (v l).1) _).trans (add_le_add hsplit hmod)

end QuantisationTheory.BVBFV.ClusterLimit

end
