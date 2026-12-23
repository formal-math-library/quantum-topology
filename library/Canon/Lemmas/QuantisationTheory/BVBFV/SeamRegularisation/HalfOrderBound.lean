/-
Squashed readings of less than half the orders are bounded by a power of the width less than one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StrataBase
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerGrowth

/-!
# Squashed readings of half orders

A squashed height moves at most like the root of its ratio to the width and is at most linear.  So
a form read by the feet and two heights as one regular along the strata, whose parts grow of
orders below half the numbers of normal vectors, pulls back by the squashed pair to a form bounded
at all heights by a power of the width less than one; a vector repeated among the normal ones
gives zero.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_squashVelocity_le_min`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_squashed_strata_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_chartReading_le_of_halfOrder`
-/

open Set Filter Function Manifold Module
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- A smaller exponent costs a constant on widths up to a bound. -/
theorem rpow_le_const_mul_rpow' {T a a' w : ℝ} (hw : w ∈ Ioc 0 T) (ha : a' ≤ a) :
    w ^ a ≤ (1 + T) ^ (a - a') * w ^ a' := by
  rw [show w ^ a = w ^ (a - a') * w ^ a' by rw [← Real.rpow_add hw.1, sub_add_cancel]]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hw.1.le (by linarith [hw.2]) (sub_nonneg.2 ha)) (Real.rpow_nonneg hw.1.le _)

/-- The root of the ratio of a squashed height to the width, at most one. -/
def squashRatio (w σ : ℝ) : ℝ :=
  min 1 √(|σ| / w)

/-- **The velocity of a squashed height** is a bounded multiple of that ratio. -/
theorem exists_squashVelocity_le_min : ∃ K : ℝ, 0 < K ∧ ∀ {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (a w : Z →L[ℝ] ℝ) (z v : Z) (A : ℝ), 0 < w z → |a v| ≤ A → |w v| ≤ A →
      |fderiv ℝ (fun y => signedSquash (w y) (a y)) z v| ≤
        K * A * squashRatio (w z) (signedSquash (w z) (a z)) := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_deriv_signedSquash_le
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    contDiff_signedSquash_one.continuous.continuousOn
  set K₁ := 1 + K₀ + K₀ * √|M|
  have hK₁ : 1 ≤ K₁ := le_add_of_le_of_nonneg (le_add_of_nonneg_right hK₀)
    (mul_nonneg hK₀ (Real.sqrt_nonneg _))
  refine ⟨2 * K₁, by positivity, fun {Z} _ _ a w z v A hw ha hv => ?_⟩
  set q := a z / w z with hq
  obtain ⟨h1, h2, h3⟩ := hK q
  have hboth : ∀ d : ℝ, (d = signedSquash 1 q - q * deriv (signedSquash 1) q ∨
      d = deriv (signedSquash 1) q) → |d| ≤ K₁ * min 1 √|signedSquash 1 q| := by
    intro d hd
    have hmin0 : 0 ≤ min 1 √|signedSquash 1 q| := le_min zero_le_one (Real.sqrt_nonneg _)
    rcases le_or_gt |q| 4 with hq4 | hq4
    · have hroot : |d| ≤ K₀ * √|signedSquash 1 q| := by
        rcases hd with rfl | rfl
        exacts [h1, h2 hq4]
      have hsmall : √|signedSquash 1 q| ≤ √|M| :=
        Real.sqrt_le_sqrt ((hM q (abs_le.1 hq4)).trans (le_abs_self M))
      rcases le_total 1 √|signedSquash 1 q| with hb | hb
      · rw [min_eq_left hb, mul_one]
        exact hroot.trans ((mul_le_mul_of_nonneg_left hsmall hK₀).trans
          (le_add_of_nonneg_left (add_nonneg zero_le_one hK₀)))
      · rw [min_eq_right hb]
        exact hroot.trans (mul_le_mul_of_nonneg_right
          (by linarith [mul_nonneg hK₀ (Real.sqrt_nonneg |M|)]) (Real.sqrt_nonneg _))
    · have hq1 : 1 ≤ √|signedSquash 1 q| := by
        rw [signedSquash_of_le_abs one_pos (by linarith), Real.one_le_sqrt]
        linarith
      rw [min_eq_left hq1, mul_one]
      rcases hd with rfl | rfl
      · rw [h3 hq4, signedSquash_of_le_abs one_pos (by linarith), mul_one, sub_self, abs_zero]
        linarith
      · rw [h3 hq4, abs_one]
        exact hK₁
  have hd : HasFDerivAt (fun y => signedSquash (w y) (a y))
      (((signedSquash 1 q - q * deriv (signedSquash 1) q) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        deriv (signedSquash 1) q • (ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp (a.prod w)) z :=
    HasFDerivAt.comp (g := fun y : ℝ × ℝ => signedSquash y.2 ((ContinuousLinearMap.id ℝ ℝ) y.1))
      (f := a.prod w) z (hasFDerivAt_signedSquash (ContinuousLinearMap.id ℝ ℝ) hw.ne')
      (a.prod w).hasFDerivAt
  have hratio : squashRatio (w z) (signedSquash (w z) (a z)) = min 1 √|signedSquash 1 q| := by
    rw [squashRatio, signedSquash_eq_mul, abs_mul, abs_of_pos hw, mul_div_assoc, mul_comm,
      div_mul_cancel₀ _ hw.ne']
  rw [hd.fderiv, hratio]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hboth _ (Or.inl rfl)) hv (abs_nonneg _) (by positivity))
    (mul_le_mul (hboth _ (Or.inr rfl)) ha (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

/-- One height of a part, with the ratio as velocity. -/
theorem squashRatio_rpow_le {w σ T n k : ℝ} (hw : w ∈ Ioc 0 T) (hσ : σ ∈ Ioc 0 T) (hn : 0 ≤ n)
    (hk : k ≤ n / 2) :
    squashRatio w σ ^ n * σ ^ (-k) ≤ (1 + T) ^ |k| * w ^ (-max k 0) := by
  have hσ0 := hσ.1
  have hw0 := hw.1
  have hT : 1 ≤ (1 + T) ^ |k| := Real.one_le_rpow (by linarith [hw.1, hw.2]) (abs_nonneg k)
  have hwm : 0 ≤ w ^ (-max k 0) := Real.rpow_nonneg hw0.le _
  have hsplit : ∀ x ∈ Ioc 0 T, k ≤ 0 → x ^ (-k) ≤ (1 + T) ^ |k| := fun x hx hk0 => by
    rw [abs_of_nonpos hk0]
    exact Real.rpow_le_rpow hx.1.le (by linarith [hx.2]) (by linarith)
  rw [squashRatio, abs_of_pos hσ0]
  rcases le_or_gt σ w with hle | hlt
  · have h1 : √(σ / w) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact (div_le_one hw0).2 hle
    rw [min_eq_right h1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.div_rpow hσ0.le hw0.le, div_mul_eq_mul_div, ← Real.rpow_add hσ0,
      show 1 / 2 * n + -k = n / 2 - k by ring]
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow hσ0.le hle (by linarith))
      (Real.rpow_nonneg hw0.le _)).trans ?_
    rw [← Real.rpow_sub hw0, show n / 2 - k - 1 / 2 * n = -k by ring]
    rcases le_total k 0 with hk0 | hk0
    · rw [max_eq_right hk0, neg_zero, Real.rpow_zero, mul_one]
      exact hsplit w hw hk0
    · rw [max_eq_left hk0]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hw0.le _) hT
  · refine (mul_le_of_le_one_left (Real.rpow_nonneg hσ0.le _) (Real.rpow_le_one
      (le_min zero_le_one (Real.sqrt_nonneg _)) (min_le_left _ _) hn)).trans ?_
    rcases le_total k 0 with hk0 | hk0
    · rw [max_eq_right hk0, neg_zero, Real.rpow_zero, mul_one]
      exact hsplit σ hσ hk0
    · rw [max_eq_left hk0]
      exact (Real.rpow_le_rpow_of_nonpos hw0 hlt.le (by linarith)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hw0.le _) hT)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {q : ℕ} {κ : Type*} [Fintype κ] {b : Basis κ ℝ X} {U : Set X}
  {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ X] [Fintype κ] in
/-- A part's orders, improved where a normal vector repeats. -/
theorem exists_halfOrder_le_half
    (hord : ∀ (T : Finset ι) (c : T → Bool) (w : Fin q → κ ⊕ T), ∃ k : T → ℝ,
      (∀ j, k j < normalCount w j / 2) ∧
        HasOrder U 0 k fun z => strataPart T c F z fun l => heightVector b (w l))
    (T : Finset ι) (c : T → Bool) (w : Fin q → κ ⊕ T) : ∃ k : T → ℝ,
      (∀ j, k j ≤ normalCount w j / 2 ∧ max (k j) 0 < 1 / 2) ∧
        HasOrder U 0 k fun z => strataPart T c F z fun l => heightVector b (w l) := by
  classical
  by_cases hinj : Injective w
  · obtain ⟨k, hk, h⟩ := hord T c w
    refine ⟨k, fun j => ⟨(hk j).le, max_lt ((hk j).trans_le ?_) (by norm_num)⟩, h⟩
    rw [div_le_div_iff_of_pos_right two_pos, normalCount, Finset.sum_apply]
    have hle : ∀ l, normalOrder (w l) j ≤ if w l = Sum.inr j then 1 else 0 := fun l => by
      rcases w l with a | i
      · simp [normalOrder]
      · by_cases hij : i = j <;> simp [normalOrder, hij, Ne.symm]
    refine (Finset.sum_le_sum fun l _ => hle l).trans ?_
    rw [Finset.sum_boole]
    refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun l hl l' hl' => hinj ?_)
    exact (Finset.mem_filter.1 hl).2.trans (Finset.mem_filter.1 hl').2.symm
  · obtain ⟨l, l', hll', hne⟩ := not_injective_iff.1 hinj
    refine ⟨0, fun j => ⟨?_, by norm_num⟩, hasOrder_zero.2 fun x _ _ => ⟨0, Eventually.of_forall
      fun u t ht => ?_⟩⟩
    · refine div_nonneg ?_ two_pos.le
      rw [normalCount, Finset.sum_apply]
      refine Finset.sum_nonneg fun i _ => ?_
      rcases w i with a | i
      · simp [normalOrder]
      · by_cases hij : i = j <;> simp [normalOrder, hij]
    · rw [zero_mul, ContinuousAlternatingMap.map_eq_zero_of_eq _ (fun l => heightVector b (w l))
        (show heightVector b (w l) = heightVector b (w l') by rw [hll']) hne, norm_zero]

/-- **A squashed reading of half orders** is bounded by a power of the width less than half the
number of heights. -/
theorem exists_squashed_strata_le [Nonempty ι]
    (hord : ∀ (T : Finset ι) (c : T → Bool) (w : Fin q → κ ⊕ T), ∃ k : T → ℝ,
      (∀ j, k j < normalCount w j / 2) ∧
        HasOrder U 0 k fun z => strataPart T c F z fun l => heightVector b (w l))
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (T : ℝ) (A : ℝ) {A' : ℝ} (hA' : 0 < A') :
    ∃ C θ : ℝ, θ < Fintype.card ι / 2 ∧ ∀ u ∈ K, ∀ w ∈ Ioc 0 T, ∀ t : ι → ℝ, (∀ i, |t i| ≤ T) →
      ∀ v : Fin q → X × (ι → ℝ),
        (∀ l, ‖(v l).1‖ ≤ A ∧ ∀ i, |(v l).2 i| ≤ A' * squashRatio w (t i)) →
          |F (u, t) v| ≤ C * w ^ (-θ) := by
  classical
  choose k hk hkord using exists_halfOrder_le_half (b := b) hord
  set e : (S : Finset ι) → (S → Bool) → (Fin q → κ ⊕ S) → ℝ := fun S c w => ∑ j, max (k S c w j) 0
  have hpos : (0 : ℝ) < Fintype.card ι / 2 := half_pos (Nat.cast_pos.2 Fintype.card_pos)
  have he : ∀ S c w, e S c w < Fintype.card ι / 2 := fun S c w => by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa [e] using hpos
    · have : Nonempty S := hS.coe_sort
      refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
          (hk S c w j).2).trans_le ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have : (S.card : ℝ) ≤ Fintype.card ι := Nat.cast_le.2 S.card_le_univ
      linarith
  -- the largest exponent
  set θ := Finset.univ.fold max (0 : ℝ) fun S : Finset ι =>
    Finset.univ.fold max (0 : ℝ) fun c : S → Bool =>
      Finset.univ.fold max (0 : ℝ) fun w : Fin q → κ ⊕ S => e S c w with hθdef
  have hθ1 : θ < Fintype.card ι / 2 := (Finset.fold_max_lt _).2 ⟨hpos, fun S _ =>
    (Finset.fold_max_lt _).2 ⟨hpos, fun c _ =>
      (Finset.fold_max_lt _).2 ⟨hpos, fun w _ => he S c w⟩⟩⟩
  have hθle : ∀ S c w, e S c w ≤ θ := fun S c w =>
    (Finset.le_fold_max _).2 (Or.inr ⟨S, Finset.mem_univ _, (Finset.le_fold_max _).2
      (Or.inr ⟨c, Finset.mem_univ _, (Finset.le_fold_max _).2 (Or.inr ⟨w, Finset.mem_univ _,
        le_rfl⟩)⟩)⟩)
  choose Cp hCp0 hCp using fun (S : Finset ι) (c : S → Bool) =>
    exists_strataPart_le (b := b) S c (k S c) (hkord S c) hK hKU T A
  set g : (S : Finset ι) → (S → Bool) → (Fin q → κ ⊕ S) → ℝ := fun S c w =>
    Cp S c w * (∏ j, A' ^ normalCount w j * (1 + T) ^ |k S c w j|) * (1 + T) ^ (θ - e S c w)
  refine ⟨∑ S : Finset ι, ∑ c, ∑ w, g S c w, θ, hθ1, fun u hu w hw t ht v hv => ?_⟩
  have hT0 : 0 < T := hw.1.trans_le hw.2
  have hT1 : 0 ≤ 1 + T := by linarith
  have hg : ∀ S c ww, 0 ≤ g S c ww := fun S c ww => mul_nonneg (mul_nonneg (hCp0 S c ww)
    (Finset.prod_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg hA'.le _) (Real.rpow_nonneg hT1 _)))
    (Real.rpow_nonneg hT1 _)
  set s : Finset ι := Finset.univ.filter fun i => t i ≠ 0
  have hts : ∀ i ∉ s, t i = 0 := fun i hi => by simpa [s] using hi
  have hvs : ∀ l, ∀ i ∉ s, (v l).2 i = 0 := fun l i hi => abs_nonpos_iff.1 (by
    simpa [hts i hi, squashRatio] using (hv l).2 i)
  rw [apply_eq_sum_stratumSum s (u, t) v hts hvs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S hS => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => mul_nonneg
      (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun ww _ => hg S c ww)
      (Real.rpow_nonneg hw.1.le _)))
  have htS : ∀ j : S, 0 < |t j| := fun j => abs_pos.2 (by
    simpa [s] using Finset.mem_powerset.1 hS j.2)
  set c : S → Bool := fun j => decide (0 < t j)
  have hρ : ∀ j : S, 0 < squashRatio w (t j) := fun j =>
    lt_min one_pos (Real.sqrt_pos.2 (div_pos (htS j) hw.1))
  rw [stratumSum_apply_eq_strataPart]
  refine (hCp S c u hu (fun j => |t j|) (fun j => ⟨htS j, ht j⟩)
    (fun j => A' * squashRatio w (t j)) (fun j => mul_pos hA' (hρ j))
    (fun l => ((v l).1, fun j : S => heightSign (t j) * (v l).2 j))
    fun l => ⟨(hv l).1, fun j => ?_⟩).trans ?_
  · have h1 : |heightSign (t j)| = 1 := by unfold heightSign; split <;> simp
    rw [abs_mul, h1, one_mul]
    exact (hv l).2 j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun c => ∑ ww, g S c ww)
    (fun c' _ => Finset.sum_nonneg fun ww _ => hg S c' ww) (Finset.mem_univ c))
    (Real.rpow_nonneg hw.1.le _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ww _ => ?_
  simp only [g, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hCp0 S c ww)
  have hn : ∀ j, 0 ≤ normalCount ww j := fun j => by
    rw [normalCount, Finset.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rcases ww i with a | i
    · simp [normalOrder]
    · by_cases hij : i = j <;> simp [normalOrder, hij]
  have habs : ∀ j : S, squashRatio w (t j) = squashRatio w |t j| := fun j => by
    rw [squashRatio, squashRatio, abs_abs]
  refine le_trans (Finset.prod_le_prod (fun j _ => mul_nonneg (Real.rpow_nonneg
    (mul_pos hA' (hρ j)).le _) (Real.rpow_nonneg (abs_nonneg _) _)) fun j _ =>
    (?_ : _ ≤ A' ^ normalCount ww j * (1 + T) ^ |k S c ww j| * w ^ (-max (k S c ww j) 0))) ?_
  · rw [Real.mul_rpow hA'.le (hρ j).le, mul_assoc, mul_assoc, habs]
    exact mul_le_mul_of_nonneg_left
      (squashRatio_rpow_le hw ⟨htS j, ht j⟩ (hn j) (hk S c ww j).1) (Real.rpow_nonneg hA'.le _)
  · rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg hA'.le _) (Real.rpow_nonneg hT1 _))
    rw [← Real.rpow_sum_of_pos hw.1, Finset.sum_neg_distrib,
        show θ - e S c ww = -e S c ww - -θ by ring]
    exact rpow_le_const_mul_rpow' hw (neg_le_neg (hθle S c ww))

/-- **The pull-back by coordinates and squashed heights of a reading of half orders** is bounded
by a power of the width less than half the number of heights. -/
theorem exists_squashed_pullback_le [Nonempty ι] (Z : Type*) [NormedAddCommGroup Z]
    [NormedSpace ℝ Z]
    (hord : ∀ (T : Finset ι) (c : T → Bool) (w : Fin q → κ ⊕ T), ∃ k : T → ℝ,
      (∀ j, k j < normalCount w j / 2) ∧
        HasOrder U 0 k fun z => strataPart T c F z fun l => heightVector b (w l))
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (T : ℝ) (A : ℝ) :
    ∃ C θ : ℝ, θ < Fintype.card ι / 2 ∧ ∀ (g : Z → X × (ι → ℝ)) (f : Z → X) (aw : Z →L[ℝ] ℝ)
      (aa : ι → Z →L[ℝ] ℝ) (z : Z),
      (g =ᶠ[𝓝 z] fun y => (f y, fun i => signedSquash (aw y) (aa i y))) →
      DifferentiableAt ℝ f z → ‖fderiv ℝ f z‖ ≤ A → f z ∈ K → ‖aw‖ ≤ 1 → (∀ i, ‖aa i‖ ≤ 1) →
      aw z ∈ Ioc 0 T → (∀ i, |signedSquash (aw z) (aa i z)| ≤ T) →
        ‖(show Z [⋀^Fin q]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, Z) 𝓘(ℝ, X × (ι → ℝ)) g F z)‖ ≤
          C * aw z ^ (-θ) := by
  obtain ⟨Kv, hKv, hvel⟩ := exists_squashVelocity_le_min
  obtain ⟨C, θ, hθ, hbound⟩ :=
    exists_squashed_strata_le hord hK hKU T A (A' := Kv * 1) (by positivity)
  refine ⟨|C|, θ, hθ, fun g f aw aa z hg hfd hfA hfK haw haa hw hσT => ?_⟩
  refine ContinuousAlternatingMap.opNorm_le_bound _
    (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg hw.1.le _)) fun ξ => ?_
  by_cases hzero : ∃ i, ξ i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [ContinuousAlternatingMap.map_coord_zero _ i hi, norm_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg hw.1.le _))
      (Finset.prod_nonneg fun i _ => norm_nonneg _)
  push Not at hzero
  set ξ' : Fin q → Z := fun i => ‖ξ i‖⁻¹ • ξ i with hξ'
  have hn1 : ∀ i, ‖ξ' i‖ = 1 := fun i => norm_smul_inv_norm (hzero i)
  have hscale : ξ = fun i => ‖ξ i‖ • ξ' i := funext fun i => by
    rw [hξ', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hzero i)), one_smul]
  rw [hscale]
  conv_lhs => rw [← ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _), mul_comm]
  refine mul_le_mul ?_ (le_of_eq (Finset.prod_congr rfl fun i _ => by
    rw [norm_smul, norm_norm, hn1 i, mul_one])) (Finset.prod_nonneg fun i _ => norm_nonneg _)
    (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg hw.1.le _))
  rw [ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  show ‖Manifold.pullback 𝓘(ℝ, Z) 𝓘(ℝ, X × (ι → ℝ)) g F z ξ'‖ ≤ _
  refine le_trans (le_of_eq (congrArg _ (Manifold.pullback_apply _ _ _ _))) ?_
  have hsd : ∀ i, DifferentiableAt ℝ (fun y => signedSquash (aw y) (aa i y)) z := fun i =>
    ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (aw z, aa i z) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hw.1, trivial⟩))
      ).differentiableAt (by simp)).comp z
        (f := fun y => (aw y, aa i y)) (aw.differentiableAt.prodMk (aa i).differentiableAt)
  set dσ : ι → Z →L[ℝ] ℝ := fun i => fderiv ℝ (fun y => signedSquash (aw y) (aa i y)) z
  have hgd : fderiv ℝ g z = (fderiv ℝ f z).prod (ContinuousLinearMap.pi dσ) :=
    hg.fderiv_eq.trans (hfd.hasFDerivAt.prodMk
      (hasFDerivAt_pi.2 fun i => (hsd i).hasFDerivAt)).fderiv
  have hval := hg.self_of_nhds
  rw [mfderiv_eq_fderiv, hgd, hval]
  have h1 : ∀ (L : Z →L[ℝ] ℝ), ‖L‖ ≤ 1 → ∀ l, |L (ξ' l)| ≤ 1 := fun L hL l =>
    (L.le_opNorm (ξ' l)).trans (by rw [hn1 l, mul_one]; exact hL)
  refine (hbound (f z) hfK (aw z) hw (fun i => signedSquash (aw z) (aa i z)) hσT _ fun l =>
    ⟨?_, fun i => ?_⟩).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_nonneg hw.1.le _))
  · show ‖fderiv ℝ f z (ξ' l)‖ ≤ A
    exact ((fderiv ℝ f z).le_opNorm _).trans (by rw [hn1 l, mul_one]; exact hfA)
  · exact hvel (aa i) aw z (ξ' l) 1 hw.1 (h1 _ (haa i) l) (h1 _ haw l)

section Collar

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ δ₀ : ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
  {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {O O' : Set S}
  {F : EuclideanSpace ℝ (Fin m) × (Fin 2 → ℝ) →
    (EuclideanSpace ℝ (Fin m) × (Fin 2 → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- **A pair read by both heights with half orders** is bounded in charts, squashed, by a power of
the width less than one at all heights up to a size whose pairs are read.  This is the clause of
`HasSquashedBound`, and at distinct feet that of `HasCornerGrowth.offDiag`. -/
theorem IsSeamCollar.exists_chartReading_le_of_halfOrder
    (h : IsSeamCollar (k := k) seam V B p t δ) (hδ₀ : δ₀ < δ) {s s' : S} (hO : IsOpen O)
    (hO' : IsOpen O') (hs : s ∈ O) (hs' : s' ∈ O') {Ω : Set (M × M)} (hΩ : IsOpen Ω)
    {φ : M × M → EuclideanSpace ℝ (Fin m)}
    (hφ : ContMDiffOn ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ φ Ω)
    (hmap : MapsTo φ Ω U)
    (hsub : ∀ r ∈ O, ∀ r' ∈ O', ∀ c c' : ℝ, |c| ≤ δ₀ → |c'| ≤ δ₀ → (B (r, c), B (r', c')) ∈ Ω)
    (hord : ∀ (T : Finset (Fin 2)) (c : T → Bool)
      (w : Fin q → Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))) ⊕ T), ∃ k : T → ℝ,
      (∀ j, k j < normalCount w j / 2) ∧ HasOrder U 0 k fun z => strataPart T c F z fun l =>
        heightVector (finBasis ℝ (EuclideanSpace ℝ (Fin m))) (w l))
    (hread : ∀ x ∈ Ω, R x = Manifold.pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Fin 2 → ℝ)) (fun x => (φ x, ![t x.1, t x.2])) F x) :
    ∃ (W W' : Set (EuclideanSpace ℝ (Fin k))) (C θ : ℝ),
      W ∈ 𝓝 (extChartAt (𝓡 k) s s) ∧ W' ∈ 𝓝 (extChartAt (𝓡 k) s' s') ∧ θ < 1 ∧
      ∀ u ∈ W, ∀ v ∈ W', ∀ a ∈ heightDomain δ₀,
        ‖chartReading s s' (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R) ((u, v), a)‖ ≤
          C * a.2.2 ^ (-θ) := by
  set e := extChartAt (𝓡 k) s
  set e' := extChartAt (𝓡 k) s'
  set P₁ := e.target ∩ e.symm ⁻¹' O
  set P₂ := e'.target ∩ e'.symm ⁻¹' O'
  have hP₁ : IsOpen P₁ :=
    (continuousOn_extChartAt_symm s).isOpen_inter_preimage (isOpen_extChartAt_target s) hO
  have hP₂ : IsOpen P₂ :=
    (continuousOn_extChartAt_symm s').isOpen_inter_preimage (isOpen_extChartAt_target s') hO'
  have hs₁ : e s ∈ P₁ := ⟨mem_extChartAt_target s, by rwa [mem_preimage, extChartAt_to_inv]⟩
  have hs₂ : e' s' ∈ P₂ := ⟨mem_extChartAt_target s', by rwa [mem_preimage, extChartAt_to_inv]⟩
  have hesymm : ∀ {r : S} {x : EuclideanSpace ℝ (Fin k)}, x ∈ (extChartAt (𝓡 k) r).target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (extChartAt (𝓡 k) r).symm x :=
    fun {r x} hx => (contMDiffOn_extChartAt_symm r).contMDiffAt
      ((isOpen_extChartAt_target r).mem_nhds hx)
  obtain ⟨W, hW, hsW, hWP⟩ := exists_compact_subset hP₁ hs₁
  obtain ⟨W', hW', hsW', hWP'⟩ := exists_compact_subset hP₂ hs₂
  -- the coordinates at two feet and heights
  set f : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin m) := fun z => φ (B (e.symm z.1.1, z.2.1), B (e'.symm z.1.2, z.2.2))
  set Δ := (W ×ˢ W') ×ˢ (Icc (-δ₀) δ₀ ×ˢ Icc (-δ₀) δ₀)
  have hΔ : IsCompact Δ := (hW.prod hW').prod (isCompact_Icc.prod isCompact_Icc)
  have hin : ∀ {c : ℝ}, c ∈ Icc (-δ₀) δ₀ → c ∈ Ioo (-δ) δ := fun hc =>
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hΔΩ : ∀ z ∈ Δ, (B (e.symm z.1.1, z.2.1), B (e'.symm z.1.2, z.2.2)) ∈ Ω := fun z hz =>
    hsub _ (hWP hz.1.1).2 _ (hWP' hz.1.2).2 _ _ (abs_le.2 hz.2.1) (abs_le.2 hz.2.2)
  have hBc : ∀ z : S × ℝ, z.2 ∈ Ioo (-δ) δ →
      ContMDiffAt ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ B z := fun z hz =>
    h.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hz⟩)
  have hf : ∀ z ∈ Δ, ContDiffAt ℝ ∞ f z := fun z hz => contMDiffAt_iff_contDiffAt.1
    ((hφ.contMDiffAt (hΩ.mem_nhds (hΔΩ z hz))).comp z
      (((hBc _ (hin hz.2.1)).comp z (((hesymm (hWP hz.1.1).1).comp z
          contDiffAt_fst.fst.contMDiffAt).prodMk contDiffAt_snd.fst.contMDiffAt)).prodMk
        ((hBc _ (hin hz.2.2)).comp z (((hesymm (hWP' hz.1.2).1).comp z
          contDiffAt_fst.snd.contMDiffAt).prodMk contDiffAt_snd.snd.contMDiffAt))))
  obtain ⟨D, hD⟩ := hΔ.exists_bound_of_continuousOn fun z hz =>
    ((hf z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨Kv, hKv, hvel⟩ := exists_squashVelocity_le_min
  obtain ⟨C, θ, hθ, hbound⟩ := exists_squashed_pullback_le
    ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ))
    (b := finBasis ℝ (EuclideanSpace ℝ (Fin m))) (ι := Fin 2) hord
    (hΔ.image_of_continuousOn fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    (by rintro _ ⟨z, hz, rfl⟩; exact hmap (hΔΩ z hz)) δ₀ (|D| * (1 + Kv))
  refine ⟨W, W', C, θ, mem_interior_iff_mem_nhds.1 hsW, mem_interior_iff_mem_nhds.1 hsW',
    hθ.trans_le (by simp), fun u hu v hv a ha => ?_⟩
  have hw : 0 < a.2.2 := ha.2.2.1
  have h8 : 8 * a.2.2 < δ₀ := by linarith [ha.2.2.2]
  have haδ : a ∈ heightDomain δ :=
    ⟨ha.1.trans hδ₀, ha.2.1.trans hδ₀, hw, ha.2.2.2.trans (by linarith)⟩
  set E := (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)
  set pc : E → (S × S) × (ℝ × ℝ × ℝ) := Prod.map (Prod.map e.symm e'.symm) id
  set aw : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))
  set aa : Fin 2 → E →L[ℝ] ℝ := ![(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)), (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))]
  set σ : Fin 2 → E → ℝ := fun i z => signedSquash (aw z) (aa i z)
  set g : E → EuclideanSpace ℝ (Fin m) × (Fin 2 → ℝ) := fun z =>
    (f (z.1, (σ 0 z, σ 1 z)), fun i => σ i z)
  have hσle : ∀ i, |σ i ((u, v), a)| ≤ δ₀ := Fin.forall_fin_two.2
    ⟨(abs_signedSquash_lt hw h8 ha.1).le, (abs_signedSquash_lt hw h8 ha.2.1).le⟩
  have hzΔ : ((u, v), (σ 0 ((u, v), a), σ 1 ((u, v), a))) ∈ Δ :=
    ⟨⟨hu, hv⟩, abs_le.1 (hσle 0), abs_le.1 (hσle 1)⟩
  set x := collarPoint B (pc ((u, v), a))
  have hxΩ : x ∈ Ω := hΔΩ _ hzΔ
  have hpcd : MDifferentiableAt 𝓘(ℝ, E) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) pc
      ((u, v), a) :=
    ((((hesymm (hWP hu).1).comp ((u, v), a) (f := fun z : E => z.1.1)
      contDiffAt_fst.fst.contMDiffAt).prodMk ((hesymm (hWP' hv).1).comp ((u, v), a)
      (f := fun z : E => z.1.2) contDiffAt_fst.snd.contMDiffAt)).prodMk
        contDiffAt_snd.contMDiffAt).mdifferentiableAt (by simp)
  have hcold := (h.contMDiffAt_collarPoint (z := pc ((u, v), a)) haδ).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hG : MDifferentiableAt ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Fin 2 → ℝ))
      (fun y : M × M => (φ y, ![t y.1, t y.2])) x :=
    MDifferentiableAt.prodMk_space
      ((hφ.contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt (by simp))
      ((contMDiffAt_pi_space.2 (Fin.forall_fin_two.2
        ⟨(h.contMDiff_height.comp contMDiff_fst) x, (h.contMDiff_height.comp contMDiff_snd) x⟩)
        ).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
  have heq : (fun z => (fun y : M × M => (φ y, ![t y.1, t y.2]))
      (collarPoint B (pc z))) =ᶠ[𝓝 ((u, v), a)] g := by
    filter_upwards [((isOpen_heightDomain δ).preimage continuous_snd).mem_nhds
      (show ((u, v), a) ∈ Prod.snd ⁻¹' heightDomain δ from haδ)] with z hz
    obtain ⟨⟨-, -, m3⟩, -, -, n3⟩ := h.collarPoint_coordinates (z := pc z) hz
    exact Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨m3, n3⟩))
  have hkey : chartReading s s' (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R) ((u, v), a) =
      (show E [⋀^Fin q]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, _) g F ((u, v), a)) := by
    refine (pullback_pullback_at (J' := (𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
      (g := pc) (h := collarPoint B) hcold hpcd R).trans ?_
    refine (Manifold.pullback_apply_congr (I := 𝓘(ℝ, E))
      (f := fun z => collarPoint B (pc z)) (hread x hxΩ)).trans ?_
    exact (pullback_pullback_at (g := fun z => collarPoint B (pc z))
      (h := fun y : M × M => (φ y, ![t y.1, t y.2])) hG (hcold.comp _ hpcd) F).trans
        (Manifold.pullback_eq_of_eventuallyEq F heq)
  rw [hkey]
  have haw : ‖aw‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]
    exact (norm_snd_le ξ.2.2).trans ((norm_snd_le ξ.2).trans (norm_snd_le ξ))
  have haa : ∀ i, ‖aa i‖ ≤ 1 := Fin.forall_fin_two.2
    ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
      rw [one_mul]; exact (norm_fst_le ξ.2).trans (norm_snd_le ξ),
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
      rw [one_mul]; exact (norm_fst_le ξ.2.2).trans ((norm_snd_le ξ.2).trans (norm_snd_le ξ))⟩
  have hsd : ∀ i, DifferentiableAt ℝ (σ i) ((u, v), a) := fun i =>
    ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (aw ((u, v), a), aa i ((u, v), a)) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hw, trivial⟩))
      ).differentiableAt (by simp)).comp ((u, v), a)
        (f := fun z : E => (aw z, aa i z)) (aw.differentiableAt.prodMk (aa i).differentiableAt)
  have hdσ : ∀ i, ‖fderiv ℝ (σ i) ((u, v), a)‖ ≤ 1 + Kv := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => by
      refine (hvel (aa i) aw ((u, v), a) ξ ‖ξ‖ hw ((aa i).le_of_opNorm_le (haa i) ξ |>.trans_eq
        (one_mul _)) ((aw.le_of_opNorm_le haw ξ).trans_eq (one_mul _))).trans ?_
      exact (mul_le_of_le_one_right (mul_nonneg hKv.le (norm_nonneg _)) (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  set df := fderiv ℝ f ((u, v), (σ 0 ((u, v), a), σ 1 ((u, v), a)))
  set L : E →L[ℝ] (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((fderiv ℝ (σ 0) ((u, v), a)).prod (fderiv ℝ (σ 1) ((u, v), a)))
  have h₁ : HasFDerivAt (fun z : E => (z.1, (σ 0 z, σ 1 z))) L ((u, v), a) :=
    hasFDerivAt_fst.prodMk ((hsd 0).hasFDerivAt.prodMk (hsd 1).hasFDerivAt)
  have h₂ : HasFDerivAt f df ((fun z : E => (z.1, (σ 0 z, σ 1 z))) ((u, v), a)) :=
    ((hf _ hzΔ).differentiableAt (by simp)).hasFDerivAt
  have hfd : HasFDerivAt (fun z : E => f (z.1, (σ 0 z, σ 1 z))) (df.comp L) ((u, v), a) :=
    HasFDerivAt.comp (g := f) (f := fun z : E => (z.1, (σ 0 z, σ 1 z))) ((u, v), a) h₂ h₁
  refine hbound g (fun z => f (z.1, (σ 0 z, σ 1 z))) aw aa ((u, v), a) EventuallyEq.rfl
    hfd.differentiableAt ?_ ⟨_, hzΔ, rfl⟩ haw haa ⟨hw, by show a.2.2 ≤ δ₀; linarith⟩ hσle
  rw [hfd.fderiv]
  refine (df.opNorm_comp_le L).trans (mul_le_mul ((hD _ hzΔ).trans (le_abs_self D)) ?_
    (norm_nonneg _) (abs_nonneg D))
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, ContinuousLinearMap.opNorm_prod,
    Prod.norm_def]
  exact max_le ((ContinuousLinearMap.norm_fst_le _ _ _).trans (le_add_of_nonneg_right hKv.le))
    (max_le (hdσ 0) (hdσ 1))

end Collar

end QuantisationTheory.BVBFV.SeamRegularisation

end
