import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Algebra.Operations

/-!
# Linear differential equations with nilpotent coefficients

In a complete normed `ℂ`-algebra the equation `G' = ω G`, with `ω` valued in a submodule `I`
satisfying `I ^ n = ⊥`, is solved by the finite Picard series, also from an end point of the
interval near which `ω` is integrable, and a solution is determined by one of its limits.
-/

noncomputable section

open Set Filter MeasureTheory Topology

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- `G' = ω G` at every point of `s`. -/
def IsSolutionOn (ω G : ℝ → 𝔸) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt G (ω t * G t) t

variable {ω G Y : ℝ → 𝔸} {s : Set ℝ}

namespace IsSolutionOn

theorem continuousOn (h : IsSolutionOn ω G s) : ContinuousOn G s :=
  fun t ht => (h t ht).continuousAt.continuousWithinAt

theorem mul_const (h : IsSolutionOn ω G s) (c : 𝔸) : IsSolutionOn ω (fun t => G t * c) s :=
  fun t ht => by simpa [mul_assoc] using (h t ht).mul_const c

theorem sub (h : IsSolutionOn ω G s) (h' : IsSolutionOn ω Y s) :
    IsSolutionOn ω (fun t => G t - Y t) s :=
  fun t ht => ((h t ht).sub (h' t ht)).congr_deriv (mul_sub _ _ _).symm

/-- A continuous linear map intertwining the coefficients carries solutions to solutions. -/
theorem map {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] (h : IsSolutionOn ω G s)
    (e : 𝔸 →L[ℂ] 𝔹) {ω' : ℝ → 𝔹} (he : ∀ t ∈ s, e (ω t * G t) = ω' t * e (G t)) :
    IsSolutionOn ω' (fun t => e (G t)) s := fun t ht => by
  have := (e.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h t ht)
  simpa [Function.comp_def, he t ht] using this

/-- Composition with a change of variable. -/
theorem comp (h : IsSolutionOn ω G s) {φ φ' : ℝ → ℝ} {s' : Set ℝ} (hmaps : MapsTo φ s' s)
    (hφ : ∀ t ∈ s', HasDerivAt φ (φ' t) t) :
    IsSolutionOn (fun t => φ' t • ω (φ t)) (fun t => G (φ t)) s' := fun t ht => by
  have := (h _ (hmaps ht)).scomp t (hφ t ht)
  simpa [Function.comp_def] using this

end IsSolutionOn

variable {I : Submodule ℂ 𝔸} {n : ℕ} (hI : I ^ n = ⊥)

include hI in
/-- A solution tending to zero along some filter within a connected open set vanishes there. -/
theorem IsSolutionOn.eq_zero (h : IsSolutionOn ω Y s) (hω : ∀ t ∈ s, ω t ∈ I) (hs : IsOpen s)
    (hs' : IsPreconnected s) {l : Filter ℝ} [l.NeBot] (hl : s ∈ l) (h0 : Tendsto Y l (𝓝 0)) :
    ∀ t ∈ s, Y t = 0 := by
  suffices key : ∀ k j, n ≤ j + k → ∀ x ∈ I ^ j, ∀ t ∈ s, x * Y t = 0 by
    intro t ht
    simpa using key n 0 (by omega) 1
      (by rw [Submodule.pow_zero]; exact Submodule.one_le.1 le_rfl) t ht
  intro k
  induction k with
  | zero =>
    intro j hj x hx t _
    have : I ^ j = ⊥ := le_bot_iff.1 fun y hy => by
      rw [show j = n + (j - n) by omega, pow_add, hI, Submodule.bot_mul] at hy
      exact hy
    simp [(Submodule.mem_bot ℂ).1 (this ▸ hx)]
  | succ k ih =>
    intro j hj x hx
    have hd : ∀ t ∈ s, HasDerivAt (fun t => x * Y t) 0 t := fun t ht => by
      have := (h t ht).const_mul x
      rwa [← mul_assoc, ih (j + 1) (by omega) (x * ω t)
        (by rw [pow_succ]; exact Submodule.mul_mem_mul hx (hω t ht)) t ht] at this
    obtain ⟨c, hc⟩ := hs.exists_is_const_of_deriv_eq_zero hs'
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) fun t ht => (hd t ht).deriv
    intro t ht
    have hc0 : Tendsto (fun t => x * Y t) l (𝓝 c) :=
      tendsto_const_nhds.congr' (eventually_of_mem hl fun t ht => (hc t ht).symm)
    rw [hc t ht, tendsto_nhds_unique hc0 (by simpa using h0.const_mul x)]

include hI in
/-- Two solutions with the same limit along some filter agree. -/
theorem IsSolutionOn.eqOn (h : IsSolutionOn ω G s) (h' : IsSolutionOn ω Y s)
    (hω : ∀ t ∈ s, ω t ∈ I) (hs : IsOpen s) (hs' : IsPreconnected s) {l : Filter ℝ} [l.NeBot]
    (hl : s ∈ l) {c : 𝔸} (hG : Tendsto G l (𝓝 c)) (hY : Tendsto Y l (𝓝 c)) : EqOn G Y s :=
  fun t ht => sub_eq_zero.1 <|
    (h.sub h').eq_zero hI hω hs hs' hl (by simpa using hG.sub hY) t ht

section Picard

variable [CompleteSpace 𝔸] (ω) (t₀ : ℝ)

/-- The terms of the Picard series with base point `t₀`. -/
def picard : ℕ → ℝ → 𝔸
  | 0 => fun _ => 1
  | k + 1 => fun t => ∫ u in t₀..t, ω u * picard k u

variable {ω t₀}

omit [CompleteSpace 𝔸] in
theorem continuousOn_picard {t : ℝ} (hω : IntervalIntegrable ω volume t₀ t) :
    ∀ k, ContinuousOn (picard ω t₀ k) (uIcc t₀ t)
  | 0 => continuousOn_const
  | k + 1 => by
    refine intervalIntegral.continuousOn_primitive_interval ?_
    exact (intervalIntegrable_iff').1 (hω.mul_continuousOn (continuousOn_picard hω k))

include hI in
theorem mul_picard_eq_zero {t : ℝ} (hω : IntervalIntegrable ω volume t₀ t)
    (hmem : ∀ u ∈ Ioo (min t₀ t) (max t₀ t), ω u ∈ I) :
    ∀ (k j : ℕ), n ≤ j + k → ∀ x ∈ I ^ j, x * picard ω t₀ k t = 0 := by
  intro k
  induction k generalizing t with
  | zero =>
    intro j hj x hx
    have : I ^ j = ⊥ := le_bot_iff.1 fun y hy => by
      rw [show j = n + (j - n) by omega, pow_add, hI, Submodule.bot_mul] at hy
      exact hy
    simp [(Submodule.mem_bot ℂ).1 (this ▸ hx)]
  | succ k ih =>
    intro j hj x hx
    have hint := hω.mul_continuousOn (continuousOn_picard hω k)
    refine ((ContinuousLinearMap.mul ℂ 𝔸 x).intervalIntegral_comp_comm hint).symm.trans
      (intervalIntegral.integral_zero_ae ?_)
    filter_upwards [Measure.ae_ne volume (max t₀ t)] with u hne hu
    have hu' : u ∈ Ioo (min t₀ t) (max t₀ t) := ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
    have hIoo : Ioo (min t₀ u) (max t₀ u) ⊆ Ioo (min t₀ t) (max t₀ t) :=
      Ioo_subset_Ioo (le_min (min_le_left _ _) hu'.1.le) (max_le (le_max_left _ _) hu'.2.le)
    rw [ContinuousLinearMap.mul_apply', ← mul_assoc]
    exact ih (hω.mono_set (uIcc_subset_uIcc_left (uIoc_subset_uIcc hu)))
      (fun v hv => hmem v (hIoo hv)) (j + 1) (by omega) _
      (by rw [pow_succ]; exact Submodule.mul_mem_mul hx (hmem u hu'))

omit [CompleteSpace 𝔸] in
theorem norm_picard_le {t : ℝ} (ht : t₀ ≤ t) (hω : IntervalIntegrable ω volume t₀ t) :
    ∀ k, ∀ u ∈ Icc t₀ t, ‖picard ω t₀ k u‖ ≤ (∫ v in t₀..t, ‖ω v‖) ^ k * ‖(1 : 𝔸)‖
  | 0 => fun u _ => by simp [picard]
  | k + 1 => fun u hu => by
    have hωu : IntervalIntegrable ω volume t₀ u :=
      hω.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
    refine (intervalIntegral.norm_integral_le_of_norm_le hu.1 (Eventually.of_forall fun v hv =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (norm_picard_le ht hω k v ⟨hv.1.le, hv.2.trans hu.2⟩) (norm_nonneg _)))
      (hωu.norm.mul_const _)).trans ?_
    rw [intervalIntegral.integral_mul_const, pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg
      (intervalIntegral.integral_nonneg ht fun v _ => norm_nonneg _) k) (norm_nonneg _))
    exact intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
      (Eventually.of_forall fun v => norm_nonneg _) hω.norm

variable {a b : ℝ}

include hI in
/-- The Picard series with base point in the closed interval, for coefficients integrable up to the
base point, solves the equation in the open interval. -/
theorem exists_solution (hcont : ContinuousOn ω (Ioo a b)) (hmem : ∀ t ∈ Ioo a b, ω t ∈ I)
    (ht₀ : t₀ ∈ Icc a b) (hint : ∀ t ∈ Ioo a b, IntervalIntegrable ω volume t₀ t) :
    ∃ G, IsSolutionOn ω G (Ioo a b) ∧ Tendsto G (𝓝[Ioo a b] t₀) (𝓝 1) ∧
      ∀ t ∈ Ioo a b, t₀ ≤ t →
        ‖G t - 1‖ ≤ (∑ k ∈ Finset.range n, (∫ v in t₀..t, ‖ω v‖) ^ (k + 1)) * ‖(1 : 𝔸)‖ := by
  have hint' : ∀ k, ∀ t ∈ Ioo a b,
      IntervalIntegrable (fun u => ω u * picard ω t₀ k u) volume t₀ t :=
    fun k t ht => (hint t ht).mul_continuousOn (continuousOn_picard (hint t ht) k)
  have hd : ∀ k, ContinuousOn (picard ω t₀ k) (Ioo a b) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (picard ω t₀ (k + 1)) (ω t * picard ω t₀ k t) t := by
    intro k
    induction k with
    | zero =>
      refine ⟨continuousOn_const, fun t ht => ?_⟩
      exact intervalIntegral.integral_hasDerivAt_right (hint' 0 t ht)
        ((hcont.mul continuousOn_const).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        ((hcont.mul continuousOn_const).continuousAt (Ioo_mem_nhds ht.1 ht.2))
    | succ k ih =>
      have hc : ContinuousOn (picard ω t₀ (k + 1)) (Ioo a b) := fun t ht =>
        (ih.2 t ht).continuousAt.continuousWithinAt
      refine ⟨hc, fun t ht => ?_⟩
      exact intervalIntegral.integral_hasDerivAt_right (hint' (k + 1) t ht)
        ((hcont.mul hc).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        ((hcont.mul hc).continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have hsum : ∀ t, ∑ k ∈ Finset.range (n + 1), picard ω t₀ k t =
      (∑ k ∈ Finset.range n, picard ω t₀ (k + 1) t) + 1 := fun t => Finset.sum_range_succ' _ n
  refine ⟨fun t => ∑ k ∈ Finset.range (n + 1), picard ω t₀ k t, fun t ht => ?_, ?_, ?_⟩
  · have hlast : ω t * picard ω t₀ n t = 0 :=
      mul_picard_eq_zero hI (hint t ht) (fun u hu => hmem u ?_) n 1 (by omega) (ω t)
        (by rw [pow_one]; exact hmem t ht)
    swap
    · exact ⟨lt_of_le_of_lt (le_min ht₀.1 ht.1.le) hu.1,
        lt_of_lt_of_le hu.2 (max_le ht₀.2 ht.2.le)⟩
    have h := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range n) => (hd k).2 t ht).add_const (1 : 𝔸)
    rw [← Finset.mul_sum] at h
    refine (h.congr_of_eventuallyEq (Eventually.of_forall hsum)).congr_deriv ?_
    show _ = ω t * ∑ k ∈ Finset.range (n + 1), picard ω t₀ k t
    rw [Finset.sum_range_succ, mul_add, hlast, add_zero]
  · rcases lt_or_ge a b with hab | hab
    swap
    · simp [Ioo_eq_empty hab.not_gt]
    have hk : ∀ k, Tendsto (fun t => picard ω t₀ (k + 1) t) (𝓝[Ioo a b] t₀) (𝓝 0) := fun k => by
      have hz : picard ω t₀ (k + 1) t₀ = 0 := intervalIntegral.integral_same
      rw [← hz]
      have hside : ∀ c ∈ Ioo a b, Tendsto (picard ω t₀ (k + 1)) (𝓝[uIcc t₀ c] t₀)
          (𝓝 (picard ω t₀ (k + 1) t₀)) := fun c hc =>
        continuousOn_picard (hint c hc) (k + 1) t₀ left_mem_uIcc
      rw [← inter_univ (Ioo a b), ← Iic_union_Ici (a := t₀), inter_union_distrib_left,
        nhdsWithin_union, tendsto_sup]
      constructor
      · rcases ht₀.1.lt_or_eq with h | rfl
        · obtain ⟨c, hac, hct⟩ := exists_between h
          refine (hside c ⟨hac, hct.trans_le ht₀.2⟩).mono_left ?_
          exact (nhdsWithin_le_iff.2 (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hct))
            fun x hx => by rw [uIcc_of_ge hct.le]; exact ⟨hx.2.le, hx.1.2⟩))
        · have : Ioo a b ∩ Iic a = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hx.1.1.not_ge hx.2
          rw [this, nhdsWithin_empty]
          exact tendsto_bot
      · rcases ht₀.2.lt_or_eq with h | rfl
        · obtain ⟨c, htc, hcb⟩ := exists_between h
          refine (hside c ⟨ht₀.1.trans_lt htc, hcb⟩).mono_left ?_
          exact nhdsWithin_le_iff.2 (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htc))
            fun x hx => by rw [uIcc_of_le htc.le]; exact ⟨hx.1.2, hx.2.le⟩)
        · have : Ioo a t₀ ∩ Ici t₀ = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
            hx.1.2.not_ge hx.2
          rw [this, nhdsWithin_empty]
          exact tendsto_bot
    have := (tendsto_finsetSum (Finset.range n) fun k _ => hk k).add_const (1 : 𝔸)
    simpa [hsum] using this
  · intro t ht h
    simp only [hsum, add_sub_cancel_right, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      norm_picard_le h (hint t ht) (k + 1) t ⟨h, le_rfl⟩)

include hI in
/-- The solution with value one at a point of the interval. -/
theorem exists_solution_eq_one (hcont : ContinuousOn ω (Ioo a b)) (hmem : ∀ t ∈ Ioo a b, ω t ∈ I)
    (ht₀ : t₀ ∈ Ioo a b) : ∃ G, IsSolutionOn ω G (Ioo a b) ∧ G t₀ = 1 := by
  obtain ⟨G, hG, hlim, -⟩ := exists_solution hI hcont hmem (Ioo_subset_Icc_self ht₀) fun t ht =>
    (hcont.mono (ordConnected_Ioo.uIcc_subset ht₀ ht)).intervalIntegrable
  have : (𝓝[Ioo a b] t₀).NeBot := nhdsWithin_neBot_of_mem ht₀
  exact ⟨G, hG, tendsto_nhds_unique (hG.continuousOn t₀ ht₀) hlim⟩

include hI in
/-- A solution invertible at one point is invertible everywhere in the interval. -/
theorem IsSolutionOn.isUnit (h : IsSolutionOn ω Y (Ioo a b)) (hcont : ContinuousOn ω (Ioo a b))
    (hmem : ∀ t ∈ Ioo a b, ω t ∈ I) (ht₀ : t₀ ∈ Ioo a b) (hu : IsUnit (Y t₀)) {t : ℝ}
    (ht : t ∈ Ioo a b) : IsUnit (Y t) := by
  obtain ⟨G, hG, hG₀⟩ := exists_solution_eq_one hI hcont hmem ht₀
  obtain ⟨H, hH, hH₀⟩ := exists_solution_eq_one hI hcont hmem ht
  have key : ∀ {F K : ℝ → 𝔸} {p : ℝ}, IsSolutionOn ω F (Ioo a b) → IsSolutionOn ω K (Ioo a b) →
      p ∈ Ioo a b → K p = 1 → EqOn F (fun x => K x * F p) (Ioo a b) := fun {F K p} hF hK hp hKp =>
    hF.eqOn hI (hK.mul_const (F p)) hmem isOpen_Ioo isPreconnected_Ioo
      (l := pure p) (mem_pure.2 hp) (tendsto_pure_nhds F p)
      (by simpa [hKp] using tendsto_pure_nhds (fun x => K x * F p) p)
  have h1 := key hG hH ht hH₀ ht₀
  have h2 := key hH hG ht₀ hG₀ ht
  rw [key h hG ht₀ hG₀ ht]
  exact (Units.mk (G t) (H t₀) (h2.symm.trans hH₀) (h1.symm.trans hG₀)).isUnit.mul hu

end Picard

end Canon.NilpotentODE
