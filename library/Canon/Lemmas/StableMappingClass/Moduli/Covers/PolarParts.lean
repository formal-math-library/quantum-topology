/-
Polar parts and their pairing with holomorphic functions; removable singularities in families.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order

/-!
# Polar parts

The polar part with coefficients `v` at `c` is `∑ j, v j / (z - c) ^ (j + 1)`.  Its small circle
integrals against a holomorphic function `F` are `2πi ∑ j, v j F⁽ʲ⁾(c) / j!`, so it is holomorphic
at `c` only when it vanishes.

## Main definitions

* `StableMappingClass.Moduli.polarPart`: a polar part.
* `StableMappingClass.Moduli.extendedValue`: the limit at each point of an open set.
-/

open Filter Set Metric
open scoped Real Topology

namespace StableMappingClass.Moduli

variable {m : ℕ} {c : ℂ} {f g : ℂ → ℂ}

/-- The polar part `∑ j, v j / (z - c) ^ (j + 1)`. -/
noncomputable def polarPart (v : Fin m → ℂ) (c z : ℂ) : ℂ :=
  ∑ j : Fin m, v j * (1 / (z - c) ^ ((j : ℕ) + 1))

/-- Polar parts are meromorphic. -/
theorem meromorphicAt_polarPart (v : Fin m → ℂ) (c z : ℂ) :
    MeromorphicAt (polarPart v c) z :=
  MeromorphicAt.fun_sum fun _ _ => (MeromorphicAt.const _ _).mul
    ((MeromorphicAt.const 1 z).div (((MeromorphicAt.id z).sub (MeromorphicAt.const c z)).pow _))

/-- Sums keep a lower bound on orders. -/
theorem le_meromorphicOrderAt_sum {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ} {x : ℂ}
    {n : WithTop ℤ} (hF : ∀ i ∈ s, MeromorphicAt (F i) x)
    (h : ∀ i ∈ s, n ≤ meromorphicOrderAt (F i) x) :
    n ≤ meromorphicOrderAt (fun z => ∑ i ∈ s, F i z) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)]
    exact le_top
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hF' : ∀ j ∈ s, MeromorphicAt (F j) x := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    refine le_trans (le_min (h i (Finset.mem_insert_self i s))
      (ih hF' fun j hj => h j (Finset.mem_insert_of_mem hj))) ?_
    exact meromorphicOrderAt_add (hF i (Finset.mem_insert_self i s)) (MeromorphicAt.fun_sum hF')

/-- A polar part has order at least minus its length. -/
theorem le_meromorphicOrderAt_polarPart (v : Fin m → ℂ) (c : ℂ) :
    ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (polarPart v c) c := by
  refine le_meromorphicOrderAt_sum (fun j _ => (MeromorphicAt.const _ _).mul
    ((MeromorphicAt.const 1 c).div (((MeromorphicAt.id c).sub (MeromorphicAt.const c c)).pow _)))
    fun j _ => ?_
  have hpow : meromorphicOrderAt (fun z => 1 / (z - c) ^ ((j : ℕ) + 1)) c =
      ((-(((j : ℕ) : ℤ) + 1) : ℤ) : WithTop ℤ) := by
    have h : (fun z => 1 / (z - c) ^ ((j : ℕ) + 1)) =
        fun z => (z - c) ^ (-(((j : ℕ) : ℤ) + 1)) := by
      funext z
      rw [zpow_neg, one_div, ← zpow_natCast, Nat.cast_add, Nat.cast_one]
    rw [h]
    exact meromorphicOrderAt_zpow_id_sub_const
  by_cases hv : v j = 0
  · rw [meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun z => by simp [hv])]
    exact le_top
  · refine le_trans ?_ (le_of_eq ((meromorphicOrderAt_mul_of_ne_zero
      (f := fun z => 1 / (z - c) ^ ((j : ℕ) + 1)) (g := fun _ => v j) analyticAt_const hv).trans
        hpow).symm)
    exact WithTop.coe_le_coe.2 (by have := j.isLt; omega)

/-- The small circle integrals of a polar part against a holomorphic function. -/
theorem eventually_circleIntegral_polarPart (v : Fin m → ℂ) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∮ z in C(c, r), polarPart v c z * F z) =
      2 * π * Complex.I * ∑ j : Fin m, v j * (iteratedDeriv j F c / (Nat.factorial j : ℂ)) := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hF.eventually_analyticAt
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hd : DifferentiableOn ℂ F (closedBall c r) := fun z hz =>
    (hball (closedBall_subset_ball hr.2 hz)).differentiableAt.differentiableWithinAt
  have hint : ∀ j : Fin m, CircleIntegrable (fun z => 1 / (z - c) ^ ((j : ℕ) + 1) * F z) c r := by
    intro j
    refine (ContinuousOn.mul ?_ (hd.continuousOn.mono sphere_subset_closedBall)).circleIntegrable
      hr.1.le
    refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow _) fun z hz => ?_
    refine pow_ne_zero _ (sub_ne_zero.2 fun h => ?_)
    subst h
    simp [hr.1.ne] at hz
  simp only [polarPart, Finset.sum_mul, mul_assoc (v _)]
  rw [circleIntegral.integral_fun_sum (s := Finset.univ)
    (f := fun (j : Fin m) z => v j * (1 / (z - c) ^ ((j : ℕ) + 1) * F z))
    (fun j _ => (hint j).const_smul (a := v j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [circleIntegral.integral_const_mul]
  have := hd.circleIntegral_one_div_sub_center_pow_smul hr.1 j
  simp only [smul_eq_mul] at this
  rw [this]
  ring

/-- A polar part that is holomorphic at its point vanishes. -/
theorem polarPart_eq_zero (v : Fin m → ℂ) (h : 0 ≤ meromorphicOrderAt (polarPart v c) c) :
    v = 0 := by
  obtain ⟨L, hL⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (meromorphicAt_polarPart v c c) h
  funext j
  set G : ℂ → ℂ := Function.update (polarPart v c) c L with hG
  have hGeq : ∀ z, z ≠ c → G z = polarPart v c z := fun z hz => Function.update_of_ne hz _ _
  have hGa : AnalyticAt ℂ G c := by
    refine ((meromorphicAt_polarPart v c c).congr ?_).analyticAt ?_
    · exact eventually_nhdsWithin_of_forall fun z hz => (hGeq z hz).symm
    · rw [continuousAt_iff_punctured_nhds, show G c = L from Function.update_self _ _ _]
      exact hL.congr' (eventually_nhdsWithin_of_forall fun z hz => (hGeq z hz).symm)
  have hp : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (j : ℕ)) c := by fun_prop
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hGa.eventually_analyticAt
  obtain ⟨r, hrI, hr⟩ := (Eventually.and (Ioo_mem_nhdsGT hR)
    (eventually_circleIntegral_polarPart v hp)).exists
  have hzero : (∮ z in C(c, r), polarPart v c z * (z - c) ^ (j : ℕ)) = 0 := by
    have hd : ∀ z ∈ closedBall c r, AnalyticAt ℂ (fun z => G z * (z - c) ^ (j : ℕ)) z := fun z hz =>
      (hball (closedBall_subset_ball hrI.2 hz)).mul (by fun_prop)
    rw [← circleIntegral.integral_congr hrI.1.le (f := fun z => G z * (z - c) ^ (j : ℕ))]
    · refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hrI.1.le
        countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt) fun z hz =>
          (hd z (ball_subset_closedBall hz.1)).differentiableAt
    · intro z hz
      change G z * _ = _
      rw [hGeq z]
      rintro rfl
      simp [hrI.1.ne] at hz
  rw [hzero] at hr
  have hsum : ∑ i : Fin m, v i * (iteratedDeriv i (fun z : ℂ => (z - c) ^ (j : ℕ)) c /
      (Nat.factorial i : ℂ)) = v j := by
    have key : ∀ i : ℕ, iteratedDeriv i (fun z : ℂ => (z - c) ^ (j : ℕ)) c =
        if i = (j : ℕ) then ((j : ℕ).factorial : ℂ) else 0 := fun i => by
      rw [iteratedDeriv_comp_sub_const i (fun z : ℂ => z ^ (j : ℕ)) c]
      simp only [sub_self, iteratedDeriv_fun_pow_zero]
      split_ifs <;> simp
    rw [Finset.sum_eq_single j]
    · rw [key, if_pos rfl, div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), mul_one]
    · intro i _ hi
      rw [key, if_neg fun h => hi (Fin.ext h), zero_div, mul_zero]
    · simp
  rw [hsum] at hr
  have := hr.symm
  simpa [Real.pi_ne_zero, Complex.I_ne_zero] using this

/-- A polar part with nonzero top coefficient has order exactly minus its length. -/
theorem meromorphicOrderAt_polarPart (v : Fin m → ℂ) (c : ℂ) {j : Fin m} (hj : (j : ℕ) + 1 = m)
    (hv : v j ≠ 0) : meromorphicOrderAt (polarPart v c) c = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨j, hj.symm⟩
  obtain rfl : j = Fin.last k := Fin.ext (by simpa using hj)
  have heq : polarPart v c =
      (fun z => v (Fin.last k) * (z - c) ^ (-((k + 1 : ℕ) : ℤ))) +
        polarPart (fun j : Fin k => v j.castSucc) c := by
    funext z
    simp only [polarPart, Pi.add_apply, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      zpow_neg, zpow_natCast, one_div]
    ring
  have h1 : meromorphicOrderAt (fun z => v (Fin.last k) * (z - c) ^ (-((k + 1 : ℕ) : ℤ))) c =
      ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_mul_of_ne_zero (f := fun z => (z - c) ^ (-((k + 1 : ℕ) : ℤ)))
      (g := fun _ => v (Fin.last k)) analyticAt_const hv).trans
      meromorphicOrderAt_zpow_id_sub_const
  rw [heq, meromorphicOrderAt_add_eq_left_of_lt (meromorphicAt_polarPart _ c c), h1]
  rw [h1]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega)) (le_meromorphicOrderAt_polarPart _ c)

/-- A meromorphic function with a pole of order at most `m` is a polar part of length `m` and an
analytic function. -/
theorem exists_eq_polarPart_add {u : ℂ → ℂ} (hu : MeromorphicAt u c)
    (h : ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt u c) :
    ∃ (v : Fin m → ℂ) (a : ℂ → ℂ), AnalyticAt ℂ a c ∧
      u =ᶠ[𝓝[≠] c] fun z => polarPart v c z + a z := by
  induction m generalizing u with
  | zero =>
    obtain ⟨L, hL⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hu (by simpa using h)
    have heq : ∀ᶠ z in 𝓝[≠] c, u z = Function.update u c L z :=
      eventually_nhdsWithin_of_forall fun z hz => (Function.update_of_ne hz L u).symm
    refine ⟨0, Function.update u c L, (hu.congr heq).analyticAt ?_, heq.mono fun z hz => ?_⟩
    · rw [continuousAt_iff_punctured_nhds, Function.update_self]
      exact hL.congr' heq
    · simpa [polarPart] using hz
  | succ k ih =>
    have hpow : MeromorphicAt (fun z : ℂ => (z - c) ^ (k + 1)) c := by fun_prop
    have hpowo : meromorphicOrderAt (fun z : ℂ => (z - c) ^ (k + 1)) c =
        (((k + 1 : ℕ) : ℤ) : WithTop ℤ) := meromorphicOrderAt_pow_id_sub_const
    obtain ⟨L, hL⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hpow.mul hu) (by
      rw [meromorphicOrderAt_mul hpow hu, hpowo]
      refine le_trans (le_of_eq ?_) (add_le_add le_rfl h)
      rw [← WithTop.coe_add, add_neg_cancel]
      rfl)
    set u' : ℂ → ℂ := fun z => u z - L * (1 / (z - c) ^ (k + 1))
    have hu' : MeromorphicAt u' c := hu.sub ((MeromorphicAt.const L c).mul
      ((MeromorphicAt.const 1 c).div hpow))
    have hlim : Tendsto ((fun z : ℂ => (z - c) ^ (k + 1)) * u') (𝓝[≠] c) (𝓝 0) := by
      rw [← sub_self L]
      refine (hL.sub_const L).congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
      have : z - c ≠ 0 := sub_ne_zero.2 hz
      simp only [Pi.mul_apply, u']
      field_simp
    have ho := (tendsto_zero_iff_meromorphicOrderAt_pos (hpow.mul hu')).1 hlim
    rw [meromorphicOrderAt_mul hpow hu', hpowo] at ho
    obtain ⟨v, a, ha, hev⟩ := ih hu' (by
      by_cases htop : meromorphicOrderAt u' c = ⊤
      · rw [htop]
        exact le_top
      · obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 htop
        rw [← hi, ← WithTop.coe_add, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl,
          WithTop.coe_lt_coe] at ho
        rw [← hi, WithTop.coe_le_coe]
        omega)
    refine ⟨Fin.snoc v L, a, ha, hev.mono fun z hz => ?_⟩
    simp only [u', polarPart] at hz
    simp only [polarPart, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc,
      Fin.snoc_last]
    linear_combination hz

open Classical in
/-- The limit at each point of `U`, zero off `U`. -/
noncomputable def extendedValue (U : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ U then limUnder (𝓝[≠] z) f else 0

/-- A function without poles is, next to every point, its extension, which is analytic. -/
theorem extendedValue_spec {U : Set ℂ} (hU : IsOpen U) (hf : ∀ z ∈ U, MeromorphicAt f z)
    (ho : ∀ z ∈ U, 0 ≤ meromorphicOrderAt f z) {z : ℂ} (hz : z ∈ U) :
    AnalyticAt ℂ (extendedValue U f) z ∧ extendedValue U f =ᶠ[𝓝[≠] z] f := by
  have hev : extendedValue U f =ᶠ[𝓝[≠] z] f := by
    filter_upwards [(hf z hz).eventually_analyticAt, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)]
      with w hw hwU
    rw [extendedValue, if_pos hwU]
    exact (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  obtain ⟨L, hL⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hf z hz) (ho z hz)
  refine ⟨((hf z hz).congr hev.symm).analyticAt ?_, hev⟩
  rw [continuousAt_iff_punctured_nhds, show extendedValue U f z = L by
    rw [extendedValue, if_pos hz, hL.limUnder_eq]]
  exact hL.congr' hev.symm

end StableMappingClass.Moduli
