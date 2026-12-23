import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Setting
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The sign of the crossings of a level

A core crosses its level at each of their common points with a sign, and every longitude in the
closed unit tube crosses there with the same sign.

## Main definitions

* `Canon.GordonLuecke.SphereLevel.crossingSign`

## Main results

* `Canon.GordonLuecke.SphereLevel.eventually_pos_iff`
* `Canon.GordonLuecke.SphereLevel.one_lt_card_points`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SphereLevel

variable {f : Circle × ℂ → SphereThree} (L : SphereLevel f)

open Classical in
/-- The sign with which the core crosses the level at a point, in the direction of the tube. It is
`-1` at parameters off the level whose derivative is not positive. -/
def crossingSign (z : Circle) : ℤˣ :=
  if 0 < deriv (fun t => L.side (f (z * Circle.exp t, 0))) 0 then 1 else -1

/-- Along the core the side has the sign of the crossing. -/
private theorem eventually_core_pos_iff {z : Circle} (hz : z ∈ L.points) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (0 < L.side (f (z * Circle.exp t, 0)) ↔
      0 < ((L.crossingSign z : ℤ) : ℝ) * t) := by
  set g : ℝ → ℝ := fun t => L.side (f (z * Circle.exp t, 0))
  have hd := L.crossing z hz
  have h0 : g 0 = 0 := by
    simpa [g] using (L.tube_mem_iff z 0 (by simp)).2 hz
  have hslope := hasDerivAt_iff_tendsto_slope.1
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have hval : ∀ t, g t = t * slope g 0 t := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h0]
    · simp [slope_def_field, h0, mul_div_cancel₀ _ ht]
  rw [← nhdsNE_sup_pure, eventually_sup]
  refine ⟨?_, eventually_pure.2 (by show 0 < g 0 ↔ _; simp [h0])⟩
  rcases lt_or_gt_of_ne hd with h | h
  · filter_upwards [hslope.eventually_lt_const h, self_mem_nhdsWithin] with t ht _
    have h1 : L.crossingSign z = -1 := if_neg h.not_gt
    show 0 < g t ↔ _
    rw [hval t, h1]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Left.neg_pos_iff]
    exact ⟨fun hp => neg_of_mul_pos_left hp ht.le, fun hn => mul_pos_of_neg_of_neg hn ht⟩
  · filter_upwards [hslope.eventually_const_lt h, self_mem_nhdsWithin] with t ht _
    have h1 : L.crossingSign z = 1 := if_pos h
    show 0 < g t ↔ _
    rw [hval t, h1]
    simp only [Units.val_one, Int.cast_one, one_mul]
    exact ⟨fun hp => (pos_iff_pos_of_mul_pos hp).2 ht, fun hp => mul_pos hp ht⟩

/-- Every longitude in the closed unit tube crosses the level with the sign of the crossing of
the core. -/
theorem eventually_pos_iff (hf : Continuous f) {a : ℝ} {z : Circle} (hz : z ∈ L.points)
    (ha : Circle.exp a = z) : ∀ᶠ t in 𝓝 a, ∀ w : ℂ, ‖w‖ ≤ 1 →
      (0 < L.side (f (Circle.exp t, w)) ↔ 0 < ((L.crossingSign z : ℤ) : ℝ) * (t - a)) := by
  classical
  have honly : ∀ᶠ t in 𝓝 a, Circle.exp t ∈ L.points → t = a := by
    obtain ⟨P, hP, hPe⟩ := isLocalHomeomorph_circleExp a
    filter_upwards [P.open_source.mem_nhds hP, Circle.exp.continuous.continuousAt.eventually_mem
      (((L.points.erase z).finite_toSet.isClosed.isOpen_compl).mem_nhds
        (show Circle.exp a ∉ (↑(L.points.erase z) : Set Circle) by simp [ha]))] with t ht ht' hm
    refine P.injOn ht hP (hPe ▸ ?_)
    rw [ha]
    by_contra hne
    exact ht' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hm⟩))
  have hshift : Tendsto (fun t : ℝ => t - a) (𝓝 a) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' _ _ (sub_self a)
  filter_upwards [honly, hshift.eventually (L.eventually_core_pos_iff hz)] with t ht hcore
  rw [← ha, ← Circle.exp_add, add_sub_cancel] at hcore
  intro w hw
  rcases eq_or_ne t a with rfl | hta
  · simp [(L.tube_mem_iff _ w hw).2 (ha ▸ hz)]
  -- beside the point the longitudes stay on one side
  rw [ha] at hcore
  rw [← hcore]
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ‖(s : ℂ) * w‖ ≤ 1 := fun s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_one₀ hs.2 (norm_nonneg _) hw
  have hcont : ContinuousOn (fun s : ℝ => L.side (f (Circle.exp t, (s : ℂ) * w))) (Icc 0 1) :=
    (L.contMDiff_side.continuous.comp (hf.comp (by fun_prop))).continuousOn
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, L.side (f (Circle.exp t, (s : ℂ) * w)) ≠ 0 := fun s hs h =>
    hta (ht ((L.tube_mem_iff _ _ (hnorm s hs)).1 h))
  constructor <;> intro hp <;> by_contra hn <;> push Not at hn
  · obtain ⟨s, hs, h0⟩ := intermediate_value_Icc zero_le_one hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hn, by simpa using hp.le⟩)
    exact hne s hs h0
  · obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' zero_le_one hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hn, by simpa using hp.le⟩)
    exact hne s hs h0

/-- The core crosses a level at least twice, as the level separates. -/
theorem one_lt_card_points (hf : Continuous f) : 1 < L.points.card := by
  by_contra! hle
  obtain ⟨z, hz⟩ := L.points_nonempty
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  set g : ℝ → ℝ := fun t => L.side (f (Circle.exp t, 0))
  have hg : Continuous g := L.contMDiff_side.continuous.comp (hf.comp (by fun_prop))
  set σ : ℝ := ((L.crossingSign (Circle.exp a) : ℤ) : ℝ)
  have hzero : ∀ t ∈ Ioo a (a + 2 * π), g t ≠ 0 := fun t ht h => by
    have hmem := (L.tube_mem_iff (Circle.exp t) 0 (by simp)).1 h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Finset.card_le_one.1 hle _ hmem _ hz)
    have h1 : (0 : ℝ) < k := by nlinarith [ht.1, Real.two_pi_pos]
    have h2 : (k : ℝ) < 1 := by nlinarith [ht.2, Real.two_pi_pos]
    norm_cast at h1 h2
    omega
  have hev := (L.eventually_pos_iff hf hz (a := a) rfl).mono fun t h => h 0 (by simp)
  have hev' := (L.eventually_pos_iff hf hz (a := a + 2 * π) (by simp [Circle.exp_add])).mono
    fun t h => h 0 (by simp)
  obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT
    (show a < a + π by linarith [Real.pi_pos]))).exists
  obtain ⟨v, hv, hv'⟩ := ((hev'.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT
    (show a + π < a + 2 * π by linarith [Real.pi_pos]))).exists
  -- just after the point and just before it the signs differ
  have key : (0 < g u ↔ g v ≤ 0) := by
    rw [← not_lt, hu, hv]
    rcases Int.units_eq_one_or (L.crossingSign (Circle.exp a)) with h | h <;> simp [h] <;>
      constructor <;> intro <;> linarith [hu'.1, hv'.2]
  obtain ⟨t, ht, h0⟩ : ∃ t ∈ Icc u v, g t = 0 := by
    rcases lt_or_ge 0 (g u) with h | h
    · exact intermediate_value_Icc' (by linarith [hu'.2, hv'.1]) hg.continuousOn
        ⟨key.1 h, h.le⟩
    · exact intermediate_value_Icc (by linarith [hu'.2, hv'.1]) hg.continuousOn
        ⟨h, (not_le.1 fun hn => h.not_gt (key.2 hn)).le⟩
  exact hzero t ⟨hu'.1.trans_le ht.1, ht.2.trans_lt hv'.2⟩ h0

end Canon.GordonLuecke.SphereLevel
