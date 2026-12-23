/-
Weighted square masses on the upper part of compact sets, and families that gain powers of a step.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Conormal
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Pointwise
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weighted masses

The mass of a function on a set `K` is the integral of `y ^ (-2 λ - 1) ‖v‖ ^ 2` over `K ∩ {y > 0}`,
with values in `[0, ∞]`.  A family of functions in a step `s` gains `p` when its mass is
`O(s ^ (2 p))` as `s` tends to `0` from above.  Masses are invariant under translations and shears
along the boundary.

## Main definitions

* `KapustinWitten.StatementNotions.weightMass`: the mass.
* `KapustinWitten.StatementNotions.IsGain`: the families that gain `p`.

## Main results

* `KapustinWitten.StatementNotions.weightMass_comp_le`: the behaviour under `z ↦ z + b + y d`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace KapustinWitten.StatementNotions

variable {F : Type*} [NormedAddCommGroup F] {lam : ℝ} {K K' : Set Coord}

/-- The integral of `y ^ (-2 λ - 1) ‖v‖ ^ 2` over the upper part of `K`. -/
def weightMass (lam : ℝ) (K : Set Coord) (v : Coord → F) : ℝ≥0∞ :=
  ∫⁻ z in K ∩ upperPart, ENNReal.ofReal (z 3 ^ (-2 * lam - 1) * ‖v z‖ ^ 2)

/-- The mass is monotone in the norm. -/
theorem weightMass_mono {G : Type*} [NormedAddCommGroup G] (hK : MeasurableSet K)
    {v : Coord → F} {g : Coord → G} (h : ∀ z ∈ K ∩ upperPart, ‖v z‖ ≤ ‖g z‖) :
    weightMass lam K v ≤ weightMass lam K g :=
  setLIntegral_mono' (hK.inter isOpen_upperPart.measurableSet) fun z hz =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (h z hz) 2) (Real.rpow_nonneg (le_of_lt hz.2) _))

/-- The mass is monotone in the set. -/
theorem weightMass_mono_set (hKK' : K ⊆ K') (v : Coord → F) :
    weightMass lam K v ≤ weightMass lam K' v :=
  lintegral_mono_set (inter_subset_inter_left _ hKK')

/-- The mass of a sum. -/
theorem weightMass_add_le (hK : MeasurableSet K) {v : Coord → F}
    (hv : ContinuousOn v (K ∩ upperPart)) (w : Coord → F) :
    weightMass lam K (fun z => v z + w z) ≤
      2 * weightMass lam K v + 2 * weightMass lam K w := by
  have hm := hK.inter isOpen_upperPart.measurableSet
  have hc : ContinuousOn (fun z : Coord => z 3 ^ (-2 * lam - 1)) (K ∩ upperPart) :=
    (continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt hz.2)
  have ha : AEMeasurable (fun z => ENNReal.ofReal (z 3 ^ (-2 * lam - 1) * ‖v z‖ ^ 2))
      (volume.restrict (K ∩ upperPart)) :=
    ((hc.mul (hv.norm.pow 2)).aemeasurable hm).ennreal_ofReal
  simp only [weightMass, ← mul_add]
  rw [← lintegral_add_left' ha, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_mono' hm fun z hz => ?_
  have hy : 0 ≤ z 3 ^ (-2 * lam - 1) := Real.rpow_nonneg (le_of_lt hz.2) _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  calc z 3 ^ (-2 * lam - 1) * ‖v z + w z‖ ^ 2
      ≤ z 3 ^ (-2 * lam - 1) * (2 * (‖v z‖ ^ 2 + ‖w z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le) hy
    _ = _ := by ring

/-- The mass of a multiple. -/
theorem weightMass_const_mul (c : ℝ) (g : Coord → ℝ) :
    weightMass lam K (fun z => c * g z) = ENNReal.ofReal (c ^ 2) * weightMass lam K g := by
  simp only [weightMass]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- A power of `y` above `λ` has finite mass on compact sets. -/
theorem weightMass_rpow_ne_top (hK : IsCompact K) {a : ℝ} (ha : lam < a) :
    weightMass lam K (fun z => z 3 ^ a) ≠ ∞ := by
  have hm : MeasurableSet (K ∩ upperPart) :=
    hK.measurableSet.inter isOpen_upperPart.measurableSet
  have hi := NahmPole.integrableOn_rpow_coordinate (3 : Fin 4)
    (show -1 < 2 * (a - lam) - 1 by linarith) hK
  have h0 : ∀ z ∈ K ∩ upperPart, z 3 ^ (-2 * lam - 1) * ‖z 3 ^ a‖ ^ 2 =
      z 3 ^ (2 * (a - lam) - 1) := fun z hz => by
    have hy : 0 < z 3 := hz.2
    rw [Real.norm_eq_abs, sq_abs, sq, ← Real.rpow_add hy, ← Real.rpow_add hy]
    ring_nf
  rw [weightMass, setLIntegral_congr_fun hm fun z hz => congrArg ENNReal.ofReal (h0 z hz)]
  refine ne_of_lt ?_
  rw [← hasFiniteIntegral_iff_ofReal ((ae_restrict_mem hm).mono fun z hz =>
    Real.rpow_nonneg (le_of_lt hz.2) _)]
  exact hi.2

/-- **Translations and shears.**  Under `z ↦ z + b + y d`, `b` along the boundary and `d` of
nonnegative height, masses grow at most by a power of `1 + d_3`. -/
theorem weightMass_comp_le {b d : Coord} (hb : b 3 = 0) (hd : 0 ≤ d 3) (hK : MeasurableSet K)
    (hK' : MeasurableSet K') (hmaps : ∀ z ∈ K ∩ upperPart, z + b + z 3 • d ∈ K') (g : Coord → F) :
    weightMass lam K (fun z => g (z + b + z 3 • d)) ≤
      ENNReal.ofReal ((1 + d 3) ^ (2 * lam + 1)) * weightMass lam K' g := by
  set e := -2 * lam - 1
  set T : Coord →ₗ[ℝ] Coord := LinearMap.transvection (LinearMap.proj (3 : Fin 4)) d
  have hT : ∀ z, T z = z + z 3 • d := fun z => rfl
  have hdet : LinearMap.det T = 1 + d 3 := LinearMap.transvection.det _ _
  have hdet0 : LinearMap.det T ≠ 0 := by rw [hdet]; linarith
  have hemb : MeasurableEmbedding T :=
    (T.equivOfDetNeZero hdet0).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  set φ : Coord → ℝ≥0∞ := (K' ∩ upperPart).indicator fun z =>
    ENNReal.ofReal (z 3 ^ e * ‖g z‖ ^ 2)
  have hpt : ∀ z ∈ K ∩ upperPart, ENNReal.ofReal (z 3 ^ e * ‖g (z + b + z 3 • d)‖ ^ 2) ≤
      ENNReal.ofReal ((1 + d 3) ^ (2 * lam + 1)) * φ (T z + b) := fun z hz => by
    have hy : 0 < z 3 := hz.2
    have hy' : (z + b + z 3 • d) 3 = z 3 * (1 + d 3) := by simp [hb]; ring
    have hmem : z + b + z 3 • d ∈ K' ∩ upperPart :=
      ⟨hmaps z hz, show 0 < (z + b + z 3 • d) 3 by rw [hy']; positivity⟩
    have hp : z 3 ^ e = (1 + d 3) ^ (2 * lam + 1) * (z + b + z 3 • d) 3 ^ e := by
      rw [hy', Real.mul_rpow hy.le (by linarith), mul_left_comm, ← Real.rpow_add (by linarith)]
      simp only [e]
      norm_num
    simp only [φ, hT, show z + z 3 • d + b = z + b + z 3 • d from add_right_comm _ _ _,
      indicator_of_mem hmem, hp, mul_assoc]
    rw [ENNReal.ofReal_mul (by positivity)]
  refine (setLIntegral_mono' (hK.inter isOpen_upperPart.measurableSet) hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  calc ∫⁻ z in K ∩ upperPart, φ (T z + b)
      ≤ ∫⁻ z, φ (T z + b) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, φ (z + b) ∂(Measure.map T volume) := (hemb.lintegral_map (fun z => φ (z + b))).symm
    _ = ENNReal.ofReal |(LinearMap.det T)⁻¹| * ∫⁻ z, φ (z + b) := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0, lintegral_smul_measure,
          smul_eq_mul]
    _ ≤ 1 * ∫⁻ z, φ z := by
        rw [lintegral_add_right_eq_self]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_one, hdet, abs_inv, abs_of_pos (by linarith)]
        exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by linarith))
    _ = _ := by
        rw [one_mul, lintegral_indicator (hK'.inter isOpen_upperPart.measurableSet)]
        rfl

/-- A family of functions that is continuous where `y > 0` and whose mass on `K` is `O(s ^ (2 p))`
as the step `s` tends to `0` from above. -/
def IsGain (lam p : ℝ) (K : Set Coord) (g : ℝ → Coord → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ContinuousOn (g s) (K ∩ upperPart) ∧
    weightMass lam K (g s) ≤ ENNReal.ofReal (C * s ^ (2 * p))

namespace IsGain

variable {p q : ℝ} {g g' : ℝ → Coord → ℝ}

/-- A smaller family. -/
theorem mono (hK : MeasurableSet K) (h : IsGain lam p K g')
    (hg : ∀ᶠ s in 𝓝[>] (0 : ℝ), ContinuousOn (g s) (K ∩ upperPart) ∧
      ∀ z ∈ K ∩ upperPart, |g s z| ≤ |g' s z|) :
    IsGain lam p K g := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, hg] with s hs hs'
  exact ⟨hs'.1, (weightMass_mono hK hs'.2).trans hs.2⟩

/-- A smaller set. -/
theorem mono_set (h : IsGain lam p K' g) (hKK' : K ⊆ K') : IsGain lam p K g := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with s hs
  exact ⟨hs.1.mono (inter_subset_inter_left _ hKK'), (weightMass_mono_set hKK' _).trans hs.2⟩

/-- A lower gain. -/
theorem of_le (h : IsGain lam p K g) (hq : q ≤ p) : IsGain lam q K g := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with s hs hs1
  exact ⟨hs.1, hs.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hs1.1 hs1.2 (by linarith)) hC))⟩

/-- A sum. -/
theorem add (hK : MeasurableSet K) (h : IsGain lam p K g) (h' : IsGain lam p K g') :
    IsGain lam p K fun s z => g s z + g' s z := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨2 * C + 2 * C', by positivity, ?_⟩
  filter_upwards [h, h', eventually_mem_nhdsWithin] with s hs hs' hs0
  have hp : 0 ≤ s ^ (2 * p) := Real.rpow_nonneg (le_of_lt hs0) _
  refine ⟨hs.1.add hs'.1, (weightMass_add_le hK hs.1 _).trans ?_⟩
  rw [add_mul, mul_assoc, mul_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul_right hs.2 _) (mul_le_mul_right hs'.2 _)

/-- Zero. -/
protected theorem zero : IsGain lam p K fun _ _ => (0 : ℝ) :=
  ⟨0, le_rfl, Eventually.of_forall fun s => ⟨continuousOn_const, by simp [weightMass]⟩⟩

/-- A finite sum. -/
theorem sum (hK : MeasurableSet K) {ι : Type*} (t : Finset ι) {h : ι → ℝ → Coord → ℝ}
    (hh : ∀ i ∈ t, IsGain lam p K (h i)) : IsGain lam p K fun s z => ∑ i ∈ t, h i s z := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsGain.zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self _ _)).add hK
      (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

/-- A multiple by a power of the step raises the gain. -/
theorem const_mul (h : IsGain lam p K g) (c q : ℝ) :
    IsGain lam (q + p) K fun s z => c * s ^ q * g s z := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨c ^ 2 * C, by positivity, ?_⟩
  filter_upwards [h, eventually_mem_nhdsWithin] with s hs hs0
  have hs1 : 0 < s := hs0
  refine ⟨continuousOn_const.mul hs.1, ?_⟩
  rw [weightMass_const_mul]
  refine (mul_le_mul_right hs.2 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, ← Real.rpow_natCast (s ^ q) 2,
    ← Real.rpow_mul hs1.le, mul_add, Real.rpow_add hs1]
  congr 1
  push_cast
  ring_nf

/-- A multiple by a number. -/
theorem smul (h : IsGain lam p K g) (c : ℝ) : IsGain lam p K fun s z => c * g s z := by
  simpa using h.const_mul c 0

/-- A fixed function of finite mass gains nothing. -/
theorem const {G : Coord → ℝ} (hG : ContinuousOn G (K ∩ upperPart))
    (h : weightMass lam K G ≠ ∞) : IsGain lam 0 K fun _ => G :=
  ⟨(weightMass lam K G).toReal, ENNReal.toReal_nonneg, Eventually.of_forall fun s => ⟨hG, by
    simp [ENNReal.ofReal_toReal h]⟩⟩

/-- A fixed power of `y` above `λ`, times a power of the step. -/
theorem rpow (hK : IsCompact K) {a : ℝ} (ha : lam < a) (c q : ℝ) :
    IsGain lam q K fun s z => c * s ^ q * z 3 ^ a := by
  simpa using (IsGain.const
    ((continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt hz.2))
    (weightMass_rpow_ne_top (lam := lam) hK ha)).const_mul c q

/-- Translations along the boundary and shears tending to the identity keep gains. -/
theorem comp (hK : IsCompact K) {W : Set Coord} (hW : IsOpen W) (hKW : K ⊆ W)
    (h : ∀ K', IsCompact K' → K' ⊆ W → IsGain lam p K' g) {b d : ℝ → Coord}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 0)) (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (hb3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), b s 3 = 0 ∧ 0 ≤ d s 3) :
    IsGain lam p K fun s z => g s (z + b s + z 3 • d s) := by
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  set K' := Metric.cthickening r K
  have hK' : IsCompact K' := hK.cthickening
  obtain ⟨C, hC, hg⟩ := h K' hK' hrW
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
  have hlim : Tendsto (fun s => ‖b s‖ + |B| * ‖d s‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using hb.norm.add (hd.norm.const_mul |B|)
  set e := 2 * lam + 1
  have hfac : Tendsto (fun s => (1 + d s 3) ^ e) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun s => 1 + d s 3) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((continuous_apply (3 : Fin 4)).tendsto 0).comp hd |>.const_add 1
    simpa using h1.rpow_const (p := e) (Or.inl one_ne_zero)
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hg, hb3, hlim.eventually (ge_mem_nhds hr),
    hfac.eventually (ge_mem_nhds one_lt_two), eventually_mem_nhdsWithin] with s hs hs3 hsr hse hs0
  have hmaps : ∀ z ∈ K ∩ upperPart, z + b s + z 3 • d s ∈ K' := fun z hz => by
    refine Metric.mem_cthickening_of_dist_le _ z _ _ hz.1 ?_
    rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) hsr)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hB z hz.1).trans (le_abs_self _)) (norm_nonneg _)
  refine ⟨hs.1.comp ((continuous_id.add continuous_const).add
    ((continuous_apply 3).smul continuous_const)).continuousOn fun z hz => ⟨hmaps z hz, ?_⟩, ?_⟩
  · have hy : 0 < z 3 := hz.2
    have := mul_nonneg hy.le hs3.2
    show 0 < (z + b s + z 3 • d s) 3
    simp [hs3.1]
    linarith
  refine (weightMass_comp_le hs3.1 hs3.2 hK.measurableSet hK'.measurableSet hmaps _).trans ?_
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hse) hs.2).trans_eq ?_
  rw [← ENNReal.ofReal_mul zero_le_two, mul_assoc]

end IsGain

end KapustinWitten.StatementNotions

end
