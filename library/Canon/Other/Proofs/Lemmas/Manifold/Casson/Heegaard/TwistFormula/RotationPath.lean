import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Centraliser
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.SqueezeHomotopy

/-!
# Moving the rotation and the target of a gauge system

A rotation, a factor of the commutator and a target near `1` are joined to `1` by squeezes.
Along the paths the radius of the squeezed rotation shrinks without changing the degree of the
gauge system.

## Main results

* `Canon.CassonHeegaard.gaugeSystem_eq_iff`
* `Canon.CassonHeegaard.exists_mem_notMem_of_mem_nhds_one`
* `Canon.CassonHeegaard.tupleDegree_squeeze_eq`
* `Canon.CassonHeegaard.tupleDegree_rotation_eq`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

/-- Only `-1` has half trace `-1`. -/
theorem eq_negOne_of_halfTrace_eq {C : SUTwoGroup} (h : halfTrace C = -1) : C = negOne := by
  rw [halfTrace_eq] at h
  have hn := normSq_firstRow C
  rw [Complex.normSq_apply, Complex.normSq_apply, h] at hn
  have h1 : (firstRow C).1.im = 0 := by
    nlinarith [mul_self_nonneg (firstRow C).2.re, mul_self_nonneg (firstRow C).2.im]
  have h2 : (firstRow C).2.re = 0 := by
    nlinarith [mul_self_nonneg (firstRow C).1.im, mul_self_nonneg (firstRow C).2.im]
  have h3 : (firstRow C).2.im = 0 := by
    nlinarith [mul_self_nonneg (firstRow C).1.im, mul_self_nonneg (firstRow C).2.re]
  refine firstRow_injective (Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)) <;>
    simp [h, h1, h2, h3] <;> simp [firstRow, negOne, ofRow]

theorem halfTrace_oneParameter (t : ℝ) : halfTrace (oneParameter 0 t) = Real.cos t := by
  simp [halfTrace, oneParameter, suTwoUnit, Complex.cos_ofReal_re]

/-- A finite set misses a point of every neighbourhood of `1`. -/
theorem exists_mem_notMem_of_mem_nhds_one {U s : Set SUTwoGroup} (hU : U ∈ 𝓝 1)
    (hs : s.Finite) : ∃ k ∈ U, k ∉ s := by
  have hc : Continuous (oneParameter 0) := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun t : ℝ =>
      (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t : ℂ) • suTwoUnit 0
    fun_prop
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds ((oneParameter_zero 0).symm ▸ hU))
  have hinf : (Ioo 0 (min e Real.pi)).Infinite := Ioo_infinite (lt_min he Real.pi_pos)
  have hinj : InjOn (oneParameter 0) (Ioo 0 (min e Real.pi)) := fun a ha b hb h =>
    Real.injOn_cos ⟨ha.1.le, ha.2.le.trans (min_le_right _ _)⟩
      ⟨hb.1.le, hb.2.le.trans (min_le_right _ _)⟩
      (by simpa [halfTrace_oneParameter] using congrArg halfTrace h)
  obtain ⟨k, ⟨t, ht, rfl⟩, hk⟩ := ((hinf.image hinj).sdiff hs).nonempty
  refine ⟨_, hball ?_, hk⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact ht.2.trans_le (min_le_left _ _)

variable {g : ℕ} {i₀ : Fin g} {d : ℝ}
  {F R : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

/-- A solution of the gauge system is a value of the handle map away from the commutator and a
gauge of the rotated second handle. -/
theorem gaugeSystem_eq_iff (hi₀ : (i₀ : ℕ) = 0) {k : SUTwoGroup}
    {η z : SUTwoTuple (Fin g × Fin 2)} :
    gaugeSystem F (fun z => conjHandle k (R z)) z = η ↔
      handleMap (differenceMap F R z) = update η (i₀, 1) ⁅F z (i₀, 0), F z (i₀, 1)⁆ ∧
      gauge (conjHandle k (R z) (i₀, 0)) (conjHandle k (R z) (i₀, 1)) = η (i₀, 1) := by
  have key : ∀ j, j ≠ (i₀, 1) → gaugeSystem F (fun z => conjHandle k (R z)) z j =
      handleMap (differenceMap F R z) j := by
    rintro ⟨i, b⟩ hj
    by_cases hi : (i : ℕ) = 0
    · obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
      obtain rfl : b = 0 := by
        fin_cases b
        · rfl
        · exact absurd rfl hj
      simp [gaugeSystem, handleMap, differenceMap, hi₀]
    · simp [gaugeSystem, handleMap, differenceMap, conjHandle, hi]
  have hb : gaugeSystem F (fun z => conjHandle k (R z)) z (i₀, 1) =
      gauge (conjHandle k (R z) (i₀, 0)) (conjHandle k (R z) (i₀, 1)) := by
    simp [gaugeSystem, hi₀]
  have hC : handleMap (differenceMap F R z) (i₀, 1) = ⁅F z (i₀, 0), F z (i₀, 1)⁆ := by
    simp [handleMap, differenceMap, hi₀]
  constructor
  · rintro rfl
    refine ⟨funext fun j => ?_, hb.symm⟩
    by_cases hj : j = (i₀, 1)
    · simp [hj, hC]
    · simp [hj, key j hj]
  · rintro ⟨h, h'⟩
    funext j
    by_cases hj : j = (i₀, 1)
    · rw [hj, hb, h']
    · rw [key j hj, h, update_of_ne hj]

/-- The conditions on a rotation and a target under which no solution reaches the boundary. -/
structure IsGoodTarget (i₀ : Fin g) (d : ℝ)
    (F R : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
    (κ : SUTwoGroup) (η : SUTwoTuple (Fin g × Fin 2)) : Prop where
  side : ∀ l, ∀ z, z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle l (R z)) →
    gaugeSystem F (fun z => conjHandle l (R z)) z = η →
      (0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re) ∧
        0 < (firstRow (conjHandle l (R z) (i₀, 0))).1.im ∧
        0 < (firstRow (conjHandle l (R z) (i₀, 1))).2.re
  frame : ∀ z, z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle κ (R z)) →
    gaugeSystem F (fun z => conjHandle κ (R z)) z = η →
      halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1

/-- The path to `1` by squeezes, over the second half of the unit interval. -/
theorem squeeze_path_eq {x : SUTwoGroup} (hx : 0 ≤ halfTrace x) {t : ℝ} (ht : t ≤ 1 / 2) :
    squeeze 1 one_mem_radius (2 - 2 * t) x = 1 := by
  rw [squeeze_of_one_le (by linarith), squeeze_eq_one (by simpa using hx)]

/-- The squeezed rotation may be moved and shrunk along paths of good targets. -/
theorem tupleDegree_squeeze_eq (hd : 0 < d ∧ d ≤ 1) (hF : IsSmoothFamily fun _ => F)
    (hR : IsSmoothFamily fun _ => R) {κ w : SUTwoGroup} {η : SUTwoTuple (Fin g × Fin 2)}
    (hκ : 0 ≤ halfTrace κ) (hw : 0 ≤ halfTrace w) (hη : ∀ j, 0 ≤ halfTrace (η j))
    (hgood : ∀ s ∈ Icc (0 : ℝ) 1, IsGoodTarget i₀ d F R (squeeze 1 one_mem_radius s κ)
      fun j => squeeze 1 one_mem_radius s (η j))
    (hone : IsGoodTarget i₀ d F R 1 1)
    (hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ C, halfTrace C = d - 1 →
      d / 2 - 1 ≤ halfTrace (squeeze 1 one_mem_radius s w * C))
    {d' : ℝ} (hd' : 0 < d' ∧ d' ≤ 1) (hle : d' ≤ d / 2) :
    tupleDegree
        (gaugeSystem F fun z => conjHandle (squeeze d hd 1 ⁅F z (i₀, 0), F z (i₀, 1)⁆) (R z))
        (gaugeRegion i₀ d F fun z =>
          conjHandle (squeeze d hd 1 ⁅F z (i₀, 0), F z (i₀, 1)⁆) (R z)) 1 =
      tupleDegree
        (gaugeSystem F fun z =>
          conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z))
        (gaugeRegion i₀ d F fun z =>
          conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z)) η := by
  set a : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  set b : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  set δ : ℝ → ℝ := fun t => (1 - a t) * d + a t * ((1 - b t) * (d / 2) + b t * d') with hδdef
  have hδ : ∀ t, 0 < δ t ∧ δ t ≤ d := fun t => by
    have ha0 : 0 ≤ a t := Real.smoothTransition.nonneg _
    have ha1 : a t ≤ 1 := Real.smoothTransition.le_one _
    have hb0 : 0 ≤ b t := Real.smoothTransition.nonneg _
    have hb1 : b t ≤ 1 := Real.smoothTransition.le_one _
    have hm : d' ≤ (1 - b t) * (d / 2) + b t * d' := by nlinarith
    have hm' : (1 - b t) * (d / 2) + b t * d' ≤ d := by nlinarith
    simp only [hδdef]
    constructor <;> nlinarith
  have hδ1 : ∀ t, 0 < δ t ∧ δ t ≤ 1 := fun t => ⟨(hδ t).1, (hδ t).2.trans hd.2⟩
  have hδs : ContDiff ℝ ∞ δ := by
    have ha : ContDiff ℝ ∞ a :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hb : ContDiff ℝ ∞ b :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact ((contDiff_const.sub ha).mul contDiff_const).add
      (ha.mul (((contDiff_const.sub hb).mul contDiff_const).add (hb.mul contDiff_const)))
  have hσ : ContDiff ℝ ∞ fun t : ℝ => 2 - 2 * t :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hpath : ∀ x : SUTwoGroup, IsSmoothValue (κ := Fin g × Fin 2)
      fun t _ => squeeze 1 one_mem_radius (2 - 2 * t) x := fun x =>
    (isSmoothValue_const x).squeeze contDiff_const hσ fun _ => one_mem_radius
  have hC : IsSmoothValue fun _ z => ⁅F z (i₀, 0), F z (i₀, 1)⁆ :=
    (hF (i₀, 0)).commutator (hF (i₀, 1))
  set k : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoGroup := fun t z =>
    squeeze 1 one_mem_radius (2 - 2 * t) κ * squeeze (δ t) (hδ1 t) 1
      (squeeze 1 one_mem_radius (2 - 2 * t) w * ⁅F z (i₀, 0), F z (i₀, 1)⁆) with hkdef
  have hk : IsSmoothValue k :=
    (hpath κ).mul (((hpath w).mul hC).squeeze hδs contDiff_const hδ1)
  have hgood' : ∀ t ∈ Icc (0 : ℝ) 1, IsGoodTarget i₀ d F R
      (squeeze 1 one_mem_radius (2 - 2 * t) κ)
      fun j => squeeze 1 one_mem_radius (2 - 2 * t) (η j) := fun t ht => by
    rcases le_total t (1 / 2) with h | h
    · simp only [squeeze_path_eq hκ h, squeeze_path_eq (hη _) h]
      exact hone
    · exact hgood _ ⟨by linarith [ht.2], by linarith⟩
  have hkκ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : SUTwoTuple (Fin g × Fin 2),
      halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ = d - 1 →
        k t z = squeeze 1 one_mem_radius (2 - 2 * t) κ := fun t ht z h => by
    have hge : δ t - 1 ≤
        halfTrace (squeeze 1 one_mem_radius (2 - 2 * t) w * ⁅F z (i₀, 0), F z (i₀, 1)⁆) := by
      rcases le_total t (1 / 2) with h' | h'
      · rw [squeeze_path_eq hw h', one_mul, h]
        linarith [(hδ t).2]
      · refine le_trans ?_ (hout _ ⟨by linarith [ht.2], by linarith⟩ _ h)
        have ha : a t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hb0 : 0 ≤ b t := Real.smoothTransition.nonneg _
        simp only [hδdef, ha]
        nlinarith
    simp only [hkdef]
    rw [squeeze_eq_one hge, mul_one]
  have hhom := tupleDegree_gaugeSystem_eq_of_homotopy (i₀ := i₀) (d := d) hF hR hk
    (γ := fun t j => squeeze 1 one_mem_radius (2 - 2 * t) (η j)) (fun j => hpath (η j))
    (κ := fun t => squeeze 1 one_mem_radius (2 - 2 * t) κ)
    (fun t ht => (hgood' t ht).side) (fun t ht => (hgood' t ht).frame)
    fun t ht z _ _ => hkκ t ht z
  have h0 : δ 0 = d := by
    simp [hδdef, a, Real.smoothTransition.zero_of_nonpos]
  have h1 : δ 1 = d' := by
    norm_num [hδdef, a, b, Real.smoothTransition.one_of_one_le]
  have hsq : ∀ {r r' : ℝ} (hr : 0 < r ∧ r ≤ 1) (hr' : 0 < r' ∧ r' ≤ 1), r = r' →
      squeeze r hr 1 = squeeze r' hr' 1 := by
    intro r r' hr hr' e
    subst e
    rfl
  have e0 : k 0 = fun z => squeeze d hd 1 ⁅F z (i₀, 0), F z (i₀, 1)⁆ := funext fun z => by
    simp only [hkdef]
    rw [squeeze_path_eq hκ (by norm_num), squeeze_path_eq hw (by norm_num),
      hsq (hδ1 0) hd h0, one_mul, one_mul]
  have e1 : k 1 = fun z => κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆) :=
    funext fun z => by
      simp only [hkdef]
      rw [show (2 : ℝ) - 2 * 1 = 0 by norm_num, squeeze_zero, squeeze_zero,
        hsq (hδ1 1) hd' h1]
  have g0 : (fun j => squeeze 1 one_mem_radius (2 - 2 * 0) (η j)) =
      (1 : SUTwoTuple (Fin g × Fin 2)) :=
    funext fun j => squeeze_path_eq (hη j) (by norm_num)
  have g1 : (fun j => squeeze 1 one_mem_radius (2 - 2 * 1) (η j)) = η := funext fun j => by
    rw [show (2 : ℝ) - 2 * 1 = 0 by norm_num, squeeze_zero]
  simp only [e0, e1, g0, g1] at hhom
  exact hhom

/-- The rotation and the target may be moved along paths of good targets. -/
theorem tupleDegree_rotation_eq (hF : IsSmoothFamily fun _ => F)
    (hR : IsSmoothFamily fun _ => R) {κ : SUTwoGroup} {η : SUTwoTuple (Fin g × Fin 2)}
    (hκ : 0 ≤ halfTrace κ) (hη : ∀ j, 0 ≤ halfTrace (η j))
    (hgood : ∀ s ∈ Icc (0 : ℝ) 1, IsGoodTarget i₀ d F R (squeeze 1 one_mem_radius s κ)
      fun j => squeeze 1 one_mem_radius s (η j)) :
    tupleDegree (gaugeSystem F R) (gaugeRegion i₀ d F R) 1 =
      tupleDegree (gaugeSystem F fun z => conjHandle κ (R z))
        (gaugeRegion i₀ d F fun z => conjHandle κ (R z)) η := by
  have hpath : ∀ x : SUTwoGroup, IsSmoothValue (κ := Fin g × Fin 2)
      fun t _ => squeeze 1 one_mem_radius (1 - t) x := fun x =>
    (isSmoothValue_const x).squeeze contDiff_const (contDiff_const.sub contDiff_id)
      fun _ => one_mem_radius
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hhom := tupleDegree_gaugeSystem_eq_of_homotopy (i₀ := i₀) (d := d) hF hR
    (k := fun t _ => squeeze 1 one_mem_radius (1 - t) κ) (hpath κ)
    (γ := fun t j => squeeze 1 one_mem_radius (1 - t) (η j)) (fun j => hpath (η j))
    (κ := fun t => squeeze 1 one_mem_radius (1 - t) κ)
    (fun t ht => (hgood _ (hI t ht)).side) (fun t ht => (hgood _ (hI t ht)).frame)
    fun _ _ _ _ _ _ => rfl
  have h0 : ∀ x : SUTwoGroup, 0 ≤ halfTrace x → squeeze 1 one_mem_radius (1 - 0) x = 1 :=
    fun x hx => by rw [sub_zero, squeeze_eq_one (by simpa using hx)]
  have g0 : (fun j => squeeze 1 one_mem_radius (1 - 0) (η j)) =
      (1 : SUTwoTuple (Fin g × Fin 2)) := funext fun j => h0 _ (hη j)
  simp only [h0 κ hκ, g0, sub_self, squeeze_zero, conjHandle_one] at hhom
  exact hhom

end Canon.CassonHeegaard

end
