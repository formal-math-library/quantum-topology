/-
Collapsing a product neighbourhood of a fibre around the circle.
-/
import Canon.Topology.FibersOverCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Homotopy.Basic

/-!
# Collapsing a product neighbourhood around the circle

An open embedding `e : F × ℝ → N` of the product of a compact space with the line gives a map
`N → S¹` that winds the band `F × [-1, 1]` once around the circle and sends the rest to `-1`
(`Topology.collapseCircle`), for a profile that is `-1` to the left of `-1` and `1` to the right
of `1`.  A map to the circle that is a product over an open set around a point is homotopic to
such a collapse of the product near its fibre (`Topology.exists_collapseCircle_homotopic`).

## Main definitions

* `Topology.IsSaturatingProfile σ`
* `Topology.collapseCircle σ e`

## Main results

* `Topology.continuous_collapseCircle`
* `Topology.collapseCircle_comp_homeomorph`
* `Topology.exists_collapseCircle_homotopic`
-/

open Real Set

namespace Topology

/-- A continuous profile of the line that is `-1` up to `-1` and `1` from `1` on. -/
structure IsSaturatingProfile (σ : ℝ → ℝ) : Prop where
  continuous : Continuous σ
  eq_one : ∀ t, 1 ≤ t → σ t = 1
  eq_neg_one : ∀ t, t ≤ -1 → σ t = -1

variable {F N : Type*} {σ : ℝ → ℝ} {e : F × ℝ → N}

/-- The map to the circle that winds the line factor of an embedded product once around by a
profile and sends what is off the product to `-1`. -/
noncomputable def collapseCircle (σ : ℝ → ℝ) (e : F × ℝ → N) : N → Circle :=
  Function.extend e (fun p => Circle.exp (π * σ p.2)) fun _ => Circle.exp π

/-- The value of the collapse on the product. -/
theorem collapseCircle_apply (he : Function.Injective e) (p : F × ℝ) :
    collapseCircle σ e (e p) = Circle.exp (π * σ p.2) :=
  he.extend_apply _ _ p

/-- The value of the collapse off the product. -/
theorem collapseCircle_of_notMem {y : N} (hy : y ∉ range e) :
    collapseCircle σ e y = Circle.exp π :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy ⟨p, hp⟩

/-- Off the closed band the collapse is `-1`. -/
theorem collapseCircle_of_notMem_band (hσ : IsSaturatingProfile σ) (he : Function.Injective e)
    {y : N} (hy : y ∉ e '' (univ ×ˢ Icc (-1) 1)) :
    collapseCircle σ e y = Circle.exp π := by
  by_cases hr : y ∈ range e
  · obtain ⟨⟨a, t⟩, rfl⟩ := hr
    rw [collapseCircle_apply he]
    rcases lt_or_ge 1 t with ht | ht
    · rw [hσ.eq_one t ht.le, mul_one]
    rcases lt_or_ge t (-1) with ht' | ht'
    · rw [hσ.eq_neg_one t ht'.le]
      exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    · exact absurd ⟨(a, t), ⟨trivial, ht', ht⟩, rfl⟩ hy
  · exact collapseCircle_of_notMem hr

variable [TopologicalSpace F] [TopologicalSpace N]

/-- The collapse of an openly embedded product with compact first factor is continuous. -/
theorem continuous_collapseCircle [CompactSpace F] [T2Space N] (hσ : IsSaturatingProfile σ)
    (he : IsOpenEmbedding e) : Continuous (collapseCircle σ e) := by
  have hB : IsClosed (e '' (univ ×ˢ Icc (-1) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ range e
  · obtain ⟨p, rfl⟩ := hy
    rw [← he.continuousAt_iff,
      show collapseCircle σ e ∘ e = fun q => Circle.exp (π * σ q.2) from
        funext (collapseCircle_apply he.injective)]
    exact (Circle.exp.continuous.comp
      (continuous_const.mul (hσ.continuous.comp continuous_snd))).continuousAt
  · refine (continuousAt_const (y := Circle.exp π)).congr ?_
    filter_upwards [hB.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
    exact (collapseCircle_of_notMem_band hσ he.injective hz).symm

omit [TopologicalSpace F] in
/-- Collapsing a product moved by a homeomorphism is collapsing it and moving back. -/
theorem collapseCircle_comp_homeomorph (σ : ℝ → ℝ) (G : N ≃ₜ N) (he : Function.Injective e) :
    collapseCircle σ (G ∘ e) = collapseCircle σ e ∘ G.symm := by
  funext y
  by_cases hy : G.symm y ∈ range e
  · obtain ⟨p, hp⟩ := hy
    have hp' : (G ∘ e) p = y := by simp [hp]
    rw [Function.comp_apply, ← hp', collapseCircle_apply (G.injective.comp he), hp',
      ← hp, collapseCircle_apply he]
  · rw [Function.comp_apply, collapseCircle_of_notMem hy, collapseCircle_of_notMem]
    rintro ⟨p, rfl⟩
    exact hy ⟨p, by simp⟩

/-- A point of the circle other than `-1` is the exponential of twice the arctangent of the
tangent of half its angle. -/
theorem _root_.Circle.exp_two_mul_arctan_div {z : Circle} (hz : 0 < 1 + (z : ℂ).re) :
    Circle.exp (2 * arctan ((z : ℂ).im / (1 + (z : ℂ).re))) = z := by
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at this
  set u := (z : ℂ).im / (1 + (z : ℂ).re) with hu
  have hden : 1 + u ^ 2 = 2 / (1 + (z : ℂ).re) := by
    rw [hu]
    field_simp
    nlinarith
  have hcs : cos (arctan u) ^ 2 = 1 / (1 + u ^ 2) := cos_sq_arctan u
  have hsc : sin (arctan u) = u * cos (arctan u) := by
    have h := tan_arctan u
    rw [tan_eq_sin_div_cos, div_eq_iff (cos_arctan_pos u).ne'] at h
    exact h
  refine Circle.ext ?_
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, cos_two_mul, hcs, hden]
    field_simp
    ring
  · rw [Complex.exp_ofReal_mul_I_im, sin_two_mul, hsc,
      show 2 * (u * cos (arctan u)) * cos (arctan u) = 2 * u * cos (arctan u) ^ 2 by ring,
      hcs, hden, hu]
    field_simp

/-- For a profile saturated at the ends and a scale at least one there is a map of the circle,
homotopic to the identity, that carries the point with tangent `u` of half the angle to the point
with angle `π σ (k u)`. -/
theorem exists_circleCollapse (hσ : IsSaturatingProfile σ) {k : ℝ} (hk : 1 ≤ k) :
    ∃ r : C(Circle, Circle), (ContinuousMap.id Circle).Homotopic r ∧
      (∀ z : Circle, 0 < 1 + (z : ℂ).re →
        r z = Circle.exp (π * σ (k * ((z : ℂ).im / (1 + (z : ℂ).re))))) ∧
      ∀ z : Circle, ¬ 0 < 1 + (z : ℂ).re → r z = Circle.exp π := by
  have hn : ∀ z : Circle, (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := fun z => by
    have := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at this
  -- the change of angle
  let d : Circle → ℝ := fun z =>
    if (z : ℂ).re ≤ 0 then 2 * arctan ((z : ℂ).im / (1 - (z : ℂ).re))
    else π * σ (k * ((z : ℂ).im / (1 + (z : ℂ).re))) - 2 * arctan ((z : ℂ).im / (1 + (z : ℂ).re))
  have hleft : ∀ z : Circle, (z : ℂ).re ≤ 0 → 0 < 1 + (z : ℂ).re →
      2 * arctan ((z : ℂ).im / (1 - (z : ℂ).re)) =
        π * σ (k * ((z : ℂ).im / (1 + (z : ℂ).re))) -
          2 * arctan ((z : ℂ).im / (1 + (z : ℂ).re)) := by
    intro z h0 h1
    set u := (z : ℂ).im / (1 + (z : ℂ).re) with hu
    have hu2 : 1 ≤ u ^ 2 := by
      rw [hu, div_pow, le_div_iff₀ (pow_pos h1 2)]
      nlinarith [hn z]
    have hne : (1 : ℝ) - (z : ℂ).re ≠ 0 := by linarith
    have hinv : (z : ℂ).im / (1 - (z : ℂ).re) = u⁻¹ := by
      have him : (z : ℂ).im ≠ 0 := fun h => by
        rw [hu, h] at hu2
        norm_num at hu2
      rw [hu]
      field_simp
      nlinarith [hn z]
    rw [hinv]
    rcases lt_trichotomy u 0 with h | h | h
    · rw [arctan_inv_of_neg h, hσ.eq_neg_one]
      · ring
      · nlinarith [mul_le_mul_of_nonpos_right hk h.le]
    · rw [h] at hu2; norm_num at hu2
    · rw [arctan_inv_of_pos h, hσ.eq_one]
      · ring
      · nlinarith [mul_le_mul_of_nonneg_right hk h.le]
  have hd : Continuous d := by
    have hre : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    refine continuous_if_le hre continuous_const ?_ ?_ fun z hz => hleft z hz.le (by linarith)
    · have hu : ContinuousOn (fun z : Circle => (z : ℂ).im / (1 - (z : ℂ).re))
          {z : Circle | (z : ℂ).re ≤ 0} :=
        him.continuousOn.div (continuous_const.sub hre).continuousOn
          fun z (hz : (z : ℂ).re ≤ 0) => by linarith
      exact continuousOn_const.mul (continuous_arctan.comp_continuousOn hu)
    · have hu : ContinuousOn (fun z : Circle => (z : ℂ).im / (1 + (z : ℂ).re))
          {z : Circle | 0 ≤ (z : ℂ).re} :=
        him.continuousOn.div (continuous_const.add hre).continuousOn
          fun z (hz : 0 ≤ (z : ℂ).re) => by linarith
      exact (continuousOn_const.mul (hσ.continuous.comp_continuousOn
        (continuousOn_const.mul hu))).sub
        (continuousOn_const.mul (continuous_arctan.comp_continuousOn hu))
  let r : C(Circle, Circle) :=
    ⟨fun z => z * Circle.exp (d z), continuous_id.mul (Circle.exp.continuous.comp hd)⟩
  refine ⟨r, ⟨{
    toFun := fun p => p.2 * Circle.exp ((p.1 : ℝ) * d p.2)
    continuous_toFun := continuous_snd.mul (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (hd.comp continuous_snd)))
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp [r] }⟩, fun z hz => ?_, fun z hz => ?_⟩
  · show z * Circle.exp (d z) = _
    have hdz : d z = π * σ (k * ((z : ℂ).im / (1 + (z : ℂ).re))) -
        2 * arctan ((z : ℂ).im / (1 + (z : ℂ).re)) := by
      by_cases h0 : (z : ℂ).re ≤ 0
      · exact (if_pos h0).trans (hleft z h0 hz)
      · exact if_neg h0
    nth_rw 1 [← Circle.exp_two_mul_arctan_div hz]
    rw [← Circle.exp_add, hdz]
    congr 1
    ring
  · have h1 : (z : ℂ).re = -1 := by
      have := hn z
      nlinarith [mul_self_nonneg (z : ℂ).im]
    have h2 : (z : ℂ).im = 0 := by
      have := hn z
      rw [h1] at this
      nlinarith
    show z * Circle.exp (d z) = _
    rw [show d z = 0 by simp [d, h1, h2], Circle.exp_zero, mul_one]
    refine Circle.ext ?_
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    exact Complex.ext (by simp [h1]) (by simp [h2])

/-- The coordinate `2 t / (1 + |t|)` on the interval from `-2` to `2`. -/
private noncomputable def squeeze (t : ℝ) : ℝ := 2 * t / (1 + |t|)

/-- The squeeze takes its values in `(-2, 2)`. -/
private theorem abs_squeeze_lt (t : ℝ) : |squeeze t| < 2 := by
  have h1 : 0 < 1 + |t| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)
  rw [squeeze, abs_div, abs_mul, abs_two, abs_of_pos h1, div_lt_iff₀ h1]
  linarith

/-- The squeeze is continuous. -/
private theorem continuous_squeeze : Continuous squeeze :=
  (continuous_const.mul continuous_id).div₀ (continuous_const.add continuous_abs) fun t =>
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)).ne'

/-- The inverse of the squeeze undoes it. -/
private theorem squeeze_div_two_sub_abs (t : ℝ) : squeeze t / (2 - |squeeze t|) = t := by
  have h1 : 0 < 1 + |t| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)
  rw [squeeze, abs_div, abs_mul, abs_two, abs_of_pos h1]
  field_simp
  ring

/-- The squeeze undoes its inverse on `(-2, 2)`. -/
private theorem squeeze_inv {v : ℝ} (hv : |v| < 2) : squeeze (v / (2 - |v|)) = v := by
  have h1 : 0 < 2 - |v| := by linarith
  rw [squeeze, abs_div, abs_of_pos h1]
  field_simp
  ring

/-- The stereographic coordinate of `exp (2 arctan u)` is `u`. -/
private theorem exp_two_mul_arctan_tan (u : ℝ) :
    0 < 1 + (Circle.exp (2 * arctan u) : ℂ).re ∧
      (Circle.exp (2 * arctan u) : ℂ).im / (1 + (Circle.exp (2 * arctan u) : ℂ).re) = u := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hc := cos_arctan_pos u
  refine ⟨by rw [cos_two_mul]; nlinarith, ?_⟩
  rw [cos_two_mul, sin_two_mul, show (1 : ℝ) + (2 * cos (arctan u) ^ 2 - 1) =
    2 * cos (arctan u) * cos (arctan u) by ring, mul_div_mul_right _ _ hc.ne',
    mul_div_mul_left _ _ two_ne_zero, ← tan_eq_sin_div_cos, tan_arctan]

/-- The half-angle tangent of a point of the circle. -/
private noncomputable def halfTan (z : Circle) : ℝ := (z : ℂ).im / (1 + (z : ℂ).re)

/-- An open set of the circle around `p` contains a short arc around `p`. -/
private theorem exists_arc {U : Set Circle} {p : Circle} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ u : ℝ, |u| ≤ 2 / k → p * Circle.exp (2 * arctan u) ∈ U := by
  have hc : Continuous fun u : ℝ => p * Circle.exp (2 * arctan u) :=
    continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul continuous_arctan))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 (by simpa using hp)
  have hm : (0 : ℝ) < max 1 (4 / δ) := lt_max_of_lt_left one_pos
  refine ⟨max 1 (4 / δ), le_max_left _ _, fun u hu => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_0_eq_abs]
  have h4 : 2 / max 1 (4 / δ) ≤ δ / 2 := by
    rw [div_le_iff₀ hm]
    have h1 : δ / 2 * (4 / δ) ≤ δ / 2 * max 1 (4 / δ) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have h2 : δ / 2 * (4 / δ) = 2 := by field_simp; norm_num
    linarith
  linarith

/-- The open arc about `p` of half-angle tangents of size below `2 / k`, as a line. -/
private theorem exists_arcHomeomorph {U : Set Circle} {p : Circle} {k : ℝ} (hk : 0 < k)
    (hkU : ∀ u : ℝ, |u| ≤ 2 / k → p * Circle.exp (2 * arctan u) ∈ U) :
    ∃ b : ℝ → ↥U, IsOpenEmbedding b ∧
      (∀ t, ((b t : U) : Circle) = p * Circle.exp (2 * arctan (squeeze t / k))) ∧
      ∀ z : Circle, 0 < 1 + ((p⁻¹ * z : Circle) : ℂ).re → |halfTan (p⁻¹ * z)| < 2 / k →
        ∃ t, ((b t : U) : Circle) = z := by
  have hw : ∀ t, |squeeze t / k| < 2 / k := fun t => by
    rw [abs_div, abs_of_pos hk]
    exact div_lt_div_of_pos_right (abs_squeeze_lt t) hk
  let a : ℝ → ↥U :=
    fun t => ⟨p * Circle.exp (2 * arctan (squeeze t / k)), hkU _ (hw t).le⟩
  have hac : Continuous a := (continuous_const.mul (Circle.exp.continuous.comp
    (continuous_const.mul (continuous_arctan.comp
      (continuous_squeeze.div_const _))))).subtype_mk _
  have hre : Continuous fun z : U => ((p⁻¹ * z : Circle) : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp
      (continuous_const.mul continuous_subtype_val))
  have him : Continuous fun z : U => ((p⁻¹ * z : Circle) : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp
      (continuous_const.mul continuous_subtype_val))
  let V : Set U := {z | 0 < 1 + ((p⁻¹ * z : Circle) : ℂ).re ∧ |halfTan (p⁻¹ * z)| < 2 / k}
  have hV : IsOpen V := by
    have h2 : ContinuousOn (fun z : U => |halfTan (p⁻¹ * z)|)
        {z : U | 0 < 1 + ((p⁻¹ * z : Circle) : ℂ).re} :=
      (him.continuousOn.div (continuous_const.add hre).continuousOn
        fun z hz => ne_of_gt hz).abs
    exact h2.isOpen_inter_preimage (isOpen_lt continuous_const (continuous_const.add hre))
      isOpen_Iio
  have hmem : ∀ t, a t ∈ V := fun t => by
    simp only [V, a, mem_ofPred_eq, inv_mul_cancel_left, halfTan]
    exact ⟨(exp_two_mul_arctan_tan _).1, by rw [(exp_two_mul_arctan_tan _).2]; exact hw t⟩
  have hlt : ∀ z : V, |k * halfTan (p⁻¹ * z.1)| < 2 := fun z => by
    have h2 := z.2.2
    rw [lt_div_iff₀ hk] at h2
    rw [abs_mul, abs_of_pos hk]
    linarith
  let b : ℝ ≃ₜ V :=
    { toFun := fun t => ⟨a t, hmem t⟩
      invFun := fun z => k * halfTan (p⁻¹ * z.1) / (2 - |k * halfTan (p⁻¹ * z.1)|)
      left_inv := fun t => by
        simp only [a, inv_mul_cancel_left, halfTan, (exp_two_mul_arctan_tan _).2,
          mul_div_cancel₀ _ hk.ne', squeeze_div_two_sub_abs]
      right_inv := fun z => by
        refine Subtype.ext (Subtype.ext ?_)
        simp only [a]
        rw [squeeze_inv (hlt z), mul_div_cancel_left₀ _ hk.ne', halfTan,
          Circle.exp_two_mul_arctan_div z.2.1, mul_inv_cancel_left]
      continuous_toFun := hac.subtype_mk _
      continuous_invFun := by
        have hu : Continuous fun z : V => k * halfTan (p⁻¹ * z.1) :=
          continuous_const.mul ((him.comp continuous_subtype_val).div₀
            (continuous_const.add (hre.comp continuous_subtype_val)) fun z => z.2.1.ne')
        exact hu.div₀ (continuous_const.sub hu.abs) fun z => by
          have := hlt z
          intro h0
          linarith }
  refine ⟨fun t => (b t).1, hV.isOpenEmbedding_subtypeVal.comp b.isOpenEmbedding, fun t => rfl,
    fun z h1 h2 => ?_⟩
  have hz : z ∈ U := by
    have := hkU _ h2.le
    rwa [halfTan, Circle.exp_two_mul_arctan_div h1, mul_inv_cancel_left] at this
  exact ⟨b.symm ⟨⟨z, hz⟩, h1, h2⟩, by
    show (((b (b.symm _)) : V).1 : Circle) = z
    rw [b.apply_symm_apply]⟩

/-- A saturated profile read in the coordinate of the interval is a saturated profile. -/
private theorem exists_profile (hσ : IsSaturatingProfile σ) :
    ∃ τ : ℝ → ℝ, IsSaturatingProfile τ ∧ ∀ t, τ (squeeze t) = σ t := by
  let clamp : ℝ → ℝ := fun v => max (-3 / 2) (min (3 / 2) v)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp : ∀ v : ℝ, |clamp v| < 2 := fun v =>
    lt_of_le_of_lt (abs_le.2 ⟨le_trans (by norm_num) (le_max_left _ _),
      max_le (by norm_num : (-3 / 2 : ℝ) ≤ 3 / 2) (min_le_left _ _)⟩) (by norm_num)
  refine ⟨fun v => σ (clamp v / (2 - |clamp v|)), ⟨hσ.continuous.comp (hc.div₀
    (continuous_const.sub hc.abs) fun v => by linarith [hclamp v]), fun v hv => ?_,
      fun v hv => ?_⟩, fun t => ?_⟩
  · refine hσ.eq_one _ ?_
    have h1 : 1 ≤ clamp v := le_max_of_le_right (le_min (by norm_num) hv)
    have h2 := hclamp v
    rw [abs_of_pos (by linarith)] at h2 ⊢
    rw [le_div_iff₀ (by linarith)]
    linarith
  · refine hσ.eq_neg_one _ ?_
    have h1 : clamp v ≤ -1 := max_le (by norm_num) ((min_le_right _ _).trans hv)
    have h2 := hclamp v
    rw [abs_of_neg (by linarith)] at h2 ⊢
    rw [div_le_iff₀ (by linarith)]
    linarith
  · show σ (clamp (squeeze t) / (2 - |clamp (squeeze t)|)) = σ t
    have h1 : 0 < 1 + |t| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)
    by_cases h : |squeeze t| ≤ 3 / 2
    · have h' := abs_le.1 h
      rw [show clamp (squeeze t) = squeeze t by
        simp only [clamp, min_eq_right h'.2, max_eq_right (show -3 / 2 ≤ squeeze t by linarith)],
        squeeze_div_two_sub_abs]
    · rw [not_le, lt_abs] at h
      rcases h with h | h
      · rw [show clamp (squeeze t) = 3 / 2 by
          simp only [clamp, min_eq_left h.le]; norm_num,
          show (3 / 2 : ℝ) / (2 - |3 / 2|) = 3 by norm_num, hσ.eq_one 3 (by norm_num), hσ.eq_one]
        rw [squeeze, lt_div_iff₀ h1] at h
        rcases le_or_gt 0 t with ht | ht
        · rw [abs_of_nonneg ht] at h
          linarith
        · rw [abs_of_neg ht] at h
          linarith
      · rw [show clamp (squeeze t) = -(3 / 2) by
          simp only [clamp, min_eq_right (show squeeze t ≤ 3 / 2 by linarith),
            max_eq_left (show squeeze t ≤ -3 / 2 by linarith)]
          norm_num,
          show (-(3 / 2) : ℝ) / (2 - |(-(3 / 2) : ℝ)|) = -3 by norm_num,
          hσ.eq_neg_one (-3) (by norm_num), hσ.eq_neg_one]
        rw [squeeze, lt_neg, div_lt_iff₀ h1] at h
        rcases le_or_gt 0 t with ht | ht
        · rw [abs_of_nonneg ht] at h
          linarith
        · rw [abs_of_neg ht] at h
          linarith

/-- A map to the circle that is a product over an open set around `p` is homotopic to the collapse
of an openly embedded product of the fibre with the line that starts at the fibre. -/
theorem exists_collapseCircle_homotopic (hσ : IsSaturatingProfile σ) (f : C(N, Circle))
    {p : Circle} {U : Set Circle} (hU : IsOpen U) (hp : p ∈ U) {S : Set N}
    (h : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥S) (hh : ∀ x, ((h x).1 : Circle) = f x) :
    ∃ e : ↥S × ℝ → N, IsOpenEmbedding e ∧
      ∃ g : C(N, Circle), ⇑g = collapseCircle σ e ∧ f.Homotopic g := by
  obtain ⟨k, hk, hkU⟩ := exists_arc hU hp
  have hk0 : 0 < k := by linarith
  obtain ⟨b, hb, hbval, hbmem⟩ := exists_arcHomeomorph hk0 hkU
  obtain ⟨τ, hτ, hτσ⟩ := exists_profile hσ
  let e : ↥S × ℝ → N := fun q => (h.symm (b q.2, q.1) : N)
  have he : IsOpenEmbedding e :=
    (hU.preimage f.continuous).isOpenEmbedding_subtypeVal.comp
      (h.symm.isOpenEmbedding.comp ((hb.prodMap IsOpenEmbedding.id).comp
        (Homeomorph.prodComm ↥S ℝ).isOpenEmbedding))
  have hfe : ∀ q, f (e q) = p * Circle.exp (2 * arctan (squeeze q.2 / k)) := fun q => by
    simp only [e]
    rw [← hh, h.apply_symm_apply]
    exact hbval _
  obtain ⟨r, hr, hr1, hr2⟩ := exists_circleCollapse hτ hk
  let sh : C(N, Circle) := ⟨fun y => p⁻¹ * f y, continuous_const.mul f.continuous⟩
  refine ⟨e, he, r.comp sh, funext fun y => ?_, ?_⟩
  · show r (p⁻¹ * f y) = collapseCircle σ e y
    by_cases hy : y ∈ range e
    · obtain ⟨q, rfl⟩ := hy
      rw [collapseCircle_apply he.injective, hfe, inv_mul_cancel_left,
        hr1 _ (exp_two_mul_arctan_tan _).1, (exp_two_mul_arctan_tan _).2,
        mul_div_cancel₀ _ hk0.ne', hτσ]
    · rw [collapseCircle_of_notMem hy]
      by_cases h1 : 0 < 1 + ((p⁻¹ * f y : Circle) : ℂ).re
      · have hbig : 1 ≤ |k * halfTan (p⁻¹ * f y)| := by
          by_contra hlt
          rw [not_le, abs_mul, abs_of_pos hk0] at hlt
          obtain ⟨t, ht⟩ := hbmem (f y) h1 (by rw [lt_div_iff₀ hk0]; linarith)
          have hmem : f y ∈ U := by rw [← ht]; exact (b t).2
          refine hy ⟨((h ⟨y, hmem⟩).2, t), ?_⟩
          show ((h.symm (b t, (h ⟨y, hmem⟩).2)) : N) = y
          rw [show b t = (h ⟨y, hmem⟩).1 from Subtype.ext (ht.trans (hh ⟨y, hmem⟩).symm),
              Prod.mk.eta,
            h.symm_apply_apply]
        rw [hr1 _ h1]
        show Circle.exp (π * τ (k * halfTan (p⁻¹ * f y))) = _
        rcases le_abs.1 hbig with hb | hb
        · rw [hτ.eq_one _ hb, mul_one]
        · rw [hτ.eq_neg_one _ (by linarith)]
          exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      · exact hr2 _ h1
  · refine ContinuousMap.Homotopic.trans ?_ (hr.comp (ContinuousMap.Homotopic.refl sh))
    obtain ⟨θ, hθ⟩ := Circle.isAddQuotientCoveringMap_exp.surjective p⁻¹
    exact ⟨{ toFun := fun s => Circle.exp ((s.1 : ℝ) * θ) * f s.2
             continuous_toFun := (Circle.exp.continuous.comp
               ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
                 (f.continuous.comp continuous_snd)
             map_zero_left := fun y => by simp
             map_one_left := fun y => by simp [hθ, sh] }⟩

end Topology
