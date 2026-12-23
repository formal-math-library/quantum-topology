import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

noncomputable section

open Set unitInterval Topology

namespace ChainMailBarModel

/-- The radial projection of the circle onto the boundary of the unit square, written out. -/
def sqPt (ζ : Circle) : I × I :=
  (projIcc 0 1 zero_le_one (1 / 2 + (ζ : ℂ).re / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)),
    projIcc 0 1 zero_le_one (1 / 2 + (ζ : ℂ).im / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)))

/-- On the circle `re² + im² = 1`. -/
theorem re_sq_add_im_sq (ζ : Circle) : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]

/-- On the circle `max(|re|, |im|) > 0`. -/
theorem max_abs_pos (ζ : Circle) : 0 < max |(ζ : ℂ).re| |(ζ : ℂ).im| := by
  have h := re_sq_add_im_sq ζ
  by_contra hc
  replace hc := not_lt.1 hc
  have h1 : (ζ : ℂ).re = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hc)
  have h2 : (ζ : ℂ).im = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans hc)
  rw [h1, h2] at h
  norm_num at h

/-- The first coordinate of `sqPt`, unclamped. -/
theorem sqPt_fst (ζ : Circle) : ((sqPt ζ).1 : ℝ) =
    1 / 2 + (ζ : ℂ).re / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) := by
  have hm := max_abs_pos ζ
  have h := abs_le.1 (le_max_left |(ζ : ℂ).re| |(ζ : ℂ).im|)
  have h1 : (ζ : ℂ).re / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : -(1 / 2) ≤ (ζ : ℂ).re / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  simp only [sqPt]
  rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]

/-- The second coordinate of `sqPt`, unclamped. -/
theorem sqPt_snd (ζ : Circle) : ((sqPt ζ).2 : ℝ) =
    1 / 2 + (ζ : ℂ).im / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) := by
  have hm := max_abs_pos ζ
  have h := abs_le.1 (le_max_right |(ζ : ℂ).re| |(ζ : ℂ).im|)
  have h1 : (ζ : ℂ).im / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : -(1 / 2) ≤ (ζ : ℂ).im / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  simp only [sqPt]
  rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]

/-- `sqPt` lands on the boundary of the square: `max(|a - ½|, |b - ½|) = ½`. -/
theorem sqPt_max (ζ : Circle) :
    max |((sqPt ζ).1 : ℝ) - 1 / 2| |((sqPt ζ).2 : ℝ) - 1 / 2| = 1 / 2 := by
  have hm := max_abs_pos ζ
  rw [sqPt_fst, sqPt_snd, add_sub_cancel_left, add_sub_cancel_left, abs_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|),
    max_div_div_right (by positivity)]
  field_simp

/-- `sqPt` is continuous. -/
theorem continuous_sqPt : Continuous sqPt := by
  have hd : Continuous fun ζ : Circle => 2 * max |(ζ : ℂ).re| |(ζ : ℂ).im| := by fun_prop
  have hne : ∀ ζ : Circle, 2 * max |(ζ : ℂ).re| |(ζ : ℂ).im| ≠ 0 :=
    fun ζ => (mul_pos two_pos (max_abs_pos ζ)).ne'
  refine Continuous.prodMk (continuous_projIcc.comp ?_) (continuous_projIcc.comp ?_)
  · exact continuous_const.add ((by fun_prop : Continuous fun ζ : Circle => (ζ : ℂ).re).div hd hne)
  · exact continuous_const.add ((by fun_prop : Continuous fun ζ : Circle => (ζ : ℂ).im).div hd hne)

/-- `sqPt` is injective. -/
theorem sqPt_injective : Function.Injective sqPt := by
  intro ζ ζ' h
  have e1 := congrArg (fun p : I × I => (p.1 : ℝ)) h
  have e2 := congrArg (fun p : I × I => (p.2 : ℝ)) h
  simp only [sqPt_fst, sqPt_snd, add_right_inj] at e1 e2
  have hm := max_abs_pos ζ
  have hm' := max_abs_pos ζ'
  have c := re_sq_add_im_sq ζ
  have c' := re_sq_add_im_sq ζ'
  set m := max |(ζ : ℂ).re| |(ζ : ℂ).im|
  set m' := max |(ζ' : ℂ).re| |(ζ' : ℂ).im|
  rw [div_eq_div_iff (by positivity) (by positivity)] at e1 e2
  have hsq : m' ^ 2 = m ^ 2 := by
    linear_combination -(m' ^ 2) * c + m ^ 2 * c' +
      ((ζ : ℂ).re * (2 * m') + (ζ' : ℂ).re * (2 * m)) / 4 * e1 +
      ((ζ : ℂ).im * (2 * m') + (ζ' : ℂ).im * (2 * m)) / 4 * e2
  have hmm : m' = m := by nlinarith
  rw [hmm] at e1 e2
  exact Circle.ext (Complex.ext (mul_right_cancel₀ (by positivity) e1)
    (mul_right_cancel₀ (by positivity) e2))

/-- The shift `x = -3` of the first cube (`false`) and `x = 3` of the second (`true`). -/
def shift (b : Bool) : ℝ := if b then 3 else -3

/-- A cube `[-1,1]³` moved by `c` along the `x`-axis. -/
def cubeMap (c : ℝ) (p : Icc (-1 : ℝ × ℝ × ℝ) 1) : ℝ × ℝ × ℝ := p.1 + (c, 0, 0)

/-- The bar `(t, v, w) ↦ (-2 + 4t, v - ½, w - ½)` from the first cube to the second. -/
def barMap (p : I × I × I) : ℝ × ℝ × ℝ :=
  (-2 + 4 * (p.1 : ℝ), (p.2.1 : ℝ) - 1 / 2, (p.2.2 : ℝ) - 1 / 2)

/-- The radius `(1 + 2s)/4 ∈ [¼, ¾]`. -/
def rad (s : I) : ℝ := (1 + 2 * (s : ℝ)) / 4

/-- The annulus of radii `[¼, ¾]` about the axis `x = -3`, `y = 0`, at height `z`. -/
def ringMap (z : ℝ) (x : Circle × I) : ℝ × ℝ × ℝ :=
  (-3 + rad x.2 * (x.1 : ℂ).re, rad x.2 * (x.1 : ℂ).im, z)

/-- The skeleton: the two cubes and the bar. -/
def skel : Set (ℝ × ℝ × ℝ) := (⋃ b : Bool, range (cubeMap (shift b))) ∪ ⋃ _ : Unit, range barMap

/-- The six bounds of a point of the cube `[-1,1]³`. -/
theorem cube_bounds (p : Icc (-1 : ℝ × ℝ × ℝ) 1) : -1 ≤ p.1.1 ∧ p.1.1 ≤ 1 ∧ -1 ≤ p.1.2.1 ∧
    p.1.2.1 ≤ 1 ∧ -1 ≤ p.1.2.2 ∧ p.1.2.2 ≤ 1 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
  exact ⟨h1, h4, h2, h5, h3, h6⟩

/-- A shifted cube is embedded. -/
theorem isEmbedding_cubeMap (c : ℝ) : IsEmbedding (cubeMap c) :=
  (Homeomorph.addRight ((c, 0, 0) : ℝ × ℝ × ℝ)).isEmbedding.comp IsEmbedding.subtypeVal

/-- The bar is continuous. -/
theorem continuous_barMap : Continuous barMap := by unfold barMap; fun_prop

/-- The bar is embedded. -/
theorem isEmbedding_barMap : IsEmbedding barMap := by
  refine (continuous_barMap.isClosedEmbedding ?_).isEmbedding
  rintro ⟨t, v, w⟩ ⟨t', v', w'⟩ h
  simp only [barMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Prod.mk.injEq]
  exact ⟨Subtype.ext (by linarith), Subtype.ext (by linarith), Subtype.ext (by linarith)⟩

/-- Polar coordinates: radius and angle are read off `(rad s · re θ, rad s · im θ)`. -/
theorem polar_inj {θ θ' : Circle} {s s' : I} (h1 : rad s * (θ : ℂ).re = rad s' * (θ' : ℂ).re)
    (h2 : rad s * (θ : ℂ).im = rad s' * (θ' : ℂ).im) : θ = θ' ∧ s = s' := by
  have c := re_sq_add_im_sq θ
  have c' := re_sq_add_im_sq θ'
  have hr : 0 < rad s := by unfold rad; linarith [s.2.1]
  have hr' : 0 < rad s' := by unfold rad; linarith [s'.2.1]
  have hsq : rad s ^ 2 = rad s' ^ 2 := by
    linear_combination -(rad s ^ 2) * c + rad s' ^ 2 * c' +
      (rad s * (θ : ℂ).re + rad s' * (θ' : ℂ).re) * h1 +
      (rad s * (θ : ℂ).im + rad s' * (θ' : ℂ).im) * h2
  have he : rad s = rad s' := by nlinarith
  rw [he] at h1 h2
  refine ⟨Circle.ext (Complex.ext (mul_left_cancel₀ hr'.ne' h1) (mul_left_cancel₀ hr'.ne' h2)),
    Subtype.ext ?_⟩
  unfold rad at he
  linarith

/-- The annulus at height `z` is continuous in the height and the point together. -/
theorem continuous_ringMap : Continuous fun q : ℝ × (Circle × I) => ringMap q.1 q.2 := by
  unfold ringMap rad; fun_prop

/-- The annulus at each height is injective. -/
theorem ringMap_injective (z : ℝ) : Function.Injective (ringMap z) := by
  rintro ⟨θ, s⟩ ⟨θ', s'⟩ h
  simp only [ringMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨rfl, rfl⟩ := polar_inj (by linarith) h2
  rfl

/-- The annulus at each height is embedded. -/
theorem isEmbedding_ringMap (z : ℝ) : IsEmbedding (ringMap z) :=
  ((continuous_ringMap.comp (Continuous.prodMk continuous_const continuous_id :
    Continuous fun x : Circle × I => (z, x))).isClosedEmbedding (ringMap_injective z)).isEmbedding

/-- The two cubes are disjoint. -/
theorem disjoint_cubes :
    Pairwise fun b b' : Bool =>
      Disjoint (range (cubeMap (shift b))) (range (cubeMap (shift b'))) := by
  have key : ∀ p q : Icc (-1 : ℝ × ℝ × ℝ) 1, cubeMap (-3) p ≠ cubeMap 3 q := by
    intro p q h
    have := congrArg Prod.fst h
    simp only [cubeMap, Prod.fst_add] at this
    linarith [(cube_bounds p).2.1, (cube_bounds q).1]
  intro b b' hb
  rcases b with _ | _ <;> rcases b' with _ | _
  · exact absurd rfl hb
  · exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => key p q (hp.trans hq.symm)
  · exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => key q p (hq.trans hp.symm)
  · exact absurd rfl hb

/-- The bar meets the cubes exactly in its two ends `t = 0` and `t = 1`. -/
theorem barMap_mem_iff (p : I × I × I) :
    barMap p ∈ (⋃ b : Bool, range (cubeMap (shift b))) ↔ (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := by
  obtain ⟨⟨t, ht0, ht1⟩, ⟨v, hv0, hv1⟩, ⟨w, hw0, hw1⟩⟩ := p
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨b, q, hq⟩
    have := congrArg Prod.fst hq
    obtain ⟨hb1, hb2, -⟩ := cube_bounds q
    simp only [cubeMap, barMap, Prod.fst_add] at this
    rcases b with _ | _
    · left; simp only [shift, Bool.false_eq_true, ↓reduceIte] at this; linarith
    · right; simp only [shift, ↓reduceIte] at this; linarith
  · rintro (h | h)
    · refine ⟨false, ⟨(1, v - 1 / 2, w - 1 / 2), ?_⟩, ?_⟩
      · simp only [mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one,
          Prod.snd_one]
        norm_num
        constructor <;> constructor <;> linarith
      · simp only [cubeMap, barMap, shift, h]
        ext <;> norm_num
    · refine ⟨true, ⟨(-1, v - 1 / 2, w - 1 / 2), ?_⟩, ?_⟩
      · simp only [mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one,
          Prod.snd_one]
        norm_num
        constructor <;> constructor <;> linarith
      · simp only [cubeMap, barMap, shift, h]
        ext <;> norm_num

/-- The bound `|rad s · re θ| ≤ ¾` (and the same for `im θ`). -/
theorem abs_rad_mul_le (s : I) (θ : Circle) :
    |rad s * (θ : ℂ).re| ≤ 3 / 4 ∧ |rad s * (θ : ℂ).im| ≤ 3 / 4 := by
  have c := re_sq_add_im_sq θ
  have h0 : 0 ≤ rad s := by unfold rad; linarith [s.2.1]
  have h1 : rad s ≤ 3 / 4 := by unfold rad; linarith [s.2.2]
  have hre : |(θ : ℂ).re| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have him : |(θ : ℂ).im| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [abs_mul, abs_mul, abs_of_nonneg h0]
  exact ⟨(mul_le_mul h1 hre (abs_nonneg _) (by norm_num)).trans (by norm_num),
    (mul_le_mul h1 him (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩

/-- The annulus at height `z ∈ [-1, 1]` lies in the first cube. -/
theorem ringMap_mem_cube (z : ℝ) (hz : -1 ≤ z) (hz' : z ≤ 1) (x : Circle × I) :
    ∃ q : Icc (-1 : ℝ × ℝ × ℝ) 1, cubeMap (shift false) q = ringMap z x := by
  obtain ⟨a, b⟩ := abs_rad_mul_le x.2 x.1
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨b1, b2⟩ := abs_le.1 b
  refine ⟨⟨(rad x.2 * (x.1 : ℂ).re, rad x.2 * (x.1 : ℂ).im, z), ?_⟩, ?_⟩
  · simp only [mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one,
      Prod.snd_one]
    exact ⟨⟨by linarith, by linarith, hz⟩, by linarith, by linarith, hz'⟩
  · simp only [cubeMap, ringMap, shift]
    ext <;> simp
    ring

/-- The annulus on the top face `z = 1` of the first cube lies in the frontier of the skeleton. -/
theorem ringMap_one_mem_frontier (x : Circle × I) : ringMap 1 x ∈ frontier skel := by
  obtain ⟨q, hq⟩ := ringMap_mem_cube 1 (by norm_num) le_rfl x
  have hmem : ringMap 1 x ∈ skel := Or.inl (mem_iUnion.2 ⟨false, q, hq⟩)
  refine ⟨subset_closure hmem, fun hint => ?_⟩
  have hc : Continuous fun e : ℝ => ((ringMap 1 x).1, (ringMap 1 x).2.1, 1 + e) := by fun_prop
  have hU : (fun e : ℝ => ((ringMap 1 x).1, (ringMap 1 x).2.1, 1 + e)) ⁻¹' interior skel ∈
      𝓝 (0 : ℝ) := by
    refine hc.continuousAt.preimage_mem_nhds ?_
    simpa [ringMap] using isOpen_interior.mem_nhds hint
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hin := interior_subset (hball (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith))
  rcases hin with h | h
  · obtain ⟨b, p, hp⟩ := mem_iUnion.1 h
    have := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hp
    simp only [cubeMap, Prod.snd_add, add_zero] at this
    linarith [(cube_bounds p).2.2.2.2.2]
  · obtain ⟨_, p, hp⟩ := mem_iUnion.1 h
    have := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hp
    simp only [barMap] at this
    linarith [p.2.2.2.2]

/-- The annulus at a height `z ∈ [½, 1)` lies in the interior of the skeleton. -/
theorem ringMap_mem_interior (z : ℝ) (hz : 1 / 2 ≤ z) (hz' : z < 1) (x : Circle × I) :
    ringMap z x ∈ interior skel := by
  obtain ⟨a, b⟩ := abs_rad_mul_le x.2 x.1
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨b1, b2⟩ := abs_le.1 b
  have hB : Ioo (-4 : ℝ) (-2) ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ skel := by
    rintro ⟨u, v, w⟩ h
    simp only [mem_prod, mem_Ioo] at h
    obtain ⟨hu, hv, hw⟩ := h
    refine Or.inl (mem_iUnion.2 ⟨false, ⟨(u + 3, v, w), ?_⟩, ?_⟩)
    · simp only [mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one,
        Prod.snd_one]
      exact ⟨⟨by linarith [hu.1], hv.1.le, hw.1.le⟩, by linarith [hu.2], hv.2.le, hw.2.le⟩
    · simp only [cubeMap, shift]
      ext <;> simp
  refine interior_maximal hB (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) ?_
  simp only [ringMap, mem_prod, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The push of the annulus: at time `t` the annulus at height `1 - t/2`. -/
def pushMap (q : I × (Σ _ : Unit, Circle × I)) : ℝ × ℝ × ℝ := ringMap (1 - (q.1 : ℝ) / 2) q.2.2

/-- The push is continuous. -/
theorem continuous_pushMap : Continuous pushMap := by
  have hs : Continuous fun x : Σ _ : Unit, Circle × I => x.2 := continuous_sigma fun _ => by
    exact continuous_id
  exact continuous_ringMap.comp (Continuous.prodMk (by fun_prop) (hs.comp continuous_snd))

/-- Each stage of the push is injective. -/
theorem pushMap_injective (t : I) : Function.Injective fun x => pushMap (t, x) := by
  rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ h
  exact congrArg _ (ringMap_injective _ h)

/-- The push starts on the top face. -/
theorem pushMap_zero (x : Circle × I) : pushMap (0, ⟨(), x⟩) = ringMap 1 x := by
  simp [pushMap]

/-- After time `0` the push lies in the interior of the skeleton. -/
theorem pushMap_mem_interior (t : I) (x : Σ _ : Unit, Circle × I) (ht : t ≠ 0) :
    pushMap (t, x) ∈ interior skel := by
  have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
  exact ringMap_mem_interior _ (by linarith [t.2.2]) (by linarith) _

/-- The λ-band: the annulus at height `½ + (u - ½)/4`. -/
def lambdaBandMap (x : Circle × I × I) : ℝ × ℝ × ℝ :=
  ringMap (1 / 2 + ((x.2.2 : ℝ) - 1 / 2) / 4) (x.1, x.2.1)

/-- The end of the push is the slice `u = ½` of the λ-band. -/
theorem pushMap_one (x : Circle × I) :
    pushMap (1, ⟨(), x⟩) = lambdaBandMap (x.1, x.2, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  simp only [pushMap, lambdaBandMap]
  norm_num

/-- The δ-band: the boundary of the cross-section `[-½,½]²` of the bar, scaled by
`1 + (u - ½)/2`, at `t = (1 + s)/3`. -/
def deltaBandMap (x : Circle × I × I) : ℝ × ℝ × ℝ :=
  (-2 + 4 * (projIcc 0 1 zero_le_one ((1 + (x.2.1 : ℝ)) / 3) : ℝ),
    (1 + ((x.2.2 : ℝ) - 1 / 2) / 2) * (((sqPt x.1).1 : ℝ) - 1 / 2),
    (1 + ((x.2.2 : ℝ) - 1 / 2) / 2) * (((sqPt x.1).2 : ℝ) - 1 / 2))

/-- The slice `u = ½` of the δ-band is the belt `{(1 + s)/3} × ∂[0,1]²` of the bar. -/
theorem deltaBandMap_half (θ : Circle) (s : I) :
    deltaBandMap (θ, s, ⟨1 / 2, by norm_num, by norm_num⟩) =
      barMap (projIcc 0 1 zero_le_one ((1 + (s : ℝ)) / 3), sqPt θ) := by
  simp only [deltaBandMap, barMap]
  norm_num

/-- The λ-band is continuous. -/
theorem continuous_lambdaBandMap : Continuous lambdaBandMap := by
  unfold lambdaBandMap ringMap rad; fun_prop

/-- The δ-band is continuous. -/
theorem continuous_deltaBandMap : Continuous deltaBandMap := by
  have h1 := continuous_subtype_val.comp (continuous_fst.comp (continuous_sqPt.comp
    (continuous_fst : Continuous fun x : Circle × I × I => x.1)))
  have h2 := continuous_subtype_val.comp (continuous_snd.comp (continuous_sqPt.comp
    (continuous_fst : Continuous fun x : Circle × I × I => x.1)))
  unfold deltaBandMap
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
      (continuous_projIcc.comp (by fun_prop))))
  · exact (by fun_prop : Continuous fun x : Circle × I × I => 1 + ((x.2.2 : ℝ) - 1 / 2) / 2).mul
      (h1.sub continuous_const)
  · exact (by fun_prop : Continuous fun x : Circle × I × I => 1 + ((x.2.2 : ℝ) - 1 / 2) / 2).mul
      (h2.sub continuous_const)

/-- The two bands: the λ-band (`inl`) and the δ-band (`inr`). -/
def bandMap : Unit ⊕ Unit → Circle × I × I → ℝ × ℝ × ℝ :=
  Sum.elim (fun _ => lambdaBandMap) fun _ => deltaBandMap

/-- The λ-band lies in `x < -2`, the δ-band in `x ≥ -2`. -/
theorem lambda_ne_delta (x y : Circle × I × I) : lambdaBandMap x ≠ deltaBandMap y := by
  intro h
  have := congrArg Prod.fst h
  have ha := (abs_le.1 (abs_rad_mul_le x.2.1 x.1).1).2
  have hp := (projIcc 0 1 zero_le_one ((1 + (y.2.1 : ℝ)) / 3)).2.1
  simp only [lambdaBandMap, ringMap, deltaBandMap] at this
  linarith

/-- The two bands together are injective. -/
theorem bandMap_injective :
    Function.Injective fun p : (Unit ⊕ Unit) × (Circle × I × I) => bandMap p.1 p.2 := by
  rintro ⟨k, θ, s, u⟩ ⟨k', θ', s', u'⟩ h
  rcases k with ⟨⟩ | ⟨⟩ <;> rcases k' with ⟨⟩ | ⟨⟩ <;> simp only [bandMap, Sum.elim_inl,
    Sum.elim_inr] at h
  · simp only [lambdaBandMap, ringMap, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨rfl, rfl⟩ := polar_inj (by linarith) h2
    obtain rfl : u = u' := Subtype.ext (by linarith)
    rfl
  · exact absurd h (lambda_ne_delta _ _)
  · exact absurd h.symm (lambda_ne_delta _ _)
  · have hk := congrArg (fun v : ℝ × ℝ × ℝ => max |v.2.1| |v.2.2|) h
    have hk0 : 0 < 1 + ((u : ℝ) - 1 / 2) / 2 := by linarith [u.2.1]
    have hk0' : 0 < 1 + ((u' : ℝ) - 1 / 2) / 2 := by linarith [u'.2.1]
    simp only [deltaBandMap, abs_mul, abs_of_pos hk0, abs_of_pos hk0', ← mul_max_of_nonneg _ _
      hk0.le, ← mul_max_of_nonneg _ _ hk0'.le, sqPt_max] at hk
    have hu : (u : ℝ) = u' := by linarith
    simp only [deltaBandMap, Prod.mk.injEq, hu] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e2 := mul_left_cancel₀ hk0'.ne' h2
    have e3 := mul_left_cancel₀ hk0'.ne' h3
    have hθ : θ = θ' := sqPt_injective (Prod.ext (Subtype.ext (by linarith))
      (Subtype.ext (by linarith)))
    have hs : s = s' := by
      have e1 : ((projIcc 0 1 zero_le_one ((1 + (s : ℝ)) / 3)) : ℝ) =
          projIcc 0 1 zero_le_one ((1 + (s' : ℝ)) / 3) := by linarith
      rw [projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith [s.2.2]⟩,
        projIcc_of_mem _ ⟨by linarith [s'.2.1], by linarith [s'.2.2]⟩] at e1
      exact Subtype.ext (by linarith)
    subst hθ hs
    obtain rfl : u = u' := Subtype.ext hu
    rfl

end ChainMailBarModel
