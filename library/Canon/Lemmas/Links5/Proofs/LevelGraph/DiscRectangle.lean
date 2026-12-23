/-
The disc as a rectangle over its upper half circle.
-/
import Canon.Manifold3.BoundaryParallel
import Mathlib.Analysis.Complex.Basic

/-!
# The disc as a rectangle

The closed unit disc is a rectangle one of whose sides is the closed upper half circle, and whose
other three sides make up the lower half circle. So in an embedded disc the upper half circle is
parallel into every set that meets the disc in its lower half circle.

The rectangle is mapped to the pentagon with the corners `1`, `i`, `-1`, `-1 - i` and `1 - i` first,
in vertical segments, and from there to the disc in radial ones.

## Main results

* `Links5.LevelGraph.isBoundaryParallelRel_range`: the upper half circle of an embedded disc is
  parallel into a set that meets the disc in its lower half circle.
-/

open Set Metric Topology

noncomputable section

namespace Links5.LevelGraph

/-- The gauge of the pentagon with the corners `1`, `i`, `-1`, `-1 - i` and `1 - i`. -/
def houseGauge (p : ℂ) : ℝ := max (|p.re| + max p.im 0) (-p.im)

/-- The gauge is continuous. -/
theorem continuous_houseGauge : Continuous houseGauge := by
  unfold houseGauge
  fun_prop

/-- The gauge bounds the real part. -/
theorem abs_re_le_houseGauge (p : ℂ) : |p.re| ≤ houseGauge p :=
  le_max_of_le_left (le_add_of_nonneg_right (le_max_right _ _))

/-- The gauge bounds the imaginary part. -/
theorem abs_im_le_houseGauge (p : ℂ) : |p.im| ≤ houseGauge p :=
  abs_le.2 ⟨neg_le.1 (le_max_right _ _), le_max_of_le_left
    ((le_max_left _ _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

/-- The gauge is nonnegative. -/
theorem houseGauge_nonneg (p : ℂ) : 0 ≤ houseGauge p :=
  (abs_nonneg _).trans (abs_re_le_houseGauge p)

/-- The gauge vanishes at the origin only. -/
theorem houseGauge_eq_zero {p : ℂ} (h : houseGauge p = 0) : p = 0 :=
  Complex.ext (abs_nonpos_iff.1 (h ▸ abs_re_le_houseGauge p))
    (abs_nonpos_iff.1 (h ▸ abs_im_le_houseGauge p))

/-- The gauge is homogeneous. -/
theorem houseGauge_smul {r : ℝ} (hr : 0 ≤ r) (p : ℂ) : houseGauge (r * p) = r * houseGauge p := by
  simp only [houseGauge, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hr]
  rw [mul_max_of_nonneg _ _ hr, mul_add, mul_max_of_nonneg _ _ hr, mul_zero, mul_neg]

/-- The map from the pentagon to the disc that preserves the rays from the origin. -/
def houseToDisc (p : ℂ) : ℂ := ((houseGauge p / ‖p‖ : ℝ) : ℂ) * p

/-- The gauge of a point is the norm of its image. -/
theorem norm_houseToDisc (p : ℂ) : ‖houseToDisc p‖ = houseGauge p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [houseToDisc, houseGauge]
  · rw [houseToDisc, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (houseGauge_nonneg p) (norm_nonneg p)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp)]

/-- The map from the pentagon to the disc is continuous. -/
theorem continuous_houseToDisc : Continuous houseToDisc := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p 0 with rfl | hp
  · have h0 : houseToDisc 0 = 0 := by simp [houseToDisc]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_houseToDisc]
    have := continuous_houseGauge.tendsto 0
    rwa [show houseGauge 0 = 0 by simp [houseGauge]] at this
  · unfold houseToDisc
    have := continuous_houseGauge
    have h1 : ContinuousAt (fun p : ℂ => houseGauge p / ‖p‖) p :=
      this.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hp)
    exact (Complex.continuous_ofReal.continuousAt.comp h1).mul continuousAt_id

/-- The map from the pentagon to the disc is injective. -/
theorem injective_houseToDisc : Function.Injective houseToDisc := by
  intro p q h
  have h1 : houseGauge p = houseGauge q := by rw [← norm_houseToDisc, h, norm_houseToDisc]
  rcases eq_or_ne p 0 with rfl | hp
  · rw [show houseGauge 0 = 0 by simp [houseGauge]] at h1
    exact (houseGauge_eq_zero h1.symm).symm
  · have hp0 : houseGauge p ≠ 0 := fun h => hp (houseGauge_eq_zero h)
    have hq : q ≠ 0 := by
      rintro rfl
      exact hp0 (h1.trans (by simp [houseGauge]))
    have h2 : p = ((‖p‖ / ‖q‖ : ℝ) : ℂ) * q := by
      have hp1 : (‖p‖ : ℂ) ≠ 0 := by simpa using hp
      have hq1 : (‖q‖ : ℂ) ≠ 0 := by simpa using hq
      have hg : (houseGauge q : ℂ) ≠ 0 := by
        rw [← h1]
        exact_mod_cast hp0
      simp only [houseToDisc, h1] at h
      push_cast at h ⊢
      field_simp at h ⊢
      linear_combination h
    have h3 := houseGauge_smul (r := ‖p‖ / ‖q‖) (by positivity) q
    rw [← h2, h1] at h3
    have h4 : ‖p‖ / ‖q‖ = 1 := by
      have := mul_right_cancel₀ (h1 ▸ hp0) (h3.symm.trans (one_mul _).symm)
      exact this
    rw [h2, h4]
    simp

/-- The closed upper half of the unit circle. -/
abbrev UpperArc : Type := {s : ℂ // ‖s‖ = 1 ∧ 0 ≤ s.im}

/-- The sum of the absolute values of the coordinates of a point of the upper half circle. -/
def UpperArc.taxi (s : UpperArc) : ℝ := |s.1.re| + s.1.im

/-- This sum is positive. -/
theorem UpperArc.taxi_pos (s : UpperArc) : 0 < s.taxi := by
  refine lt_of_le_of_ne (add_nonneg (abs_nonneg _) s.2.2) fun h => ?_
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) s.2.2).1 h.symm
  have h3 : s.1 = 0 := Complex.ext (abs_eq_zero.1 h1) h2
  have := s.2.1
  rw [h3, norm_zero] at this
  exact zero_ne_one this

/-- The point at the time `t` of the vertical segment that goes from `s / s.taxi` at the time `0` to
the lower side of the pentagon at the time `1`. -/
def housePoint (q : UpperArc × unitInterval) : ℂ :=
  ⟨q.1.1.re / q.1.taxi, (1 - q.2) * (q.1.1.im / q.1.taxi) - q.2⟩

/-- The map from the rectangle to the pentagon is continuous. -/
theorem continuous_housePoint : Continuous housePoint := by
  have h1 : Continuous fun q : UpperArc × unitInterval => q.1.taxi := by
    unfold UpperArc.taxi
    fun_prop
  have h2 : Continuous fun q : UpperArc × unitInterval => q.1.1.re / q.1.taxi :=
    Continuous.div (by fun_prop) h1 fun q => q.1.taxi_pos.ne'
  have h3 : Continuous fun q : UpperArc × unitInterval => q.1.1.im / q.1.taxi :=
    Continuous.div (by fun_prop) h1 fun q => q.1.taxi_pos.ne'
  have h4 : Continuous fun q : UpperArc × unitInterval =>
      (1 - (q.2 : ℝ)) * (q.1.1.im / q.1.taxi) - q.2 := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (h2.prodMk h4)

/-- The points `s / s.taxi` lie on the two upper sides of the pentagon. -/
theorem abs_add_div_taxi (s : UpperArc) : |s.1.re / s.taxi| + s.1.im / s.taxi = 1 := by
  rw [abs_div, abs_of_pos s.taxi_pos, ← add_div]
  exact div_self s.taxi_pos.ne'

/-- The map from the rectangle to the pentagon is injective. -/
theorem injective_housePoint : Function.Injective housePoint := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have h1 : s.1.re / s.taxi = s'.1.re / s'.taxi := congrArg Complex.re h
  have h2 : (1 - (t : ℝ)) * (s.1.im / s.taxi) - t = (1 - (t' : ℝ)) * (s'.1.im / s'.taxi) - t' :=
    congrArg Complex.im h
  have h3 : s.1.im / s.taxi = s'.1.im / s'.taxi := by
    have := abs_add_div_taxi s
    rw [h1] at this
    linarith [abs_add_div_taxi s']
  have h4 : s.1 / (s.taxi : ℂ) = s'.1 / (s'.taxi : ℂ) :=
    Complex.ext (by simpa using h1) (by simpa using h3)
  have h5 : s.taxi = s'.taxi := by
    have := congrArg norm h4
    rw [norm_div, norm_div, s.2.1, s'.2.1, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg s.taxi_pos.le, Real.norm_of_nonneg s'.taxi_pos.le] at this
    simpa using this
  have h6 : s = s' := by
    refine Subtype.ext ?_
    rw [h5] at h4
    have : (s'.taxi : ℂ) ≠ 0 := by exact_mod_cast s'.taxi_pos.ne'
    exact (div_left_inj' this).1 h4
  subst h6
  have h7 : 0 ≤ s.1.im / s.taxi := div_nonneg s.2.2 s.taxi_pos.le
  have h8 : ((t' : ℝ) - t) * (s.1.im / s.taxi + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h8 with h9 | h9
  · rw [Subtype.ext (sub_eq_zero.1 h9)]
  · linarith

/-- The disc as a rectangle over its upper half circle. -/
def discRectangle (q : UpperArc × unitInterval) : ℂ := houseToDisc (housePoint q)

/-- The first side of the rectangle is the upper half circle. -/
theorem discRectangle_zero (s : UpperArc) : discRectangle (s, 0) = s := by
  have h1 : housePoint (s, 0) = ((1 / s.taxi : ℝ) : ℂ) * s.1 :=
    Complex.ext (by rw [Complex.re_ofReal_mul, one_div_mul_eq_div]; rfl)
      (by rw [Complex.im_ofReal_mul, one_div_mul_eq_div]; simp [housePoint])
  have h2 : houseGauge (housePoint (s, 0)) = 1 := by
    have h := div_nonneg s.2.2 s.taxi_pos.le
    have h3 : (housePoint (s, 0)).im = s.1.im / s.taxi := by simp [housePoint]
    rw [houseGauge, h3, max_eq_left h]
    show max (|s.1.re / s.taxi| + _) _ = _
    rw [abs_add_div_taxi]
    exact max_eq_left (by linarith)
  have h4 : ‖housePoint (s, 0)‖ = 1 / s.taxi := by
    rw [h1, norm_mul, Complex.norm_real, s.2.1, mul_one,
      Real.norm_of_nonneg (one_div_nonneg.2 s.taxi_pos.le)]
  rw [discRectangle, houseToDisc, h2, h4, h1, ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ (one_div_ne_zero s.taxi_pos.ne'), Complex.ofReal_one, one_mul]

/-- The rectangle lies in the closed disc. -/
theorem norm_discRectangle_le (q : UpperArc × unitInterval) : ‖discRectangle q‖ ≤ 1 := by
  obtain ⟨s, t⟩ := q
  have h0 := div_nonneg s.2.2 s.taxi_pos.le
  have h1 := abs_add_div_taxi s
  have ht0 := t.2.1
  have ht1 := t.2.2
  rw [discRectangle, norm_houseToDisc]
  show max (|s.1.re / s.taxi| + max ((1 - (t : ℝ)) * (s.1.im / s.taxi) - t) 0)
    (-((1 - (t : ℝ)) * (s.1.im / s.taxi) - t)) ≤ 1
  have h2 : (1 - (t : ℝ)) * (s.1.im / s.taxi) ≤ s.1.im / s.taxi :=
    mul_le_of_le_one_left h0 (by linarith)
  have h3 : 0 ≤ (1 - (t : ℝ)) * (s.1.im / s.taxi) := mul_nonneg (by linarith) h0
  refine max_le ?_ (by linarith)
  rw [← max_add_add_left]
  exact max_le (by linarith) (by linarith)

/-- The other three sides lie on the lower half circle. -/
theorem discRectangle_lower (q : UpperArc × unitInterval) (h : q.2 = 1 ∨ q.1.1.im = 0) :
    ‖discRectangle q‖ = 1 ∧ (discRectangle q).im ≤ 0 := by
  obtain ⟨s, t⟩ := q
  have h0 := div_nonneg s.2.2 s.taxi_pos.le
  have h1 := abs_add_div_taxi s
  have ht0 := t.2.1
  have ht1 := t.2.2
  have h2 : (1 - (t : ℝ)) * (s.1.im / s.taxi) = 0 := by
    rcases h with h | h
    · rw [show t = 1 from h]; simp
    · rw [show s.1.im = 0 from h]; simp
  have h3 : (housePoint (s, t)).im = -t := by
    show (1 - (t : ℝ)) * (s.1.im / s.taxi) - t = -t
    rw [h2, zero_sub]
  constructor
  · refine le_antisymm (norm_discRectangle_le _) ?_
    rw [discRectangle, norm_houseToDisc, houseGauge, h3]
    rcases h with h | h
    · rw [show t = 1 from h]
      exact le_max_of_le_right (by simp)
    · have h4 : |s.1.re / s.taxi| = 1 := by
        rw [show s.1.im = 0 from h] at h1
        simpa using h1
      exact le_max_of_le_left (by
        show 1 ≤ |s.1.re / s.taxi| + _
        rw [h4]
        exact le_add_of_nonneg_right (le_max_right _ _))
  · rw [discRectangle, houseToDisc, Complex.im_ofReal_mul, h3]
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg ?_ (norm_nonneg _)) (by linarith)
    rw [← norm_houseToDisc]
    exact norm_nonneg _

/-- The point of the closed upper half circle over a point of the interval from `-1` to `1`. -/
def upperPoint (x : ℝ) : UpperArc :=
  ⟨⟨projIcc (-1 : ℝ) 1 (by norm_num) x, √(1 - (projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) ^ 2)⟩, by
    have h := (projIcc (-1 : ℝ) 1 (by norm_num) x).2
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by nlinarith [h.1, h.2])]
    simp, Real.sqrt_nonneg _⟩

/-- The point of the half circle depends continuously on the point below it. -/
theorem continuous_upperPoint : Continuous upperPoint := by
  have h : Continuous fun x => (projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    (h.prodMk (continuous_const.sub (h.pow 2)).sqrt)).subtype_mk _

/-- The real part of the point over `x` is `x`. -/
theorem re_upperPoint {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (upperPoint x).1.re = x := by
  simp [upperPoint, projIcc_of_mem _ hx]

/-- The imaginary part of the point over `x` is the square root of `1 - x ^ 2`. -/
theorem im_upperPoint {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (upperPoint x).1.im = √(1 - x ^ 2) := by
  simp [upperPoint, projIcc_of_mem _ hx]

/-- Each point of the closed upper half circle lies over a point of the interval. -/
theorem exists_upperPoint_eq (s : UpperArc) : ∃ x ∈ Icc (-1 : ℝ) 1, upperPoint x = s := by
  have h : s.1.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((Complex.abs_re_le_norm _).trans s.2.1.le)
  refine ⟨s.1.re, h, Subtype.ext (Complex.ext (re_upperPoint h) ((im_upperPoint h).trans ?_))⟩
  have h1 := Complex.sq_norm s.1
  rw [s.2.1, Complex.normSq_apply] at h1
  rw [show 1 - s.1.re ^ 2 = s.1.im ^ 2 by linear_combination h1, Real.sqrt_sq s.2.2]

/-- The closed upper half circle is compact. -/
instance : CompactSpace UpperArc := by
  refine isCompact_iff_compactSpace.1 (isCompact_of_isClosed_isBounded ?_ ?_)
  · exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  · exact isBounded_iff_forall_norm_le.2 ⟨1, fun s hs => hs.1.le⟩

/-- **In an embedded disc the closed upper half circle is parallel into every set that meets the
disc in its closed lower half circle.** -/
theorem isBoundaryParallelRel_range {N : Type*} [TopologicalSpace N] [T2Space N] {B : Set N}
    {d : closedBall (0 : ℂ) 1 → N} (hd : Continuous d) (hinj : Function.Injective d)
    (hB : ∀ w, d w ∈ B ↔ ‖w.1‖ = 1 ∧ w.1.im ≤ 0) :
    Manifold3.IsBoundaryParallelRel B
      (range fun s : UpperArc => d ⟨s, mem_closedBall_zero_iff.2 s.2.1.le⟩) := by
  have h1 : IsEmbedding fun s : UpperArc => d ⟨s, mem_closedBall_zero_iff.2 s.2.1.le⟩ :=
    (Continuous.isClosedEmbedding (hd.comp (continuous_subtype_val.subtype_mk fun s : UpperArc =>
      mem_closedBall_zero_iff.2 s.2.1.le))
        fun _ _ h => Subtype.ext (Subtype.mk.inj (hinj h))).isEmbedding
  have h2 : IsEmbedding fun q : UpperArc × unitInterval =>
      d ⟨discRectangle q, mem_closedBall_zero_iff.2 (norm_discRectangle_le q)⟩ :=
    (Continuous.isClosedEmbedding
      (hd.comp ((continuous_houseToDisc.comp continuous_housePoint).subtype_mk _))
        fun _ _ h => injective_housePoint
          (injective_houseToDisc (Subtype.mk.inj (hinj h)))).isEmbedding
  refine ⟨_, h2.comp (h1.toHomeomorph.symm.prodCongr (Homeomorph.refl unitInterval)).isEmbedding,
    fun s => ?_, fun s => (hB _).2 (discRectangle_lower _ (Or.inl rfl)),
    fun s hs t => (hB _).2 (discRectangle_lower _ (Or.inr ?_))⟩ <;>
    obtain ⟨s, rfl⟩ := h1.toHomeomorph.surjective s
  · show d ⟨discRectangle (h1.toHomeomorph.symm (h1.toHomeomorph s), 0), _⟩ = _
    simp only [h1.toHomeomorph.symm_apply_apply, discRectangle_zero]
    rfl
  · show (h1.toHomeomorph.symm (h1.toHomeomorph s)).1.im = 0
    rw [h1.toHomeomorph.symm_apply_apply]
    exact le_antisymm ((hB _).1 hs).2 s.2.2

end Links5.LevelGraph

end
