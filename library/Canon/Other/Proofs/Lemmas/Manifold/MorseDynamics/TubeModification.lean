import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Axis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A function without critical points along an arc from a minimum through a saddle

A function increasing along the field `(s (s² - 1) / (s² + 1), w)` has a minimum at axial
coordinate `-1` and a saddle at `0`. If on the axis it falls beyond the saddle below the value at
the minimum, it can be changed in a compact set about that piece of the axis so that it has no
critical point there.

## Main definitions

* `tubeSpeed`, `tubeField`: the field.

## Main results

* `exists_forall_fderiv_ne_zero`: the changed function.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace Canon.MorseDynamics

variable {n : ℕ}

/-- Space of dimension `n + 1`. -/
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The speed along an arc from a source at `-1` through a saddle at `0`. -/
def tubeSpeed (s : ℝ) : ℝ := s * (s ^ 2 - 1) / (s ^ 2 + 1)

/-- The field about such an arc. -/
def tubeField (y : Space n) : Space n := EuclideanSpace.single 0 (tubeSpeed (y 0)) + perp y

/-- The speed is negative before the source. -/
theorem tubeSpeed_neg_of_lt {s : ℝ} (h : s < -1) : tubeSpeed s < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by nlinarith)) (by positivity)

/-- The speed is negative just beyond the saddle. -/
theorem tubeSpeed_neg_of_mem {s : ℝ} (h : s ∈ Ioo 0 1) : tubeSpeed s < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.1 (by nlinarith [h.1, h.2])) (by positivity)

/-- The speed is positive from the source to the saddle. -/
theorem tubeSpeed_pos_of_mem {s : ℝ} (h : s ∈ Ioo (-1) 0) : 0 < tubeSpeed s :=
  div_pos (mul_pos_of_neg_of_neg h.2 (by nlinarith [h.1, h.2])) (by positivity)

/-- The speed is at most one before the end of the arc. -/
theorem tubeSpeed_le_one {s : ℝ} (h : s < 1) : tubeSpeed s ≤ 1 := by
  rcases le_or_gt s (-1) with h1 | h1
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)) (by positivity)) zero_le_one
  · rw [tubeSpeed, div_le_one (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - s) (by linarith : (0:ℝ) ≤ 1 + s))
      (by linarith : (0:ℝ) ≤ 1 + s)]

/-- The field on the axis. -/
theorem tubeField_single (s : ℝ) :
    tubeField (EuclideanSpace.single 0 s : Space n) =
      tubeSpeed s • EuclideanSpace.single 0 1 := by
  rw [tubeField, perp_single, add_zero, smul_single_one]
  simp

variable {V : Set (EuclideanSpace ℝ (Fin (n + 1)))} {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- The derivative along the axis of a function increasing along the field. -/
private theorem speed_mul_deriv_pos (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V)
    (hpos : ∀ y ∈ V, y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 → 0 < fderiv ℝ F y (tubeField y))
    {s : ℝ} (hs : (EuclideanSpace.single 0 s : Space n) ∈ V) (h1 : s ≠ -1) (h0 : s ≠ 0) :
    HasDerivAt (fun r => F (EuclideanSpace.single 0 r))
        (fderiv ℝ F (EuclideanSpace.single 0 s) (EuclideanSpace.single 0 1)) s ∧
      0 < tubeSpeed s * fderiv ℝ F (EuclideanSpace.single 0 s) (EuclideanSpace.single 0 1) := by
  have hc : HasDerivAt (fun r => (EuclideanSpace.single 0 r : Space n))
      (EuclideanSpace.single 0 1) s := by
    simpa only [smul_single_one, one_smul, id] using
      (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
  refine ⟨((hF.contDiffAt (hV.mem_nhds hs)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt s hc, ?_⟩
  have h := hpos _ hs (fun e => h1 (by simpa using congrArg (fun y : Space n => y 0) e))
    (fun e => h0 (by simpa using congrArg (fun y : Space n => y 0) e))
  rwa [tubeField_single, map_smul, smul_eq_mul] at h

/-- Up to a point beyond the saddle where the value is below that at the minimum, the values on
the axis are at least that one. -/
private theorem le_axis (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V)
    (hpos : ∀ y ∈ V, y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 → 0 < fderiv ℝ F y (tubeField y))
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (hd : d < 1)
    (hseg : ∀ s ∈ Icc (-3) d, (EuclideanSpace.single 0 s : Space n) ∈ V)
    (hlow : F (EuclideanSpace.single 0 a) < F (EuclideanSpace.single 0 (-1)))
    {s : ℝ} (hs : s ∈ Icc (-3) a) :
    F (EuclideanSpace.single 0 a) ≤ F (EuclideanSpace.single 0 s) := by
  set h : ℝ → ℝ := fun r => F (EuclideanSpace.single 0 r)
  have hcont : ∀ u v, -3 ≤ u → v ≤ a → ContinuousOn h (Icc u v) := fun u v hu hv r hr =>
    ((hF.continuousOn.continuousAt (hV.mem_nhds
      (hseg r ⟨hu.trans hr.1, (hr.2.trans hv).trans had⟩))).comp
        (f := fun r => (EuclideanSpace.single 0 r : Space n))
        continuous_single_zero.continuousAt).continuousWithinAt
  have hsign : ∀ r ∈ Icc (-3) a, r ≠ -1 → r ≠ 0 → ∃ v, HasDerivAt h v r ∧ 0 < tubeSpeed r * v :=
    fun r hr h1 h0 => ⟨_, speed_mul_deriv_pos hV hF hpos (hseg r ⟨hr.1, hr.2.trans had⟩) h1 h0⟩
  have key1 : AntitoneOn h (Icc (-3) (-1)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont _ _ le_rfl (by linarith))
      (fun r hr => ?_) fun r hr => ?_ <;> rw [interior_Icc] at hr <;>
      obtain ⟨v, hv, hv'⟩ := hsign r ⟨hr.1.le, by linarith [hr.2]⟩ hr.2.ne (by linarith [hr.2])
    · exact hv.differentiableAt.differentiableWithinAt
    · rw [hv.deriv]
      exact (neg_of_mul_pos_right hv' (tubeSpeed_neg_of_lt hr.2).le).le
  have key2 : MonotoneOn h (Icc (-1) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont _ _ (by norm_num) ha.le)
      (fun r hr => ?_) fun r hr => ?_ <;> rw [interior_Icc] at hr <;>
      obtain ⟨v, hv, hv'⟩ := hsign r ⟨by linarith [hr.1], by linarith [hr.2]⟩ hr.1.ne' hr.2.ne
    · exact hv.differentiableAt.differentiableWithinAt
    · rw [hv.deriv]
      exact (pos_of_mul_pos_right hv' (tubeSpeed_pos_of_mem hr).le).le
  have key3 : AntitoneOn h (Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont _ _ (by norm_num) le_rfl)
      (fun r hr => ?_) fun r hr => ?_ <;> rw [interior_Icc] at hr <;>
      obtain ⟨v, hv, hv'⟩ := hsign r ⟨by linarith [hr.1], hr.2.le⟩ (by linarith [hr.1]) hr.1.ne'
    · exact hv.differentiableAt.differentiableWithinAt
    · rw [hv.deriv]
      exact (neg_of_mul_pos_right hv'
        (tubeSpeed_neg_of_mem ⟨hr.1, by linarith [hr.2]⟩).le).le
  rcases le_or_gt s (-1) with h1 | h1
  · exact hlow.le.trans (key1 ⟨hs.1, h1⟩ (right_mem_Icc.2 (by norm_num)) h1)
  rcases le_or_gt s 0 with h0 | h0
  · exact hlow.le.trans (key2 (left_mem_Icc.2 (by norm_num)) ⟨h1.le, h0⟩ h1.le)
  · exact key3 ⟨h0.le, hs.2⟩ (right_mem_Icc.2 ha.le) hs.2

/-- The derivative of the ramp is nonnegative. -/
private theorem deriv_ramp_nonneg {x₀ x₁ : ℝ} (h : x₀ ≤ x₁) (x : ℝ) :
    0 ≤ deriv (ramp x₀ x₁) x :=
  Monotone.deriv_nonneg (Real.smoothTransition.monotone.comp fun u v huv =>
    div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- The derivative of the ramp vanishes from its upper end on. -/
private theorem deriv_ramp_eq_zero_of_le {x₀ x₁ x : ℝ} (h : x₀ < x₁) (hx : x₁ ≤ x) :
    deriv (ramp x₀ x₁) x = 0 :=
  IsLocalMax.deriv_eq_zero <| Eventually.of_forall fun z => by
    rw [ramp_eq_one h hx]
    exact (le_abs_self _).trans (abs_ramp_le_one z)

/-- The axis is a smooth curve. -/
private theorem contDiff_single_zero :
    ContDiff ℝ ∞ fun r : ℝ => (EuclideanSpace.single (0 : Fin (n + 1)) r : Space n) :=
  (funext smul_single_one :
    (fun r : ℝ => r • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) = _) ▸
    contDiff_id.smul contDiff_const

/-- The derivative of a blend of a function with one of the axial coordinate and the squared
distance from the axis. -/
private theorem fderiv_blend_apply {ψ κ G : ℝ → ℝ} {L : ℝ} {y : Space n}
    (hF : DifferentiableAt ℝ F y) (hψ : DifferentiableAt ℝ ψ (y 0))
    (hκ : DifferentiableAt ℝ κ (‖perp y‖ ^ 2)) (hG : DifferentiableAt ℝ G (y 0))
    (hg : DifferentiableAt ℝ (fun z => F z + ψ (z 0) * κ (‖perp z‖ ^ 2) *
      (G (z 0) + L * ‖perp z‖ ^ 2 - F z)) y) (v : Space n) :
    fderiv ℝ (fun z => F z + ψ (z 0) * κ (‖perp z‖ ^ 2) *
        (G (z 0) + L * ‖perp z‖ ^ 2 - F z)) y v =
      (1 - ψ (y 0) * κ (‖perp y‖ ^ 2)) * fderiv ℝ F y v +
      ψ (y 0) * κ (‖perp y‖ ^ 2) *
        (deriv G (y 0) * v 0 + L * (2 * ⟪perp y, perp v⟫)) +
      (deriv ψ (y 0) * v 0 * κ (‖perp y‖ ^ 2) +
        ψ (y 0) * (deriv κ (‖perp y‖ ^ 2) * (2 * ⟪perp y, perp v⟫))) *
          (G (y 0) + L * ‖perp y‖ ^ 2 - F y) := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hgl := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hFl := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hsl : HasDerivAt (fun t : ℝ => (y + t • v) 0) (v 0) 0 :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) : Space n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hl
  have hRl : HasDerivAt (fun t : ℝ => ‖perp (y + t • v)‖ ^ 2) (2 * ⟪perp y, perp v⟫) 0 := by
    simpa using (hasDerivAt_perp hl).norm_sq
  have hψl := hψ.hasDerivAt.comp_of_eq (0 : ℝ) hsl (by simp)
  have hGl := hG.hasDerivAt.comp_of_eq (0 : ℝ) hsl (by simp)
  have hκl := hκ.hasDerivAt.comp_of_eq (0 : ℝ) hRl (by simp)
  refine hgl.unique ((hFl.add ((hψl.mul hκl).mul
    ((hGl.add (hRl.const_mul L)).sub hFl))).congr_deriv ?_)
  simp only [Function.comp_apply, zero_smul, add_zero, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- A function increasing along the field, with the critical points of a source at `-1` and a
saddle at `0` of the axis, which at `a` beyond the saddle is below its value at the source, agrees
off a compact set with a function without critical points. -/
theorem exists_forall_fderiv_ne_zero (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V)
    (hpos : ∀ y ∈ V, y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 → 0 < fderiv ℝ F y (tubeField y))
    {a d : ℝ} (ha : 0 < a) (had : a < d) (hd : d < 1)
    (hseg : ∀ s ∈ Icc (-3) d, (EuclideanSpace.single 0 s : Space n) ∈ V)
    (hlow : F (EuclideanSpace.single 0 a) < F (EuclideanSpace.single 0 (-1))) :
    ∃ (g : Space n → ℝ) (K : Set (Space n)), IsCompact K ∧ K ⊆ V ∧
      EuclideanSpace.single 0 (-1) ∈ K ∧ 0 ∈ K ∧ ContDiffOn ℝ ∞ g V ∧ EqOn g F Kᶜ ∧
        ∀ y ∈ V, fderiv ℝ g y ≠ 0 := by
  set b := (2 * a + d) / 3 with hb
  set c := (a + 2 * d) / 3 with hc
  have hab : a < b := by rw [hb]; linarith
  have hbc : b < c := by rw [hb, hc]; linarith
  have hcd : c < d := by rw [hc]; linarith
  set e0 : Space n := EuclideanSpace.single 0 1
  set h : ℝ → ℝ := fun r => F (EuclideanSpace.single 0 r) with hh
  set h' : ℝ → ℝ := fun r => fderiv ℝ F (EuclideanSpace.single 0 r) e0
  have hax : ∀ r ∈ Icc a d, HasDerivAt h (h' r) r ∧ h' r < 0 := fun r hr => by
    obtain ⟨h1, h2⟩ := speed_mul_deriv_pos hV hF hpos (hseg r ⟨by linarith [hr.1], hr.2⟩)
      (by linarith [hr.1]) (by linarith [hr.1])
    exact ⟨h1, neg_of_mul_pos_right h2
      (tubeSpeed_neg_of_mem ⟨by linarith [hr.1], by linarith [hr.2]⟩).le⟩
  -- the fall along the axis beyond the saddle
  have hF' : ContinuousOn (fun y => fderiv ℝ F y e0) V :=
    (hF.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 had.le)
    (hF'.comp continuous_single_zero.continuousOn
      fun r (hr : r ∈ Icc a d) => hseg r ⟨by linarith [hr.1], hr.2⟩)
  set e := -h' r₀ / 2 with he
  have he0 : 0 < e := by rw [he]; linarith [(hax r₀ hr₀).2]
  have hle : ∀ r ∈ Icc a d, h' r < -e := fun r hr => by
    have : h' r ≤ h' r₀ := hmax hr
    linarith
  set μ := h a - h b with hμ
  have hμ0 : 0 < μ := by
    have := strictAntiOn_of_deriv_neg (f := h) (convex_Icc a d)
      (fun r hr => (hax r hr).1.continuousAt.continuousWithinAt) fun r hr => by
        rw [interior_Icc] at hr
        obtain ⟨h1, h2⟩ := hax r (Ioo_subset_Icc_self hr)
        rwa [h1.deriv]
    linarith [this (left_mem_Icc.2 had.le) ⟨hab.le, by linarith⟩ hab]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    ((contDiff_ramp (x₀ := c) (x₁ := d)).continuous_deriv (by simp)).continuousOn
  set C' := max C 0 + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  set ε := e / (4 * C')
  have hε : 0 < ε := by positivity
  set m := min (min e (μ / 16)) (e / (16 * C'))
  have hm : 0 < m := lt_min (lt_min he0 (by linarith)) (by positivity)
  have hme : m ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have hmμ : m ≤ μ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hmC : C' * (ε + 4 * m) < e := by
    have h1 : m * (16 * C') ≤ e := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : ε * (4 * C') = e := div_mul_cancel₀ _ (by positivity)
    linarith [show C' * (ε + 4 * m) = ε * (4 * C') / 4 + m * (16 * C') / 4 by ring]
  -- the tube
  set U₀ : Set (Space n) := {y | (EuclideanSpace.single 0 (y 0) : Space n) ∈ V}
  have hax0 : Continuous fun y : Space n => (EuclideanSpace.single 0 (y 0) : Space n) :=
    continuous_single_zero.comp (by fun_prop)
  have hU₀ : IsOpen U₀ := hV.preimage hax0
  have hW1 : IsOpen (V ∩ F ⁻¹' Ioi (h a - μ / 2)) :=
    hF.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
  have hW2 : IsOpen ((V ∩ U₀) ∩ {y | |F y - h (y 0)| < ε ∧ fderiv ℝ F y e0 < -e}) := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun y => (|F y - h (y 0)|, fderiv ℝ F y e0))
      ?_ (hV.inter hU₀) (isOpen_Iio.prod isOpen_Iio : IsOpen (Iio ε ×ˢ Iio (-e)))
    exact ((hF.continuousOn.mono inter_subset_left).sub
      (hF.continuousOn.comp hax0.continuousOn fun y hy => hy.2)).abs.prodMk
      (hF'.mono inter_subset_left)
  have t1 := exists_tube_subset (a := -3) (b := a) hW1 fun s hs =>
    ⟨hseg s ⟨hs.1, hs.2.trans had.le⟩, mem_preimage.2 <| mem_Ioi.2 <| by
      have := le_axis hV hF hpos ha had.le hd hseg hlow hs
      simp only [hh]; linarith⟩
  have t2 := exists_tube_subset (a := a) (b := d) hW2 fun s hs =>
    ⟨⟨hseg s ⟨by linarith [hs.1], hs.2⟩, by
      simpa [U₀] using hseg s ⟨by linarith [hs.1], hs.2⟩⟩, by simp [hh, hε], hle s hs⟩
  have t3 := exists_tube_subset (a := -3) (b := d) hV hseg
  obtain ⟨δ', ⟨⟨h1δ, h2δ⟩, h3δ⟩, hδ' : 0 < δ'⟩ :=
    (((t1.and t2).and t3).and self_mem_nhdsWithin).exists
  set δ := δ' / 2
  have hδ : 0 < δ := half_pos hδ'
  have hδ2 : 2 * δ = δ' := mul_div_cancel₀ δ' two_ne_zero
  have hδ4 : (2 * δ) ^ 2 = 4 * δ ^ 2 := by ring
  -- the modified function
  set ψ : ℝ → ℝ := fun s => ramp (-3) (-2) s * (1 - ramp c d s) with hψ
  set κ : ℝ → ℝ := fun R => 1 - ramp (δ ^ 2) (4 * δ ^ 2) R with hκ
  set G : ℝ → ℝ := fun s => ramp b c s * h s + (1 - ramp b c s) * (h b + m * (b - s)) with hG
  set L := m / δ ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set g : Space n → ℝ := fun y =>
    F y + ψ (y 0) * κ (‖perp y‖ ^ 2) * (G (y 0) + L * ‖perp y‖ ^ 2 - F y) with hg
  have hr01 : ∀ x₀ x₁ x, 0 ≤ ramp x₀ x₁ x ∧ ramp x₀ x₁ x ≤ 1 := fun x₀ x₁ x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsq : δ ^ 2 < 4 * δ ^ 2 := by linarith [pow_pos hδ 2]
  have hκ01 : ∀ R, 0 ≤ κ R ∧ κ R ≤ 1 := fun R => by
    simp only [hκ]; constructor <;> linarith [hr01 (δ ^ 2) (4 * δ ^ 2) R]
  have hψ01 : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1 := fun s => by
    obtain ⟨h1, h2⟩ := hr01 (-3) (-2) s
    obtain ⟨h3, h4⟩ := hr01 c d s
    exact ⟨mul_nonneg h1 (by linarith), mul_le_one₀ h2 (by linarith) (by linarith)⟩
  have hψ0 : ∀ s ∉ Icc (-3) d, ψ s = 0 := fun s hs => by
    rcases not_and_or.1 hs with hs | hs <;> rw [not_le] at hs
    · simp [hψ, ramp_eq_zero (show (-3 : ℝ) < -2 by norm_num) hs.le]
    · simp [hψ, ramp_eq_one hcd hs.le]
  set K : Set (Space n) := box 1 (-3) d (2 * δ) with hK
  have hmemK : ∀ y, y ∈ K ↔ y 0 ∈ Icc (-3) d ∧ ‖perp y‖ ≤ 2 * δ := fun y => by simp [hK, box]
  have hKc : IsCompact K := isCompact_box abs_one
  have hout : ∀ y ∉ K, g y = F y := fun y hy => by
    by_cases hs : y 0 ∈ Icc (-3) d
    · have hk : κ (‖perp y‖ ^ 2) = 0 := by
        simp only [hκ]
        rw [ramp_eq_one hsq, sub_self]
        rw [← hδ4]
        exact pow_le_pow_left₀ (by positivity) (not_le.1 fun h => hy ((hmemK y).2 ⟨hs, h⟩)).le 2
      simp [hg, hk]
    · simp [hg, hψ0 _ hs]
  have hy0 : ContDiff ℝ ∞ fun y : Space n => y 0 := contDiff_euclidean.1 contDiff_id 0
  have hR : ContDiff ℝ ∞ fun y : Space n => ‖perp y‖ ^ 2 := perpMap.contDiff.norm_sq ℝ
  have hgs : ContDiffOn ℝ ∞ g V := fun y hy => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hU : y ∈ U₀
    · have hhy : ContDiffAt ℝ ∞ (fun z : Space n => h (z 0)) y :=
        (hF.contDiffAt (hV.mem_nhds hU)).comp (f := fun z : Space n =>
          (EuclideanSpace.single 0 (z 0) : Space n)) y (contDiff_single_zero.comp hy0).contDiffAt
      have hFy := hF.contDiffAt (hV.mem_nhds hy)
      have hr : ∀ x₀ x₁, ContDiffAt ℝ ∞ (fun z : Space n => ramp x₀ x₁ (z 0)) y := fun x₀ x₁ =>
        (contDiff_ramp.comp hy0).contDiffAt
      exact hFy.add ((((hr _ _).mul (contDiffAt_const.sub (hr _ _))).mul
        (contDiffAt_const.sub (contDiff_ramp.comp hR).contDiffAt)).mul
        (((((hr _ _).mul hhy).add ((contDiffAt_const.sub (hr _ _)).mul
          (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub hy0.contDiffAt))))).add
          (contDiffAt_const.mul hR.contDiffAt)).sub hFy))
    · refine (hF.contDiffAt (hV.mem_nhds hy)).congr_of_eventuallyEq ?_
      have hs : y 0 ∉ Icc (-3) d := fun hs => hU (hseg _ hs)
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage
        (by fun_prop : Continuous fun z : Space n =>
        z 0)).mem_nhds hs] with z hz
      simp [hg, hψ0 _ hz]
  refine ⟨g, K, hKc, fun y hy => ?_, (hmemK _).2 ⟨by simp; linarith, by simp [hδ.le]⟩,
    (hmemK _).2 ⟨by simp; linarith, by simp [hδ.le]⟩, hgs, fun y hy => hout y hy, fun y hyV => ?_⟩
  · obtain ⟨h1, h2⟩ := (hmemK y).1 hy
    exact h3δ y h1 (hδ2 ▸ h2)
  by_cases hyK : y ∈ K
  swap
  · rw [Filter.EventuallyEq.fderiv_eq
      (eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hyK) fun z hz => hout z hz)]
    intro h0
    have := hpos y hyV (fun e => hyK (e ▸ (hmemK _).2 ⟨by simp; linarith, by simp [hδ.le]⟩))
      (fun e => hyK (e ▸ (hmemK _).2 ⟨by simp; linarith, by simp [hδ.le]⟩))
    simp [h0] at this
  obtain ⟨hs, hw⟩ := (hmemK y).1 hyK
  set s := y 0 with hsdef
  set R := ‖perp y‖ ^ 2 with hRdef
  have hR4 : R ≤ 4 * δ ^ 2 := hδ4 ▸ pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hLR : L * R ≤ 4 * m := by
    refine (mul_le_mul_of_nonneg_left hR4 hL0).trans (le_of_eq ?_)
    rw [hL]; field_simp
  set Δ := G s + L * R - F y with hΔ
  set φ := ψ s * κ R with hφ
  set ψ' := deriv ψ s with hψ'
  set κ' := deriv κ R with hκ'
  set G' := deriv G s with hG'
  have hsd : DifferentiableAt ℝ h s :=
    ((hF.contDiffAt (hV.mem_nhds (hseg s hs))).differentiableAt (by simp)).comp
      (f := fun r => (EuclideanSpace.single 0 r : Space n)) s
        (contDiff_single_zero.differentiable (by simp) s)
  have hrd : ∀ x₀ x₁ x, DifferentiableAt ℝ (ramp x₀ x₁) x := fun _ _ x =>
    contDiff_ramp.differentiable (by simp) x
  have hGd : HasDerivAt G (deriv (ramp b c) s * (h s - (h b + m * (b - s))) +
      ramp b c s * deriv h s - (1 - ramp b c s) * m) s := by
    have h1 := (hrd b c s).hasDerivAt
    have h2 := ((hasDerivAt_id' s).const_sub b).const_mul m |>.const_add (h b)
    refine ((h1.mul hsd.hasDerivAt).add ((h1.const_sub 1).mul h2)).congr_deriv ?_
    ring
  have hψd : HasDerivAt ψ (deriv (ramp (-3) (-2)) s * (1 - ramp c d s) +
      ramp (-3) (-2) s * -deriv (ramp c d) s) s :=
    (hrd _ _ s).hasDerivAt.mul ((hrd _ _ s).hasDerivAt.const_sub 1)
  have hκd : HasDerivAt κ (-deriv (ramp (δ ^ 2) (4 * δ ^ 2)) R) R :=
    (hrd _ _ R).hasDerivAt.const_sub 1
  have key : ∀ v : Space n, fderiv ℝ g y v = (1 - φ) * fderiv ℝ F y v +
      φ * (G' * v 0 + L * (2 * ⟪perp y, perp v⟫)) +
        (ψ' * v 0 * κ R + ψ s * (κ' * (2 * ⟪perp y, perp v⟫))) * Δ :=
    fderiv_blend_apply ((hF.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp))
      hψd.differentiableAt hκd.differentiableAt hGd.differentiableAt
      ((hgs.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp))
  intro hzero
  have key0 : ∀ v : Space n, (1 - φ) * fderiv ℝ F y v +
      φ * (G' * v 0 + L * (2 * ⟪perp y, perp v⟫)) +
        (ψ' * v 0 * κ R + ψ s * (κ' * (2 * ⟪perp y, perp v⟫))) * Δ = 0 := fun v => by
    rw [← key, hzero]; rfl
  have keye : (1 - φ) * fderiv ℝ F y e0 + φ * G' + ψ' * κ R * Δ = 0 := by
    simpa [e0] using key0 e0
  obtain ⟨hφ0, hφ1⟩ : 0 ≤ φ ∧ φ ≤ 1 := ⟨mul_nonneg (hψ01 s).1 (hκ01 R).1,
    mul_le_one₀ (hψ01 s).2 (hκ01 R).1 (hκ01 R).2⟩
  by_cases hsa : s ≤ a
  · -- up to `a`, where the new profile is linear
    have hθ : ramp b c s = 0 ∧ deriv (ramp b c) s = 0 :=
      ⟨ramp_eq_zero hbc (by linarith), deriv_ramp_eq_zero hbc fun h => by linarith [h.1]⟩
    have hG's : G' = -m := by rw [hG', hGd.deriv, hθ.1, hθ.2]; ring
    have hψ's : ψ' = deriv (ramp (-3) (-2)) s := by
      rw [hψ', hψd.deriv, ramp_eq_zero hcd (by linarith),
        deriv_ramp_eq_zero hcd fun h => by linarith [h.1]]
      ring
    have hψ'0 : 0 ≤ ψ' := hψ's ▸ deriv_ramp_nonneg (by norm_num) s
    have hκ'0 : κ' ≤ 0 := by
      rw [hκ', hκd.deriv]; linarith [deriv_ramp_nonneg hsq.le R]
    have hΔ0 : Δ < 0 := by
      have hFy : h a - μ / 2 < F y := (h1δ y ⟨hs.1, hsa⟩ (hδ2 ▸ hw)).2
      have hlin : m * (b - s) ≤ m * 4 := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hm.le
      have hGs : G s = h b + m * (b - s) := by simp [hG, hθ.1]
      rw [hΔ, hGs]
      linarith
    by_cases hφeq : φ = 1
    · rw [hφeq, hG's] at keye
      linarith only [keye, hm, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hψ'0 (hκ01 R).1) hΔ0.le]
    have hne1 : y ≠ EuclideanSpace.single 0 (-1) := fun e => hφeq <| by
      simp only [hφ, hψ, hκ, hsdef, hRdef, e]
      rw [perp_single, ramp_eq_one (by norm_num) (by simp), ramp_eq_zero hcd (by simp; linarith),
        ramp_eq_zero hsq (by simp; positivity)]
      ring
    have hne0 : y ≠ 0 := fun e => hφeq <| by
      simp only [hφ, hψ, hκ, hsdef, hRdef, e]
      rw [perp_zero, ramp_eq_one (by norm_num) (by simp), ramp_eq_zero hcd (by simp; linarith),
        ramp_eq_zero hsq (by simp; positivity)]
      ring
    have kv := key0 (tubeField y)
    have hv0 : tubeField y 0 = tubeSpeed s := by simp [tubeField, perp_apply_zero, hsdef]
    have hvw : ⟪perp y, perp (tubeField y)⟫ = R := by
      simp [tubeField, perp_add, hRdef]
    rw [hv0, hvw, hG's] at kv
    have hterm : 0 ≤ -m * tubeSpeed s + L * (2 * R) := by
      have hψκ : ψ s < 1 ∨ κ R < 1 := by
        by_contra hcon
        push Not at hcon
        exact hφeq (le_antisymm hφ1 (one_le_mul_of_one_le_of_one_le hcon.1 hcon.2))
      rcases hψκ with hlt | hlt
      · have hs2 : s < -2 := by
          by_contra hs2
          simp only [hψ, ramp_eq_one (show (-3 : ℝ) < -2 by norm_num) (not_lt.1 hs2),
            ramp_eq_zero hcd (show s ≤ c by linarith), sub_zero, mul_one, lt_self_iff_false] at hlt
        linarith only [mul_nonneg hm.le
          (neg_nonneg.2 (tubeSpeed_neg_of_lt (show s < -1 by linarith only [hs2])).le),
          mul_nonneg hL0 (show 0 ≤ R from sq_nonneg _)]
      · have hR1 : δ ^ 2 < R := by
          by_contra hR1
          simp [hκ, ramp_eq_zero hsq (not_lt.1 hR1)] at hlt
        have : L * δ ^ 2 = m := div_mul_cancel₀ _ (by positivity)
        linarith only [this, hm, mul_le_mul_of_nonneg_left hR1.le hL0, mul_le_mul_of_nonneg_left
          (tubeSpeed_le_one (show s < 1 by linarith only [hsa, had, hd])) hm.le]
    have hcross : ψ' * tubeSpeed s * κ R + ψ s * (κ' * (2 * R)) ≤ 0 := by
      refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (hκ01 R).1)
        (mul_nonpos_of_nonneg_of_nonpos (hψ01 s).1
          (mul_nonpos_of_nonpos_of_nonneg hκ'0 (by positivity)))
      by_cases hs2 : s ∈ Icc (-3) (-2)
      · exact mul_nonpos_of_nonneg_of_nonpos hψ'0
          (tubeSpeed_neg_of_lt (by linarith [hs2.2])).le
      · simp [hψ's, deriv_ramp_eq_zero (show (-3 : ℝ) < -2 by norm_num) hs2]
    linarith only [kv, mul_pos (sub_pos.2 (lt_of_le_of_ne hφ1 hφeq)) (hpos y hyV hne1 hne0),
      mul_nonneg hφ0 hterm, mul_nonneg_of_nonpos_of_nonpos hcross hΔ0.le]
  · -- beyond `a`, where the old function falls along the axis
    rw [not_le] at hsa
    obtain ⟨⟨-, -⟩, hFε, hFe⟩ := h2δ y ⟨hsa.le, hs.2⟩ (hδ2 ▸ hw)
    obtain ⟨hhd, -⟩ := hax s ⟨hsa.le, hs.2⟩
    have hh's : deriv h s < -e := hhd.deriv ▸ hle s ⟨hsa.le, hs.2⟩
    have hψ's : ψ' = -deriv (ramp c d) s := by
      rw [hψ', hψd.deriv,
        deriv_ramp_eq_zero (x₀ := -3) (x₁ := -2) (by norm_num) fun h => by
          linarith only [h.2, hsa, ha],
        ramp_eq_one (x₀ := -3) (x₁ := -2) (by norm_num) (by linarith only [hsa, ha])]
      ring
    by_cases hsc : s < c
    · have hψ'0 : ψ' = 0 := by
        rw [hψ's, deriv_ramp_eq_zero hcd fun h => by linarith [h.1], neg_zero]
      have hcross : deriv (ramp b c) s * (h s - (h b + m * (b - s))) ≤ 0 := by
        by_cases hsb : s ∈ Icc b c
        · refine mul_nonpos_of_nonneg_of_nonpos (deriv_ramp_nonneg hbc.le s) ?_
          have hanti : AntitoneOn (fun r => h r + m * r) (Icc b s) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc b s) (fun r hr => ?_) (fun r hr => ?_)
              fun r hr => ?_
            · exact ((hax r ⟨by linarith [hr.1], by linarith [hr.2]⟩).1.add
                ((hasDerivAt_id' r).const_mul m)).continuousAt.continuousWithinAt
            all_goals rw [interior_Icc] at hr
            all_goals have hr' : r ∈ Icc a d := ⟨by linarith [hr.1], by linarith [hr.2]⟩
            · exact ((hax r hr').1.add
                ((hasDerivAt_id' r).const_mul m)).differentiableAt.differentiableWithinAt
            · rw [((hax r hr').1.fun_add ((hasDerivAt_id' r).const_mul m)).deriv]
              linarith [hle r hr']
          linarith [hanti (left_mem_Icc.2 hsb.1) (right_mem_Icc.2 hsb.1) hsb.1]
        · simp [deriv_ramp_eq_zero hbc hsb]
      have hG's : G' ≤ -m := by
        rw [hG', hGd.deriv]
        linarith only [hcross,
          mul_nonneg (hr01 b c s).1 (show 0 ≤ -m - deriv h s by linarith only [hme, hh's])]
      rw [hψ'0] at keye
      linarith only [keye, hm, mul_nonneg hφ0 (show 0 ≤ -G' - m by linarith only [hG's]),
        mul_nonneg (sub_nonneg.2 hφ1)
          (show 0 ≤ -fderiv ℝ F y e0 - m by linarith only [hFe, hme])]
    · rw [not_lt] at hsc
      have hG's : G' = deriv h s := by
        rw [hG', hGd.deriv, deriv_ramp_eq_zero_of_le hbc hsc, ramp_eq_one hbc hsc]
        ring
      have hGs : G s = h s := by simp [hG, ramp_eq_one hbc hsc]
      have hΔb : |Δ| ≤ ε + 4 * m := by
        have h1 : 0 ≤ L * R := mul_nonneg hL0 (sq_nonneg _)
        obtain ⟨h2, h3⟩ := abs_lt.1 hFε
        rw [hΔ, hGs, abs_le]
        constructor <;> linarith
      have hψ'b : |ψ' * κ R| ≤ C' := by
        rw [abs_mul, abs_of_nonneg (hκ01 R).1, hψ's, abs_neg]
        refine (mul_le_of_le_one_right (abs_nonneg _) (hκ01 R).2).trans ?_
        by_cases hsI : s ∈ Icc c d
        · exact (Real.norm_eq_abs _ ▸ hC s hsI).trans (by rw [hC']; linarith [le_max_left C 0])
        · rw [deriv_ramp_eq_zero hcd hsI, abs_zero]; positivity
      have hsmall : |ψ' * κ R * Δ| < e := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul hψ'b hΔb (abs_nonneg _) hC'0.le) hmC
      linarith only [keye, (abs_lt.1 hsmall).2, hh's,
        mul_nonneg hφ0 (show 0 ≤ -G' - e by linarith only [hG's, hh's]),
        mul_nonneg (sub_nonneg.2 hφ1) (show 0 ≤ -fderiv ℝ F y e0 - e by linarith only [hFe])]

end Canon.MorseDynamics
