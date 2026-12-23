/-
A disc with an open arc of its rim, and two such pieces glued along the arcs.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# Discs with an open arc of the rim

A Möbius map of the disc carries every open arc of the rim to the upper half of the circle, and
the disc with that half is a half-plane, its vertical segments being the half-lines.  Two closed
half-planes that meet in their lines make a plane, whatever the gluing of the lines is.

## Main results

* `TopManifold.exists_homeomorph_halfPlane_of_arc`: the open disc with an open arc of the rim.
* `TopManifold.nonempty_homeomorph_plane_of_halfPlanes`: two half-planes make a plane.
-/

noncomputable section

open Set Topology Metric Function
open scoped unitInterval ComplexConjugate

namespace TopManifold

/-- The open disc with the upper half of the rim is a closed half-plane. -/
theorem exists_homeomorph_halfPlane :
    ∃ ψ : ↥{z : ℂ | ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → 0 < z.im)} ≃ₜ ↥{w : ℂ | 0 ≤ w.im},
      ∀ z, (ψ z).1.im = 0 ↔ ‖z.1‖ = 1 := by
  set D := {z : ℂ | ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → 0 < z.im)}
  let s : ℝ → ℝ := fun x => √(1 - x ^ 2)
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : ∀ z : D, |z.1.re| < 1 := fun z => by
    refine lt_of_le_of_ne ((Complex.abs_re_le_norm _).trans z.2.1) fun h => ?_
    have hn : ‖z.1‖ = 1 := le_antisymm z.2.1 (h ▸ Complex.abs_re_le_norm z.1)
    have := hnorm z
    rw [hn, ← sq_abs z.1.re, h] at this
    nlinarith [z.2.2 hn]
  have hs : ∀ x : ℝ, |x| < 1 → 0 < s x ∧ s x ^ 2 = 1 - x ^ 2 := fun x hx => by
    have : 0 < 1 - x ^ 2 := by
      nlinarith [sq_abs x, abs_nonneg x]
    exact ⟨Real.sqrt_pos.2 this, Real.sq_sqrt this.le⟩
  have him : ∀ z : D, z.1.im ≤ s z.1.re ∧ 0 < s z.1.re + z.1.im := fun z => by
    obtain ⟨h0, h2⟩ := hs _ (hre z)
    have hle : z.1.im ^ 2 ≤ s z.1.re ^ 2 := by nlinarith [hnorm z, z.2.1, norm_nonneg z.1]
    refine ⟨by nlinarith, by_contra fun hn => ?_⟩
    have h1 : ‖z.1‖ = 1 := by
      have : ‖z.1‖ ^ 2 = 1 := by rw [hnorm]; nlinarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    linarith [z.2.2 h1]
  have hab : ∀ u : ℝ, |u / (1 + |u|)| < 1 := fun u => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |u|), div_lt_one (by positivity)]
    linarith
  have hback : ∀ w : ℂ, 0 ≤ w.im →
      (⟨w.re / (1 + |w.re|), s (w.re / (1 + |w.re|)) * ((1 - w.im) / (1 + w.im))⟩ : ℂ) ∈ D := by
    intro w hw
    obtain ⟨h0, h2⟩ := hs _ (hab w.re)
    set r := (1 - w.im) / (1 + w.im) with hr
    have hr1 : r ≤ 1 ∧ -1 < r := by
      rw [hr]
      constructor
      · rw [div_le_one (by linarith)]; linarith
      · rw [lt_div_iff₀ (by linarith)]; linarith
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr1.1, hr1.2]
    have hn := hnorm ⟨w.re / (1 + |w.re|), s (w.re / (1 + |w.re|)) * r⟩
    refine ⟨?_, fun h => mul_pos h0 ?_⟩
    · refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [hn, mul_pow, h2]
      nlinarith
    · rw [h, one_pow, mul_pow, h2] at hn
      have : r ^ 2 = 1 := by nlinarith [h2 ▸ pow_pos h0 2]
      rcases mul_self_eq_one_iff.1 (by linarith [sq r] : r * r = 1) with e | e <;>
        linarith [hr1.2]
  refine ⟨{
    toFun := fun z => ⟨⟨z.1.re / (1 - |z.1.re|),
      (s z.1.re - z.1.im) / (s z.1.re + z.1.im)⟩,
      div_nonneg (sub_nonneg.2 (him z).1) (him z).2.le⟩
    invFun := fun w => ⟨_, hback w.1 w.2⟩
    left_inv := fun z => Subtype.ext ?_
    right_inv := fun w => Subtype.ext ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun z => ?_⟩
  · have h1 : 0 < 1 - |z.1.re| := by linarith [hre z]
    have key : z.1.re / (1 - |z.1.re|) / (1 + |z.1.re / (1 - |z.1.re|)|) = z.1.re := by
      rw [abs_div, abs_of_pos h1]
      field_simp
      ring
    have h0 := (hs _ (hre z)).1
    have h3 := (him z).2
    refine Complex.ext key ?_
    show s _ * _ = z.1.im
    rw [key]
    field_simp
    ring_nf
    field_simp
  · have h0 := (hs _ (hab w.1.re)).1
    have h2 : (0 : ℝ) < 1 + |w.1.re| := by positivity
    have h4 : 0 < 1 + w.1.im := by linarith [show 0 ≤ w.1.im from w.2]
    refine Complex.ext ?_ ?_
    · show w.1.re / (1 + |w.1.re|) / (1 - |w.1.re / (1 + |w.1.re|)|) = w.1.re
      rw [abs_div, abs_of_pos h2]
      field_simp
      ring
    · show (s _ - s _ * _) / (s _ + s _ * _) = w.1.im
      field_simp
      ring
  · refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      ((Continuous.div ?_ ?_ fun z => (sub_pos.2 (hre z)).ne').prodMk
        (Continuous.div ?_ ?_ fun z => (him z).2.ne'))) _ <;> fun_prop
  · refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (((Continuous.div ?_ ?_ fun w : ↥{w : ℂ | 0 ≤ w.im} =>
        (by positivity : (1 : ℝ) + |w.1.re| ≠ 0))).prodMk
        (Continuous.mul ?_ (Continuous.div ?_ ?_ fun w => ?_)))) _
    any_goals fun_prop
    · refine Real.continuous_sqrt.comp (continuous_const.sub (Continuous.pow ?_ 2))
      exact Continuous.div (by fun_prop) (by fun_prop) fun w =>
        (by positivity : (1 : ℝ) + |w.1.re| ≠ 0)
    · exact (by linarith [show 0 ≤ w.1.im from w.2] : (0 : ℝ) < 1 + w.1.im).ne'
  · show (s z.1.re - z.1.im) / (s z.1.re + z.1.im) = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left (him z).2.ne', sub_eq_zero]
    have h2 := (hs _ (hre z)).2
    refine ⟨fun h => (pow_eq_one_iff_of_nonneg (norm_nonneg z.1) two_ne_zero).1
      (by rw [hnorm, ← h, h2]; ring), fun h => ?_⟩
    have := hnorm z
    rw [h] at this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show s z.1.re ^ 2 = z.1.im ^ 2 by linarith) with e | e
    · exact e
    · linarith [(him z).2]

/-- The Möbius map of the disc that moves the chord of height `2 t / (1 + t²)` to the axis. -/
def discShift (t : ℝ) (z : ℂ) : ℂ := (z - t * Complex.I) / (1 + t * Complex.I * z)

/-- The denominator of a shift does not vanish on the disc. -/
theorem discShift_den_ne_zero {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + (t : ℂ) * Complex.I * z ≠ 0 := fun h => by
  have h' : (t : ℂ) * Complex.I * z = -1 := by linear_combination h
  have := congrArg norm h'
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    norm_neg, norm_one] at this
  nlinarith [abs_nonneg t]

/-- A shift keeps the disc and its rim, and its sign of height on the rim. -/
theorem discShift_props {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖discShift t z‖ ≤ 1 ∧ (‖discShift t z‖ = 1 ↔ ‖z‖ = 1) ∧
      (‖z‖ = 1 → (0 < (discShift t z).im ↔ 2 * t < z.im * (1 + t ^ 2))) ∧
      discShift (-t) (discShift t z) = z := by
  have hd := discShift_den_ne_zero ht hz
  have hpos : 0 < Complex.normSq (1 + (t : ℂ) * Complex.I * z) := Complex.normSq_pos.2 hd
  have ht1 : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hdiff : Complex.normSq (1 + (t : ℂ) * Complex.I * z) - Complex.normSq (z - t * Complex.I) =
      (1 - t ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsq : ‖discShift t z‖ ^ 2 =
      Complex.normSq (z - t * Complex.I) / Complex.normSq (1 + (t : ℂ) * Complex.I * z) := by
    rw [Complex.sq_norm, discShift, map_div₀]
  have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  refine ⟨?_, ?_, fun h1 => ?_, ?_⟩
  · refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [hsq, div_le_one hpos]
    nlinarith
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hsq, div_eq_one_iff_eq hpos.ne',
      ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
    constructor <;> intro h
    · nlinarith
    · nlinarith
  · have h1' : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, h1, one_pow]
    rw [discShift, Complex.div_im, ← sub_div, div_pos_iff_of_pos_right hpos]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have key : t * (z.re * z.re + z.im * z.im) = t := by rw [h1', mul_one]
    constructor <;> intro h <;> nlinarith
  · have ht2 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast ht1.ne'
    rw [discShift, discShift, Complex.ofReal_neg]
    have hI := Complex.I_sq
    have e1 : (z - t * Complex.I) / (1 + t * Complex.I * z) - -↑t * Complex.I =
        z * (1 - (t : ℂ) ^ 2) / (1 + t * Complex.I * z) := by
      rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
      linear_combination (t : ℂ) ^ 2 * z * hI
    have e2 : 1 + -↑t * Complex.I * ((z - t * Complex.I) / (1 + t * Complex.I * z)) =
        (1 - (t : ℂ) ^ 2) / (1 + t * Complex.I * z) := by
      rw [eq_div_iff hd, add_mul, one_mul, mul_assoc (-↑t * Complex.I), div_mul_cancel₀ _ hd]
      linear_combination (t : ℂ) ^ 2 * hI
    rw [e1, e2, div_div_div_cancel_right₀ hd, mul_div_assoc, div_self ht2, mul_one]

/-- An embedded arc of the circle is cut off by a chord. -/
theorem exists_chord_of_arc {β : I → ℂ} (hβ : IsEmbedding β) (hs : ∀ t, ‖β t‖ = 1) :
    ∃ (m : Circle) (c : ℝ), |c| < 1 ∧
      β '' Ioo 0 1 = {z | ‖z‖ = 1 ∧ c < (z * conj (m : ℂ)).im} := by
  let γ : C(I, Circle) := ⟨fun t => ⟨β t, mem_sphere_zero_iff_norm.2 (hs t)⟩,
    hβ.continuous.subtype_mk _⟩
  obtain ⟨θ, hθ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ (Complex.arg (γ 0 : ℂ))
    (Circle.exp_arg _).symm
  have hexp : ∀ t, (Circle.exp (θ t) : ℂ) = β t := fun t =>
    congrArg Subtype.val (congrFun hθ t)
  have hinj : Injective θ := fun t u h => hβ.injective (by rw [← hexp, ← hexp, h])
  -- the ends of the lifted arc
  obtain ⟨a, b, hab, hI, hIcc⟩ : ∃ a b : ℝ, a < b ∧ θ '' Ioo 0 1 = Ioo a b ∧
      Icc a b ⊆ range θ := by
    have hne : θ 0 ≠ θ 1 := hinj.ne zero_ne_one
    have hivt := intermediate_value_univ (0 : I) 1 θ.continuous
    have hivt' := intermediate_value_univ (1 : I) 0 θ.continuous
    rcases θ.continuous.strictMono_of_inj_boundedOrder' hinj with h | h
    · refine ⟨θ 0, θ 1, h zero_lt_one, Subset.antisymm (image_subset_iff.2 fun t ht =>
        ⟨h ht.1, h ht.2⟩) fun y hy => ?_, hivt⟩
      obtain ⟨t, rfl⟩ := hivt (Ioo_subset_Icc_self hy)
      exact ⟨t, ⟨h.lt_iff_lt.1 hy.1, h.lt_iff_lt.1 hy.2⟩, rfl⟩
    · refine ⟨θ 1, θ 0, h zero_lt_one, Subset.antisymm (image_subset_iff.2 fun t ht =>
        ⟨h ht.2, h ht.1⟩) fun y hy => ?_, hivt'⟩
      obtain ⟨t, rfl⟩ := hivt' (Ioo_subset_Icc_self hy)
      exact ⟨t, ⟨h.lt_iff_gt.1 hy.2, h.lt_iff_gt.1 hy.1⟩, rfl⟩
  have hlen : b - a < 2 * Real.pi := by
    by_contra hge
    obtain ⟨t, ht⟩ := hIcc (left_mem_Icc.2 hab.le)
    obtain ⟨u, hu⟩ := hIcc (⟨by linarith [Real.pi_pos], by linarith⟩ :
      a + 2 * Real.pi ∈ Icc a b)
    have : t = u := hβ.injective (by
      rw [← hexp, ← hexp, ht, hu, Circle.exp_add, Circle.exp_two_pi, mul_one])
    subst this
    linarith [Real.pi_pos]
  set d := (a + b) / 2
  set h := (b - a) / 2 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  have hπ : h < Real.pi := by rw [hh]; linarith
  have key : ∀ φ, ((Circle.exp φ : ℂ) * conj (Circle.exp (d - Real.pi / 2) : ℂ)).im =
      Real.cos (φ - d) := fun φ => by
    rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, ← Circle.coe_mul, ← Circle.exp_add,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, show φ + -(d - Real.pi / 2) =
        φ - d + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  refine ⟨Circle.exp (d - Real.pi / 2), Real.cos h, abs_lt.2 ⟨?_, ?_⟩, ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    rwa [Real.cos_pi] at this
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
    rwa [Real.cos_zero] at this
  refine Subset.antisymm (image_subset_iff.2 fun t ht => ⟨hs t, ?_⟩) ?_
  · have hm : θ t ∈ Ioo a b := hI ▸ mem_image_of_mem θ ht
    rw [← hexp, key, ← Real.cos_abs (θ t - d)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ.le
      (abs_lt.2 ⟨by simp only [d, h]; linarith [hm.1], by simp only [d, h]; linarith [hm.2]⟩)
  · rintro z ⟨hz, hc⟩
    -- the angle of `z` nearest to the middle
    set w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ / Circle.exp d
    set r := Complex.arg (w : ℂ)
    have hr : Circle.exp (d + r) = (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Circle) := by
      rw [Circle.exp_add, Circle.exp_arg]
      exact mul_div_cancel _ _
    rw [show z = (Circle.exp (d + r) : ℂ) by rw [hr], key, add_sub_cancel_left] at hc
    have hlt : |r| < h := not_le.1 fun hle => hc.not_ge (by
      rw [← Real.cos_abs r]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (Complex.abs_arg_le_pi _) hle)
    obtain ⟨t, ht, hθt⟩ : d + r ∈ θ '' Ioo 0 1 := by
      rw [hI]
      have := abs_lt.1 hlt
      constructor <;> simp only [d, h] at this ⊢ <;> linarith
    exact ⟨t, ht, by rw [← hexp, hθt, hr]⟩

/-- **The open disc with an open arc of the rim is a closed half-plane**, the arc going to the
line. -/
theorem exists_homeomorph_halfPlane_of_arc {β : I → ℂ} (hβ : IsEmbedding β)
    (hs : ∀ t, ‖β t‖ = 1) :
    ∃ ψ : ↥(ball (0 : ℂ) 1 ∪ β '' Ioo 0 1) ≃ₜ ↥{w : ℂ | 0 ≤ w.im},
      ∀ z, (ψ z).1.im = 0 ↔ z.1 ∈ β '' Ioo 0 1 := by
  obtain ⟨m, c, hc, harc⟩ := exists_chord_of_arc hβ hs
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
  set r := √(1 - c ^ 2)
  have hr : r ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc2.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hc2
  set t := c / (1 + r) with ht_def
  have ht : |t| < 1 := by
    rw [ht_def, abs_div, abs_of_pos (by linarith : 0 < 1 + r), div_lt_one (by linarith)]
    linarith
  have htc : c * (1 + t ^ 2) = 2 * t := by
    rw [ht_def]
    field_simp
    linear_combination c * hr
  set S := ball (0 : ℂ) 1 ∪ β '' Ioo 0 1
  set D := {z : ℂ | ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → 0 < z.im)}
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_halfPlane
  have hm : (m : ℂ) * conj (m : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hrot : ∀ z : ℂ, ‖z * conj (m : ℂ)‖ = ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
  have hSle : ∀ z ∈ S, ‖z‖ ≤ 1 := by
    rintro z (hz | hz)
    · exact (mem_ball_zero_iff.1 hz).le
    · rw [harc] at hz; exact hz.1.le
  have hSiff : ∀ z, ‖z‖ ≤ 1 → (z ∈ S ↔ discShift t (z * conj (m : ℂ)) ∈ D) := by
    intro z hz
    have hz' : ‖z * conj (m : ℂ)‖ ≤ 1 := (hrot z).trans_le hz
    obtain ⟨h1, h2, h3, -⟩ := discShift_props ht hz'
    rw [hrot] at h2 h3
    simp only [S, D, harc, mem_union, mem_ball_zero_iff, mem_ofPred_eq, h1, true_and, h2]
    rcases hz.lt_or_eq with hlt | he
    · simp [hlt, hlt.ne]
    · simp only [he, lt_irrefl, false_or, true_and, true_implies, h3 he, ← htc]
      exact (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)).symm
  have ht' : |-t| < 1 := by rwa [abs_neg]
  have hback : ∀ w : D, ‖discShift (-t) w * (m : ℂ)‖ ≤ 1 ∧
      discShift (-t) w * (m : ℂ) * conj (m : ℂ) = discShift (-t) w ∧
      discShift t (discShift (-t) w) = w := fun w => by
    obtain ⟨h1, -, -, h4⟩ := discShift_props ht' w.2.1
    rw [neg_neg] at h4
    exact ⟨by rwa [norm_mul, Circle.norm_coe, mul_one], by rw [mul_assoc, hm, mul_one], h4⟩
  let A : ↥S ≃ₜ ↥D :=
    { toFun := fun z => ⟨_, (hSiff z (hSle z z.2)).1 z.2⟩
      invFun := fun w => ⟨discShift (-t) w * (m : ℂ), (hSiff _ (hback w).1).2 (by
        rw [(hback w).2.1, (hback w).2.2]; exact w.2)⟩
      left_inv := fun z => Subtype.ext (by
        show discShift (-t) (discShift t (z.1 * conj (m : ℂ))) * (m : ℂ) = z.1
        rw [(discShift_props ht ((hrot _).trans_le (hSle z z.2))).2.2.2, mul_assoc,
          mul_comm (conj _), hm, mul_one])
      right_inv := fun w => Subtype.ext (by
        show discShift t (discShift (-t) w * (m : ℂ) * conj (m : ℂ)) = w
        rw [(hback w).2.1, (hback w).2.2])
      continuous_toFun := Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop)
        fun z : ↥S => discShift_den_ne_zero ht ((hrot _).trans_le (hSle z z.2))) _
      continuous_invFun := Continuous.subtype_mk ((Continuous.div (by fun_prop) (by fun_prop)
        fun w : ↥D => discShift_den_ne_zero ht' w.2.1).mul continuous_const) _ }
  refine ⟨A.trans ψ, fun z => ?_⟩
  rw [Homeomorph.trans_apply]
  refine (hψ _).trans ?_
  refine (discShift_props ht ((hrot _).trans_le (hSle z z.2))).2.1.trans ?_
  rw [hrot]
  constructor
  · intro h
    rcases z.2 with hz | hz
    · exact absurd h (mem_ball_zero_iff.1 hz).ne
    · exact hz
  · rintro ⟨u, -, hu⟩
    exact hu ▸ hs u

/-- **Two closed half-planes that meet in their lines make a plane.** -/
theorem nonempty_homeomorph_plane_of_halfPlanes {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hU : A ∪ B = univ)
    (a : ↥A ≃ₜ ↥{w : ℂ | 0 ≤ w.im}) (b : ↥B ≃ₜ ↥{w : ℂ | 0 ≤ w.im})
    (ha : ∀ x, (a x).1.im = 0 ↔ x.1 ∈ B) (hb : ∀ x, (b x).1.im = 0 ↔ x.1 ∈ A) :
    Nonempty (X ≃ₜ ℂ) := by
  classical
  -- the gluing of the lines
  let a₀ : ℝ → X := fun r => (a.symm ⟨(r : ℂ), by simp⟩).1
  let b₀ : ℝ → X := fun r => (b.symm ⟨(r : ℂ), by simp⟩).1
  have haB : ∀ r, a₀ r ∈ B := fun r => (ha _).1 (by simp)
  have hbA : ∀ r, b₀ r ∈ A := fun r => (hb _).1 (by simp)
  let τ : ℝ → ℝ := fun r => (b ⟨a₀ r, haB r⟩).1.re
  let ρ : ℝ → ℝ := fun r => (a ⟨b₀ r, hbA r⟩).1.re
  have hτ : Continuous τ := Complex.continuous_re.comp (continuous_subtype_val.comp
    (b.continuous.comp ((continuous_subtype_val.comp (a.symm.continuous.comp
      (Complex.continuous_ofReal.subtype_mk _))).subtype_mk _)))
  have hρ : Continuous ρ := Complex.continuous_re.comp (continuous_subtype_val.comp
    (a.continuous.comp ((continuous_subtype_val.comp (b.symm.continuous.comp
      (Complex.continuous_ofReal.subtype_mk _))).subtype_mk _)))
  have hline : ∀ x (hx : x ∈ A) (hx' : x ∈ B),
      a₀ (a ⟨x, hx⟩).1.re = x ∧ b₀ (b ⟨x, hx'⟩).1.re = x := fun x hx hx' => by
    constructor
    · have e : (⟨((a ⟨x, hx⟩).1.re : ℂ), by simp⟩ : ↥{w : ℂ | 0 ≤ w.im}) = a ⟨x, hx⟩ :=
        Subtype.ext (Complex.ext (by simp) (by simpa using ((ha ⟨x, hx⟩).2 hx').symm))
      simp only [a₀, e, Homeomorph.symm_apply_apply]
    · have e : (⟨((b ⟨x, hx'⟩).1.re : ℂ), by simp⟩ : ↥{w : ℂ | 0 ≤ w.im}) = b ⟨x, hx'⟩ :=
        Subtype.ext (Complex.ext (by simp) (by simpa using ((hb ⟨x, hx'⟩).2 hx).symm))
      simp only [b₀, e, Homeomorph.symm_apply_apply]
  have hτρ : ∀ r, τ (ρ r) = r := fun r => by
    have h : a₀ (ρ r) = b₀ r := (hline _ (hbA r) (b.symm _).2).1
    simp only [τ, h]
    simp [b₀]
  have hρτ : ∀ r, ρ (τ r) = r := fun r => by
    have h : b₀ (τ r) = a₀ r := (hline _ (a.symm _).2 (haB r)).2
    simp only [ρ, h]
    simp [a₀]
  -- the plane map on the two pieces
  let g₂ : ↥B → ℂ := fun x => ⟨ρ (b x).1.re, -(b x).1.im⟩
  let F : X → ℂ := fun x => if h : x ∈ A then (a ⟨x, h⟩).1
    else g₂ ⟨x, (hU.symm ▸ mem_univ x).resolve_left h⟩
  have hFA : ∀ x : ↥A, F x = (a x).1 := fun x => dif_pos x.2
  have hFB : ∀ x : ↥B, F x = g₂ x := fun ⟨x, hx⟩ => by
    by_cases h : x ∈ A
    · rw [show F x = (a ⟨x, h⟩).1 from dif_pos h]
      have h1 := hline x h hx
      refine Complex.ext ?_ (by simp [g₂, (ha ⟨x, h⟩).2 hx, (hb ⟨x, hx⟩).2 h])
      show _ = ρ (b ⟨x, hx⟩).1.re
      simp only [ρ, h1.2]
    · exact dif_neg h
  let G₁ : ↥{w : ℂ | 0 ≤ w.im} → X := fun w => (a.symm w).1
  let G₂ : ↥{w : ℂ | w.im ≤ 0} → X := fun w =>
    (b.symm ⟨⟨τ w.1.re, -w.1.im⟩, (neg_nonneg.2 (show w.1.im ≤ 0 from w.2) : (0 : ℝ) ≤ -w.1.im)⟩).1
  let G : ℂ → X := fun w => if h : 0 ≤ w.im then G₁ ⟨w, h⟩ else G₂ ⟨w, (not_le.1 h).le⟩
  have hGA : ∀ w (h : 0 ≤ w.im), G w = G₁ ⟨w, h⟩ := fun w h => dif_pos h
  have hGB : ∀ w (h : w.im ≤ 0), G w = G₂ ⟨w, h⟩ := fun w h => by
    by_cases h' : 0 ≤ w.im
    · rw [hGA w h']
      have h0 : w.im = 0 := le_antisymm h h'
      have e1 : G₁ ⟨w, h'⟩ = a₀ w.re := by
        simp only [G₁, a₀]
        congr 3
        exact Complex.ext (by simp) (by simp [h0])
      have e2 : G₂ ⟨w, h⟩ = b₀ (τ w.re) := by
        simp only [G₂, b₀]
        congr 3
        exact Complex.ext (by simp) (by simp [h0])
      rw [e1, e2]
      exact ((hline _ (a.symm _).2 (haB _)).2).symm
    · exact dif_neg h'
  have hcA : Continuous fun x : ↥A => F x := by
    rw [funext hFA]; fun_prop
  have hcB : Continuous fun x : ↥B => F x := by
    rw [funext hFB]
    have hb' : Continuous fun x : ↥B => (b x).1 := continuous_subtype_val.comp b.continuous
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((hρ.comp (Complex.continuous_re.comp hb')).prodMk (Complex.continuous_im.comp hb').neg)
  refine ⟨{ toFun := F, invFun := G, left_inv := fun x => ?_, right_inv := fun w => ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · rcases (hU.symm ▸ mem_univ x : x ∈ A ∪ B) with h | h
    · rw [hFA ⟨x, h⟩, hGA _ (a ⟨x, h⟩).2]
      simp [G₁]
    · rw [hFB ⟨x, h⟩, hGB _ (by simpa [g₂] using (show 0 ≤ (b ⟨x, h⟩).1.im from (b ⟨x, h⟩).2))]
      have hn : 0 ≤ -(g₂ ⟨x, h⟩).im := by
        simpa [g₂] using (show 0 ≤ (b ⟨x, h⟩).1.im from (b ⟨x, h⟩).2)
      have e : (⟨⟨τ (g₂ ⟨x, h⟩).re, -(g₂ ⟨x, h⟩).im⟩, hn⟩ : ↥{w : ℂ | 0 ≤ w.im}) = b ⟨x, h⟩ :=
        Subtype.ext (Complex.ext (by simp [g₂, hτρ]) (by simp [g₂]))
      show (b.symm _).1 = x
      rw [e, b.symm_apply_apply]
  · by_cases h : 0 ≤ w.im
    · rw [hGA w h, show G₁ ⟨w, h⟩ = ((a.symm ⟨w, h⟩ : ↥A) : X) from rfl, hFA]
      simp
    · rw [hGB w (not_le.1 h).le]
      refine (hFB (b.symm _)).trans (Complex.ext ?_ ?_) <;> simp [g₂, hρτ]
  · have h1 : ContinuousOn F A := continuousOn_iff_continuous_domRestrict.2 hcA
    have h2 : ContinuousOn F B := continuousOn_iff_continuous_domRestrict.2 hcB
    exact continuousOn_univ.1 (hU ▸ h1.union_of_isClosed h2 hA hB)
  · have h1 : ContinuousOn G {w | 0 ≤ w.im} := continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp a.symm.continuous).congr fun w => (hGA w.1 w.2).symm)
    have h2 : ContinuousOn G {w | w.im ≤ 0} := continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp (b.symm.continuous.comp
        ((Complex.equivRealProdCLM.symm.continuous.comp
          ((hτ.comp (Complex.continuous_re.comp continuous_subtype_val)).prodMk
            (Complex.continuous_im.comp continuous_subtype_val).neg)).subtype_mk _))).congr
        fun w => (hGB w.1 w.2).symm)
    refine continuousOn_univ.1 ((h1.union_of_isClosed h2
      (isClosed_le continuous_const Complex.continuous_im)
      (isClosed_le Complex.continuous_im continuous_const)).mono fun w _ => le_total 0 w.im)

end TopManifold
