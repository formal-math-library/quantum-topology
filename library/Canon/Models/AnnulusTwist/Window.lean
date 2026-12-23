import Canon.Models.AnnulusTwist.Raw
import Canon.Models.AnnulusTwist.Pieces

noncomputable section

namespace AnnulusTwist.Window

open AnnulusTwist
open Set unitInterval Topology

/-- A continuous function of the angle that vanishes for `|θ| > 1` is continuous as a function of
the point of the circle. -/
theorem continuous_comp_arg {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ θ, 1 < |θ| → f θ = 0) :
    Continuous fun z : Circle => f (Complex.arg z) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hre : (z : ℂ).re < 0
  · have hopen : IsOpen {w : Circle | (w : ℂ).re < 0} :=
      isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
    have hev : (fun _ : Circle => (0 : ℝ)) =ᶠ[𝓝 z] fun w : Circle => f (Complex.arg w) := by
      filter_upwards [hopen.mem_nhds hre] with w hw
      have hw' : (w : ℂ).re < 0 := hw
      refine (hz _ ?_).symm
      have h1 : ¬ |Complex.arg w| ≤ Real.pi / 2 := fun h =>
        (not_le.2 hw') (Complex.abs_arg_le_pi_div_two_iff.1 h)
      linarith [Real.pi_gt_three, not_le.1 h1]
    exact continuousAt_const.congr hev
  · have hs : (z : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases (not_lt.1 hre).lt_or_eq with h | h
      · exact Or.inl h
      · right
        intro him
        exact Circle.coe_ne_zero z (Complex.ext (by simp [← h]) (by simp [him]))
    exact hf.continuousAt.comp
      ((Complex.continuousAt_arg hs).comp continuous_subtype_val.continuousAt)

/-- The piecewise-linear map `ρ` is continuous: its three pieces agree at `±1/2`. -/
theorem continuous_rho : Continuous rho := by
  unfold rho
  refine Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro x hx
    rw [hx]
    norm_num
  · intro x hx
    rw [hx]
    norm_num

/-- The displacement `δ` is continuous: `ρ - id` vanishes at `±1`. -/
theorem continuous_delta : Continuous delta := by
  unfold delta
  refine Continuous.if_le (continuous_rho.sub continuous_id) continuous_const continuous_abs
    continuous_const ?_
  intro x hx
  obtain ⟨r1, -, -, r4, -⟩ := pin_rho
  rcases (abs_eq zero_le_one).1 hx with h | h
  · rw [h, r4, sub_self]
  · rw [h, r1, sub_self]

/-- The tent `μ` is continuous. -/
theorem continuous_tent : Continuous tent :=
  continuous_const.mul (continuous_const.max (continuous_const.sub continuous_abs))

/-- The displacement of the angle of a point is continuous on the annulus. -/
theorem continuous_delta_ang : Continuous fun x : F => delta (ang x) :=
  (continuous_comp_arg continuous_delta fun _ h => if_neg (not_le.2 h)).comp continuous_fst

/-- The tent of the angle of a point is continuous on the annulus. -/
theorem continuous_tent_ang : Continuous fun x : F => tent (ang x) :=
  (continuous_comp_arg continuous_tent fun _ h => by
    rw [tent, max_eq_left (by linarith), mul_zero]).comp continuous_fst

theorem continuous_U : AnnulusTwist.owed_continuous_U := by
  have h1 : Continuous fun p : I × F => delta (ang p.2) := continuous_delta_ang.comp continuous_snd
  have hh : Continuous fun p : I × F => ((p.2.2 : Icc (-1 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact Continuous.prodMk ((continuous_fst.comp continuous_snd).mul
    (Circle.exp.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
      (hh.max continuous_const)).mul h1)))
    (continuous_snd.comp continuous_snd)

theorem continuous_V : AnnulusTwist.owed_continuous_V := by
  have h1 : Continuous fun p : I × F => tent (ang p.2) := continuous_tent_ang.comp continuous_snd
  have hh : Continuous fun p : I × F => ((p.2.2 : Icc (-1 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact Continuous.prodMk (continuous_fst.comp continuous_snd) (continuous_projIcc.comp
    (hh.sub (((continuous_subtype_val.comp continuous_fst).mul h1).mul
      (hh.max continuous_const))))

/-- The circle coordinate of a slid point is the exponential of the moved angle. -/
theorem U_fst (s : ℝ) (x : F) :
    (U s x).1 = Circle.exp (ang x + s * max (x.2 : ℝ) 0 * delta (ang x)) := by
  show x.1 * Circle.exp (s * max (x.2 : ℝ) 0 * delta (ang x)) = _
  rw [Circle.exp_add]
  congr 1
  exact (Circle.exp_arg x.1).symm

/-- On the window the moved angle `θ + k δ(θ)`, `0 ≤ k ≤ 1`, stays in `[-1, 1]`. -/
theorem moved_mem {k θ : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hθ : |θ| ≤ 1) :
    -1 ≤ θ + k * delta θ ∧ θ + k * delta θ ≤ 1 := by
  obtain ⟨r1, -, -, r4, r5⟩ := pin_rho
  obtain ⟨a1, a2⟩ := abs_le.1 hθ
  have hm : θ ∈ Icc (-1 : ℝ) 1 := ⟨a1, a2⟩
  have l : rho (-1) ≤ rho θ := r5.monotoneOn ⟨le_rfl, by norm_num⟩ hm a1
  have u : rho θ ≤ rho 1 := r5.monotoneOn hm ⟨by norm_num, le_rfl⟩ a2
  rw [r1] at l
  rw [r4] at u
  rw [delta, if_pos hθ]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hk1) (by linarith : (0 : ℝ) ≤ θ + 1),
      mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ rho θ + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hk1) (by linarith : (0 : ℝ) ≤ 1 - θ),
      mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ 1 - rho θ)]

/-- The moved angle `θ + k δ(θ)`, `0 ≤ k ≤ 1`, stays in `(-π, π]` when `θ` does. -/
theorem moved_bounds {k θ : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (h1 : -Real.pi < θ)
    (h2 : θ ≤ Real.pi) : -Real.pi < θ + k * delta θ ∧ θ + k * delta θ ≤ Real.pi := by
  by_cases hθ : |θ| ≤ 1
  · obtain ⟨m1, m2⟩ := moved_mem hk0 hk1 hθ
    constructor <;> linarith [Real.pi_gt_three]
  · rw [delta, if_neg hθ, mul_zero, add_zero]
    exact ⟨h1, h2⟩

/-- The moved angle `θ ↦ θ + k δ(θ)`, `0 ≤ k ≤ 1`, is injective: strictly increasing on the
window, the identity off it, and the window is kept. -/
theorem moved_injective {k a b : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (h : a + k * delta a = b + k * delta b) : a = b := by
  obtain ⟨-, -, -, -, r5⟩ := pin_rho
  by_cases ha : |a| ≤ 1 <;> by_cases hb : |b| ≤ 1
  · obtain ⟨ma1, mb1⟩ := moved_mem hk0 hk1 ha
    rw [delta, if_pos ha, delta, if_pos hb] at h
    have hma : a ∈ Icc (-1 : ℝ) 1 := ⟨(abs_le.1 ha).1, (abs_le.1 ha).2⟩
    have hmb : b ∈ Icc (-1 : ℝ) 1 := ⟨(abs_le.1 hb).1, (abs_le.1 hb).2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hab
    · have hr := r5 hma hmb hab
      rcases le_total k (1 / 2) with hk | hk
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - k) (by linarith : (0 : ℝ) ≤ b - a),
          mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ rho b - rho a)]
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - 1 / 2)
            (by linarith : (0 : ℝ) ≤ rho b - rho a),
          mul_nonneg (sub_nonneg.2 hk1) (by linarith : (0 : ℝ) ≤ b - a)]
    · have hr := r5 hmb hma hab
      rcases le_total k (1 / 2) with hk | hk
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - k) (by linarith : (0 : ℝ) ≤ a - b),
          mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ rho a - rho b)]
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - 1 / 2)
            (by linarith : (0 : ℝ) ≤ rho a - rho b),
          mul_nonneg (sub_nonneg.2 hk1) (by linarith : (0 : ℝ) ≤ a - b)]
  · obtain ⟨m1, m2⟩ := moved_mem hk0 hk1 ha
    rw [show delta b = 0 from if_neg hb, mul_zero, add_zero] at h
    exact (hb (abs_le.2 ⟨by linarith, by linarith⟩)).elim
  · obtain ⟨m1, m2⟩ := moved_mem hk0 hk1 hb
    rw [show delta a = 0 from if_neg ha, mul_zero, add_zero] at h
    exact (ha (abs_le.2 ⟨by linarith, by linarith⟩)).elim
  · rw [show delta a = 0 from if_neg ha, show delta b = 0 from if_neg hb] at h
    simpa using h

/-- The angle of a slid point is the moved angle, for `0 ≤ s h⁺ ≤ 1`. -/
theorem ang_U {s : ℝ} (x : F) (hk0 : 0 ≤ s * max (x.2 : ℝ) 0) (hk1 : s * max (x.2 : ℝ) 0 ≤ 1) :
    ang (U s x) = ang x + s * max (x.2 : ℝ) 0 * delta (ang x) := by
  have e : ang (U s x) = ang (pt (ang x + s * max (x.2 : ℝ) 0 * delta (ang x)) 0) :=
    congrArg (fun z : Circle => Complex.arg (z : ℂ)) (U_fst s x)
  obtain ⟨b1, b2⟩ := moved_bounds (θ := ang x) hk0 hk1 (Complex.neg_pi_lt_arg (x.1 : ℂ))
    (Complex.arg_le_pi (x.1 : ℂ))
  rw [e, ang_pt b1 b2]

theorem injective_U : AnnulusTwist.owed_injective_U := by
  intro s x y hxy
  have h2 := congrArg Prod.snd hxy
  change x.2 = y.2 at h2
  have hk0 : 0 ≤ (s : ℝ) * max (x.2 : ℝ) 0 := mul_nonneg s.2.1 (le_max_right _ _)
  have hk1 : (s : ℝ) * max (x.2 : ℝ) 0 ≤ 1 := by
    have hm0 : 0 ≤ max (x.2 : ℝ) 0 := le_max_right _ _
    have hm1 : max (x.2 : ℝ) 0 ≤ 1 := max_le x.2.2.2 zero_le_one
    nlinarith [s.2.1, s.2.2]
  have hx := ang_U x hk0 hk1
  have hy := ang_U (s := s) y (by rw [← h2]; exact hk0) (by rw [← h2]; exact hk1)
  have ha : ang x = ang y := by
    refine moved_injective hk0 hk1 ?_
    rw [← hx, hxy, hy, h2]
  refine Prod.ext ?_ h2
  calc x.1 = Circle.exp (ang x) := (Circle.exp_arg x.1).symm
    _ = Circle.exp (ang y) := by rw [ha]
    _ = y.1 := Circle.exp_arg y.1

/-- The angle of a point of the square is `2 s - 1`. -/
theorem ang_Dfun (p : I × I) : ang (Dfun p) = 2 * (p.1 : ℝ) - 1 :=
  ang_pt (by linarith [p.1.2.1, Real.pi_gt_three]) (by linarith [p.1.2.2, Real.pi_gt_three])

/-- The height of a point of the square is `t`. -/
theorem hgt_Dfun (p : I × I) : ((Dfun p).2 : ℝ) = p.2 :=
  coe_hgt (by linarith [p.2.2.1]) p.2.2.2

/-- The open set of the annulus with `re z > 0`, `|arg z| < 1` and positive height. -/
def window : Set F :=
  {x : F | 0 < (x.1 : ℂ).re} ∩ (fun x : F => Complex.arg (x.1 : ℂ)) ⁻¹' Ioo (-1) 1 ∩
    {x : F | 0 < (x.2 : ℝ)}

/-- The set `window` is open. -/
theorem isOpen_window : IsOpen window := by
  have hc : Continuous fun x : F => (x.1 : ℂ) := continuous_subtype_val.comp continuous_fst
  have hs : IsOpen {x : F | 0 < (x.1 : ℂ).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hc)
  have hcont : ContinuousOn (fun x : F => Complex.arg (x.1 : ℂ)) {x : F | 0 < (x.1 : ℂ).re} :=
    fun x hx => (ContinuousAt.comp (g := Complex.arg) (f := fun x : F => (x.1 : ℂ))
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hx)))
      hc.continuousAt).continuousWithinAt
  exact (hcont.isOpen_inter_preimage hs isOpen_Ioo).inter
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))

/-- The set `window` lies in the range of the square. -/
theorem window_subset : window ⊆ range Dfun := by
  rintro x ⟨⟨-, hθ⟩, hh⟩
  obtain ⟨l, u⟩ := hθ
  have hh' : (0 : ℝ) < x.2 := hh
  refine ⟨(⟨(ang x + 1) / 2, by change -1 < ang x at l; linarith,
    by change ang x < 1 at u; linarith⟩, ⟨x.2, hh'.le, x.2.2.2⟩), Prod.ext ?_ ?_⟩
  · simp only [Dfun, pt]
    rw [show 2 * ((ang x + 1) / 2) - 1 = ang x by ring]
    exact Circle.exp_arg x.1
  · exact hgt_coe x.2

/-- Every point of the edge lies in `window`. -/
theorem aEdge_mem_window (t : I) : aEdge t ∈ window := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change 0 < ((Circle.exp ((t : ℝ) - 1 / 2) : Circle) : ℂ).re
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  · change ang (pt ((t : ℝ) - 1 / 2) 1) ∈ Ioo (-1) 1
    rw [ang_pt (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
    constructor <;> linarith
  · change (0 : ℝ) < (hgt 1 : ℝ)
    rw [coe_hgt (by norm_num) le_rfl]
    norm_num

theorem D_holds : AnnulusTwist.owed_D := by
  refine ⟨?_, ?_, ?_⟩
  · exact Continuous.prodMk (Circle.exp.continuous.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const))
      (continuous_projIcc.comp (continuous_subtype_val.comp continuous_snd))
  · intro p q hpq
    have hθ := congrArg ang hpq
    rw [ang_Dfun, ang_Dfun] at hθ
    have hh := congrArg (fun x : F => (x.2 : ℝ)) hpq
    simp only [hgt_Dfun] at hh
    exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext hh)
  · rintro _ ⟨t, rfl⟩
    exact mem_interior.2 ⟨window, window_subset, isOpen_window, aEdge_mem_window t⟩

end AnnulusTwist.Window
