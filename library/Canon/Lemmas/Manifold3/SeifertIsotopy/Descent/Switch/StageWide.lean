/-
The middle level of the height on Seifert blocks, stretched along the rays of `1 - s²`.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Discs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Profiles
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Support
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideChart
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideModel

/-!
# The wide middle level

Over each value of the fibre coordinate the middle level is a graph over the directions of
`1 - s²`, within distance `1/4` of the figure eight. An isotopy along these rays carries it to
the graph of a function of the fibre coordinate alone, a clamped multiple of the cosine that
reaches the sizes `exp (± 5/2)`. Where the direction is `1` the figure eight has its double
point, which has to stay: there the push is linear about it.

## Main definitions

* `Manifold3.SeifertBlocks.wideRadius`: the new graph.

## Main results

* `Manifold3.SeifertBlocks.exists_stage_wide`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric unitInterval
open scoped Manifold ContDiff Real ComplexConjugate
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertIsotopy.IsSaddleProfile

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)

/-- The radius of the surface as a function on the torus. -/
def dirRadius (c w : Circle) : ℝ :=
  hg.radius c (Complex.arg (w : ℂ))

/-- The profile at the point of the surface over a point of the torus. -/
def dirProfile (c w : Circle) : ℝ :=
  g (1 - (Real.exp (hg.dirRadius c w) : ℂ) * (w : ℂ))

theorem dirRadius_eq (c w : Circle) :
    hg.dirRadius c w = (c : ℂ).re * hg.dirProfile c w := by
  have h := (hg.radius_spec c (Complex.arg (w : ℂ))).2
  have e : Complex.exp ((Complex.arg (w : ℂ) : ℂ) * Complex.I) = (w : ℂ) := by
    have := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  rw [dirRadius, dirProfile]
  rw [Complex.exp_add, e, ← Complex.ofReal_exp] at h
  exact h

theorem radius_congr (c : Circle) {θ θ' : ℝ} (h : Circle.exp θ = Circle.exp θ') :
    hg.radius c θ = hg.radius c θ' := by
  have h1 := hg.radius_spec c θ
  have h2 := hg.radius_spec c θ'
  refine (hg.radial_strictMono c θ).injOn ⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩
    ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩ ?_
  have e : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ' : ℂ) * Complex.I) :=
    congrArg Subtype.val h
  show _ - _ = hg.radius c θ' - (c : ℂ).re * g (1 - Complex.exp (_ + _))
  rw [Complex.exp_add (hg.radius c θ' : ℂ), e, ← Complex.exp_add, ← h1.2, ← h2.2]
  simp

theorem continuous_dirRadius : Continuous fun x : Circle × Circle => hg.dirRadius x.1 x.2 := by
  have h : Continuous fun x : ℝ × Circle => hg.radius x.2 x.1 :=
    hg.continuous_radius.comp (f := fun x : ℝ × Circle => (x.2, x.1)) (by fun_prop)
  exact (continuous_periodic_comp_arg h fun θ θ' c hθ => hg.radius_congr c hθ).comp
    (f := fun x : Circle × Circle => (x.2, x.1)) (by fun_prop)

theorem continuous_dirProfile : Continuous fun x : Circle × Circle => hg.dirProfile x.1 x.2 :=
  hg.continuous.comp (continuous_const.sub ((Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp hg.continuous_dirRadius)).mul
      (continuous_subtype_val.comp continuous_snd)))

/-- Near the direction `1` the profile on the surface is positive. -/
theorem exists_dirProfile_ge :
    ∃ δ > (0 : ℝ), ∃ m ∈ Ioc (0 : ℝ) (1 / 4),
      ∀ c w : Circle, ‖(w : ℂ) - 1‖ < δ → m ≤ hg.dirProfile c w := by
  have hone : ∀ c : Circle, 0 < hg.dirProfile c 1 := fun c => by
    refine lt_of_le_of_ne (hg.nonneg _) fun h => ?_
    have h0 := hg.dirRadius_eq c 1
    rw [← h, mul_zero] at h0
    rw [dirProfile, h0] at h
    exact hg.pos.ne' (by simpa using h.symm)
  obtain ⟨U, V, -, hV, hU, h1V, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (1 : Circle)))
    (isOpen_lt continuous_const hg.continuous_dirProfile)
    (fun x hx => by rw [mem_singleton_iff.1 hx.2 |> fun e => show x = (x.1, 1) from Prod.ext rfl e]
                    exact hone x.1)
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > (0 : ℝ), ∀ w : Circle, ‖(w : ℂ) - 1‖ < δ → w ∈ V := by
    obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hW 1 (by
      have : (1 : Circle) ∈ Subtype.val ⁻¹' W := hWV.symm ▸ h1V rfl
      exact this)
    exact ⟨δ, hδ, fun w hw => hWV ▸ hb (by simpa [dist_eq_norm] using hw)⟩
  set S : Set (Circle × Circle) := {x | ‖(x.2 : ℂ) - 1‖ ≤ δ / 2}
  have hS : IsCompact S := (isClosed_le (by fun_prop) continuous_const).isCompact
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn ⟨(1, 1), by simp [S]; linarith⟩
    hg.continuous_dirProfile.continuousOn
  refine ⟨δ / 2, half_pos hδ, hg.dirProfile x.1 x.2, ⟨?_, hg.le _⟩, fun c w hw => ?_⟩
  · exact hUV ⟨hU (mem_univ _), hball _ (lt_of_le_of_lt hx (half_lt_self hδ))⟩
  · exact hmin (show ((c, w) : Circle × Circle) ∈ S from hw.le)

end Manifold3.SeifertIsotopy.IsSaddleProfile

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

/-- The wide graph: the cosine, clamped at `± 1/√2` and scaled to `± 5/2`. -/
def wideRadius (φ : ℝ) : ℝ :=
  5 / 2 * max (-1) (min 1 (√2 * Real.cos φ))

theorem abs_wideRadius_le (φ : ℝ) : |wideRadius φ| ≤ 5 / 2 := by
  rw [wideRadius, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  exact mul_le_of_le_one_right (by norm_num)
    (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)

/-- The scale of the linear push at the double point. -/
def saddleScale (φ : ℝ) : ℝ :=
  5 / 2 * (√2 / max 1 (√2 * |Real.cos φ|))

theorem saddleScale_mem (φ : ℝ) : saddleScale φ ∈ Ioo (0 : ℝ) 4 := by
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  refine ⟨by rw [saddleScale]; positivity, ?_⟩
  have : √2 / max 1 (√2 * |Real.cos φ|) ≤ √2 :=
    div_le_self h0.le (le_max_left _ _)
  rw [saddleScale]
  linarith

theorem saddleScale_mul_cos (φ : ℝ) : saddleScale φ * Real.cos φ = wideRadius φ := by
  rw [saddleScale, wideRadius, mul_assoc]
  congr 1
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  set x := √2 * Real.cos φ with hx
  have hax : √2 * |Real.cos φ| = |x| := by rw [hx, abs_mul, abs_of_pos h0]
  rw [hax, div_mul_eq_mul_div, ← hx]
  rcases le_or_gt |x| 1 with h | h
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [max_eq_left h, min_eq_right h2, max_eq_right h1, div_one]
  rw [max_eq_right h.le]
  rcases lt_or_ge x 0 with h' | h'
  · rw [abs_of_neg h'] at h ⊢
    rw [min_eq_right (by linarith), max_eq_left (by linarith), div_neg, div_self h'.ne]
  · rw [abs_of_nonneg h'] at h ⊢
    rw [min_eq_left h.le, max_eq_right (by norm_num), div_self (by linarith)]

theorem continuous_wideRadius : Continuous wideRadius := by
  unfold wideRadius
  fun_prop

theorem continuous_saddleScale : Continuous saddleScale :=
  continuous_const.mul (continuous_const.div (by fun_prop) fun φ =>
    (zero_lt_one.trans_le (le_max_left _ _)).ne')

/-- Where a scaled root stays off the cut. -/
theorem ratio_mem_slitPlane {k : ℝ} {s : ℂ} (hk : 0 < k) (hs : s ≠ 0)
    (h : ∀ r : ℝ, 0 < r → 1 - s ^ 2 = r → (r < 1 → k * r < 1) ∧ (1 < r → 1 < k * r)) :
    (k : ℂ) + (1 - k) / s ^ 2 ∈ Complex.slitPlane := by
  set u := (k : ℂ) + (1 - k) / s ^ 2 with hu
  have hmul : u * s ^ 2 = 1 - k * (1 - s ^ 2) := by
    rw [hu]
    field_simp
    ring
  refine Complex.mem_slitPlane_iff.2 ?_
  by_contra hne
  rw [not_or, not_lt, not_not] at hne
  obtain ⟨hre, him⟩ := hne
  have hreal : u = (u.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hreal] at hmul
  have hne1 : (u.re : ℂ) - k ≠ 0 ∨ k = 1 := by
    by_cases h0 : (u.re : ℂ) - k = 0
    · right
      have : (1 : ℂ) - k = 0 := by linear_combination (s ^ 2) * h0 - hmul
      exact_mod_cast (sub_eq_zero.1 this).symm
    · exact Or.inl h0
  rcases hne1 with hne1 | rfl
  · have hne1' : u.re - k ≠ 0 := fun e => hne1 (by rw [← Complex.ofReal_sub, e]; simp)
    set r : ℝ := (u.re - 1) / (u.re - k) with hr
    have hsr : 1 - s ^ 2 = (r : ℂ) := by
      rw [hr]
      push_cast
      field_simp
      linear_combination -hmul
    have hval : u.re * (1 - r) = 1 - k * r := by
      rw [hsr, show s ^ 2 = ((1 - r : ℝ) : ℂ) by push_cast; linear_combination -hsr] at hmul
      exact_mod_cast hmul
    rcases lt_trichotomy r 0 with h0 | h0 | h0
    · nlinarith
    · rw [h0] at hval
      linarith
    · obtain ⟨h1, h2⟩ := h r h0 hsr
      rcases lt_trichotomy r 1 with h3 | h3 | h3
      · nlinarith [h1 h3]
      · rw [h3] at hsr
        exact hs (by simpa using hsr)
      · nlinarith [h2 h3]
  · simp [hu] at hre
    linarith

theorem inPants_of_log_lt {s : ℂ} (hne : 1 - s ^ 2 ≠ 0) (h : Real.log ‖1 - s ^ 2‖ < 4) :
    InPants s := by
  refine mem_coordDomain_iff.2 ⟨hne, not_le.1 fun h4 => ?_⟩
  have hb : ‖1 - s ^ 2‖ < 55 := by
    refine lt_of_lt_of_le ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hne)).1 h) ?_
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4) (by norm_num)
  have h1 := norm_sub_norm_le (Sweep.saddlePoint s) Sweep.hole
  rw [Sweep.norm_hole] at h1
  nlinarith [Sweep.norm_mul_saddlePoint s]

/-- A family of increasing maps of the line over the torus that is the identity far out, keeps
`0` over the direction `1` and ends on the wide graph. -/
theorem exists_wideFamily {g : ℂ → ℝ} (hg : IsSaddleProfile g) :
    ∃ H : I → ℝ → Circle → ℝ → ℝ,
      Continuous (fun x : I × ℝ × Circle × ℝ => H x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      (∀ t φ w, StrictMono (H t φ w)) ∧ (∀ t φ w l, 4 ≤ |l| → H t φ w l = l) ∧
      (∀ φ w l, H 0 φ w l = l) ∧ (∀ t φ, H t φ 1 0 = 0) ∧
      (∀ φ w, H 1 φ w (hg.dirRadius (Circle.exp φ) w) = wideRadius φ) ∧
      ∀ t φ (n : ℤ) w l, H t (φ + n * (2 * π)) w l = H t φ w l := by
  obtain ⟨δ, hδ, m, hm, hprof⟩ := hg.exists_dirProfile_ge
  let ρ : ℝ → Circle → ℝ := fun φ w => hg.dirRadius (Circle.exp φ) w
  let gp : ℝ → Circle → ℝ := fun φ w => max (hg.dirProfile (Circle.exp φ) w) m
  let lam : Circle → ℝ := fun w => max 0 (1 - ‖(w : ℂ) - 1‖ / δ)
  let push₁ : I → ℝ → Circle → ℝ → ℝ := fun t φ w l =>
    centredShift (ρ φ w) ((1 - (t : ℝ)) * ρ φ w + (t : ℝ) * wideRadius φ) 4 l
  let push₂ : I → ℝ → Circle → ℝ → ℝ := fun t φ w l =>
    oddShift (gp φ w) ((1 - (t : ℝ)) * gp φ w + (t : ℝ) * saddleScale φ) 4 l
  let H : I → ℝ → Circle → ℝ → ℝ := fun t φ w l =>
    (1 - lam w) * push₁ t φ w l + lam w * push₂ t φ w l
  have hρ : ∀ φ w, |ρ φ w| < 4 := fun φ w => by
    obtain ⟨h1, h2⟩ := (hg.radius_spec (Circle.exp φ) (Complex.arg (w : ℂ))).1
    exact (abs_le.2 ⟨h1, h2⟩).trans_lt (by norm_num)
  have hgp : ∀ φ w, gp φ w ∈ Ioo (0 : ℝ) 4 := fun φ w =>
    ⟨hm.1.trans_le (le_max_right _ _), (max_le (hg.le _) hm.2).trans_lt (by norm_num)⟩
  have hmix : ∀ (t : I) {x y : ℝ}, |x| < 4 → |y| < 4 → |(1 - (t : ℝ)) * x + (t : ℝ) * y| < 4 := by
    intro t x y hx hy
    have := (convex_Ioo (-4 : ℝ) 4) (abs_lt.1 hx) (abs_lt.1 hy) (sub_nonneg.2 t.2.2) t.2.1
      (by ring)
    exact abs_lt.2 this
  have hmix' : ∀ (t : I) φ w, (1 - (t : ℝ)) * gp φ w + (t : ℝ) * saddleScale φ ∈ Ioo (0 : ℝ) 4 :=
    fun t φ w => (convex_Ioo (0 : ℝ) 4) (hgp φ w) (saddleScale_mem φ) (sub_nonneg.2 t.2.2) t.2.1
      (by ring)
  have hwide : ∀ φ, |wideRadius φ| < 4 := fun φ =>
    (abs_wideRadius_le φ).trans_lt (by norm_num)
  have hlam : ∀ w, lam w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg (norm_nonneg ((w : ℂ) - 1)) hδ.le])⟩
  have hHmono : ∀ t φ w, StrictMono (H t φ w) := by
    intro t φ w x y hxy
    have h1 : push₁ t φ w x < push₁ t φ w y :=
      strictMono_centredShift (hρ φ w) (hmix t (hρ φ w) (hwide φ)) hxy
    have h2 : push₂ t φ w x < push₂ t φ w y :=
      strictMono_oddShift (hgp φ w) (hmix' t φ w) hxy
    obtain ⟨l0, l1⟩ := hlam w
    rcases l0.eq_or_lt with h | h
    · simp [H, ← h, h1]
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (by linarith))
        (mul_lt_mul_of_pos_left h2 h)
  have hHid : ∀ t φ w l, 4 ≤ |l| → H t φ w l = l := fun t φ w l hl => by
    simp only [H, push₁, push₂, centredShift_of_ge (hρ φ w) hl, oddShift_of_ge (hgp φ w) hl]
    ring
  have hH0 : ∀ φ w l, H 0 φ w l = l := fun φ w l => by
    simp [H, push₁, push₂, centredShift_self, oddShift_self]
    ring
  have hHc : Continuous fun x : I × ℝ × Circle × ℝ => H x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    have hp : Continuous fun x : I × ℝ × Circle × ℝ => (x.2.1, x.2.2.1) := by fun_prop
    have hl : Continuous fun x : I × ℝ × Circle × ℝ => lam x.2.2.1 := by
      simp only [lam]
      fun_prop
    have hw : Continuous fun x : I × ℝ × Circle × ℝ => wideRadius x.2.1 :=
      continuous_wideRadius.comp (by fun_prop)
    have hs : Continuous fun x : I × ℝ × Circle × ℝ => saddleScale x.2.1 :=
      continuous_saddleScale.comp (by fun_prop)
    have ht : Continuous fun x : I × ℝ × Circle × ℝ => (x.1 : ℝ) := by fun_prop
    have hs4 : Continuous fun x : I × ℝ × Circle × ℝ => x.2.2.2 := by fun_prop
    have hexp : Continuous fun x : I × ℝ × Circle × ℝ => (Circle.exp x.2.1, x.2.2.1) :=
      (Circle.exp.continuous.comp hp.fst).prodMk hp.snd
    have hρp : Continuous fun x : I × ℝ × Circle × ℝ => ρ x.2.1 x.2.2.1 := by
      exact Continuous.comp (f := fun x : I × ℝ × Circle × ℝ => (Circle.exp x.2.1, x.2.2.1))
        (g := fun y : Circle × Circle => hg.dirRadius y.1 y.2) hg.continuous_dirRadius hexp
    have hgpp : Continuous fun x : I × ℝ × Circle × ℝ => gp x.2.1 x.2.2.1 := by
      exact (Continuous.comp (f := fun x : I × ℝ × Circle × ℝ => (Circle.exp x.2.1, x.2.2.1))
        (g := fun y : Circle × Circle => hg.dirProfile y.1 y.2) hg.continuous_dirProfile hexp).max
          continuous_const
    have hb₁ : Continuous fun x : I × ℝ × Circle × ℝ =>
        (1 - (x.1 : ℝ)) * ρ x.2.1 x.2.2.1 + (x.1 : ℝ) * wideRadius x.2.1 :=
      ((continuous_const.sub ht).mul hρp).add (ht.mul hw)
    have hb₂ : Continuous fun x : I × ℝ × Circle × ℝ =>
        (1 - (x.1 : ℝ)) * gp x.2.1 x.2.2.1 + (x.1 : ℝ) * saddleScale x.2.1 :=
      ((continuous_const.sub ht).mul hgpp).add (ht.mul hs)
    have k₁ := continuous_centredShift hρp hb₁ hs4 (R := 4) fun x => hρ x.2.1 x.2.2.1
    have k₂ := continuous_oddShift hgpp hb₂ hs4 (R := 4) fun x => hgp x.2.1 x.2.2.1
    exact ((continuous_const.sub hl).mul k₁).add (hl.mul k₂)
  have hH1 : ∀ t φ, H t φ 1 0 = 0 := fun t φ => by
    simp [H, lam, push₂, oddShift_zero]
  have hHgraph : ∀ φ w, H 1 φ w (ρ φ w) = wideRadius φ := by
    intro φ w
    rcases (hlam w).1.eq_or_lt with h | h
    · simp [H, ← h, push₁, centredShift_apply (hρ φ w)]
    · have hclose : ‖(w : ℂ) - 1‖ < δ := by
        by_contra hc
        rw [not_lt, ← one_le_div hδ] at hc
        exact h.ne' (max_eq_left (by linarith))
      have hpr := hprof (Circle.exp φ) w hclose
      have e : gp φ w = hg.dirProfile (Circle.exp φ) w := max_eq_left hpr
      have he : (Circle.exp φ : ℂ).re = Real.cos φ := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have hρe : ρ φ w = Real.cos φ * gp φ w := by
        rw [e, ← he]
        exact hg.dirRadius_eq _ _
      have h2 : push₂ 1 φ w (ρ φ w) = wideRadius φ := by
        simp only [push₂, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
        rw [oddShift_of_abs_le (hgp φ w) (by
          rw [hρe, abs_mul, abs_of_pos (hgp φ w).1]
          exact mul_le_of_le_one_left (hgp φ w).1.le (Real.abs_cos_le_one _)), hρe,
          ← saddleScale_mul_cos]
        field_simp [(hgp φ w).1.ne']
      simp only [H, h2, push₁, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul,
        centredShift_apply (hρ φ w)]
      ring
  refine ⟨H, hHc, hHmono, hHid, hH0, hH1, hHgraph, fun t φ n w l => ?_⟩
  have he : Circle.exp (φ + n * (2 * π)) = Circle.exp φ := Circle.exp_eq_exp.2 ⟨n, rfl⟩
  simp [H, push₁, push₂, ρ, gp, he, wideRadius, saddleScale, Real.cos_add_int_mul_two_pi]

/-- A family of maps of the line over the torus, increasing and fixed far out, lifts to the
coordinate `s` about the saddle along the rays of `1 - s²`, next to `s`. -/
theorem exists_rootFamily {H : I → ℝ → Circle → ℝ → ℝ}
    (hHc : Continuous fun x : I × ℝ × Circle × ℝ => H x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hHmono : ∀ t φ w, StrictMono (H t φ w)) (hHid : ∀ t φ w l, 4 ≤ |l| → H t φ w l = l)
    (hH1 : ∀ t φ, H t φ 1 0 = 0) :
    ∃ S : I → ℝ → ℂ → ℂ,
      (∀ t φ s, InPants s → ContinuousAt (fun x : I × ℝ × ℂ => S x.1 x.2.1 x.2.2) (t, φ, s)) ∧
      (∀ t φ, BijOn (S t φ) {s | InPants s} {s | InPants s}) ∧
      (∀ t φ s, InPants s → (∃ μ : ℝ, 0 < μ ∧ 1 - S t φ s ^ 2 = (μ : ℂ) * (1 - s ^ 2)) ∧
        (s ≠ 0 → 0 < (S t φ s * conj s).re) ∧
        Real.log ‖1 - S t φ s ^ 2‖ = H t φ (dir (1 - s ^ 2)) (Real.log ‖1 - s ^ 2‖)) ∧
      (∀ t φ s, H t φ (dir (1 - s ^ 2)) (Real.log ‖1 - s ^ 2‖) = Real.log ‖1 - s ^ 2‖ →
        S t φ s = s) ∧
      ∀ t φ φ', (∀ w l, H t φ w l = H t φ' w l) → S t φ = S t φ' := by
  have hHbij : ∀ t φ w, Bijective (H t φ w) := fun t φ w =>
    bijective_of_strictMono_of_eq_id (hHc.comp (f := fun l : ℝ => (t, φ, w, l)) (by fun_prop))
      (hHmono t φ w) (by norm_num) (hHid t φ w)
  let factor : I → ℝ → ℂ → ℝ := fun t φ s =>
    Real.exp (H t φ (dir (1 - s ^ 2)) (Real.log ‖1 - s ^ 2‖) - Real.log ‖1 - s ^ 2‖)
  let S : I → ℝ → ℂ → ℂ := fun t φ s => scaleRoot (factor t φ s) s
  have hfac : ∀ t φ s, 0 < factor t φ s := fun t φ s => Real.exp_pos _
  have hzero : ∀ t φ, factor t φ 0 = 1 := fun t φ => by
    have h : dir (1 : ℂ) = (1 : Circle) := Circle.ext (by rw [Jordan.coe_dir one_ne_zero]; simp)
    simp [factor, h, hH1]
  have hsq : ∀ t φ s, 1 - S t φ s ^ 2 = (factor t φ s : ℂ) * (1 - s ^ 2) := fun t φ s => by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [S, hzero, scaleRoot]
    · exact scaleRoot_sq _ hs
  have hlog : ∀ t φ s, 1 - s ^ 2 ≠ 0 →
      Real.log ‖1 - S t φ s ^ 2‖ = H t φ (dir (1 - s ^ 2)) (Real.log ‖1 - s ^ 2‖) ∧
        dir (1 - S t φ s ^ 2) = dir (1 - s ^ 2) := fun t φ s hs => by
    rw [hsq]
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfac t φ s).le,
        Real.log_mul (hfac t φ s).ne' (norm_ne_zero_iff.2 hs)]
      simp [factor]
    · conv_lhs => rw [← Jordan.norm_mul_dir hs, ← mul_assoc, ← Complex.ofReal_mul]
      exact Jordan.dir_ofReal_mul (mul_pos (hfac t φ s) (norm_pos_iff.2 hs)) _
  have hslit : ∀ t φ s, s ≠ 0 →
      (factor t φ s : ℂ) + (1 - factor t φ s) / s ^ 2 ∈ Complex.slitPlane := fun t φ s hs => by
    refine ratio_mem_slitPlane (hfac t φ s) hs fun r hr h => ?_
    have hd : dir (1 - s ^ 2) = 1 := by
      rw [h, show (r : ℂ) = (r : ℂ) * ((1 : Circle) : ℂ) by simp]
      exact Jordan.dir_ofReal_mul hr _
    have hn : ‖1 - s ^ 2‖ = r := by rw [h, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hk : factor t φ s * r = Real.exp (H t φ 1 (Real.log r)) := by
      simp only [factor, hd, hn]
      rw [Real.exp_sub, Real.exp_log hr]
      field_simp
    rw [hk, Real.exp_lt_one_iff, Real.one_lt_exp_iff, ← hH1 t φ, (hHmono t φ 1).lt_iff_lt,
      (hHmono t φ 1).lt_iff_lt]
    exact ⟨Real.log_neg hr, Real.log_pos⟩
  have hneg : ∀ t φ s, S t φ (-s) = -S t φ s := fun t φ s => by
    simp [S, factor, scaleRoot]
  have hSinj : ∀ t φ s s', InPants s → InPants s' → S t φ s = S t φ s' → s = s' := by
    intro t φ s s' hs hs' h
    have h1 := one_sub_sq_ne_zero hs
    have h1' := one_sub_sq_ne_zero hs'
    obtain ⟨hl, hd⟩ := hlog t φ s h1
    obtain ⟨hl', hd'⟩ := hlog t φ s' h1'
    rw [h] at hl hd
    have hdd : dir (1 - s ^ 2) = dir (1 - s' ^ 2) := hd.symm.trans hd'
    rw [hdd] at hl
    have hll := (hHbij t φ _).1 (hl.symm.trans hl')
    have hv : 1 - s ^ 2 = 1 - s' ^ 2 := by
      rw [← Jordan.norm_mul_dir h1, ← Jordan.norm_mul_dir h1', hdd,
        Real.log_injOn_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h1') hll]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show s ^ 2 = s' ^ 2 by linear_combination -hv) with e | e
    · exact e
    · rw [e, hneg] at h
      have h0 : S t φ s' = 0 := by linear_combination -h / 2
      rcases eq_or_ne s' 0 with h2 | h2
      · rw [e, h2, neg_zero]
      · refine absurd h0 (mul_ne_zero h2 fun hh => ?_)
        exact (halfPower_re_pos (hslit t φ s' h2)).ne' (by rw [hh]; rfl)
  have hfix : ∀ t φ s, 4 ≤ |Real.log ‖1 - s ^ 2‖| → S t φ s = s := fun t φ s h => by
    simp [S, factor, hHid t φ _ _ h, scaleRoot_one]
  have hmem : ∀ t φ s, InPants s → InPants (S t φ s) := by
    intro t φ s hs
    have h1 := one_sub_sq_ne_zero hs
    rcases le_or_gt 4 |Real.log ‖1 - s ^ 2‖| with h | h
    · rwa [hfix t φ s h]
    refine inPants_of_log_lt (by rw [hsq]; exact mul_ne_zero (by simp [(hfac t φ s).ne']) h1) ?_
    rw [(hlog t φ s h1).1, ← hHid t φ (dir (1 - s ^ 2)) 4 (le_abs_self _)]
    exact hHmono t φ _ ((le_abs_self _).trans_lt h)
  have hsurj : ∀ t φ s', InPants s' → ∃ s, InPants s ∧ S t φ s = s' := by
    intro t φ s' hs'
    have h1' := one_sub_sq_ne_zero hs'
    obtain ⟨l, hl⟩ := (hHbij t φ (dir (1 - s' ^ 2))).2 (Real.log ‖1 - s' ^ 2‖)
    rcases le_or_gt 4 |l| with h | h
    · rw [hHid t φ _ _ h] at hl
      exact ⟨s', hs', hfix t φ s' (hl ▸ h)⟩
    set v : ℂ := (Real.exp l : ℂ) * (dir (1 - s' ^ 2) : ℂ)
    set r := halfPower (1 - v)
    have hv : 1 - r ^ 2 = v := by rw [halfPower_sq, sub_sub_cancel]
    have hvn : ‖1 - r ^ 2‖ = Real.exp l := by
      rw [hv]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos l).le]
    have hne : 1 - r ^ 2 ≠ 0 := norm_pos_iff.1 (hvn ▸ Real.exp_pos l)
    have hd : dir (1 - r ^ 2) = dir (1 - s' ^ 2) := by
      rw [hv]
      exact Jordan.dir_ofReal_mul (Real.exp_pos l) _
    have hr : InPants r := inPants_of_log_lt hne (by
      rw [hvn, Real.log_exp]
      exact (le_abs_self _).trans_lt h)
    obtain ⟨hl1, hd1⟩ := hlog t φ r hne
    rw [hd, hvn, Real.log_exp, hl] at hl1
    have hne' : 1 - S t φ r ^ 2 ≠ 0 := by
      rw [hsq]
      exact mul_ne_zero (by simp [(hfac t φ r).ne']) hne
    have he : 1 - S t φ r ^ 2 = 1 - s' ^ 2 := by
      rw [← Jordan.norm_mul_dir hne', ← Jordan.norm_mul_dir h1', hd1, hd,
        Real.log_injOn_pos (norm_pos_iff.2 hne') (norm_pos_iff.2 h1') hl1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show S t φ r ^ 2 = s' ^ 2 by linear_combination -he)
      with e | e
    · exact ⟨r, hr, e⟩
    · refine ⟨-r, mem_coordDomain_iff.2 ⟨by rwa [neg_sq], ?_⟩, by rw [hneg, e, neg_neg]⟩
      exact (mem_coordDomain_iff.1 (inPants_of_log_lt (s := -r) (by rwa [neg_sq])
        (by rw [neg_sq, hvn, Real.log_exp]; exact (le_abs_self _).trans_lt h))).2
  -- continuity
  have hScont : ∀ t φ s, InPants s →
      ContinuousAt (fun x : I × ℝ × ℂ => S x.1 x.2.1 x.2.2) (t, φ, s) := by
    intro t φ s hs
    have h1 := one_sub_sq_ne_zero hs
    have hv : ContinuousAt (fun x : I × ℝ × ℂ => 1 - x.2.2 ^ 2) (t, φ, s) := by fun_prop
    have hl : ContinuousAt (fun x : I × ℝ × ℂ => Real.log ‖1 - x.2.2 ^ 2‖) (t, φ, s) :=
      ContinuousAt.comp (g := Real.log) (Real.continuousAt_log (norm_ne_zero_iff.2 h1)) hv.norm
    have hd : ContinuousAt (fun x : I × ℝ × ℂ => dir (1 - x.2.2 ^ 2)) (t, φ, s) :=
      ContinuousAt.comp (g := dir)
        (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds h1)) hv
    have hk : ContinuousAt (fun x : I × ℝ × ℂ => factor x.1 x.2.1 x.2.2) (t, φ, s) :=
      Real.continuous_exp.continuousAt.comp ((hHc.continuousAt.comp
        (f := fun x : I × ℝ × ℂ => (x.1, x.2.1, dir (1 - x.2.2 ^ 2),
          Real.log ‖1 - x.2.2 ^ 2‖))
        (continuousAt_fst.prodMk ((continuousAt_fst.comp continuousAt_snd).prodMk
          (hd.prodMk hl)))).sub hl)
    rcases eq_or_ne s 0 with rfl | hs0
    · have hc : ContinuousAt
          (fun x : I × ℝ × ℂ => √‖1 - (factor x.1 x.2.1 x.2.2 : ℂ) * (1 - x.2.2 ^ 2)‖)
          (t, φ, 0) :=
        ((continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt.comp hk).mul hv)).norm).sqrt
      have h0 : S t φ 0 = 0 := by simp [S, scaleRoot]
      refine Metric.continuousAt_iff'.2 fun e he => ?_
      filter_upwards [hc.eventually (gt_mem_nhds (show √‖1 - (factor t φ 0 : ℂ) * (1 - 0 ^ 2)‖ < e
        by simp [hzero, he]))] with x hx
      rw [h0, dist_zero_right, show ‖S x.1 x.2.1 x.2.2‖ =
        √‖1 - (factor x.1 x.2.1 x.2.2 : ℂ) * (1 - x.2.2 ^ 2)‖ by
          rw [← hsq, sub_sub_cancel, norm_pow, Real.sqrt_sq (norm_nonneg _)]]
      exact hx
    · exact ContinuousAt.comp (g := fun q : ℝ × ℂ => scaleRoot q.1 q.2)
        (f := fun x : I × ℝ × ℂ => (factor x.1 x.2.1 x.2.2, x.2.2))
        (continuousAt_scaleRoot hs0 (hslit t φ s hs0))
        (hk.prodMk (continuousAt_snd.comp continuousAt_snd))
  refine ⟨S, hScont, fun t φ => BijOn.mk (fun s => hmem t φ s)
    (fun s hs s' hs' => hSinj t φ s s' hs hs') fun s hs => hsurj t φ s hs, fun t φ s hs =>
    ⟨⟨factor t φ s, hfac t φ s, hsq t φ s⟩, fun h0 => ?_, (hlog t φ s (one_sub_sq_ne_zero hs)).1⟩,
    fun t φ s h => by simp [S, factor, h, scaleRoot_one], fun t φ φ' h => funext fun s => by
      simp [S, factor, h]⟩
  have h := halfPower_re_pos (hslit t φ s h0)
  simp only [S, scaleRoot]
  set u := halfPower ((factor t φ s : ℂ) + (1 - factor t φ s) / s ^ 2)
  rw [show s * u * conj s = ((Complex.normSq s : ℝ) : ℂ) * u by
    rw [← Complex.mul_conj s]; ring, Complex.re_ofReal_mul]
  exact mul_pos (Complex.normSq_pos.2 h0) h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- **The wide middle level.** An isotopy along the rays of `1 - s²` on the pants carries the
middle level with its two sides to the graph of `wideRadius`. -/
theorem exists_stage_wide (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ i t, k (B.torus i (t, 0)) = B.torus i (t, 0)) ∧
      ∀ φ s, InPants s → ∃ s', InPants s' ∧
        k (B.pants (φ, Sweep.saddlePoint s)) = B.pants (φ, Sweep.saddlePoint s') ∧
        (∃ μ : ℝ, 0 < μ ∧ 1 - s' ^ 2 = (μ : ℂ) * (1 - s ^ 2)) ∧
        (s ≠ 0 → 0 < (s' * conj s).re) ∧
        (B.height ε (B.pants (φ, Sweep.saddlePoint s)) ≤ midValue ↔
          wideRadius φ ≤ Real.log ‖1 - s' ^ 2‖) ∧
        (midValue ≤ B.height ε (B.pants (φ, Sweep.saddlePoint s)) ↔
          Real.log ‖1 - s' ^ 2‖ ≤ wideRadius φ) := by
  obtain ⟨H, hHc, hHmono, hHid, hH0, hH1, hHgraph, hHper⟩ := exists_wideFamily hg
  obtain ⟨S, hScont, hSbij, hSspec, hSfix, hSper⟩ := exists_rootFamily hHc hHmono hHid hH1
  -- the family on the pants
  let toS : ℂ → ℂ := fun z => (z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ)
  have hsp : ∀ z, Sweep.saddlePoint (toS z) = z := fun z => by
    rw [Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
  have hts : ∀ s, toS (Sweep.saddlePoint s) = s := fun s => injective_saddlePoint (hsp _)
  have hin : ∀ z ∈ domain, InPants (toS z) := fun z hz => by rwa [InPants, hsp]
  let F : I → ℝ × ℂ → ℝ × ℂ := fun t x => (x.1, Sweep.saddlePoint (S t x.1 (toS x.2)))
  set K : Set ℂ := closedBall 0 4 ∩
    {z | ‖z‖ * ‖z - Sweep.hole‖ ∈ Icc (9 / 64 * Real.exp (-4)) (9 / 64 * Real.exp 4)}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage (by fun_prop))
  have hKd : K ⊆ domain := fun z hz => by
    have hp : 0 < ‖z‖ * ‖z - Sweep.hole‖ := lt_of_lt_of_le (by positivity) hz.2.1
    refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1) fun h4 => ?_), ?_⟩
    · have h1 := norm_sub_norm_le z Sweep.hole
      rw [Sweep.norm_hole] at h1
      have h55 : Real.exp 4 ≤ 55 := by
        rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4) (by norm_num)
      nlinarith [hz.2.2]
    · rintro (h | h)
      · simp [h] at hp
      · rw [mem_singleton_iff.1 h] at hp
        simp [Sweep.hole] at hp
  obtain ⟨k, hk, hkp, hko⟩ := B.exists_isotopic_of_family (F := F) (by
    rintro ⟨t, φ, z⟩ ⟨-, -, hz⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun x : I × ℝ × ℂ => (x.1, x.2.1, toS x.2.2)) (t, φ, z) := by fun_prop
    exact (continuousAt_fst.comp continuousAt_snd).prodMk
      (continuousAt_const.add (continuousAt_const.mul
        (ContinuousAt.comp (g := fun x : I × ℝ × ℂ => S x.1 x.2.1 x.2.2)
          (f := fun x : I × ℝ × ℂ => (x.1, x.2.1, toS x.2.2)) (hScont t φ (toS z) (hin z hz)) h1))))
    (fun t => BijOn.mk (fun x hx => ⟨mem_univ _, (hSbij t x.1).mapsTo (hin _ hx.2)⟩)
      (fun x hx y hy h => by
        simp only [F, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        refine Prod.ext h1 ?_
        rw [h1] at h2
        rw [← hsp x.2, ← hsp y.2,
          (hSbij t y.1).injOn (hin _ hx.2) (hin _ hy.2) (injective_saddlePoint h2)])
      fun x hx => by
        obtain ⟨s, hs, he⟩ := (hSbij t x.1).surjOn (hin _ hx.2)
        exact ⟨(x.1, Sweep.saddlePoint s), ⟨mem_univ _, hs⟩, by simp [F, hts, he, hsp]⟩)
    (fun t φ z _ n => by
      simp [F, hSper t _ φ (hHper t φ n)])
    (fun φ z _ => by simp [F, hSfix 0 φ _ (hH0 _ _ _), hsp]) hK hKd
    (fun t φ z hz hzK => by
      have h1 := one_sub_sq_ne_zero (hin z hz)
      have h : 4 ≤ |Real.log ‖1 - toS z ^ 2‖| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        refine hzK ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz.1).le, ?_⟩
        show ‖z‖ * ‖z - Sweep.hole‖ ∈ Icc (9 / 64 * Real.exp (-4)) (9 / 64 * Real.exp 4)
        have := Sweep.norm_mul_saddlePoint (toS z)
        rw [hsp] at this
        rw [this, ← Real.exp_log (norm_pos_iff.2 h1)]
        constructor <;> gcongr <;> linarith
      simp [F, hSfix t φ _ (hHid _ _ _ _ h), hsp])
  refine ⟨k, hk, fun i t => hko _ ?_, fun φ s hs => ?_⟩
  · rintro ⟨⟨φ, z⟩, ⟨-, hz⟩, he⟩
    exact B.torus_zero_ne i t φ z (hKd hz) he.symm
  · obtain ⟨hμ, hsign, hl⟩ := hSspec 1 φ s hs
    refine ⟨S 1 φ s, (hSbij 1 φ).mapsTo hs, ?_, hμ, hsign, ?_⟩
    · rw [hkp φ _ hs]
      simp [F, hts]
    have h1 := one_sub_sq_ne_zero hs
    have hd : Complex.arg (dir (1 - s ^ 2) : ℂ) = Complex.arg (1 - s ^ 2) := by
      rw [Jordan.coe_dir h1, div_eq_inv_mul, ← Complex.ofReal_inv,
        Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 h1))]
    obtain ⟨hA, hA'⟩ := B.height_middlePoint_le_iff hε hε' hg (ψ := φ / (2 * π)) hs
      (θ := Complex.arg (1 - s ^ 2)) (Complex.norm_mul_exp_arg_mul_I _).symm
    rw [middlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hA hA'
    rw [hA, hA', hl, ← hHgraph φ (dir (1 - s ^ 2)), (hHmono 1 φ _).le_iff_le,
      (hHmono 1 φ _).le_iff_le]
    simp [IsSaddleProfile.dirRadius, hd]

end Manifold3.SeifertBlocks

end
