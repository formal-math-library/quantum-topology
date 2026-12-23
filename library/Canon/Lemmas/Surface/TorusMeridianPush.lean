/-
Pushing a meridian of the torus off a point where a curve touches it.
-/
import Canon.Surface.Intersection
import Canon.Lemmas.Surface.TorusMeridians
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Pushing a meridian off a point of tangency

The torus is `Circle × Circle`, and its two meridians are `Circle × {1}` and `Circle × {-1}`, the
points whose second coordinate is real.  If an injective loop touches a meridian at a point
without crossing it, the meridian can be pushed off the point, to the side on which the loop has
no points nearby, by an isotopy of the torus that moves only a small box around the point.  The
pushed meridians then meet the loop in fewer points.

* `Surface.TorusEven.injective_fibre_rotation`: a map of the torus that rotates each fibre
  `{z} × Circle` by an angle varying slowly along the fibre is injective;
* `Surface.TorusEven.exists_isotopy_dent_meridian`: the isotopy that dents one meridian near a
  point, to a chosen side and inside a chosen box, and fixes the rest of the two meridians;
* `Surface.TorusEven.exists_isotopic_two_meridians_inter_subset`: the two meridians are isotopic
  to a set that meets the loop only in points where the meridians met it, and not in the point of
  tangency.
-/

open Topology Set

namespace Surface.TorusEven

/-- The rotation of the circle by the angle `x` moves every point by at most `|x|`. -/
theorem norm_coe_exp_sub_one_le (x : ℝ) : ‖((Circle.exp x : Circle) : ℂ) - 1‖ ≤ |x| := by
  rw [Circle.coe_exp, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A map of the torus which rotates the fibre `{z} × Circle` by the angle `κ z * c w` at the
point `w`, where `|κ z| < 1` and `c` does not increase distances, is injective. -/
theorem injective_fibre_rotation {κ c : Circle → ℝ} (hκ : ∀ z, |κ z| < 1)
    (hc : ∀ w w' : Circle, |c w - c w'| ≤ ‖(w : ℂ) - w'‖) :
    Function.Injective fun p : Circle × Circle => (p.1, p.2 * Circle.exp (κ p.1 * c p.2)) := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  have hz : z = z' := congrArg Prod.fst h
  subst hz
  have hw : w * Circle.exp (κ z * c w) = w' * Circle.exp (κ z * c w') := congrArg Prod.snd h
  have h1 : w = w' * Circle.exp (κ z * (c w' - c w)) := by
    rw [mul_sub, Circle.exp_sub, div_eq_mul_inv, ← mul_assoc]
    exact eq_mul_inv_of_mul_eq hw
  have h2 : (w : ℂ) - w' =
      (w' : ℂ) * (((Circle.exp (κ z * (c w' - c w)) : Circle) : ℂ) - 1) := by
    rw [mul_sub, mul_one, ← Circle.coe_mul, ← h1]
  have h3 : ‖(w : ℂ) - w'‖ ≤ |κ z| * ‖(w : ℂ) - w'‖ := by
    calc ‖(w : ℂ) - w'‖ = ‖((Circle.exp (κ z * (c w' - c w)) : Circle) : ℂ) - 1‖ := by
          rw [h2, norm_mul, Circle.norm_coe, one_mul]
      _ ≤ |κ z * (c w' - c w)| := norm_coe_exp_sub_one_le _
      _ = |κ z| * |c w' - c w| := abs_mul _ _
      _ ≤ |κ z| * ‖(w : ℂ) - w'‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_sub_comm]
          exact hc w w'
  have h4 : ‖(w : ℂ) - w'‖ = 0 := by
    have h5 := hκ z
    have h6 := norm_nonneg ((w : ℂ) - w')
    nlinarith
  have h5 : w = w' := Circle.ext (sub_eq_zero.1 (norm_eq_zero.1 h4))
  rw [h5]

/-- **Denting a meridian.**  Let `w₀` be `1` or `-1`, let `z₀` be a point of the circle, let
`V₁`, `V₂` be neighbourhoods of `z₀`, `w₀`, and let `σ` be a sign.  There is an isotopy of the
torus, starting at the identity, whose last stage moves each point of the two meridians either
not at all, and then the point is not `(z₀, w₀)`, or into the box `V₁ × V₂`, to a point whose
second coordinate has imaginary part of the sign of `σ * Re w₀`. -/
theorem exists_isotopy_dent_meridian (z₀ : Circle) {w₀ : Circle} (hw₀ : w₀ = 1 ∨ w₀ = -1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {V₁ V₂ : Set Circle} (hV₁ : V₁ ∈ 𝓝 z₀) (hV₂ : V₂ ∈ 𝓝 w₀) :
    ∃ h : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun p : unitInterval × (Circle × Circle) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl (Circle × Circle) ∧
      ∀ p : Circle × Circle, (p.2 = 1 ∨ p.2 = -1) →
        (h 1 p = p ∧ p ≠ (z₀, w₀)) ∨
          ((h 1 p).1 ∈ V₁ ∧ (h 1 p).2 ∈ V₂ ∧ 0 < σ * (w₀ : ℂ).re * ((h 1 p).2 : ℂ).im) := by
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV₁
  -- the depth of the dent
  have hpre : (fun s : ℝ => w₀ * Circle.exp s) ⁻¹' V₂ ∈ 𝓝 (0 : ℝ) := by
    have hcont : Continuous fun s : ℝ => w₀ * Circle.exp s :=
      continuous_const.mul Circle.exp.continuous
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using hV₂
  obtain ⟨η₀, hη₀, hη₀V⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨η, hη0, hη1, hηV⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ s : ℝ, |s| ≤ η → w₀ * Circle.exp s ∈ V₂ := by
    refine ⟨min (η₀ / 2) (1 / 2), lt_min (half_pos hη₀) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun s hs => hη₀V ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact lt_of_le_of_lt (hs.trans (min_le_left _ _)) (half_lt_self hη₀)
  have hρ : (w₀ : ℂ).re = 1 ∨ (w₀ : ℂ).re = -1 := by
    rcases hw₀ with h | h <;> simp [h]
  have hρi : (w₀ : ℂ).im = 0 := by
    rcases hw₀ with h | h <;> simp [h]
  have hρ2 : (w₀ : ℂ).re * (w₀ : ℂ).re = 1 := by
    rcases hρ with h | h <;> rw [h] <;> norm_num
  have hσ1 : |σ| = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  -- the cut-off along the meridian
  obtain ⟨b, hbc, hb0, hb1, hbz₀, hbV⟩ : ∃ b : Circle → ℝ, Continuous b ∧ (∀ z, 0 ≤ b z) ∧
      (∀ z, b z ≤ 1) ∧ b z₀ = 1 ∧ ∀ z, 0 < b z → z ∈ V₁ := by
    refine ⟨fun z => max 0 (1 - dist z z₀ / r), by fun_prop, fun z => le_max_left _ _,
      fun z => ?_, by simp, fun z hz => hrV ?_⟩
    · exact max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hr.le))
    · rw [Metric.mem_ball]
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : 1 - dist z z₀ / r ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hr, one_mul]
        exact hcon
      have hz' : 0 < max 0 (1 - dist z z₀ / r) := hz
      rw [max_eq_left h1] at hz'
      exact lt_irrefl _ hz'
  -- the cut-off across the meridian
  obtain ⟨c, hcc, hclip, hcw₀, hcneg⟩ : ∃ c : Circle → ℝ, Continuous c ∧
      (∀ w w' : Circle, |c w - c w'| ≤ ‖(w : ℂ) - w'‖) ∧ c w₀ = 1 ∧ c (-w₀) = 0 := by
    refine ⟨fun w => max 0 ((w₀ : ℂ).re * (w : ℂ).re), by fun_prop, fun w w' => ?_, ?_, ?_⟩
    · have h1 := abs_max_sub_max_le_max 0 ((w₀ : ℂ).re * (w : ℂ).re) 0
        ((w₀ : ℂ).re * (w' : ℂ).re)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg
        ((w₀ : ℂ).re * (w : ℂ).re - (w₀ : ℂ).re * (w' : ℂ).re))] at h1
      refine h1.trans ?_
      have h2 : |(w₀ : ℂ).re| = 1 := by
        rcases hρ with h | h <;> rw [h] <;> norm_num
      rw [← mul_sub, abs_mul, ← Complex.sub_re, h2, one_mul]
      exact Complex.abs_re_le_norm _
    · show max 0 ((w₀ : ℂ).re * (w₀ : ℂ).re) = 1
      rw [hρ2]
      norm_num
    · show max 0 ((w₀ : ℂ).re * ((-w₀ : Circle) : ℂ).re) = 0
      rw [Circle.coe_neg, Complex.neg_re, mul_neg, hρ2]
      norm_num
  -- the rotation of the fibre over `z` at the time `t` has a small angle
  have hκ : ∀ (t : unitInterval) (z : Circle), |σ * ((t : ℝ) * η * b z)| < 1 := by
    intro t z
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hbz0 := hb0 z
    have hbz1 := hb1 z
    rw [abs_mul, hσ1, one_mul, abs_of_nonneg (by positivity)]
    calc (t : ℝ) * η * b z ≤ 1 * η * 1 := by gcongr
      _ < 1 := by linarith
  let F : unitInterval → Circle × Circle → Circle × Circle := fun t p =>
    (p.1, p.2 * Circle.exp (σ * ((t : ℝ) * η * b p.1) * c p.2))
  have hFc : Continuous fun q : unitInterval × (Circle × Circle) => F q.1 q.2 := by
    show Continuous fun q : unitInterval × (Circle × Circle) =>
      (q.2.1, q.2.2 * Circle.exp (σ * ((q.1 : ℝ) * η * b q.2.1) * c q.2.2))
    fun_prop
  have hFt : ∀ t, Continuous (F t) := fun t =>
    hFc.comp (continuous_const.prodMk continuous_id)
  have hFinj : ∀ t, Function.Injective (F t) := fun t =>
    injective_fibre_rotation (κ := fun z => σ * ((t : ℝ) * η * b z)) (hκ t) hclip
  have hFsurj : ∀ t, Function.Surjective (F t) := by
    rintro t ⟨z, w'⟩
    have hg : Continuous fun w : Circle => w * Circle.exp (σ * ((t : ℝ) * η * b z) * c w) := by
      fun_prop
    have hgi : Function.Injective fun w : Circle =>
        w * Circle.exp (σ * ((t : ℝ) * η * b z) * c w) := by
      intro w₁ w₂ h
      have h1 : F t (z, w₁) = F t (z, w₂) := Prod.ext rfl h
      exact congrArg Prod.snd (hFinj t h1)
    obtain ⟨w, hw⟩ := Circle.surjective_of_continuous_of_injective hg hgi w'
    exact ⟨(z, w), Prod.ext rfl hw⟩
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (F t) ⟨hFinj t, hFsurj t⟩) (hFt t), hFc, ?_, ?_⟩
  · ext p : 1
    show F 0 p = p
    simp [F]
  · rintro ⟨z, w⟩ hw
    show (F 1 (z, w) = (z, w) ∧ (z, w) ≠ (z₀, w₀)) ∨ ((F 1 (z, w)).1 ∈ V₁ ∧
      (F 1 (z, w)).2 ∈ V₂ ∧ 0 < σ * (w₀ : ℂ).re * (((F 1 (z, w)).2 : Circle) : ℂ).im)
    have hF1 : F 1 (z, w) = (z, w * Circle.exp (σ * (η * b z) * c w)) := by
      simp [F]
    rw [hF1]
    by_cases hwe : w = w₀
    · rw [hwe, hcw₀, mul_one]
      rcases (hb0 z).eq_or_lt with hbz | hbz
      · -- a point of the meridian away from `z₀` does not move
        left
        rw [← hbz]
        refine ⟨by simp, fun h => ?_⟩
        have h1 : z = z₀ := congrArg Prod.fst h
        rw [h1, hbz₀] at hbz
        exact zero_ne_one hbz
      · -- a point of the meridian near `z₀` moves to the chosen side
        right
        have hs0 : 0 < η * b z := mul_pos hη0 hbz
        have hs1 : η * b z ≤ η := by
          have := hb1 z
          nlinarith
        refine ⟨hbV z hbz, hηV _ ?_, ?_⟩
        · rw [abs_mul, hσ1, one_mul, abs_of_pos hs0]
          exact hs1
        · have him : ((w₀ * Circle.exp (σ * (η * b z)) : Circle) : ℂ).im =
              (w₀ : ℂ).re * Real.sin (σ * (η * b z)) := by
            rw [Circle.coe_mul, Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
              hρi, zero_mul, add_zero]
          have hsin : 0 < Real.sin (η * b z) :=
            Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.two_le_pi])
          have hval : σ * (w₀ : ℂ).re * ((w₀ : ℂ).re * Real.sin (σ * (η * b z))) =
              Real.sin (η * b z) := by
            have e : σ * (w₀ : ℂ).re * ((w₀ : ℂ).re * Real.sin (σ * (η * b z))) =
                (w₀ : ℂ).re * (w₀ : ℂ).re * (σ * Real.sin (σ * (η * b z))) := by ring
            rw [e, hρ2, one_mul]
            rcases hσ with h | h <;> rw [h] <;> simp
          show 0 < σ * (w₀ : ℂ).re * ((w₀ * Circle.exp (σ * (η * b z)) : Circle) : ℂ).im
          rw [him, hval]
          exact hsin
    · -- the other meridian does not move
      have hw2 : w = 1 ∨ w = -1 := hw
      have hw' : w = -w₀ := by
        rcases hw2 with h | h <;> rcases hw₀ with h' | h'
        · exact absurd (h.trans h'.symm) hwe
        · rw [h, h', neg_neg]
        · rw [h, h']
        · exact absurd (h.trans h'.symm) hwe
      left
      rw [hw', hcneg]
      refine ⟨by simp, fun h => ?_⟩
      have h1 : -w₀ = w₀ := congrArg Prod.snd h
      exact Circle.neg_ne_self w₀ h1

/-- Let `γ` be an injective loop on the torus which, near the parameter `ζ₀`, stays on one side
of the two meridians `Circle × {1}`, `Circle × {-1}` and touches them at `γ ζ₀`.  Then the two
meridians can be moved by an isotopy to a set that meets the loop only in points where the
meridians met it, and not in `γ ζ₀`. -/
theorem exists_isotopic_two_meridians_inter_subset {γ : Circle → Circle × Circle}
    (hγ : Continuous γ) (hinj : Function.Injective γ) {ζ₀ : Circle}
    (h0 : ((γ ζ₀).2 : ℂ).im = 0)
    (hside : ∃ U ∈ 𝓝 ζ₀, (∀ x ∈ U, 0 ≤ ((γ x).2 : ℂ).im) ∨ ∀ x ∈ U, ((γ x).2 : ℂ).im ≤ 0) :
    ∃ α' : Set (Circle × Circle),
      IsotopicWithCompactSupport {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} α' ∧
      α' ∩ range γ ⊆ ({p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ range γ) \ {γ ζ₀} := by
  obtain ⟨U, hU, hUside⟩ := hside
  have hw₀ : (γ ζ₀).2 = 1 ∨ (γ ζ₀).2 = -1 := (TorusMeridian.im_eq_zero_iff _).1 h0
  have hρ : ((γ ζ₀).2 : ℂ).re = 1 ∨ ((γ ζ₀).2 : ℂ).re = -1 := by
    rcases hw₀ with h | h <;> simp [h]
  -- a box around `γ ζ₀` which the loop enters only with parameters in `U`
  have hK : IsClosed (γ '' (interior U)ᶜ) :=
    (isOpen_interior.isClosed_compl.isCompact.image hγ).isClosed
  have hx : γ ζ₀ ∉ γ '' (interior U)ᶜ := by
    rintro ⟨ζ, hζ, he⟩
    rw [hinj he] at hζ
    exact hζ (mem_interior_iff_mem_nhds.2 hU)
  have hN : (γ '' (interior U)ᶜ)ᶜ ∈ 𝓝 ((γ ζ₀).1, (γ ζ₀).2) := hK.isOpen_compl.mem_nhds hx
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.1 hN
  have hbox : ∀ ζ, (γ ζ).1 ∈ V₁ → (γ ζ).2 ∈ V₂ → ζ ∈ U := by
    intro ζ h1 h2
    by_contra hζ
    exact hV (⟨h1, h2⟩ : γ ζ ∈ V₁ ×ˢ V₂) ⟨ζ, fun h => hζ (interior_subset h), rfl⟩
  -- a dent to the side on which the loop has no point near `γ ζ₀`
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∀ ζ ∈ U, σ * ((γ ζ₀).2 : ℂ).re * ((γ ζ).2 : ℂ).im ≤ 0) →
      ∃ α' : Set (Circle × Circle),
        IsotopicWithCompactSupport {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} α' ∧
        α' ∩ range γ ⊆ ({p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ range γ) \ {γ ζ₀} := by
    intro σ hσ hsign
    obtain ⟨h, hc, h0', hdent⟩ := exists_isotopy_dent_meridian (γ ζ₀).1 hw₀ hσ hV₁ hV₂
    refine ⟨h 1 '' {p | p.2 = 1 ∨ p.2 = -1},
      ⟨h, hc, h0', ⟨univ, isCompact_univ, fun _ x hx => absurd (mem_univ x) hx⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨p, hp, rfl⟩, ζ, hζ⟩
    rcases hdent p hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [h1] at hζ ⊢
      exact ⟨⟨hp, ζ, hζ⟩, h2⟩
    · exfalso
      rw [← hζ] at h1 h2 h3
      exact absurd (hsign ζ (hbox ζ h1 h2)) (not_le.2 h3)
  rcases hUside with hpos | hneg
  · refine key (-((γ ζ₀).2 : ℂ).re) ?_ fun ζ hζ => ?_
    · rcases hρ with h | h <;> rw [h] <;> norm_num
    · have h1 := hpos ζ hζ
      rcases hρ with h | h <;> rw [h] <;> linarith
  · refine key (((γ ζ₀).2 : ℂ).re) hρ fun ζ hζ => ?_
    have h1 := hneg ζ hζ
    rcases hρ with h | h <;> rw [h] <;> linarith

end Surface.TorusEven
