import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.StraightCrossing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.MeridianHomotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.ShearedArc
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.FingerShape

/-!
# The meridian of a crossing

The strand at a straight crossing is pushed up to a finger over a ball that holds the rest of the
link, while the meridian is the horizontal line under the top of the finger. Rolled into the plane
the finger is a far arc and this line is the vertical line under its top, so it is forgotten where
the swings agree.

## Main definitions

* `Link.crossingParam`.

## Main results

* `ClarkMorrisonWalker.SwingsAgree.isForgotten_meridianLoop`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (smoothTransition sin cos)
open scoped Real

namespace Canon

open SphereTurn SphereIsotopy FingerProfile

namespace Link

/-- The parameter of the finger at the point `o` of the window around the crossing. -/
def crossingParam (A : Link) (k : Fin A.numComponents) (t₀ d η o : ℝ) : ℝ :=
  A.curve k (t₀ - d + o) 0 / η

variable {A : Link} {k : Fin A.numComponents} {t₀ d a b η : ℝ}

theorem contDiff_crossingParam : ContDiff ℝ ∞ (A.crossingParam k t₀ d η) :=
  (((contDiff_euclidean.1 (A.smooth k) 0).comp (contDiff_const.add contDiff_id)).div_const η :)

namespace IsStraightCrossing

variable (h : A.IsStraightCrossing k t₀ d a b) (hη : 0 < η)

theorem mem_of_window {o : ℝ} (ho : o ∈ Icc 0 (2 * d)) : o - d ∈ Icc (-d) d :=
  ⟨by linarith [ho.1], by linarith [ho.2]⟩

include h hη

theorem curve_window {o : ℝ} (ho : o ∈ Icc 0 (2 * d)) :
    A.curve k (t₀ - d + o) = !₂[η * A.crossingParam k t₀ d η o, 0, -1] := by
  have := h.curve_eq _ (mem_of_window ho)
  rw [show t₀ + (o - d) = t₀ - d + o by ring] at this
  rw [crossingParam, mul_div_cancel₀ _ hη.ne']
  exact this

theorem crossingParam_injOn : InjOn (A.crossingParam k t₀ d η) (Icc 0 (2 * d)) :=
  fun u hu v hv e => by
    have e' : A.curve k (t₀ - d + u) 0 = A.curve k (t₀ - d + v) 0 := by
      simpa [crossingParam, hη.ne'] using e
    have := injOn_of_deriv_ne_zero (contDiff_euclidean.1 (A.smooth k) 0).continuous
      (p := t₀ - d) (q := t₀ + d) (fun t ht => by
        simpa using h.deriv_ne_zero (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩ e'
    linarith

theorem deriv_crossingParam {o : ℝ} (ho : o ∈ Icc 0 (2 * d)) :
    deriv (A.crossingParam k t₀ d η) o ≠ 0 := by
  show deriv (fun o => A.curve k (t₀ - d + o) 0 / η) o ≠ 0
  rw [deriv_div_const, deriv_comp_const_add (fun t => A.curve k t 0),
    show t₀ - d + o = t₀ + (o - d) by ring]
  exact div_ne_zero (h.deriv_ne_zero _ (mem_of_window ho)) hη.ne'

theorem crossingParam_eq_zero {o : ℝ} (ho : o ∈ Icc 0 (2 * d)) :
    A.crossingParam k t₀ d η o = 0 ↔ o = d := by
  have h0 : A.crossingParam k t₀ d η d = 0 := by simp [crossingParam, h.apply_zero]
  exact ⟨fun e => h.crossingParam_injOn hη ho ⟨h.width_pos.le, by linarith [h.width_pos]⟩
    (e.trans h0.symm), fun e => e ▸ h0⟩

omit hη in
/-- A scale at which the ends of the window are outside the finger. -/
theorem exists_size : ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ 1 ≤ |A.crossingParam k t₀ d η 0| ∧
    1 ≤ |A.crossingParam k t₀ d η (2 * d)| ∧ ∀ o ∈ Icc 0 (2 * d), o ≤ δ ∨ 2 * d - δ ≤ o →
      5 / 6 ≤ |A.crossingParam k t₀ d η o| := by
  have hd0 := h.width_pos
  have hxne : ∀ o ∈ Icc 0 (2 * d), o ≠ d → A.curve k (t₀ - d + o) 0 ≠ 0 := fun o ho hne e =>
    hne ((h.crossingParam_eq_zero one_pos ho).1 (by simp [Link.crossingParam, e]))
  obtain ⟨η, hη, hη₀, hη₁⟩ : ∃ η > 0, η ≤ |A.curve k (t₀ - d + 0) 0| ∧
      η ≤ |A.curve k (t₀ - d + 2 * d) 0| :=
    ⟨_, lt_min (abs_pos.2 (hxne 0 (left_mem_Icc.2 (by linarith)) (by linarith)))
      (abs_pos.2 (hxne (2 * d) (right_mem_Icc.2 (by linarith)) (by linarith))),
      min_le_left _ _, min_le_right _ _⟩
  have habs : ∀ o, |A.crossingParam k t₀ d η o| = |A.curve k (t₀ - d + o) 0| / η := fun o => by
    simp [Link.crossingParam, abs_div, abs_of_pos hη]
  have hp₀ : 1 ≤ |A.crossingParam k t₀ d η 0| := by rwa [habs, one_le_div hη]
  have hp₁ : 1 ≤ |A.crossingParam k t₀ d η (2 * d)| := by rwa [habs, one_le_div hη]
  have hcont : Continuous (A.crossingParam k t₀ d η) := Link.contDiff_crossingParam.continuous
  obtain ⟨δ, hδ, hmargin⟩ : ∃ δ > 0, ∀ o ∈ Icc 0 (2 * d), o ≤ δ ∨ 2 * d - δ ≤ o →
      5 / 6 ≤ |A.crossingParam k t₀ d η o| := by
    obtain ⟨e₁, he₁, h₁⟩ := Metric.eventually_nhds_iff.1 ((hcont.abs.continuousAt (x := 0)
      ).eventually (Ioi_mem_nhds (lt_of_lt_of_le (show (5 : ℝ) / 6 < 1 by norm_num) hp₀)))
    obtain ⟨e₂, he₂, h₂⟩ := Metric.eventually_nhds_iff.1 ((hcont.abs.continuousAt (x := 2 * d)
      ).eventually (Ioi_mem_nhds (lt_of_lt_of_le (show (5 : ℝ) / 6 < 1 by norm_num) hp₁)))
    refine ⟨min e₁ e₂ / 2, by positivity, fun o ho hside => ?_⟩
    have := min_le_left e₁ e₂
    have := min_le_right e₁ e₂
    rcases hside with h' | h'
    · refine (h₁ (y := o) ?_).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ho.1]
      linarith
    · refine (h₂ (y := o) ?_).le
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ho.2])]
      linarith
  exact ⟨η, δ, hη, hδ, hp₀, hp₁, hmargin⟩

/-- A family of profiles that keep the outer part and rise gives a motion in the window. -/
theorem isWindowMotion {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ o ∈ Icc 0 (2 * d), o ≤ δ ∨ 2 * d - δ ≤ o →
      5 / 6 ≤ |A.crossingParam k t₀ d η o|)
    {Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hsm : ContDiff ℝ ∞ (uncurry Φ))
    (hinj : ∀ s, Injective (Φ s)) (hd : ∀ s u, deriv (Φ s) u ≠ 0)
    (houter : ∀ s u, 5 / 6 ≤ |u| → Φ s u = !₂[η * u, 0, -1])
    (hcases : ∀ s u, Φ s u = !₂[η * u, 0, -1] ∨ -1 < Φ s u 2) :
    A.IsWindowMotion k (t₀ - d) (2 * d) δ fun s o => Φ s (A.crossingParam k t₀ d η o) where
  width_pos := by linarith [h.width_pos]
  width_lt := by linarith [h.width_lt]
  margin_pos := hδ
  smooth := (hsm.comp (contDiff_fst.prodMk (contDiff_crossingParam.comp contDiff_snd)) :)
  germ s o ho hside := by rw [houter s _ (hmargin o ho hside), h.curve_window hη ho]
  deriv_ne_zero s o ho := by
    have hΦ : ContDiff ℝ ∞ (Φ s) := (hsm.comp (contDiff_const.prodMk contDiff_id) :)
    have hu := (contDiff_crossingParam (A := A) (k := k) (t₀ := t₀) (d := d)
      (η := η)).differentiable
      (by simp) o
    refine (((hΦ.differentiable (by simp) _).hasDerivAt.scomp o hu.hasDerivAt).deriv).trans_ne ?_
    exact smul_ne_zero (h.deriv_crossingParam hη (Ioo_subset_Icc_self ho)) (hd s _)
  injOn s u hu v hv e := h.crossingParam_injOn hη hu hv (hinj s e)
  ne_rest s o ho i t ht e := by
    rcases hcases s (A.crossingParam k t₀ d η o) with h' | h'
    · rw [h', ← h.curve_window hη ho] at e
      obtain ⟨rfl, m, hm⟩ := A.eq_imp k i _ _ e
      exact not_isOutside_add (by linarith [h.width_lt]) ho m hm ht
    · rw [e] at h'
      linarith [h.apply_two_le i t]

omit hη in
/-- Outside the window the segment across the crossing is not met. -/
theorem not_mem_of_isOutside {i : Fin A.numComponents} {t : ℝ}
    (ht : A.IsOutside k (t₀ - d) (2 * d) i t) (e : A.curve i t 0 = 0) :
    A.curve i t 1 ∉ Icc a b := fun hy => by
  obtain ⟨rfl, m, hm⟩ := h.eq_of_mem i t e hy
  exact not_isOutside_add (o := d) (by linarith [h.width_lt])
    ⟨h.width_pos.le, by linarith [h.width_pos]⟩ m (by linarith) ht

end IsStraightCrossing

/-- An injective continuous function that is at least one in size at the ends and vanishes
between takes each smaller size twice and is smaller exactly between. -/
theorem exists_Ioo_of_injOn {f : ℝ → ℝ} {w c ρ : ℝ} (hw : 0 < w) (hρ : ρ ∈ Ioo 0 1)
    (hf : ContinuousOn f (Icc 0 w)) (hinj : InjOn f (Icc 0 w)) (hc : c ∈ Icc 0 w) (hfc : f c = 0)
    (h₀ : 1 ≤ |f 0|) (h₁ : 1 ≤ |f w|) :
    ∃ o₁ o₂, 0 < o₁ ∧ o₁ < o₂ ∧ o₂ < w ∧ |f o₁| = ρ ∧ |f o₂| = ρ ∧
      ∀ o ∈ Icc 0 w, (o ∈ Ioo o₁ o₂ ↔ |f o| < ρ) ∧ (|f o| = ρ → o = o₁ ∨ o = o₂) := by
  obtain ⟨hρ₀, hρ₁⟩ := hρ
  wlog hmono : StrictMonoOn f (Icc 0 w) generalizing f
  · have hanti := (hf.strictMonoOn_of_injOn_Icc' hw.le hinj).resolve_left hmono
    have := this (f := fun o => -f o) hf.neg (fun u hu v hv e => hinj hu hv (neg_injective e))
      (by simpa using hfc) (by simpa using h₀) (by simpa using h₁) hanti.neg
    simpa using this
  have h0c := (hmono.monotoneOn (left_mem_Icc.2 hw.le) hc hc.1).trans_eq hfc
  have hcw := hfc.symm.trans_le (hmono.monotoneOn hc (right_mem_Icc.2 hw.le) hc.2)
  rw [abs_of_nonpos h0c] at h₀
  rw [abs_of_nonneg hcw] at h₁
  obtain ⟨o₁, ho₁, e₁⟩ := intermediate_value_Icc hw.le hf
    (show -ρ ∈ Icc (f 0) (f w) from ⟨by linarith, by linarith⟩)
  obtain ⟨o₂, ho₂, e₂⟩ := intermediate_value_Icc hw.le hf
    (show ρ ∈ Icc (f 0) (f w) from ⟨by linarith, by linarith⟩)
  refine ⟨o₁, o₂, ?_, (hmono.lt_iff_lt ho₁ ho₂).1 (by linarith), ?_,
    by rw [e₁, abs_neg, abs_of_pos hρ₀], by rw [e₂, abs_of_pos hρ₀],
    fun o ho => ⟨?_, fun he => ?_⟩⟩
  · exact (hmono.lt_iff_lt (left_mem_Icc.2 hw.le) ho₁).1 (by linarith)
  · exact (hmono.lt_iff_lt ho₂ (right_mem_Icc.2 hw.le)).1 (by linarith)
  · rw [abs_lt, mem_Ioo, ← hmono.lt_iff_lt ho₁ ho, ← hmono.lt_iff_lt ho ho₂, e₁, e₂]
  · rcases abs_choice (f o) with e | e <;> rw [he] at e
    · exact .inr (hinj ho ho₂ (by linarith))
    · exact .inl (hinj ho ho₁ (by linarith))

end Link

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}
  {A : Link}

/-- The finger in the plane makes the line under its top forgotten. -/
theorem SwingsAgree.isForgotten_lineLoop_finger (hF : IsMovieFunctor hsq cls)
    (hS : SwingsAgree cls) {L : Link} {k : Fin L.numComponents} {r w η M R₀ : ℝ} {u : ℝ → ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hη : 0 < η) (hR₀ : 0 ≤ R₀)
    (hM : 5 * (R₀ + 3) ≤ M) (hu : ContDiff ℝ ∞ u)
    (hinj : InjOn u (Icc 0 w)) (hd : ∀ o ∈ Icc 0 w, deriv u o ≠ 0) {c : ℝ} (hc : c ∈ Icc 0 w)
    (huc : u c = 0) (hu₀ : 1 ≤ |u 0|) (hu₁ : 1 ≤ |u w|) (hubd : ∀ o ∈ Icc 0 w, η * |u o| ≤ R₀)
    (hwin : ∀ o ∈ Icc 0 w, L.curve k (r + o) = fingerRoll η M 0 (u o))
    (hrest : ∀ i t, L.IsOutside k r w i t → ‖L.curve i t‖ ≤ R₀) :
    IsForgotten cls L (lineLoop (0, 2 * M)) := by
  have hM0 : 0 < M := by linarith
  obtain ⟨hκ₁, hκ₂⟩ := legWidth_mem
  have hρ₁ := mul_le_mul_of_nonneg_left hκ₁ hM0.le
  have hρ₂ := mul_le_mul_of_nonneg_left hκ₂ hM0.le
  obtain ⟨o₁, o₂, ho₁, ho, ho₂, he₁, he₂, hfull⟩ := Link.exists_Ioo_of_injOn (ρ := 7 / 12) hw0
    ⟨by norm_num, by norm_num⟩ hu.continuous.continuousOn hinj hc huc hu₀ hu₁
  have hiff := fun o ho => (hfull o ho).1
  obtain ⟨o₃, o₄, ho₃, ho₃₄, ho₄, he₃, he₄, hturn⟩ := Link.exists_Ioo_of_injOn (ρ := 3 / 8) hw0
    ⟨by norm_num, by norm_num⟩ hu.continuous.continuousOn hinj hc huc hu₀ hu₁
  have hroll : ∀ v, fingerRoll η M 0 v = !₂[along η M v, 4 * M * topStep v, -1 + legStep v] :=
    fun v => by simp [fingerRoll]
  have harc : ∀ t ∈ Ioo (r + o₁) (r + o₂), |u (t - r)| < 7 / 12 ∧
      L.curve k t = !₂[along η M (u (t - r)), 4 * M * topStep (u (t - r)), 0] := fun t ht => by
    have ho' : t - r ∈ Icc 0 w := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlt := (hiff _ ho').1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hlt, ?_⟩
    have := hwin _ ho'
    rw [add_sub_cancel, hroll, legStep_of_abs_le (hlt.le.trans (by norm_num))] at this
    simpa using this
  have hdeep : ∀ i t, (∀ j : ℤ, i = k → t + (j : ℝ) ∉ Ioo (r + o₁) (r + o₂)) →
      (L.curve i t 2 = 0 ∧ ‖L.curve i t‖ ≤ M * legWidth) ∨ ‖L.curve i t‖ ≤ M * legWidth - 1 := by
    intro i t h
    by_cases hout : L.IsOutside k r w i t
    · exact .inr ((hrest i t hout).trans (by linarith))
    obtain ⟨rfl, hle⟩ : i = k ∧ Int.fract (t - r) ≤ w := by
      simpa [Link.IsOutside] using hout
    set o := Int.fract (t - r) with ho'
    have hmem : o ∈ Icc 0 w := ⟨Int.fract_nonneg _, hle⟩
    have e : L.curve i t = fingerRoll η M 0 (u o) := by
      rw [← hwin o hmem, ho', apply_add_fract (L.periodic i)]
    have hbig : 7 / 12 ≤ |u o| := by
      by_contra hlt
      obtain ⟨h1, h2⟩ := (hiff o hmem).2 (not_le.1 hlt)
      refine h (-⌊t - r⌋) rfl ?_
      rw [ho', Int.fract] at h1 h2
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [e, hroll, topStep_of_le_abs (le_trans (by norm_num) hbig), mul_zero]
    have hn : ∀ x z : ℝ, ‖(!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3))‖ ≤ |x| + |z| := fun x z => by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
      refine ⟨add_nonneg (abs_nonneg x) (abs_nonneg z), ?_⟩
      simp
      nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg z), sq_abs x, sq_abs z]
    rcases abs_along_le hη.le hM0.le hbig with ⟨hleg, hx⟩ | hx
    · refine .inl ⟨by simp [hleg], (hn _ _).trans ?_⟩
      simpa [hleg] using hx
    · refine .inr ((hn _ _).trans ?_)
      have hz : |-1 + legStep (u o)| ≤ 1 :=
        abs_le.2 ⟨by linarith [legStep_nonneg (u o)], by linarith [legStep_le_one (u o)]⟩
      nlinarith [hubd o hmem]
  -- the legs are on the axis
  have hend : ∀ o, o ∈ Ioo 0 w → |u o| = 7 / 12 →
      ∀ᶠ t in 𝓝 (r + o), L.curve k t 1 = 0 ∧ L.curve k t 2 = 0 := by
    intro o ho' he
    have hcont : Tendsto (fun t => t - r) (𝓝 (r + o)) (𝓝 o) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
    have habs : ∀ᶠ x in 𝓝 o, 9 / 16 ≤ |u x| ∧ |u x| ≤ 29 / 48 :=
      (hu.continuous.abs.continuousAt (x := o)).eventually
        (Icc_mem_nhds (a := 9 / 16) (b := 29 / 48)
          (by simp only [he]; norm_num) (by simp only [he]; norm_num))
    filter_upwards [hcont.eventually habs,
      hcont.eventually (Icc_mem_nhds ho'.1 ho'.2)] with t ⟨h1, h2⟩ hmem
    have := hwin _ hmem
    rw [add_sub_cancel, hroll, topStep_of_le_abs h1, legStep_of_abs_le h2] at this
    rw [this]
    simp
  let F : L.FarArc :=
    { component := k
      first := r + o₁
      last := r + o₂
      radius := M * legWidth
      height := 4 * M
      first_lt_last := by linarith
      last_lt := by linarith
      radius_pos := by linarith
      radius_lt_height := by linarith
      norm_le := fun i t h => (hdeep i t h).elim (·.2) (by intro h'; linarith)
      lt_norm := fun t ht => by
        obtain ⟨hlt, e⟩ := harc t ht
        rw [e]
        rcases le_or_gt |u (t - r)| (3 / 16) with h | h
        · refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ 1)
          simp [topStep_of_abs_le h, abs_of_pos hM0]
          linarith
        · refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ 0)
          simp [along_eq_mul_wide (hlt.le.trans (by norm_num)), abs_of_pos hM0]
          nlinarith [legWidth_lt_abs_wide h hlt]
      apply_two := fun t ht => by rw [(harc t ht).2]; simp
      apply_one_nonneg := fun t ht => by
        rw [(harc t ht).2]
        simpa using mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * M) (topStep_nonneg _)
      eventually_on_axis := fun t ht => by
        rcases ht with rfl | rfl
        exacts [hend o₁ ⟨ho₁, ho.trans ho₂⟩ he₁, hend o₂ ⟨ho₁.trans ho, ho₂⟩ he₂]
      straight := fun t ht h => by
        obtain ⟨hlt, e⟩ := harc t ht
        have h' : |u (t - r)| ≤ 3 / 16 := by
          by_contra hcon
          have hmul := mul_lt_mul_of_pos_left (legWidth_lt_abs_wide (not_le.1 hcon) hlt) hM0
          rw [e] at h
          simp [along_eq_mul_wide (hlt.le.trans (by norm_num)), abs_mul, abs_of_pos hM0] at h
          linarith
        refine ⟨by rw [e]; simp [topStep_of_abs_le h'], ?_⟩
        have he : (fun t' => L.curve k t' 0) =ᶠ[𝓝 t] fun t' => along η M (u (t' - r)) := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
          rw [(harc t' ht').2]
          simp
        rw [he.deriv_eq, deriv_comp_sub_const (f := fun x => along η M (u x))]
        refine (((contDiff_along η M).differentiable (by simp) _).hasDerivAt.comp (t - r)
          (hu.differentiable (by simp) _).hasDerivAt).deriv.trans_ne ?_
        exact mul_ne_zero (deriv_along_ne_zero hM0 (lt_of_le_of_lt h' (by norm_num)))
          (hd _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) }
  have hreg : F.HasRegularAxisPart := by
    have hval : ∀ t ∈ Ioo (r + o₁) (r + o₂),
        L.curve k t 0 / sqLength (L.curve k t) = axisPart (u (t - r)) / M := fun t ht => by
      obtain ⟨hlt, e⟩ := harc t ht
      rw [e]
      simp [sqLength, axisPart, along_eq_mul_wide (hlt.le.trans (by norm_num))]
      field_simp
    refine ⟨by show 2 * (M * legWidth) < 4 * M; linarith, fun t ht t' ht' e => ?_, fun t ht => ?_⟩
    · change t ∈ Ioo (r + o₁) (r + o₂) at ht
      change t' ∈ Ioo (r + o₁) (r + o₂) at ht'
      change L.curve k t 0 / sqLength (L.curve k t) = L.curve k t' 0 / sqLength (L.curve k t') at e
      rw [hval t ht, hval t' ht'] at e
      have h1 := abs_lt.1 (harc t ht).1
      have h2 := abs_lt.1 (harc t' ht').1
      have := hinj ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
        (axisPart_injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ((div_left_inj' hM0.ne').1 e))
      linarith
    · change t ∈ Ioo (r + o₁) (r + o₂) at ht
      have he : (fun t' => L.curve k t' 0 / sqLength (L.curve k t')) =ᶠ[𝓝 t]
          fun t' => axisPart (u (t' - r)) / M := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht' using hval t' ht'
      refine he.deriv_eq.trans_ne ?_
      rw [deriv_div_const, deriv_comp_sub_const (f := fun x => axisPart (u x))]
      obtain ⟨h1, h2⟩ := abs_lt.1 (harc t ht).1
      have hax := deriv_axisPart_ne_zero (u := u (t - r)) (by linarith) h2
      refine div_ne_zero (((differentiableAt_of_deriv_ne_zero hax).hasDerivAt.comp (t - r)
        (hu.differentiable (by simp) _).hasDerivAt).deriv.trans_ne ?_) hM0.ne'
      exact mul_ne_zero hax (hd _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hx : ∀ t ∈ Ioo (r + o₁) (r + o₂), (fun t' => L.curve k t' 0) =ᶠ[𝓝 t]
      fun t' => M * wide (u (t' - r)) := fun t ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
    obtain ⟨hlt, e⟩ := harc t' ht'
    rw [e]
    simp [along_eq_mul_wide (hlt.le.trans (by norm_num))]
  have hu' : ∀ x, HasDerivAt u (deriv u x) x := fun x => (hu.differentiable (by simp) x).hasDerivAt
  have hw' : ∀ x, HasDerivAt wide (deriv wide x) x := fun x =>
    (contDiff_wide.differentiable (by simp) x).hasDerivAt
  have hD : ∀ t, HasDerivAt (fun t' => M * wide (u (t' - r)))
      (M * (deriv wide (u (t - r)) * deriv u (t - r))) t := fun t =>
    (((hw' _).comp (t - r) (hu' _)).comp_sub_const t r).const_mul M
  have hmid : ∀ o ∈ Icc 0 w, |u o| = 3 / 8 → r + o ∈ Ioo (r + o₁) (r + o₂) := fun o ho' e => by
    have := (hiff o ho').2 (e.trans_lt (by norm_num))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsecond : ∀ o ∈ Icc 0 w, |u o| = 3 / 8 →
      deriv (deriv fun t' => L.curve k t' 0) (r + o) ≠ 0 := fun o ho' e => by
    rw [(hx _ (hmid o ho' e)).deriv.deriv_eq,
      show deriv (fun t' => M * wide (u (t' - r))) =
        fun t => M * (deriv wide (u (t - r)) * deriv u (t - r)) from funext fun t => (hD t).deriv]
    have h1 := (((contDiff_infty_iff_deriv.1 contDiff_wide).2.differentiable (by simp) (u o)
      ).hasDerivAt.comp o (hu' o)).mul
        (((contDiff_infty_iff_deriv.1 hu).2.differentiable (by simp) o).hasDerivAt)
    refine (((((add_sub_cancel_left r o).symm ▸ h1 :) : HasDerivAt _ _ (r + o - r)
      ).comp_sub_const (r + o) r).const_mul M).deriv.trans_ne ?_
    simp only [comp_apply, add_sub_cancel_left,
      (deriv_wide_eq_zero_iff (e.trans_lt (by norm_num))).2 e, zero_mul, add_zero]
    exact mul_ne_zero hM0.ne' (mul_ne_zero (mul_ne_zero (deriv_deriv_wide_ne_zero e) (hd o ho'))
      (hd o ho'))
  have h₃ : o₃ ∈ Icc 0 w := ⟨ho₃.le, (ho₃₄.trans ho₄).le⟩
  have h₄ : o₄ ∈ Icc 0 w := ⟨(ho₃.trans ho₃₄).le, ho₄.le⟩
  have htwo : F.HasTwoTurns := by
    refine ⟨hreg.two_radius_lt, r + o₃, r + o₄, (hmid o₃ h₃ he₃).1, by linarith,
      (hmid o₄ h₄ he₄).2, fun t ht => ?_, hsecond o₃ h₃ he₃, hsecond o₄ h₄ he₄⟩
    change t ∈ Ioo (r + o₁) (r + o₂) at ht
    show deriv (fun t' => L.curve k t' 0) t = 0 ↔ _
    have ho' : t - r ∈ Icc 0 w := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [(hx t ht).deriv_eq, (hD t).deriv, mul_eq_zero, or_iff_right hM0.ne', mul_eq_zero,
      or_iff_left (hd _ ho'), deriv_wide_eq_zero_iff ((harc t ht).1.trans (by norm_num))]
    refine ⟨fun e => ((hturn _ ho').2 e).imp (fun h => by linarith) fun h => by linarith, ?_⟩
    rintro (rfl | rfl) <;> simpa
  have key := hS.isForgotten_lineLoop_of_margin hF hreg htwo one_pos fun i t hn =>
    (hdeep i t fun j hi hj => hn ⟨hi, j, hj⟩).imp (·.1) id
  rwa [show F.height / 2 = 2 * M by show 4 * M / 2 = 2 * M; ring] at key

/-- While the finger rises it does not meet the meridian. -/
theorem isForgotten_meridianLoop_of_rise {k : Fin A.numComponents} {t₀ d a b η M δ : ℝ}
    (h : A.IsStraightCrossing k t₀ d a b) (hη : 0 < η)
    (h2 : A.IsWindowMotion k (t₀ - d) (2 * d) δ
      fun s o => fingerRise η M s (A.crossingParam k t₀ d η o))
    (hm : IsForgotten cls (h2.stage 1) (meridianLoop 0 a b)) :
    IsForgotten cls A (meridianLoop 0 a b) := by
  have h0 : ∀ s, s ≤ 0 → ∀ o ∈ Icc 0 (2 * d),
      fingerRise η M s (A.crossingParam k t₀ d η o) = A.curve k (t₀ - d + o) :=
    fun s hs o ho => (fingerRise_of_nonpos hs _).trans (h.curve_window hη ho).symm
  have h1 : ∀ s, 1 ≤ s → ∀ o ∈ Icc 0 (2 * d), fingerRise η M s (A.crossingParam k t₀ d η o) =
      fingerRise η M 1 (A.crossingParam k t₀ d η o) :=
    fun s hs o _ => (fingerRise_of_one_le hs _).trans (fingerRise_of_one_le le_rfl _).symm
  have hoff : ∀ i s t, ((h2.curve i s t 0, h2.curve i s t 1) : ℝ × ℝ) ≠ (0, a) ∧
      ((h2.curve i s t 0, h2.curve i s t 1) : ℝ × ℝ) ≠ (0, b) := by
    intro i s t
    rcases h2.curve_cases i s t with ⟨-, -, e⟩ | ⟨ht, e⟩ <;> rw [e]
    · simp only [ne_eq, Prod.mk.injEq, (fingerRise_apply _ _).2.1]
      exact ⟨fun e' => h.lt_zero.ne e'.2.symm, fun e' => h.zero_lt.ne e'.2⟩
    · simp only [ne_eq, Prod.mk.injEq]
      refine ⟨fun e' => h.not_mem_of_isOutside ht e'.1 ?_,
        fun e' => h.not_mem_of_isOutside ht e'.1 ?_⟩ <;> rw [e'.2] <;>
          exact ⟨by linarith [h.lt_zero, h.zero_lt], by linarith [h.lt_zero, h.zero_lt]⟩
  refine (isForgotten_iff_of_isotopy (h2.avoidsPole_isotopy (h0 := h0) (h1 := h1))
    (isRestingPath_meridianLoop 0 a b) fun i τ s t => ?_).1 hm
  exact (h2.isotopy_apply i τ t).trans_ne
    (toSphereThree_ne_meridianLoop (hoff i τ t).1 (hoff i τ t).2 s)

/-- As the finger rolls down, the horizontal line under its top becomes vertical. -/
theorem isForgotten_rolledLine_of_roll {B : Link} {k : Fin B.numComponents} {r w δ η M : ℝ}
    {u : ℝ → ℝ} (hη : 0 < η) (hM : 0 < M)
    (h3 : B.IsWindowMotion k r w δ fun s o => fingerRoll η M (rollAngle s) (u o))
    (hstart : ∀ o ∈ Icc 0 w, B.curve k (r + o) = fingerRoll η M (π / 2) (u o))
    (hn : ∀ i t, B.IsOutside k r w i t → ‖B.curve i t‖ ≤ M / 2)
    (hL : IsForgotten cls (h3.stage 1) (lineLoop (0, 2 * M))) :
    IsForgotten cls B (rolledLine (π / 2) (0, 2 * M)) := by
  have h0 : ∀ s, s ≤ 0 → ∀ o ∈ Icc 0 w,
      fingerRoll η M (rollAngle s) (u o) = B.curve k (r + o) :=
    fun s hs o ho => by rw [rollAngle_of_nonpos hs, hstart o ho]
  have h1 : ∀ s, 1 ≤ s → ∀ o ∈ Icc 0 w,
      fingerRoll η M (rollAngle s) (u o) = fingerRoll η M (rollAngle 1) (u o) :=
    fun s hs o _ => by rw [rollAngle_of_one_le hs, rollAngle_of_one_le le_rfl]
  let P : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun τ => rolledLine (rollAngle τ) (0, 2 * M)
  have hPne : ∀ τ s, Link.roll (rollAngle τ) (vertVector (0, 2 * M) (π * smoothTransition s)) ≠ 0 ∨
      sin (π * smoothTransition s) ≠ 0 := fun τ s =>
    (vertVector_ne_zero (0, 2 * M) (π * smoothTransition s)).imp_left fun hv e => hv (by
      rw [← norm_eq_zero, ← Link.norm_roll (rollAngle τ), e, norm_zero])
  have hP0 : P 0 = rolledLine (π / 2) (0, 2 * M) := by simp only [P, rollAngle_of_nonpos le_rfl]
  have hP1 : P 1 = lineLoop (0, 2 * M) := by
    simp only [P, rollAngle_of_one_le le_rfl, rolledLine_zero]
  rw [← hP0]
  refine (isForgotten_iff_transport (h3.avoidsPole_isotopy (h0 := h0) (h1 := h1)) (P := P)
    ?_ (fun τ s => norm_homPoint (hPne τ s)) (fun τ s hs => ?_) (fun τ s hs => ?_)
    (fun i τ s t => ?_) (fun τ hτ => ?_) (fun τ hτ => ?_)).1 (hP1 ▸ hL)
  · refine contDiff_homPoint ?_ ?_ fun z => hPne z.1 z.2
    · exact (Link.contDiff_roll.comp ((contDiff_rollAngle.comp contDiff_fst).prodMk
        (contDiff_vertVector.comp ((contDiff_const (c := ((0 : ℝ), 2 * M))).prodMk
          ((contDiff_const (c := π)).mul
            (smoothTransition.contDiff.comp (contDiff_snd (E := ℝ) (F := ℝ))))))) :)
    · exact (Real.contDiff_sin.comp
        ((contDiff_const (c := π)).mul
          (smoothTransition.contDiff.comp (contDiff_snd (E := ℝ) (F := ℝ)))) :)
  · have hz := sin_pi_smoothTransition_eq_zero.2 (.inl hs : s ≤ 0 ∨ 1 ≤ s)
    show homPoint _ _ = pole
    rw [hz, homPoint_zero_weight ((hPne τ s).resolve_right (by simp [hz]))]
  · have hz := sin_pi_smoothTransition_eq_zero.2 (.inr hs : s ≤ 0 ∨ 1 ≤ s)
    show homPoint _ _ = pole
    rw [hz, homPoint_zero_weight ((hPne τ s).resolve_right (by simp [hz]))]
  · refine (h3.isotopy_apply i τ t).trans_ne (toSphereThree_ne_homPoint (hPne τ s) fun hw e => ?_)
    have e₀ : h3.curve i τ t 0 = 0 := by rw [e]; simp [Link.roll, vertVector]
    have hline : cos (rollAngle τ) * h3.curve i τ t 1 + sin (rollAngle τ) * h3.curve i τ t 2 =
        2 * M := by
      rw [e]
      simp [Link.roll, vertVector]
      field_simp
      linear_combination
        (2 * M * sin (π * smoothTransition s)) * Real.sin_sq_add_cos_sq (rollAngle τ)
    rcases h3.curve_cases i τ t with ⟨-, -, e'⟩ | ⟨ht, e'⟩
    · rw [e'] at e₀ hline
      rw [(along_eq_zero hη hM).1 e₀, fingerRoll_at_zero] at hline
      simp at hline
      nlinarith [Real.sin_sq_add_cos_sq (rollAngle τ)]
    · rw [e'] at hline
      have h1 : |cos (rollAngle τ) * B.curve i t 1| ≤ M / 2 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          ((PiLp.norm_apply_le (B.curve i t) 1).trans (hn i t ht))
      have h2 : |sin (rollAngle τ) * B.curve i t 2| ≤ M / 2 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          ((PiLp.norm_apply_le (B.curve i t) 2).trans (hn i t ht))
      linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  · simp only [P, rollAngle_of_nonpos hτ, rollAngle_of_nonpos le_rfl]
  · simp only [P, rollAngle_of_one_le hτ, rollAngle_of_one_le le_rfl]

/-- The meridian of a straight crossing is forgotten where the swings agree. -/
theorem SwingsAgree.isForgotten_meridianLoop_straight (hF : IsMovieFunctor hsq cls)
    (hS : SwingsAgree cls) {k : Fin A.numComponents} {t₀ d a b : ℝ}
    (h : A.IsStraightCrossing k t₀ d a b) : IsForgotten cls A (meridianLoop 0 a b) := by
  obtain ⟨R₁, hR₁⟩ := (isCompact_iUnion fun i => (A.periodic i).compact_of_continuous one_ne_zero
    (A.smooth i).continuous).isBounded.exists_norm_le
  have hR : ∀ i t, ‖A.curve i t‖ ≤ R₁ := fun i t => hR₁ _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hR0 : 0 ≤ R₁ := (norm_nonneg _).trans (hR k t₀)
  have hd0 := h.width_pos
  have hd1 := h.width_lt
  obtain ⟨η, δ, hη, hδ, hp₀, hp₁, hmargin⟩ := h.exists_size
  obtain ⟨M, hM, hMeq⟩ : ∃ M > 0, M = 5 * (R₁ + 3) := ⟨_, by linarith, rfl⟩
  have hM2 : R₁ + 3 ≤ M / 2 := by linarith
  have h2 := h.isWindowMotion hη hδ hmargin (contDiff_fingerRise η M)
    (fingerRise_injective hη hM) (deriv_fingerRise_ne_zero hη hM)
    (fun τ _ hu => fingerRise_of_le_abs τ hu) (fingerRise_cases hM)
  have h3' := h.isWindowMotion hη hδ hmargin (Φ := fun s => fingerRoll η M (rollAngle s))
    ((contDiff_fingerRoll η M).comp
      ((contDiff_rollAngle.comp contDiff_fst).prodMk contDiff_snd) :)
    (fun s => fingerRoll_injective hη hM (rollAngle_mem s))
    (fun s => deriv_fingerRoll_ne_zero hη hM (rollAngle_mem s))
    (fun s _ hu => fingerRoll_of_le_abs (rollAngle s) hu)
    fun s => fingerRoll_cases hM (rollAngle_mem s)
  have hout : ∀ i t, A.IsOutside k (t₀ - d) (2 * d) i t → ‖(h2.stage 1).curve i t‖ ≤ R₁ :=
    fun i t ht => (congrArg norm (h2.curve_of_isOutside 1 ht)).trans_le (hR i t)
  refine isForgotten_meridianLoop_of_rise h hη h2 ?_
  refine (isForgotten_meridianLoop_iff_rolledLine hM h.lt_zero h.zero_lt fun i t e₀ => ?_).2 ?_
  · change h2.curve i 1 t 0 = 0 at e₀
    rcases h2.curve_cases i 1 t with ⟨-, -, e⟩ | ⟨ht, e⟩ <;> rw [e] at e₀
    · refine .inl (e.trans ?_)
      rw [fingerRise_apply_zero_eq_zero hη hM e₀, fingerRise_of_one_le le_rfl, fingerRoll_at_zero]
      simp
    · exact .inr ⟨(hout i t ht).trans (by linarith),
        fun hy => h.not_mem_of_isOutside ht e₀ (by
          change h2.curve i 1 t 1 ∈ Icc a b at hy
          rwa [e] at hy)⟩
  have h3 := h2.restage h3' 1
  refine isForgotten_rolledLine_of_roll hη hM h3
    (fun o ho => (h2.curve_window 1 ho).trans (fingerRise_of_one_le le_rfl _))
    (fun i t ht => (hout i t ht).trans (by linarith)) ?_
  -- the finger in the plane
  have hwin : ∀ o ∈ Icc 0 (2 * d), (h3.stage 1).curve k (t₀ - d + o) =
      fingerRoll η M 0 (A.crossingParam k t₀ d η o) := fun o ho => by
    rw [← rollAngle_of_one_le le_rfl]
    exact h3.curve_window 1 ho
  have hrest : ∀ i t, (h3.stage 1).IsOutside k (t₀ - d) (2 * d) i t →
      ‖(h3.stage 1).curve i t‖ ≤ R₁ := fun i t ht =>
    (congrArg norm (h3.curve_of_isOutside 1 ht)).trans_le (hout i t ht)
  have hbd : ∀ o ∈ Icc 0 (2 * d), η * |A.crossingParam k t₀ d η o| ≤ R₁ := fun o _ => by
    rw [Link.crossingParam, abs_div, abs_of_pos hη, mul_div_cancel₀ _ hη.ne']
    exact (PiLp.norm_apply_le (A.curve k (t₀ - d + o)) 0).trans (hR _ _)
  have hc0 : d ∈ Icc 0 (2 * d) := ⟨hd0.le, by linarith⟩
  exact hS.isForgotten_lineLoop_finger (L := h3.stage 1) hF (by linarith) (by linarith) hη hR0
    hMeq.ge (Link.contDiff_crossingParam (η := η)) (h.crossingParam_injOn hη)
    (fun o ho => h.deriv_crossingParam hη ho) hc0
    ((h.crossingParam_eq_zero hη hc0).2 rfl) hp₀ hp₁ hbd hwin hrest

/-- The meridians of plain crossings are forgotten where the swings agree. -/
theorem SwingsAgree.isForgotten_meridianLoop (hF : IsMovieFunctor hsq cls)
    (hS : SwingsAgree cls) {i : Fin A.numComponents} {t₀ a b : ℝ}
    (h : A.IsPlainCrossing i t₀ a b) :
    IsForgotten cls A (meridianLoop (A.shadow i t₀).1 a b) :=
  isForgotten_meridianLoop_of_straight h fun _ _ _ _ _ _ hB =>
    hS.isForgotten_meridianLoop_straight hF hB

end ClarkMorrisonWalker

end Canon

end
