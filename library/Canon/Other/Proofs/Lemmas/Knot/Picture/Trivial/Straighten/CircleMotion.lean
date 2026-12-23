import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircledArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Polar
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RestingMotion

/-!
# A descending circle is moved out of the arcs and made small

Given a motion of the other components inside the disc, a descending circle among descending arcs
moves along: while the arcs below it are lowered and those above raised, the circle is unknotted
in the gap, shrunk, carried to a place over which no arc passes and lifted above everything; then
the arcs come back and do their motion, and the circle comes down to the middle of the picture,
seen as an embedded curve as small as wanted.

## Main results

* `Canon.Link.CircledArcs.exists_circleMotion`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.Link.CircledArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- The `k`-th of eight successive phases of the time. -/
private def phase (k : ℕ) (τ : ℝ) : ℝ := Real.smoothTransition (8 * τ - k)

private theorem phase_mem (k : ℕ) (τ : ℝ) : phase k τ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem contDiff_phase (k : ℕ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => phase k q.1 :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)

private theorem phase_eq_one {k l : ℕ} {τ : ℝ} (hkl : k < l) (h : phase l τ ≠ 0) :
    phase k τ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 0 < 8 * τ - l := lt_of_not_ge fun h' => h (Real.smoothTransition.zero_of_nonpos h')
  have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  linarith

private theorem phase_eq_zero {k l : ℕ} {τ : ℝ} (hkl : k < l) (h : phase k τ ≠ 1) :
    phase l τ = 0 :=
  by_contra fun h' => h (phase_eq_one hkl h')

private theorem phase_zero (k : ℕ) : phase k 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

private theorem phase_one {k : ℕ} (h : k ≤ 7) : phase k 1 = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : (k : ℝ) ≤ 7 := by exact_mod_cast h
  linarith

private theorem re_im_eq (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧ ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

/-- The motion of space that turns the plane at the height `h` by `ν φ h` and then tilts by `β`,
applied to a point. -/
private def tilt (φ : ℝ → ℝ) (ν β : ℝ) (x : ℂ × ℝ) : ℂ × ℝ :=
  let w := Complex.exp ((ν * φ x.2 : ℝ) * Complex.I) * x.1
  (((w.re * Real.cos β - x.2 * Real.sin β : ℝ) : ℂ) + (w.im : ℂ) * Complex.I,
    w.re * Real.sin β + x.2 * Real.cos β)

private theorem tilt_injective (φ : ℝ → ℝ) (ν β : ℝ) : Injective (tilt φ ν β) := by
  rintro ⟨p, h⟩ ⟨p', h'⟩ e
  set w := Complex.exp ((ν * φ h : ℝ) * Complex.I) * p
  set w' := Complex.exp ((ν * φ h' : ℝ) * Complex.I) * p'
  have e₁ : w.re * Real.cos β - h * Real.sin β = w'.re * Real.cos β - h' * Real.sin β := by
    have := congrArg (fun v : ℂ × ℝ => v.1.re) e
    simp only [tilt, (re_im_eq _ _).1] at this
    exact this
  have e₂ : w.im = w'.im := by
    have := congrArg (fun v : ℂ × ℝ => v.1.im) e
    simp only [tilt, (re_im_eq _ _).2] at this
    exact this
  have e₃ : w.re * Real.sin β + h * Real.cos β = w'.re * Real.sin β + h' * Real.cos β :=
    congrArg Prod.snd e
  have hcs := Real.sin_sq_add_cos_sq β
  have hre : w.re = w'.re := by
    linear_combination Real.cos β * e₁ + Real.sin β * e₃ + (w'.re - w.re) * hcs
  have hh : h = h' := by
    linear_combination -Real.sin β * e₁ + Real.cos β * e₃ + (h' - h) * hcs
  subst hh
  have hw : w = w' := Complex.ext hre e₂
  exact Prod.ext (mul_left_cancel₀ (Complex.exp_ne_zero _) hw) rfl

/-- The velocity of a tilted curve stops only with that of the curve. -/
private theorem deriv_tilt_ne_zero {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {ν β : ℝ} {p : ℝ → ℂ}
    {h : ℝ → ℝ} {s : ℝ} {p' : ℂ} {h' : ℝ} (hp : HasDerivAt p p' s) (hh : HasDerivAt h h' s)
    (hne : p' ≠ 0 ∨ h' ≠ 0) {v : ℂ} {y : ℝ}
    (hv : HasDerivAt (fun x => (tilt φ ν β (p x, h x)).1) v s)
    (hy : HasDerivAt (fun x => (tilt φ ν β (p x, h x)).2) y s) : v ≠ 0 ∨ y ≠ 0 := by
  set w := fun x => Complex.exp ((ν * φ (h x) : ℝ) * Complex.I) * p x with hw
  have hθ : HasDerivAt (fun x => ν * φ (h x)) (ν * (deriv φ (h s) * h')) s :=
    (((hφ _).hasDerivAt.comp s hh).const_mul ν)
  have hwd := ((hθ.ofReal_comp.mul_const Complex.I).cexp.mul hp)
  set w' := Complex.exp ((ν * φ (h s) : ℝ) * Complex.I) *
    (((ν * (deriv φ (h s) * h') : ℝ) : ℂ) * Complex.I) * p s +
      Complex.exp ((ν * φ (h s) : ℝ) * Complex.I) * p' with hw'
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hwd
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hwd
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_def, Pi.mul_apply] at hre him
  have hy' : y = w'.re * Real.sin β + h' * Real.cos β :=
    hy.unique ((hre.mul_const _).add (hh.mul_const _))
  have hv' : v = ((w'.re * Real.cos β - h' * Real.sin β : ℝ) : ℂ) + (w'.im : ℂ) * Complex.I :=
    hv.unique (((hre.mul_const _).sub (hh.mul_const _)).ofReal_comp.add
      (him.ofReal_comp.mul_const Complex.I))
  by_contra hboth
  simp only [not_or, ne_eq, not_not] at hboth
  obtain ⟨hv0, hy0⟩ := hboth
  rw [hv0] at hv'
  rw [hy0] at hy'
  have e₁ : w'.re * Real.cos β - h' * Real.sin β = 0 := by
    have := congrArg Complex.re hv'
    rw [(re_im_eq _ _).1, Complex.zero_re] at this
    exact this.symm
  have e₂ : w'.im = 0 := by
    have := congrArg Complex.im hv'
    rw [(re_im_eq _ _).2, Complex.zero_im] at this
    exact this.symm
  have hcs := Real.sin_sq_add_cos_sq β
  have hre0 : w'.re = 0 := by
    linear_combination Real.cos β * e₁ - Real.sin β * hy' - w'.re * hcs
  have hh0 : h' = 0 := by
    linear_combination -Real.sin β * e₁ - Real.cos β * hy' - h' * hcs
  have hw0 : w' = 0 := Complex.ext hre0 e₂
  rw [hw', hh0] at hw0
  simp [Complex.exp_ne_zero] at hw0
  exact hne.elim (fun h => h hw0) fun h => h hh0

private theorem norm_tilt_le (φ : ℝ → ℝ) (ν β : ℝ) (x : ℂ × ℝ) :
    ‖(tilt φ ν β x).1‖ ≤ ‖x.1‖ + |x.2| ∧ |(tilt φ ν β x).2| ≤ ‖x.1‖ + |x.2| := by
  obtain ⟨p, h⟩ := x
  set w := Complex.exp ((ν * φ h : ℝ) * Complex.I) * p with hw
  have hn : ‖w‖ = ‖p‖ := by rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [Complex.sq_norm]
    show Complex.normSq (((w.re * Real.cos β - h * Real.sin β : ℝ) : ℂ) + (w.im : ℂ) * Complex.I)
      ≤ _
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    rw [← hn]
    have h2 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    have hcs := Real.sin_sq_add_cos_sq β
    have hcross : |w.re| * |h| ≤ ‖w‖ * |h| :=
      mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (abs_nonneg _)
    nlinarith [sq_nonneg (w.re * Real.sin β + h * Real.cos β), sq_abs h,
      mul_nonneg (norm_nonneg w) (abs_nonneg h)]
  · show |w.re * Real.sin β + h * Real.cos β| ≤ ‖p‖ + |h|
    calc |w.re * Real.sin β + h * Real.cos β|
        ≤ |w.re| * |Real.sin β| + |h| * |Real.cos β| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖p‖ * 1 + |h| * 1 := add_le_add
          (mul_le_mul (hn ▸ Complex.abs_re_le_norm w) (Real.abs_sin_le_one β) (abs_nonneg _)
            (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) (abs_nonneg _))
      _ = _ := by ring

private theorem tilt_zero_angle (φ : ℝ → ℝ) (ν : ℝ) (x : ℂ × ℝ) :
    ‖(tilt φ ν 0 x).1‖ = ‖x.1‖ ∧ (tilt φ ν 0 x).2 = x.2 := by
  simp only [tilt, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add,
    Complex.re_add_im, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, and_self]

variable (A : L.CircledArcs c r m)

/-- Below the circle the shift is downwards, above it upwards. -/
private def sign (j : Fin m) : ℝ := if (j : ℕ) < A.pos then -1 else 1

private theorem sign_le {j j' : Fin m} (h : j ≤ j') : A.sign j ≤ A.sign j' := by
  have h' : (j : ℕ) ≤ (j' : ℕ) := h
  unfold sign
  split_ifs <;> linarith

/-- A shift of the heights that is the sign of each arc over a disc and none near the rim. -/
private theorem exists_shift {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') (hR'r : R' < r) :
    ∃ W : Fin (L.without A.circle).numComponents → ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (W k)) ∧ (∀ k, Periodic (W k) 1) ∧
      (∀ j, ∀ s ∈ Icc (A.arcs.lo j) (A.arcs.hi j),
        (L.without A.circle).sqDist c (A.arcs.comp j) s ≤ R ^ 2 →
          W (A.arcs.comp j) s = A.sign j) ∧
      ∀ k s, R' ^ 2 ≤ (L.without A.circle).sqDist c k s → W k s = 0 := by
  have hgap : 0 < R' ^ 2 - R ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hRR' hR.le two_ne_zero)
  have hR' : R' ^ 2 < r ^ 2 := pow_lt_pow_left₀ hR'r (hR.trans hRR').le two_ne_zero
  set χ := fun d : ℝ => Real.smoothTransition ((R' ^ 2 - d) / (R' ^ 2 - R ^ 2)) with hχ
  have hχ0 : ∀ d, R' ^ 2 ≤ d → χ d = 0 := fun d hd =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hd) hgap.le)
  have hχ1 : ∀ d, d ≤ R ^ 2 → χ d = 1 := fun d hd =>
    Real.smoothTransition.one_of_one_le ((one_le_div hgap).2 (by linarith))
  obtain ⟨η, hη, hηlo, hηhi⟩ : ∃ η > (0 : ℝ),
      (∀ j, ∀ s, |s - A.arcs.lo j| ≤ 2 * η → R' ^ 2 < (L.without A.circle).sqDist c (A.arcs.comp j) s) ∧
      ∀ j, ∀ s, |s - A.arcs.hi j| ≤ 2 * η → R' ^ 2 < (L.without A.circle).sqDist c (A.arcs.comp j) s := by
    have key : ∀ j x, (L.without A.circle).sqDist c (A.arcs.comp j) x = r ^ 2 → ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ s, |s - x| ≤ 2 * η → R' ^ 2 < (L.without A.circle).sqDist c (A.arcs.comp j) s := fun j x hx => by
      obtain ⟨d, hd, hP⟩ := Metric.eventually_nhds_iff.1
        (((L.without A.circle).continuous_sqDist c (A.arcs.comp j)).continuousAt.eventually
          (lt_mem_nhds (hx ▸ hR' : R' ^ 2 < (L.without A.circle).sqDist c (A.arcs.comp j) x)))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hd))] with η hη s hs
      exact hP (by rw [Real.dist_eq]; linarith)
    obtain ⟨η, h0, h1, h2⟩ := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_all.2 fun j => key j _ (A.arcs.sqDist_lo j)).and
        (eventually_all.2 fun j => key j _ (A.arcs.sqDist_hi j))) |>.exists
    exact ⟨η, h0, h1, h2⟩
  obtain ⟨W, hW, hWper, hWeq, hW0⟩ := A.arcs.exists_displacement
    (lo' := fun j => A.arcs.lo j + η / 2) (hi' := fun j => A.arcs.hi j - η / 2)
    (fun j => by linarith) (fun j => by linarith)
    (f := fun j w => A.sign j * endsWeight (A.arcs.lo j) (A.arcs.hi j) η w.2 *
      χ ((L.without A.circle).sqDist c (A.arcs.comp j) w.2))
    (fun j => ((contDiff_const.mul ((contDiff_endsWeight _ _ _).comp contDiff_snd))).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub
        (((((L.without A.circle).contDiff_shadow_infty _).fst.sub contDiff_const).pow 2).add
          ((((L.without A.circle).contDiff_shadow_infty _).snd.sub contDiff_const).pow 2) |>.comp
            contDiff_snd)).div_const _)))
    (fun j τ s hs => by
      rw [endsWeight_eq_zero hη, mul_zero, zero_mul]
      rcases not_and_or.1 hs with h | h <;> [left; right] <;> dsimp only at h ⊢ <;> linarith)
  have hval : ∀ j, ∀ s ∈ Icc (A.arcs.lo j) (A.arcs.hi j),
      W (A.arcs.comp j) (0, s) = A.sign j * χ ((L.without A.circle).sqDist c (A.arcs.comp j) s) := fun j s hs => by
    rw [hWeq j 0 s hs]
    by_cases h : s ≤ A.arcs.lo j + 2 * η ∨ A.arcs.hi j - 2 * η ≤ s
    · have : R' ^ 2 < (L.without A.circle).sqDist c (A.arcs.comp j) s := by
        rcases h with h | h
        · exact hηlo j s (abs_le.2 ⟨by linarith [hs.1], by linarith⟩)
        · exact hηhi j s (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩)
      simp [hχ0 _ this.le]
    · obtain ⟨h₁, h₂⟩ := not_or.1 h
      rw [endsWeight_eq_one hη (not_le.1 h₁).le (not_le.1 h₂).le, mul_one]
  refine ⟨fun k s => W k (0, s), fun k => (hW k).comp (contDiff_const.prodMk contDiff_id),
    fun k s => hWper k 0 s, fun j s hs hd => (hval j s hs).trans (by rw [hχ1 _ hd, mul_one]),
    fun k s hd => ?_⟩
  by_cases h : ∀ j, A.arcs.comp j = k → ∀ i : ℤ,
      s + i ∉ Ioo (A.arcs.lo j + η / 2) (A.arcs.hi j - η / 2)
  · exact hW0 k 0 s h
  push Not at h
  obtain ⟨j, rfl, i, hi⟩ := h
  have hper : W (A.arcs.comp j) (0, s + i) = W (A.arcs.comp j) (0, s) := by
    simpa using Periodic.int_mul (f := fun t => W (A.arcs.comp j) (0, t))
      (fun t => hWper (A.arcs.comp j) 0 t) i s
  show W (A.arcs.comp j) (0, s) = 0
  rw [← hper, hval j _ ⟨by linarith [hi.1], by linarith [hi.2]⟩,
    hχ0 _ (by rwa [sqDist, (L.without A.circle).shadow_add_int]), mul_zero]

/-- A point of a circle near the rim over which no arc passes, with a margin. -/
private theorem exists_freePlace {ρ : ℝ} {a b : Fin m → ℝ} (hC : A.arcs.IsCore ρ a b) {R : ℝ}
    (hR : ρ < R) (hRr : R < r) : ∃ (P : ℂ) (d : ℝ), ‖P‖ = R ∧ 0 < d ∧
      ∀ k s v, (L.without A.circle).shadow k s = ((P + v).re + c.1, (P + v).im + c.2) →
        d ≤ ‖v‖ := by
  have hR0 : 0 < R := hC.pos.trans hR
  set S : Set (ℝ × ℝ) := ⋃ j, (L.without A.circle).shadow (A.arcs.comp j) ''
    {s ∈ Icc (A.arcs.lo j) (A.arcs.hi j) | (L.without A.circle).sqDist c (A.arcs.comp j) s = R ^ 2}
  have hS : S.Finite := finite_iUnion fun j => Set.Finite.image _ (by
    have hd : ∀ s, HasDerivAt ((L.without A.circle).sqDist c (A.arcs.comp j))
        (2 * (L.without A.circle).radialSpeed c (A.arcs.comp j) s) s := (L.without A.circle).hasDerivAt_sqDist_self c _
    have hcont := (L.without A.circle).continuous_sqDist c (A.arcs.comp j)
    have hanti : StrictAntiOn ((L.without A.circle).sqDist c (A.arcs.comp j)) (Icc (A.arcs.lo j) (a j)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun s hs => by
        rw [interior_Icc] at hs
        rw [(hd s).deriv]
        linarith [hC.speed_neg j s (Ioo_subset_Icc_self hs)]
    have hmono : StrictMonoOn ((L.without A.circle).sqDist c (A.arcs.comp j)) (Icc (b j) (A.arcs.hi j)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun s hs => by
        rw [interior_Icc] at hs
        rw [(hd s).deriv]
        linarith [hC.speed_pos j s (Ioo_subset_Icc_self hs)]
    refine (Set.Finite.union
      (Set.Subsingleton.finite (s := {s ∈ Icc (A.arcs.lo j) (a j) |
        (L.without A.circle).sqDist c (A.arcs.comp j) s = R ^ 2})
        fun x hx y hy => hanti.injOn hx.1 hy.1 (hx.2.trans hy.2.symm))
      (Set.Subsingleton.finite (s := {s ∈ Icc (b j) (A.arcs.hi j) |
        (L.without A.circle).sqDist c (A.arcs.comp j) s = R ^ 2})
        fun x hx y hy => hmono.injOn hx.1 hy.1 (hx.2.trans hy.2.symm))).subset fun s hs => ?_
    have hout : s ∉ Ioo (a j) (b j) := fun h => by
      have := (hC.mem_iff j s hs.1).2 h
      exact (show (L.without A.circle).sqDist c (A.arcs.comp j) s < ρ ^ 2 from this).not_ge
        (hs.2 ▸ pow_le_pow_left₀ hC.pos.le hR.le 2)
    rcases not_and_or.1 hout with h | h
    · exact .inl ⟨⟨hs.1.1, not_lt.1 h⟩, hs.2⟩
    · exact .inr ⟨⟨not_lt.1 h, hs.1.2⟩, hs.2⟩)
  obtain ⟨θ, -, hn⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1, circlePlanePoint c R θ ∉ S := by
    have hinf : ((circlePlanePoint c R) '' Ioo 0 1).Infinite :=
      (Ioo_infinite zero_lt_one).image fun x hx y hy e =>
        (circlePlanePoint_inj hR0 hR0 e (abs_lt.2 ⟨by linarith [hx.1, hy.2, Real.two_le_pi],
          by linarith [hx.2, hy.1, Real.two_le_pi]⟩)).2
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hn⟩ := (hinf.sdiff hS).nonempty
    exact ⟨θ, hθ, hn⟩
  set P := (R : ℂ) * Complex.exp (θ * Complex.I) with hP
  have hPp : circlePlanePoint c R θ = (P.re + c.1, P.im + c.2) := by
    simp [hP, circlePlanePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm]
  have hPnorm : ‖P‖ = R := by
    rw [hP, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR0.le]
  set K : Set (ℝ × ℝ) := ⋃ j, (L.without A.circle).shadow (A.arcs.comp j) '' Icc (A.arcs.lo j) (A.arcs.hi j)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j =>
    (isCompact_Icc.image ((L.without A.circle).contDiff_shadow_infty _).continuous).isClosed
  have hPK : circlePlanePoint c R θ ∉ K := fun h => by
    obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 h
    exact hn (mem_iUnion.2 ⟨j, s, ⟨hs, by rw [sqDist, e, sqDist_circlePlanePoint]⟩, e⟩)
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hPK
  refine ⟨P, min d (r - R), hPnorm, lt_min hd (sub_pos.2 hRr), fun k s v e => ?_⟩
  by_contra! hv
  have hvd := lt_of_lt_of_le hv (min_le_left _ _)
  have hvr := lt_of_lt_of_le hv (min_le_right _ _)
  have hmem : (L.without A.circle).shadow k s ∈ roundDisc c r := by
    show (_ - c.1) ^ 2 + (_ - c.2) ^ 2 ≤ r ^ 2
    rw [e]
    simp only [add_sub_cancel_right]
    have : ‖P + v‖ ≤ r := (norm_add_le _ _).trans (by linarith)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    nlinarith
  obtain ⟨j, rfl, i, hi⟩ := A.arcs.cover k s hmem
  have hin : ((P + v).re + c.1, (P + v).im + c.2) ∈ K :=
    mem_iUnion.2 ⟨j, s + i, hi, by rw [(L.without A.circle).shadow_add_int, e]⟩
  refine hball ?_ hin
  rw [Metric.mem_ball, hPp, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Complex.add_re, Complex.add_im]
  refine max_lt ?_ ?_
  · rw [show P.re + v.re + c.1 - (P.re + c.1) = v.re by ring]
    exact (Complex.abs_re_le_norm v).trans_lt hvd
  · rw [show P.im + v.im + c.2 - (P.im + c.2) = v.im by ring]
    exact (Complex.abs_im_le_norm v).trans_lt hvd

/-- A continuous periodic function is bounded. -/
private theorem exists_bound {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (hper : ∀ i, Periodic (f i) 1) : ∃ M, ∀ i s, |f i s| ≤ M := by
  have := Fintype.ofFinite ι
  choose M hM using fun i =>
    (Function.Periodic.compact_of_continuous (hper i) one_ne_zero (hf i)).isBounded.exists_norm_le
  refine ⟨∑ i, |M i|, fun i s => ?_⟩
  exact ((hM i _ (mem_range_self s)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
/-- The path of the circle: at first it rests, during the second phase it is unknotted and shrunk
where it is, then it is tilted, carried to the free place, lifted to the height `top` and at the
end brought back over the middle. -/
private structure IsCirclePath (M R d top δ : ℝ) (Q : ℂ) (x : ℝ × ℝ → ℂ) (y : ℝ × ℝ → ℝ) :
    Prop where
  contDiff_plane : ContDiff ℝ ∞ x
  contDiff_height : ContDiff ℝ ∞ y
  periodic : ∀ τ t, x (τ, t + 1) = x (τ, t) ∧ y (τ, t + 1) = y (τ, t)
  injective : ∀ τ t t', x (τ, t) = x (τ, t') → y (τ, t) = y (τ, t') → ∃ i : ℤ, t' = t + i
  immersed : ∀ τ t, deriv (fun u => x (τ, u)) t ≠ 0 ∨ deriv (fun u => y (τ, u)) t ≠ 0
  initial : ∀ τ t, phase 1 τ = 0 →
    L.shadow A.circle t = ((x (τ, t)).re + c.1, (x (τ, t)).im + c.2) ∧
      L.curve A.circle t 2 = y (τ, t)
  inside : ∀ q, ‖x q‖ < R
  gap : ∀ q : ℝ × ℝ, phase 4 q.1 = 0 → |y q| ≤ M + 1
  free : ∀ q : ℝ × ℝ, phase 4 q.1 ≠ 0 → phase 6 q.1 = 0 → ‖x q - Q‖ < d
  high : ∀ q : ℝ × ℝ, phase 6 q.1 ≠ 0 → top - 1 ≤ y q
  final_small : ∀ t, ‖x (1, t)‖ < δ
  final_injective : ∀ t t', x (1, t) = x (1, t') → ∃ i : ℤ, t' = t + i
  final_immersed : ∀ t, deriv (fun u => x (1, u)) t ≠ 0

/-- The circle has a path. -/
private theorem exists_circlePath {ρ M R R₁ d top δ : ℝ} {Q : ℂ}
    (hρ : ∀ s, ‖A.loop s‖ ≤ ρ) (hρR : ρ < R) (hR₁ : 0 ≤ R₁) (hR₁R : R₁ < R) (hQ : ‖Q‖ = R₁)
    (hd : 0 < d) (hδ : 0 < δ) (hM : 1 ≤ M) (hMz : ∀ s, |A.loopHeight s| ≤ M) :
    ∃ x y, A.IsCirclePath M R d top δ Q x y := by
  set p := A.loop with hpdef
  set z := A.loopHeight with hzdef
  have hloop := A.isDescendingLoop
  obtain ⟨g, φ, hg, hgper, hgI, hφ, hmuinj, hmuimm, hsideinj, hsideimm⟩ := hloop.exists_profile
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  set N := ρ + M with hN
  obtain ⟨ε, hε, hεd, hεδ, hεone, hεR, hε1⟩ : ∃ ε, 0 < ε ∧ ε * N < d ∧ ε * N < δ ∧ ε * N < 1 ∧
      ε * N < R - R₁ ∧ ε ≤ 1 := by
    have key : ∀ u : ℝ, 0 < u → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * N < u := fun u hu =>
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simpa)))
    obtain ⟨ε, e0, e1, e2, e3, e4, e5⟩ := (eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Ioi 0)).and ((key d hd).and ((key δ hδ).and ((key 1 one_pos).and
        ((key _ (sub_pos.2 hR₁R)).and
          (Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one))))))
      |>.exists
    exact ⟨ε, e0, e1, e2, e3, e4, e5⟩
  set lam := fun τ => 1 - (1 - ε) * phase 1 τ with hlam
  set β := fun τ => phase 2 τ * (Real.pi / 2) with hβ
  set o := fun τ => ((phase 3 τ * (1 - phase 7 τ) : ℝ) : ℂ) * Q with ho
  set H := fun q : ℝ × ℝ => (1 - phase 1 q.1) * z (A.loopParam q.2) +
    phase 1 q.1 * g (A.loopParam q.2) with hH
  set T := fun q : ℝ × ℝ => tilt φ (phase 1 q.1) (β q.1) (p (A.loopParam q.2), H q) with hT
  set x := fun q : ℝ × ℝ => o q.1 + (lam q.1 : ℂ) * (T q).1 with hx
  set y := fun q : ℝ × ℝ => phase 4 q.1 * top + lam q.1 * (T q).2 with hy
  -- smoothness
  have hph := contDiff_phase
  have hlp : ContDiff ℝ ∞ fun q : ℝ × ℝ => A.loopParam q.2 :=
    contDiff_const.mul (contDiff_snd.sub contDiff_const)
  have hHs : ContDiff ℝ ∞ H :=
    ((contDiff_const.sub (hph 1)).mul (hloop.contDiff_height.comp hlp)).add
      ((hph 1).mul (hg.comp hlp))
  have hβs : ContDiff ℝ ∞ fun q : ℝ × ℝ => β q.1 := (hph 2).mul contDiff_const
  have hws : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      Complex.exp ((phase 1 q.1 * φ (H q) : ℝ) * Complex.I) * p (A.loopParam q.2) :=
    ((Complex.ofRealCLM.contDiff.comp ((hph 1).mul (hφ.comp hHs))).mul contDiff_const).cexp.mul
      (hloop.contDiff_shadow.comp hlp)
  have hT1 : ContDiff ℝ ∞ fun q => (T q).1 :=
    (Complex.ofRealCLM.contDiff.comp
      (((Complex.reCLM.contDiff.comp hws).mul (Real.contDiff_cos.comp hβs)).sub
        (hHs.mul (Real.contDiff_sin.comp hβs)))).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hws)).mul contDiff_const)
  have hT2 : ContDiff ℝ ∞ fun q => (T q).2 :=
    ((Complex.reCLM.contDiff.comp hws).mul (Real.contDiff_sin.comp hβs)).add
      (hHs.mul (Real.contDiff_cos.comp hβs))
  have hlams : ContDiff ℝ ∞ fun q : ℝ × ℝ => lam q.1 :=
    contDiff_const.sub (contDiff_const.mul (hph 1))
  have hxs : ContDiff ℝ ∞ x :=
    ((Complex.ofRealCLM.contDiff.comp ((hph 3).mul (contDiff_const.sub (hph 7)))).mul
      contDiff_const).add ((Complex.ofRealCLM.contDiff.comp hlams).mul hT1)
  have hys : ContDiff ℝ ∞ y := ((hph 4).mul contDiff_const).add (hlams.mul hT2)
  -- bounds
  have hlamI : ∀ τ, 0 < lam τ ∧ lam τ ≤ 1 := fun τ => by
    obtain ⟨h₁, h₂⟩ := phase_mem 1 τ
    constructor <;> simp only [hlam] <;> nlinarith
  have hlamε : ∀ τ, phase 1 τ = 1 → lam τ = ε := fun τ h => by simp [hlam, h]
  have hHb : ∀ q, |H q| ≤ M := fun q => by
    obtain ⟨h₁, h₂⟩ := phase_mem 1 q.1
    have hz1 := abs_le.1 (hMz (A.loopParam q.2))
    obtain ⟨hg1, hg2⟩ := hgI (A.loopParam q.2)
    rw [abs_le]
    constructor <;> simp only [hH] <;> nlinarith
  have hTb : ∀ q, ‖(T q).1‖ ≤ N ∧ |(T q).2| ≤ N := fun q => by
    obtain ⟨h₁, h₂⟩ := norm_tilt_le φ (phase 1 q.1) (β q.1) (p (A.loopParam q.2), H q)
    have := add_le_add (hρ (A.loopParam q.2)) (hHb q)
    exact ⟨h₁.trans this, h₂.trans this⟩
  have hsmall : ∀ q : ℝ × ℝ, phase 2 q.1 ≠ 0 →
      ‖(lam q.1 : ℂ) * (T q).1‖ ≤ ε * N ∧ |lam q.1 * (T q).2| ≤ ε * N := fun q h => by
    rw [norm_mul, Complex.norm_real, abs_mul, Real.norm_eq_abs,
      hlamε _ (phase_eq_one (by norm_num) h), abs_of_pos hε]
    exact ⟨mul_le_mul_of_nonneg_left (hTb q).1 hε.le, mul_le_mul_of_nonneg_left (hTb q).2 hε.le⟩
  have hflat : ∀ q : ℝ × ℝ, phase 2 q.1 = 0 → o q.1 = 0 ∧
      ‖(T q).1‖ = ‖p (A.loopParam q.2)‖ ∧ (T q).2 = H q := fun q h => by
    have h3 : phase 3 q.1 = 0 := phase_eq_zero (k := 2) (by norm_num) (by simp [h])
    have hb : β q.1 = 0 := by simp [hβ, h]
    refine ⟨by simp [ho, h3], ?_⟩
    simp only [hT, hb]
    exact tilt_zero_angle φ _ _
  have hone : ∀ k ≤ 7, phase k 1 = 1 := fun k hk => phase_one hk
  have hlp1 : ∀ t, ∃ i : ℤ, A.loopParam (t + 1) = A.loopParam t + i := fun t => by
    rcases A.dir_eq with h | h
    · exact ⟨1, by simp [loopParam, h]; ring⟩
    · exact ⟨-1, by simp [loopParam, h]; ring⟩
  have hTper : ∀ τ t, T (τ, t + 1) = T (τ, t) := fun τ t => by
    obtain ⟨i, hi⟩ := hlp1 t
    have h1 : p (A.loopParam t + i) = p (A.loopParam t) := by
      simpa using hloop.periodic_shadow.int_mul i (A.loopParam t)
    have h2 : z (A.loopParam t + i) = z (A.loopParam t) := by
      simpa using hloop.periodic_height.int_mul i (A.loopParam t)
    have h3 : g (A.loopParam t + i) = g (A.loopParam t) := by
      simpa using hgper.int_mul i (A.loopParam t)
    simp only [hT, hH, hi, h1, h2, h3]
  have hlp' : ∀ t, HasDerivAt A.loopParam A.dir t := fun t => by
    simpa [loopParam] using! ((hasDerivAt_id' t).sub_const A.base).const_mul A.dir
  have hd0 : A.dir ≠ 0 := by rcases A.dir_eq with h | h <;> simp [h]
  have hend : ∀ t, x (1, t) = (ε : ℂ) * ((-g (A.loopParam t) : ℝ) +
      ((Complex.exp (φ (g (A.loopParam t)) * Complex.I) * p (A.loopParam t)).im : ℂ) *
        Complex.I) := fun t => by
    simp [hx, ho, hT, tilt, hH, hlam, hβ, hone]
  refine ⟨x, y, hxs, hys, fun τ t => ⟨by simp only [hx, hTper], by simp only [hy, hTper]⟩,
    fun τ t t' e1 e2 => ?_, fun τ t => ?_, fun τ t h1 => ?_, fun q => ?_, fun q h4 => ?_,
    fun q h4 h6 => ?_, fun q h6 => ?_, fun t => ?_, fun t t' e => ?_, fun t => ?_⟩
  · simp only [hx, add_right_inj, mul_right_inj' (Complex.ofReal_ne_zero.2 (hlamI τ).1.ne')] at e1
    simp only [hy, add_right_inj, mul_right_inj' (hlamI τ).1.ne'] at e2
    have := tilt_injective _ _ _ (Prod.ext e1 e2)
    obtain ⟨i, hi⟩ := hmuinj _ (phase_mem 1 τ) _ _ (congrArg Prod.fst this)
      (congrArg Prod.snd this)
    exact A.exists_int_of_loopParam hi
  · have hpd := (hloop.contDiff_shadow.differentiable (by simp) (A.loopParam t)).hasDerivAt.scomp
      t (hlp' t)
    have hHd : HasDerivAt (fun u => H (τ, u))
        (A.dir * ((1 - phase 1 τ) * deriv z (A.loopParam t) +
          phase 1 τ * deriv g (A.loopParam t))) t := by
      refine ((((hloop.contDiff_height.differentiable (by simp) _).hasDerivAt.comp t
        (hlp' t)).const_mul (1 - phase 1 τ)).add (((hg.differentiable (by simp) _).hasDerivAt.comp t
        (hlp' t)).const_mul (phase 1 τ))).congr_deriv ?_
      ring
    have hne : A.dir • deriv p (A.loopParam t) ≠ 0 ∨ A.dir * ((1 - phase 1 τ) *
        deriv z (A.loopParam t) + phase 1 τ * deriv g (A.loopParam t)) ≠ 0 :=
      (hmuimm _ (phase_mem 1 τ) (A.loopParam t)).imp (smul_ne_zero hd0) (mul_ne_zero hd0)
    have hv := hasDerivAt_param (f := fun q => (T q).1) (τ := τ) (t := t)
      (hT1.differentiable (by simp) _)
    have hw := hasDerivAt_param (f := fun q => (T q).2) (τ := τ) (t := t)
      (hT2.differentiable (by simp) _)
    show deriv (fun u => o τ + (lam τ : ℂ) * (T (τ, u)).1) t ≠ 0 ∨
      deriv (fun u => phase 4 τ * top + lam τ * (T (τ, u)).2) t ≠ 0
    rw [((hv.const_mul (lam τ : ℂ)).const_add (o τ)).deriv,
      ((hw.const_mul (lam τ)).const_add (phase 4 τ * top)).deriv]
    exact (deriv_tilt_ne_zero (φ := φ) (ν := phase 1 τ) (β := β τ) (p := p ∘ A.loopParam)
      (h := fun u => H (τ, u)) (hφ.differentiable (by simp)) hpd hHd hne hv hw).imp
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (hlamI τ).1.ne')) (mul_ne_zero (hlamI τ).1.ne')
  · have h2 : phase 2 τ = 0 := phase_eq_zero (k := 1) (by norm_num) (by simp [h1])
    have h3 : phase 3 τ = 0 := phase_eq_zero (k := 1) (by norm_num) (by simp [h1])
    have h4 : phase 4 τ = 0 := phase_eq_zero (k := 1) (by norm_num) (by simp [h1])
    rw [A.shadow_circle t, ← A.loopHeight_loopParam t]
    simp [hx, hy, ho, h3, h4, hlam, h1, hT, hβ, h2, tilt, hH, hpdef, hzdef]
  · by_cases h : phase 2 q.1 = 0
    · obtain ⟨ho0, hn, -⟩ := hflat q h
      simp only [hx, ho0, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hlamI q.1).1, hn]
      calc lam q.1 * ‖p (A.loopParam q.2)‖ ≤ 1 * ρ :=
            mul_le_mul (hlamI q.1).2 (hρ _) (norm_nonneg _) zero_le_one
        _ < R := by linarith
    · have ho1 : ‖o q.1‖ ≤ R₁ := by
        simp only [ho, norm_mul, Complex.norm_real, hQ, Real.norm_eq_abs]
        refine mul_le_of_le_one_left hR₁ ?_
        obtain ⟨h₁, h₂⟩ := phase_mem 3 q.1
        obtain ⟨h₃, h₄⟩ := phase_mem 7 q.1
        rw [← abs_mul, abs_of_nonneg (mul_nonneg h₁ (sub_nonneg.2 h₄))]
        exact mul_le_one₀ h₂ (sub_nonneg.2 h₄) (by linarith)
      simp only [hx]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hsmall q h).1])
  · simp only [hy, h4, zero_mul, zero_add]
    by_cases h : phase 2 q.1 = 0
    · rw [(hflat q h).2.2, abs_mul, abs_of_pos (hlamI q.1).1]
      exact (mul_le_mul (hlamI q.1).2 (hHb q) (abs_nonneg _) zero_le_one).trans (by linarith)
    · linarith [(hsmall q h).2]
  · have h2 : phase 2 q.1 ≠ 0 := by
      rw [phase_eq_one (show 2 < 4 by norm_num) h4]; exact one_ne_zero
    have h7 : phase 7 q.1 = 0 := phase_eq_zero (k := 6) (by norm_num) (by simp [h6])
    simp only [hx, ho, phase_eq_one (show 3 < 4 by norm_num) h4, h7, sub_zero, mul_one,
      Complex.ofReal_one, one_mul, add_sub_cancel_left]
    exact (hsmall q h2).1.trans_lt hεd
  · have h2 : phase 2 q.1 ≠ 0 := by
      rw [phase_eq_one (show 2 < 6 by norm_num) h6]; exact one_ne_zero
    simp only [hy, phase_eq_one (show 4 < 6 by norm_num) h6, one_mul]
    linarith [(abs_le.1 (hsmall q h2).2).1]
  · have h2 := (hsmall (1, t) (by simp [hone])).1
    simp only [hx, ho, hone 3 (by norm_num), hone 7 le_rfl, sub_self, mul_zero, Complex.ofReal_zero,
      zero_mul, zero_add]
    linarith
  · rw [hend, hend, mul_right_inj' (Complex.ofReal_ne_zero.2 hε.ne')] at e
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    rw [(re_im_eq _ _).1, (re_im_eq _ _).1, neg_inj] at hre
    rw [(re_im_eq _ _).2, (re_im_eq _ _).2] at him
    obtain ⟨i, hi⟩ := hsideinj _ _ hre him
    exact A.exists_int_of_loopParam hi
  · have hY : ContDiff ℝ ∞ fun u => (Complex.exp (φ (g u) * Complex.I) * p u).im :=
      Complex.imCLM.contDiff.comp ((((Complex.ofRealCLM.contDiff.comp (hφ.comp hg)).mul
        contDiff_const).cexp).mul hloop.contDiff_shadow)
    have hX := ((hg.differentiable (by simp) (A.loopParam t)).hasDerivAt.comp t (hlp' t)).neg
    have hYd := (hY.differentiable (by simp) (A.loopParam t)).hasDerivAt.comp t (hlp' t)
    have hd := ((hX.ofReal_comp.add (hYd.ofReal_comp.mul_const Complex.I)).const_mul
      (ε : ℂ)).congr_of_eventuallyEq (f₁ := fun u => x (1, u)) (.of_forall fun u => hend u)
    rw [hd.deriv]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') fun h0 => ?_
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    rw [(re_im_eq _ _).1, Complex.zero_re] at h1
    rw [(re_im_eq _ _).2, Complex.zero_im] at h2
    rcases hsideimm (A.loopParam t) with h | h
    · exact h (by simpa [hd0] using h1)
    · exact h (by simpa [hd0] using h2)

/-- Shifting the heights by the signs keeps different points apart. -/
private theorem eq_of_shift {ρ : ℝ} {a b : Fin m → ℝ} (hC : A.arcs.IsCore ρ a b)
    {W : Fin (L.without A.circle).numComponents → ℝ → ℝ} (hWper : ∀ k, Periodic (W k) 1)
    (hWcore : ∀ j, ∀ s ∈ Ioo (a j) (b j), W (A.arcs.comp j) s = A.sign j)
    (hWout : ∀ k s, (L.without A.circle).shadow k s ∉ roundDisc c r → W k s = 0)
    {t : ℝ} (ht : 0 ≤ t) {k k' : Fin (L.without A.circle).numComponents} {s u : ℝ}
    (hsh : (L.without A.circle).shadow k s = (L.without A.circle).shadow k' u)
    (hz : (L.without A.circle).curve k s 2 + t * W k s =
      (L.without A.circle).curve k' u 2 + t * W k' u) : k = k' ∧ ∃ i : ℤ, u = s + i := by
  by_cases hzz : (L.without A.circle).curve k s 2 = (L.without A.circle).curve k' u 2
  · exact (L.without A.circle).eq_imp k k' s u (by
      ext l
      fin_cases l
      exacts [congrArg Prod.fst hsh, congrArg Prod.snd hsh, hzz])
  exfalso
  by_cases hin : (L.without A.circle).shadow k s ∈ roundDisc c r
  swap
  · rw [hWout k s hin, hWout k' u (hsh ▸ hin)] at hz
    exact hzz (by linarith)
  obtain ⟨j, rfl, i, hi⟩ := A.arcs.cover k s hin
  obtain ⟨j', rfl, i', hi'⟩ := A.arcs.cover k' u (hsh ▸ hin)
  have hsh' : (L.without A.circle).shadow (A.arcs.comp j) (s + i) = (L.without A.circle).shadow (A.arcs.comp j') (u + i') := by
    rw [(L.without A.circle).shadow_add_int, (L.without A.circle).shadow_add_int, hsh]
  have hW_int : ∀ k s (i : ℤ), W k (s + i) = W k s := fun k s i => by
    simpa using (hWper k).int_mul i s
  rw [← (L.without A.circle).curve_add_int _ s i, ← (L.without A.circle).curve_add_int _ u i'] at hzz hz
  rw [← hW_int _ s i, ← hW_int _ u i'] at hz
  by_cases hcore : s + i ∈ Ioo (a j) (b j)
  swap
  · obtain ⟨rfl, h⟩ := hC.simple j j' _ hi _ hi' hsh' hcore
    exact hzz (by rw [h])
  have hcore' : u + i' ∈ Ioo (a j') (b j') := (hC.mem_iff j' _ hi').1
    (hsh' ▸ (hC.mem_iff j _ hi).2 hcore)
  rw [hWcore j _ hcore, hWcore j' _ hcore'] at hz
  have hord : ∀ {x y : ℝ} {j j' : Fin m}, x ∈ Icc (A.arcs.lo j) (A.arcs.hi j) →
      y ∈ Icc (A.arcs.lo j') (A.arcs.hi j') →
      (L.without A.circle).shadow (A.arcs.comp j) x = (L.without A.circle).shadow (A.arcs.comp j') y →
      (j < j' ∨ j = j' ∧ A.arcs.dir j * x < A.arcs.dir j * y) →
      (L.without A.circle).curve (A.arcs.comp j) x 2 + t * A.sign j <
        (L.without A.circle).curve (A.arcs.comp j') y 2 + t * A.sign j' := fun {x y j j'} hx hy he ho => by
    have h1 := A.arcs.later_higher j j' x hx y hy ho he
    have h2 : A.sign j ≤ A.sign j' := A.sign_le (ho.elim le_of_lt fun e => e.1.le)
    linarith [mul_le_mul_of_nonneg_left h2 ht]
  rcases lt_trichotomy j j' with hl | rfl | hl
  · exact (hord hi hi' hsh' (.inl hl)).ne hz
  · rcases lt_trichotomy (A.arcs.dir j * (s + i)) (A.arcs.dir j * (u + i')) with hl | hl | hl
    · exact (hord hi hi' hsh' (.inr ⟨rfl, hl⟩)).ne hz
    · refine hzz ?_
      rw [mul_left_cancel₀ (by rcases A.arcs.dir_eq j with e | e <;> simp [e]) hl]
    · exact (hord hi' hi hsh'.symm (.inr ⟨rfl, hl⟩)).ne' hz
  · exact (hord hi' hi hsh'.symm (.inl hl)).ne' hz

/-- Where the shadow of an arc stops, the shift is constant. -/
private theorem shift_deriv_eq_zero {ρ R : ℝ} {a b : Fin m → ℝ} (hC : A.arcs.IsCore ρ a b)
    {W : Fin (L.without A.circle).numComponents → ℝ → ℝ} (hWper : ∀ k, Periodic (W k) 1)
    (hWcore : ∀ j, ∀ s ∈ Ioo (a j) (b j), W (A.arcs.comp j) s = A.sign j)
    (hR : R ^ 2 ≤ r ^ 2)
    (hW0 : ∀ k s, R ^ 2 ≤ (L.without A.circle).sqDist c k s → W k s = 0)
    {k : Fin (L.without A.circle).numComponents} {t : ℝ}
    (h : deriv ((L.without A.circle).shadow k) t = 0) : deriv (W k) t = 0 := by
  by_cases hin : (L.without A.circle).shadow k t ∈ roundDisc c r
  · obtain ⟨j, rfl, i, hi⟩ := A.arcs.cover k t hin
    have hcore : t + i ∈ Ioo (a j) (b j) := by
      by_contra hout
      have h0 : (L.without A.circle).radialSpeed c (A.arcs.comp j) (t + i) = 0 := by
        simp [radialSpeed, (L.without A.circle).deriv_shadow_add_int, h]
      rcases not_and_or.1 hout with h' | h'
      · exact (hC.speed_neg j _ ⟨hi.1, not_lt.1 h'⟩).ne h0
      · exact (hC.speed_pos j _ ⟨not_lt.1 h', hi.2⟩).ne' h0
    have hev : W (A.arcs.comp j) =ᶠ[𝓝 t] fun _ => A.sign j := by
      filter_upwards [((continuous_id.add continuous_const).continuousAt (x := t)).eventually
        (Ioo_mem_nhds hcore.1 hcore.2 :
          {x | x ∈ Ioo (a j) (b j)} ∈ 𝓝 (t + i))] with x hx
      rw [← hWcore j _ hx]
      exact (by simpa using ((hWper _).int_mul i x).symm)
    rw [hev.deriv_eq, deriv_const]
  · have hev : W k =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (((L.without A.circle).continuous_sqDist c k).continuousAt.eventually
        (lt_mem_nhds (lt_of_le_of_lt hR (lt_of_not_ge hin)))).mono fun x hx => hW0 k x hx.le
    rw [hev.deriv_eq, deriv_const]

/-- **A descending circle is moved out and made small.** A motion of the other components inside
the disc extends to the whole link so that at the end the circle is seen as an embedded curve in
an arbitrarily small disc in the middle. -/
theorem exists_circleMotion {r₁ δ : ℝ} {F₀ : CurveFamily}
    {e₀ : Fin (L.without A.circle).numComponents ≃ Fin F₀.numComponents}
    (h₀ : (L.without A.circle).IsRestingMotion c r₁ F₀ e₀) (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ < r)
    (hδ : 0 < δ) :
    ∃ (r₂ : ℝ) (F : CurveFamily) (e : Fin L.numComponents ≃ Fin F.numComponents),
      0 < r₂ ∧ r₂ < r ∧ L.IsRestingMotion c r₂ F e ∧
      (∀ k s, F.plane (e (L.withoutIndex A.circle k)) (1, s) = F₀.plane (e₀ k) (1, s) ∧
        F.height (e (L.withoutIndex A.circle k)) (1, s) = F₀.height (e₀ k) (1, s)) ∧
      (∀ s, F.plane (e A.circle) (1, s) ∈ openRoundDisc c δ) ∧
      (∀ s u, F.plane (e A.circle) (1, s) = F.plane (e A.circle) (1, u) →
        ∃ k : ℤ, u = s + k) ∧
      ∀ s, partialParam (F.plane (e A.circle)) (1, s) ≠ 0 := by
  classical
  have hloop := A.isDescendingLoop
  -- radii
  obtain ⟨ρc, hρc, hρcr⟩ : ∃ ρc, (∀ s, ‖A.loop s‖ ≤ ρc) ∧ ρc < r := by
    obtain ⟨s₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (nonempty_Icc.2 zero_le_one) hloop.contDiff_shadow.continuous.norm.continuousOn
    refine ⟨‖A.loop s₀‖, fun s => ?_, lt_of_pow_lt_pow_left₀ 2 A.radius_pos.le ?_⟩
    · have hfr : A.loop (Int.fract s) = A.loop s := by
        rw [Int.fract]; simpa only [mul_one] using hloop.periodic_shadow.sub_int_mul_eq (x := s) ⌊s⌋
      rw [← hfr]
      exact hmax ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    · rw [A.norm_loop_sq]
      exact A.mem_open _
  obtain ⟨ρ, a, b, hC, hρlt, -⟩ := A.arcs.exists_isCore one_pos (max_lt hρcr hr₁)
  have hρcρ : ρc < ρ := (le_max_left _ _).trans_lt hρlt
  have hr₁ρ : r₁ < ρ := (le_max_right _ _).trans_lt hρlt
  have hρ0 := hC.pos
  have hρr := hC.lt
  set R₂ := (ρ + r) / 2 with hR₂
  set R₁ := (ρ + R₂) / 2 with hR₁
  set R₃ := (R₂ + r) / 2 with hR₃
  have hρR₁ : ρ < R₁ := by linarith
  have hR₁R₂ : R₁ < R₂ := by linarith
  have hR₂R₃ : R₂ < R₃ := by linarith
  have hR₃r : R₃ < r := by linarith
  have hR₂0 : 0 < R₂ := by linarith
  obtain ⟨W, hW, hWper, hW1, hW0⟩ := A.exists_shift hR₂0 hR₂R₃ hR₃r
  have hR₃sq : R₃ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hR₃r.le 2
  have hWcore : ∀ j, ∀ s ∈ Ioo (a j) (b j), W (A.arcs.comp j) s = A.sign j := fun j s hs => by
    have hsI : s ∈ Icc (A.arcs.lo j) (A.arcs.hi j) :=
      ⟨(hC.lo_lt j).le.trans hs.1.le, hs.2.le.trans (hC.b_lt j).le⟩
    exact hW1 j s hsI ((show _ < ρ ^ 2 from (hC.mem_iff j s hsI).2 hs).le.trans
      (pow_le_pow_left₀ hρ0.le (by linarith) 2))
  have hWout : ∀ k s, (L.without A.circle).shadow k s ∉ roundDisc c r → W k s = 0 := fun k s h =>
    hW0 k s (le_of_lt (lt_of_le_of_lt hR₃sq (lt_of_not_ge h)))
  obtain ⟨Q, d, hQ, hd, hfree⟩ := A.exists_freePlace hC hρR₁ (by linarith)
  -- bounds of heights
  obtain ⟨Mz, hMz⟩ := exists_bound (f := fun k s => (L.without A.circle).curve k s 2)
    (fun k => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((L.without A.circle).smooth k).continuous)
    (fun k s => by simp only [(L.without A.circle).periodic k s])
  obtain ⟨Mc, hMc⟩ := exists_bound (f := fun (_ : Unit) s => A.loopHeight s)
    (fun _ => hloop.contDiff_height.continuous) (fun _ => hloop.periodic_height)
  set M := max 1 (max Mz Mc) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMz' : ∀ k s, |(L.without A.circle).curve k s 2| ≤ M := fun k s =>
    (hMz k s).trans (((le_max_left Mz Mc).trans (le_max_right 1 _)).trans_eq hM.symm)
  obtain ⟨Mt, hMt⟩ : ∃ Mt, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ k s, |F₀.height k (τ, s)| ≤ Mt := by
    choose B hB using fun k => ((isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).image
      (F₀.contDiff_height k).continuous).isBounded.exists_norm_le
    refine ⟨∑ k, |B k|, fun τ hτ k s => ?_⟩
    rw [← F₀.height_add_int k τ s (-⌊s⌋)]
    refine ((hB k _ ⟨(τ, s + ((-⌊s⌋ : ℤ) : ℝ)), ⟨⟨hτ.1, ?_⟩, ⟨hτ.2, ?_⟩⟩, rfl⟩).trans
      (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
    · push_cast; linarith [Int.floor_le s]
    · push_cast; linarith [Int.lt_floor_add_one s]
  obtain ⟨x, y, hP⟩ := A.exists_circlePath (M := M) (d := d) (top := |Mt| + 2) hρc
    (hρcρ.trans (hρR₁.trans hR₁R₂)) (by linarith) hR₁R₂ hQ hd hδ hM1
    (fun s => (hMc () s).trans (((le_max_right Mz Mc).trans (le_max_right 1 _)).trans_eq hM.symm))
  set bup := fun τ => phase 0 τ * (1 - phase 5 τ) with hbup
  set C := 2 * M + 2 with hC'
  have hb0 : ∀ τ, 0 ≤ C * bup τ := fun τ => mul_nonneg (by linarith)
    (mul_nonneg (phase_mem 0 τ).1 (sub_nonneg.2 (phase_mem 5 τ).2))
  -- the other components
  set rp := fun k (q : ℝ × ℝ) => F₀.plane (e₀ k) (phase 6 q.1, q.2) with hrp
  set rz := fun k (q : ℝ × ℝ) => F₀.height (e₀ k) (phase 6 q.1, q.2) + C * bup q.1 * W k q.2
    with hrz
  have hbup0 : ∀ τ, phase 6 τ ≠ 0 → bup τ = 0 := fun τ h => by
    simp [hbup, phase_eq_one (show 5 < 6 by norm_num) h]
  have hrest : ∀ k (q : ℝ × ℝ), phase 6 q.1 = 0 → rp k q = (L.without A.circle).shadow k q.2 ∧
      rz k q = (L.without A.circle).curve k q.2 2 + C * bup q.1 * W k q.2 := fun k q h => by
    simp only [hrp, hrz, h, h₀.start k q.2, and_self]
  have hsep : ∀ τ k s t, ((x (τ, t)).re + c.1, (x (τ, t)).im + c.2) = rp k (τ, s) →
      y (τ, t) ≠ rz k (τ, s) := by
    intro τ k s t hpl hh
    by_cases h4 : phase 4 τ = 0
    · have h6 : phase 6 τ = 0 := phase_eq_zero (k := 4) (by norm_num) (by simp [h4])
      have h5 : phase 5 τ = 0 := phase_eq_zero (k := 4) (by norm_num) (by simp [h4])
      rw [(hrest k (τ, s) h6).1] at hpl
      rw [(hrest k (τ, s) h6).2] at hh
      have hd2 : (L.without A.circle).sqDist c k s < R₂ ^ 2 := by
        rw [sqDist, ← hpl]
        simp only [add_sub_cancel_right]
        have := pow_lt_pow_left₀ (hP.inside (τ, t)) (norm_nonneg _) two_ne_zero
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        nlinarith
      obtain ⟨j, rfl, i, hi⟩ := A.arcs.cover k s (hd2.le.trans
        (pow_le_pow_left₀ hR₂0.le (hR₂R₃.trans hR₃r).le 2))
      have hWs : W (A.arcs.comp j) s = A.sign j := by
        rw [← hW1 j _ hi (by rw [sqDist, Link.shadow_add_int]; exact hd2.le)]
        simpa using ((hWper _).int_mul i s).symm
      rw [hWs] at hh
      by_cases h1 : phase 1 τ = 0
      · obtain ⟨hsc, hzc⟩ := hP.initial τ t h1
        have hb := A.below j (s + i) hi t (by rw [Link.shadow_add_int, hsc, hpl])
        rw [Link.curve_add_int] at hb
        rw [← hzc] at hh
        have := hb0 τ
        unfold sign at hh
        split_ifs at hb hh with hpos <;> nlinarith
      · have hb1 : bup τ = 1 := by
          simp [hbup, phase_eq_one (show 0 < 1 by norm_num) h1, h5]
        have hzb := abs_le.1 (hMz' (A.arcs.comp j) s)
        have hcb := abs_le.1 (hP.gap (τ, t) h4)
        rw [hb1] at hh
        unfold sign at hh
        split_ifs at hh <;> linarith
    · by_cases h6 : phase 6 τ = 0
      · rw [(hrest k (τ, s) h6).1] at hpl
        have h1 := hfree k s (x (τ, t) - Q) (by rw [add_sub_cancel, hpl])
        linarith [hP.free (τ, t) h4 h6]
      · have hrzb : |rz k (τ, s)| ≤ |Mt| := by
          simp only [hrz, hbup0 τ h6, mul_zero, zero_mul, add_zero]
          exact (hMt _ (phase_mem 6 τ) _ _).trans (le_abs_self _)
        linarith [(abs_le.1 hrzb).2, hP.high (τ, t) h6]
  -- the family
  choose idx hidx using fun l (h : l ≠ A.circle) => L.exists_withoutIndex h
  let Pl : Fin L.numComponents → ℝ × ℝ → ℝ × ℝ := fun l =>
    if h : l = A.circle then fun q => ((x q).re + c.1, (x q).im + c.2) else rp (idx l h)
  let Hl : Fin L.numComponents → ℝ × ℝ → ℝ := fun l =>
    if h : l = A.circle then y else rz (idx l h)
  have hPc : Pl A.circle = fun q => ((x q).re + c.1, (x q).im + c.2) := dif_pos rfl
  have hHc : Hl A.circle = y := dif_pos rfl
  have hPk : ∀ k, Pl (L.withoutIndex A.circle k) = rp k := fun k => by
    simp only [Pl, dif_neg (L.withoutIndex_ne A.circle k)]
    exact congrArg rp (L.withoutIndex_injective _ (hidx _ _))
  have hHk : ∀ k, Hl (L.withoutIndex A.circle k) = rz k := fun k => by
    simp only [Hl, dif_neg (L.withoutIndex_ne A.circle k)]
    exact congrArg rz (L.withoutIndex_injective _ (hidx _ _))
  have hcases : ∀ l, l = A.circle ∨ ∃ k, L.withoutIndex A.circle k = l := fun l =>
    (em (l = A.circle)).imp_right fun h => ⟨_, hidx l h⟩
  have hph := contDiff_phase
  have hPs : ∀ l, ContDiff ℝ ∞ (Pl l) := fun l => by
    rcases hcases l with rfl | ⟨k, rfl⟩
    · rw [hPc]
      exact ((Complex.reCLM.contDiff.comp hP.contDiff_plane).add contDiff_const).prodMk
        ((Complex.imCLM.contDiff.comp hP.contDiff_plane).add contDiff_const)
    · rw [hPk]
      exact (F₀.contDiff_plane _).comp ((hph 6).prodMk contDiff_snd)
  have hHls : ∀ l, ContDiff ℝ ∞ (Hl l) := fun l => by
    rcases hcases l with rfl | ⟨k, rfl⟩
    · rw [hHc]; exact hP.contDiff_height
    · rw [hHk]
      exact ((F₀.contDiff_height _).comp ((hph 6).prodMk contDiff_snd)).add
        ((contDiff_const.mul ((hph 0).mul (contDiff_const.sub (hph 5)))).mul
          ((hW k).comp contDiff_snd))
  let F : CurveFamily :=
    { numComponents := L.numComponents
      plane := Pl
      height := Hl
      contDiff_plane := hPs
      contDiff_height := hHls
      periodic_plane := fun l τ t => by
        rcases hcases l with rfl | ⟨k, rfl⟩
        · simp only [hPc, (hP.periodic τ t).1]
        · simp only [hPk, hrp, F₀.periodic_plane]
      periodic_height := fun l τ t => by
        rcases hcases l with rfl | ⟨k, rfl⟩
        · simp only [hHc, (hP.periodic τ t).2]
        · simp only [hHk, hrz, F₀.periodic_height, hWper k t]
      injective := fun τ hτ l l' s t hpl hh => ?inj
      immersed := fun τ hτ l t => ?imm }
  case inj =>
    rcases hcases l with rfl | ⟨k, rfl⟩ <;> rcases hcases l' with rfl | ⟨k', rfl⟩
    · simp only [hPc, Prod.mk.injEq, add_left_inj] at hpl
      simp only [hHc] at hh
      exact ⟨rfl, hP.injective τ s t (Complex.ext hpl.1 hpl.2) hh⟩
    · simp only [hPc, hPk] at hpl
      simp only [hHc, hHk] at hh
      exact absurd hh (hsep τ k' t s hpl)
    · simp only [hPc, hPk] at hpl
      simp only [hHc, hHk] at hh
      exact absurd hh.symm (hsep τ k s t hpl.symm)
    · simp only [hPk, hHk] at hpl hh
      by_cases h6 : phase 6 τ = 0
      · rw [(hrest k (τ, s) h6).1, (hrest k' (τ, t) h6).1] at hpl
        rw [(hrest k (τ, s) h6).2, (hrest k' (τ, t) h6).2] at hh
        obtain ⟨rfl, hi⟩ := A.eq_of_shift hC hWper hWcore hWout (hb0 τ) hpl hh
        exact ⟨rfl, hi⟩
      · simp only [hrp, hrz, hbup0 τ h6, mul_zero, zero_mul, add_zero] at hpl hh
        obtain ⟨he, hi⟩ := F₀.injective _ (phase_mem 6 τ) _ _ s t hpl hh
        exact ⟨congrArg _ (e₀.injective he), hi⟩
  case imm =>
    have hdP : HasDerivAt (fun u => Pl l (τ, u)) (partialParam (Pl l) (τ, t)) t :=
      hasDerivAt_param ((hPs l).differentiable (by simp) _)
    have hdH : HasDerivAt (fun u => Hl l (τ, u)) (partialParam (Hl l) (τ, t)) t :=
      hasDerivAt_param ((hHls l).differentiable (by simp) _)
    by_contra hboth
    simp only [not_or, ne_eq, not_not] at hboth
    rw [hboth.1] at hdP
    rw [hboth.2] at hdH
    rcases hcases l with rfl | ⟨k, rfl⟩
    · simp only [hPc] at hdP
      simp only [hHc] at hdH
      rcases hP.immersed τ t with h | h
      · have h2 := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
          (hdP.sub_const c)
        rw [map_zero] at h2
        exact h (h2.congr_of_eventuallyEq (.of_forall fun u => by apply Complex.ext <;> simp)).deriv
      · exact h hdH.deriv
    · simp only [hPk] at hdP
      simp only [hHk] at hdH
      by_cases h6 : phase 6 τ = 0
      · have hsh0 : deriv ((L.without A.circle).shadow k) t = 0 :=
          (hdP.congr_of_eventuallyEq (.of_forall fun u => ((hrest k (τ, u) h6).1).symm)).deriv
        have hc := (((L.without A.circle).smooth k).differentiable (by simp) t).hasDerivAt
        have hl : ∀ l : Fin 3, HasDerivAt (fun u => (L.without A.circle).curve k u l)
            (deriv ((L.without A.circle).curve k) t l) t :=
          fun l => (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hc
        refine (L.without A.circle).deriv_ne_zero k t ?_
        have hsh : HasDerivAt ((L.without A.circle).shadow k)
            (deriv ((L.without A.circle).curve k) t 0,
              deriv ((L.without A.circle).curve k) t 1) t := (hl 0).prodMk (hl 1)
        have hz' : deriv ((L.without A.circle).curve k) t 2 = 0 := by
          have h1 := ((hl 2).add
            ((((hW k).differentiable (by simp) t).hasDerivAt).const_mul
              (C * bup τ))).congr_of_eventuallyEq
            (f₁ := fun u => rz k (τ, u)) (.of_forall fun u => (hrest k (τ, u) h6).2)
          have := h1.unique hdH
          rwa [A.shift_deriv_eq_zero hC hWper hWcore hR₃sq hW0 hsh0, mul_zero, add_zero] at this
        rw [hsh.deriv] at hsh0
        ext l
        fin_cases l
        exacts [congrArg Prod.fst hsh0, congrArg Prod.snd hsh0, hz']
      · rcases F₀.immersed _ (phase_mem 6 τ) (e₀ k) t with h | h
        · exact h ((hasDerivAt_param ((F₀.contDiff_plane _).differentiable (by simp) _)).unique hdP)
        · refine h ((hasDerivAt_param ((F₀.contDiff_height _).differentiable (by simp) _)).unique
            (hdH.congr_of_eventuallyEq (.of_forall fun u => ?_)))
          simp [hrz, hbup0 τ h6]
  have hone : ∀ k ≤ 7, phase k 1 = 1 := fun k hk => phase_one hk
  have hmem : ∀ (q : ℝ × ℝ) {R : ℝ}, ‖x q‖ < R →
      ((x q).re + c.1, (x q).im + c.2) ∈ openRoundDisc c R := fun q R hq => by
    show (_ - c.1) ^ 2 + (_ - c.2) ^ 2 < R ^ 2
    simp only [add_sub_cancel_right]
    have := pow_lt_pow_left₀ hq (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  refine ⟨R₃, F, Equiv.refl _, hR₂0.trans hR₂R₃, hR₃r, ⟨fun l s => ?_, fun τ l s hs => ?_,
    fun τ l s hs => ?_⟩, fun k s => ?_, fun s => ?_, fun s u he => ?_, fun s => ?_⟩
  · show Pl l (0, s) = _ ∧ Hl l (0, s) = _
    rcases hcases l with rfl | ⟨k, rfl⟩
    · obtain ⟨h1, h2⟩ := hP.initial 0 s (phase_zero 1)
      rw [hPc, hHc]
      exact ⟨h1.symm, h2.symm⟩
    · obtain ⟨h1, h2⟩ := hrest k (0, s) (phase_zero 6)
      rw [hPk, hHk, h1, h2, hbup]
      simp only [phase_zero, zero_mul, mul_zero, add_zero]
      exact ⟨rfl, rfl⟩
  · show Pl l (τ, s) = _ ∧ Hl l (τ, s) = _
    rcases hcases l with rfl | ⟨k, rfl⟩
    · refine absurd ?_ hs
      show L.sqDist c A.circle s < R₃ ^ 2
      rw [← A.base_add_loopParam s, ← A.norm_loop_sq]
      exact pow_lt_pow_left₀ ((hρc _).trans_lt (by linarith)) (norm_nonneg _) two_ne_zero
    · obtain ⟨h1, h2⟩ := h₀.outside (phase 6 τ) k s fun hm => hs
        (lt_of_lt_of_le (show (L.without A.circle).sqDist c k s < r₁ ^ 2 from hm)
          (pow_le_pow_left₀ hr₁0 (by linarith) 2))
      rw [hPk, hHk]
      simp only [hrp, hrz, h1, h2, hW0 k s (not_lt.1 hs), mul_zero, add_zero]
      exact ⟨rfl, rfl⟩
  · show Pl l (τ, s) ∈ _
    rcases hcases l with rfl | ⟨k, rfl⟩
    · rw [hPc]; exact hmem _ ((hP.inside _).trans hR₂R₃)
    · rw [hPk]
      by_cases hm : (L.without A.circle).shadow k s ∈ openRoundDisc c r₁
      · exact lt_of_lt_of_le (h₀.inside (phase 6 τ) k s hm)
          (pow_le_pow_left₀ hr₁0 (by linarith) 2)
      · simp only [hrp, (h₀.outside (phase 6 τ) k s hm).1]
        exact hs
  · show Pl _ (1, s) = _ ∧ Hl _ (1, s) = _
    simp [hPk, hHk, hrp, hrz, hbup, hone]
  · show Pl A.circle (1, s) ∈ openRoundDisc c δ
    rw [hPc]
    exact hmem _ (hP.final_small s)
  · change Pl A.circle (1, s) = Pl A.circle (1, u) at he
    simp only [hPc, Prod.mk.injEq, add_left_inj] at he
    exact hP.final_injective s u (Complex.ext he.1 he.2)
  · show partialParam (Pl A.circle) (1, s) ≠ 0
    intro h0
    have hd := hasDerivAt_param (τ := (1 : ℝ)) (t := s) ((hPs A.circle).differentiable (by simp) _)
    rw [h0] at hd
    simp only [hPc] at hd
    have h2 := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s
      (hd.sub_const c)
    rw [map_zero] at h2
    exact hP.final_immersed s (h2.congr_of_eventuallyEq (.of_forall fun u => by apply Complex.ext <;> simp)).deriv

end Canon.Link.CircledArcs

end
