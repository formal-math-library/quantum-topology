/-
The window of a trivial loop in a box: a circle in the column of a picture chart reads a cup
below a cap.
-/
import Canon.Lemmas.Skein.BigonPictureColumn
import Canon.Lemmas.Tangle.CrossTurnWindow

/-!
# The window of a trivial loop

A framed tangle which is the circle of radius `u` in the column of a picture chart
(`Skein.Bigon.IsPictureOn` for `Skein.Bigon.ringCore`) reads, in the window of the column, a cup
below a cap.

The circle is known as a set only.  Along a component of the tangle through one of its points,
the abscissa is the image under the chart of a smooth function `ξ` (the local inverse of the
chart) which satisfies, with the height, the equation of the circle.  Differentiating the
equation once shows that the height is critical at the two poles only, and differentiating it
twice that the poles are nondegenerate.

## Main results

* `Skein.Bigon.IsPictureOn.exists_ring_coordinate`: the local coordinate of the circle along a
  component.
* `Skein.Bigon.IsPictureOn.ring_deriv_height_ne_zero`, `Skein.Bigon.IsPictureOn.ring_pole`: the
  critical points of the height on the circle.
* `Skein.Bigon.IsPictureOn.exists_isLevelWord_ring`,
  `Skein.Bigon.IsPictureOn.exists_isLayerAt_ring`: the levels of the window of the circle.
* `Skein.Bigon.IsPictureOn.exists_isWordIn_ring`: the window reads a cup below a cap.
-/

open scoped ContDiff Topology
open Set Filter Autonomous.WordCat

noncomputable section

/-! ### Curves on an ellipse -/

/-- The derivative of the equation of an ellipse along a curve on it. -/
theorem mul_add_mul_eq_zero_of_eventually_sq_add_sq {H ξ : ℝ → ℝ} {Z κ C t H' ξ' : ℝ}
    (hH : HasDerivAt H H' t) (hξ : HasDerivAt ξ ξ' t)
    (h : ∀ᶠ τ in 𝓝 t, (H τ - Z) ^ 2 + κ ^ 2 * ξ τ ^ 2 = C) :
    (H t - Z) * H' + κ ^ 2 * (ξ t * ξ') = 0 := by
  have h1 : HasDerivAt (fun τ => (H τ - Z) ^ 2 + κ ^ 2 * ξ τ ^ 2)
      (2 * (H t - Z) * H' + κ ^ 2 * (2 * ξ t * ξ')) t := by
    simpa using ((hH.sub_const Z).fun_pow 2).fun_add ((hξ.fun_pow 2).const_mul (κ ^ 2))
  have h2 : HasDerivAt (fun τ => (H τ - Z) ^ 2 + κ ^ 2 * ξ τ ^ 2) 0 t :=
    (hasDerivAt_const t C).congr_of_eventuallyEq h
  have h3 := h1.unique h2
  linear_combination h3 / 2

/-- The second derivative of the height at a pole of an ellipse along a curve on it. -/
theorem iteratedDeriv_two_mul_eq_of_eventually_sq_add_sq {H ξ : ℝ → ℝ} {Z κ C t : ℝ}
    (hH : ContDiff ℝ ∞ H) (hξ : ContDiffAt ℝ 2 ξ t)
    (h : ∀ᶠ τ in 𝓝 t, (H τ - Z) ^ 2 + κ ^ 2 * ξ τ ^ 2 = C) (hξ0 : ξ t = 0)
    (hH0 : deriv H t = 0) :
    iteratedDeriv 2 H t * (H t - Z) = -(κ ^ 2 * deriv ξ t ^ 2) := by
  have h2 : iteratedDeriv 2 H = deriv (deriv H) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hdH := contDiff_infty_iff_deriv.1 hH
  have hev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ ξ τ :=
    (hξ.eventually (by simp)).mono fun τ hτ => hτ.differentiableAt (by simp)
  have hrel : ∀ᶠ τ in 𝓝 t, (H τ - Z) * deriv H τ + κ ^ 2 * (ξ τ * deriv ξ τ) = 0 := by
    filter_upwards [hev, h.eventually_nhds] with τ h1 h3
    exact mul_add_mul_eq_zero_of_eventually_sq_add_sq (hdH.1 τ).hasDerivAt h1.hasDerivAt h3
  have h3 : HasDerivAt (deriv H) (deriv (deriv H) t) t :=
    ((hdH.2.differentiable (by simp)) t).hasDerivAt
  have h4 : HasDerivAt (deriv ξ) (deriv (deriv ξ) t) t :=
    ((hξ.derivWithin (m := 1) le_rfl).differentiableAt (by simp)).hasDerivAt
  have h5 := (((hdH.1 t).hasDerivAt.sub_const Z).fun_mul h3).fun_add
    (((hξ.differentiableAt (by simp)).hasDerivAt.fun_mul h4).const_mul (κ ^ 2))
  have h6 : HasDerivAt (fun τ => (H τ - Z) * deriv H τ + κ ^ 2 * (ξ τ * deriv ξ τ)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hrel
  have h7 := h5.unique h6
  rw [hξ0, hH0] at h7
  rw [h2]
  linear_combination h7

/-- The two coordinates of a point of a circle of radius `u` are at most `u` in absolute
value. -/
theorem abs_le_of_sq_add_sq_eq {ξ ζ u : ℝ} (hu : 0 ≤ u) (h : ξ ^ 2 + ζ ^ 2 = u ^ 2) :
    |ξ| ≤ u ∧ |ζ| ≤ u :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ζ]) hu,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ξ]) hu⟩

/-! ### Components of a tangle -/

namespace TangleB

variable {a c : ℕ}

/-- The parameters of the points of a component at heights inside the box are parameters of
points of the tangle, with the parameters near them. -/
theorem eventually_comp_mem_jets (S : TangleB a c) (κ' : Fin a ⊕ Fin c) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h0 : 0 < (S.comp κ' t₀).2.2)
    (h1 : (S.comp κ' t₀).2.2 < S.height) :
    ∀ᶠ τ in 𝓝 t₀, (S.comp κ' τ, deriv (S.comp κ') τ) ∈ S.jets := by
  rcases κ' with i | k
  · have hne0 : t₀ ≠ 0 := by
      rintro rfl
      rcases (S.arc_zero_mem i).2.2.2 with e | e
      · exact h0.ne' e
      · exact h1.ne e
    have hne1 : t₀ ≠ 1 := by
      rintro rfl
      rcases (S.arc_one_mem i).2.2.2 with e | e
      · exact h0.ne' e
      · exact h1.ne e
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht₀.1 (Ne.symm hne0))
      (lt_of_le_of_ne ht₀.2 hne1)] with τ hτ
    exact Or.inl ⟨i, τ, ⟨hτ.1.le, hτ.2.le⟩, rfl⟩
  · exact Eventually.of_forall fun τ => Or.inr ⟨k, τ, rfl⟩

/-- The derivative of the depth along a component of a tangle is the second coordinate of the
velocity. -/
theorem hasDerivAt_comp_depth (S : TangleB a c) (κ' : Fin a ⊕ Fin c) (t : ℝ) :
    HasDerivAt (fun τ => (S.comp κ' τ).2.1) (deriv (S.comp κ') t).2.1 t :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    |>.comp_hasDerivAt t (((S.comp_contDiff κ').differentiable (by simp)) t).hasDerivAt

end TangleB

namespace Skein.Bigon

variable {a c : ℕ} {T : FramedTangleB a c} {f g : ℝ → ℝ} {Z κ u : ℝ}

/-! ### The circle along a component -/

/-- The points of a picture of the circle in the column are the images of the points of the
circle. -/
theorem IsPictureOn.exists_ring_of_mem_jets
    (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T) (hu : 0 ≤ u)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hcol : j.1 ∈ pictureColumn f Z κ (1 / 8)) :
    ∃ ξ ζ : ℝ, |ξ| ≤ u ∧ |ζ| ≤ u ∧ ξ ^ 2 + ζ ^ 2 = u ^ 2 ∧ j.1 = (f ξ, g 0, Z + κ * ζ) := by
  obtain ⟨q, hq, e⟩ := T.exists_mem_framing_of_mem_jets hj
  obtain ⟨x, hx, e', -⟩ := hring.2 q hq (e ▸ hcol)
  refine ⟨x.1, x.2.2, (abs_le_of_sq_add_sq_eq hu hx.1).1, (abs_le_of_sq_add_sq_eq hu hx.1).2,
    hx.1, ?_⟩
  rw [← e, e', pictureChart, hx.2]

/-- **The local coordinate of a circle.**  Near a parameter of a point of a picture of the
circle in the column, the abscissa along the component is the image of a smooth function `ξ`
which satisfies, with the height, the equation of the circle; the depth is constant. -/
theorem IsPictureOn.exists_ring_coordinate (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 < u) (hu8 : u < 1 / 8) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T)
    {κ' : Fin a ⊕ Fin c} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hcol : T.comp κ' t₀ ∈ pictureColumn f Z κ (1 / 8)) :
    ∃ ξ : ℝ → ℝ, ContDiffAt ℝ ∞ ξ t₀ ∧ ∀ᶠ τ in 𝓝 t₀, (T.comp κ' τ).1 = f (ξ τ) ∧
      (T.comp κ' τ).2.1 = g 0 ∧ ((T.comp κ' τ).2.2 - Z) ^ 2 + κ ^ 2 * ξ τ ^ 2 = κ ^ 2 * u ^ 2 := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hj₀ : (T.comp κ' t₀, deriv (T.comp κ') t₀) ∈ T.jets :=
    T.toTangleB.mem_jets_iff_comp.2 ⟨κ', t₀, ht₀, rfl⟩
  obtain ⟨ξ₀, ζ₀, hξ₀, hζ₀, -, e₀⟩ := hring.exists_ring_of_mem_jets hu.le hj₀ hcol
  replace e₀ : T.comp κ' t₀ = (f ξ₀, g 0, Z + κ * ζ₀) := e₀
  have hbox := hc.height_mem_Ioo (ζ := ζ₀) (by linarith)
  -- the local inverse of `f` at `ξ₀`
  have hd : deriv f ξ₀ ≠ 0 := (hc.2.2.1 ξ₀).ne'
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd)
  have he : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f ξ₀) := by
    ext
    simp [e]
  have hf' : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) ξ₀ := by
    rw [he]
    exact ((hc.1.differentiable (by simp)) ξ₀).hasDerivAt.hasFDerivAt
  have hcd : ContDiffAt ℝ ∞ f ξ₀ := hc.1.contDiffAt
  have hφ := hcd.to_localInverse hf' (by simp)
  have hright := (hcd.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
  have hX₀ : (T.comp κ' t₀).1 = f ξ₀ := by rw [e₀]
  have hcont : ContinuousAt (T.comp κ') t₀ :=
    (T.toTangleB.comp_contDiff κ').continuous.continuousAt
  have hXt : Tendsto (fun τ => (T.comp κ' τ).1) (𝓝 t₀) (𝓝 (f ξ₀)) := by
    rw [← hX₀]
    exact (continuous_fst.comp (T.toTangleB.comp_contDiff κ').continuous).continuousAt
  -- the component stays in the column
  have hN : ∀ᶠ τ in 𝓝 t₀, T.comp κ' τ ∈ pictureColumn f Z κ (1 / 8) := by
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | f (-(1 / 8)) < p.1 ∧ p.1 < f (1 / 8) ∧
        |p.2.2 - Z| < κ * (1 / 8)} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).abs
            continuous_const))
    have hmem : T.comp κ' t₀ ∈ {p : ℝ × ℝ × ℝ | f (-(1 / 8)) < p.1 ∧ p.1 < f (1 / 8) ∧
        |p.2.2 - Z| < κ * (1 / 8)} := by
      rw [e₀]
      refine ⟨hc.strictMono (by linarith [(abs_le.1 hξ₀).1]),
        hc.strictMono (by linarith [(abs_le.1 hξ₀).2]), ?_⟩
      show |Z + κ * ζ₀ - Z| < κ * (1 / 8)
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hκ]
      exact mul_lt_mul_of_pos_left (hζ₀.trans_lt hu8) hκ
    filter_upwards [hcont.eventually (hopen.mem_nhds hmem)] with τ hτ
    exact hc.mem_pictureColumn_of_mem_Icc (by norm_num) ⟨hτ.1.le, hτ.2.1.le⟩ hτ.2.2.le
  have hjets := T.toTangleB.eventually_comp_mem_jets κ' ht₀ (by rw [e₀]; exact hbox.1)
    (by rw [e₀]; exact hbox.2)
  refine ⟨fun τ => hcd.localInverse hf' (by simp) (T.comp κ' τ).1, ?_, ?_⟩
  · rw [← hX₀] at hφ
    exact hφ.comp t₀ (T.toTangleB.comp_contDiff κ').fst.contDiffAt
  · filter_upwards [hN, hjets, hXt.eventually hright] with τ h1 h2 h3
    obtain ⟨ξ, ζ, -, -, hr, e⟩ := hring.exists_ring_of_mem_jets hu.le h2 h1
    replace e : T.comp κ' τ = (f ξ, g 0, Z + κ * ζ) := e
    have hξ : hcd.localInverse hf' (by simp) (T.comp κ' τ).1 = ξ :=
      hc.strictMono.injective (h3.trans (by rw [e]))
    refine ⟨h3.symm, by rw [e], ?_⟩
    rw [hξ, e]
    linear_combination κ ^ 2 * hr

/-- The velocity along a picture of the circle in the column has no component in the direction
of the depth, and its first coordinate is that of the local coordinate `ξ` of the circle. -/
theorem IsPictureOn.exists_ring_deriv (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 < u) (hu8 : u < 1 / 8) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T)
    {κ' : Fin a ⊕ Fin c} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hcol : T.comp κ' t₀ ∈ pictureColumn f Z κ (1 / 8)) :
    ∃ ξ : ℝ → ℝ, ContDiffAt ℝ ∞ ξ t₀ ∧
      (∀ᶠ τ in 𝓝 t₀, ((T.comp κ' τ).2.2 - Z) ^ 2 + κ ^ 2 * ξ τ ^ 2 = κ ^ 2 * u ^ 2) ∧
      (deriv (T.comp κ') t₀).2.1 = 0 ∧ (deriv (T.comp κ') t₀).1 = deriv f (ξ t₀) * deriv ξ t₀ := by
  obtain ⟨ξ, hξ, hev⟩ := hring.exists_ring_coordinate hc hu hu8 ht₀ hcol
  refine ⟨ξ, hξ, hev.mono fun τ hτ => hτ.2.2, ?_, ?_⟩
  · exact (T.toTangleB.hasDerivAt_comp_depth κ' t₀).unique
      ((hasDerivAt_const t₀ (g 0)).congr_of_eventuallyEq (hev.mono fun τ hτ => hτ.2.1))
  · have h1 : HasDerivAt (fun τ => f (ξ τ)) (deriv f (ξ t₀) * deriv ξ t₀) t₀ :=
      ((hc.1.differentiable (by simp)) (ξ t₀)).hasDerivAt.comp t₀
        (hξ.differentiableAt (by simp)).hasDerivAt
    exact (T.toTangleB.hasDerivAt_comp_fst κ' t₀).unique
      (h1.congr_of_eventuallyEq (hev.mono fun τ hτ => hτ.1))

/-- A point of a picture of the circle in the column which is not one of the two poles is not a
critical point of the height. -/
theorem IsPictureOn.ring_deriv_height_ne_zero (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 < u) (hu8 : u < 1 / 8) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T)
    {κ' : Fin a ⊕ Fin c} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hcol : T.comp κ' t₀ ∈ pictureColumn f Z κ (1 / 8))
    (h1 : (T.comp κ' t₀).2.2 ≠ Z - κ * u) (h2 : (T.comp κ' t₀).2.2 ≠ Z + κ * u) :
    (deriv (T.comp κ') t₀).2.2 ≠ 0 := by
  obtain ⟨ξ, hξ, hev, hy, hx⟩ := hring.exists_ring_deriv hc hu hu8 ht₀ hcol
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hrel := hev.self_of_nhds
  have hξ0 : ξ t₀ ≠ 0 := by
    intro h0
    rw [h0] at hrel
    have h3 : ((T.comp κ' t₀).2.2 - Z) ^ 2 = (κ * u) ^ 2 := by linear_combination hrel
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · exact h2 (by linarith)
    · exact h1 (by linarith)
  intro hv
  have h3 := mul_add_mul_eq_zero_of_eventually_sq_add_sq
    (T.toTangleB.hasDerivAt_comp_height κ' t₀) (hξ.differentiableAt (by simp)).hasDerivAt hev
  rw [hv, mul_zero, zero_add] at h3
  have hξ' : deriv ξ t₀ = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (pow_ne_zero 2 hκ.ne')
    · exact (mul_eq_zero.1 h).resolve_left hξ0
  refine T.toTangleB.comp_deriv_ne_zero κ' ht₀ (Prod.ext ?_ (Prod.ext hy hv))
  rw [hx, hξ', mul_zero]
  rfl

/-- The two poles of a picture of the circle in the column are nondegenerate critical points of
the height, at which the velocity is not vertical: the second derivative of the height has the
sign opposite to that of the height above the centre. -/
theorem IsPictureOn.ring_pole (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 < u) (hu8 : u < 1 / 8) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T)
    {κ' : Fin a ⊕ Fin c} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hcol : T.comp κ' t₀ ∈ pictureColumn f Z κ (1 / 8))
    (hpole : (T.comp κ' t₀).2.2 = Z - κ * u ∨ (T.comp κ' t₀).2.2 = Z + κ * u) :
    (deriv (T.comp κ') t₀).2.2 = 0 ∧ (deriv (T.comp κ') t₀).1 ≠ 0 ∧
      iteratedDeriv 2 (fun τ => (T.comp κ' τ).2.2) t₀ * ((T.comp κ' t₀).2.2 - Z) < 0 := by
  obtain ⟨ξ, hξ, hev, hy, hx⟩ := hring.exists_ring_deriv hc hu hu8 ht₀ hcol
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hrel := hev.self_of_nhds
  have hne : (T.comp κ' t₀).2.2 - Z ≠ 0 := by
    rcases hpole with h | h <;> rw [h]
    · have := mul_pos hκ hu
      intro h0
      linarith
    · have := mul_pos hκ hu
      intro h0
      linarith
  have hξ0 : ξ t₀ = 0 := by
    have h3 : κ ^ 2 * ξ t₀ ^ 2 = 0 := by
      rcases hpole with h | h <;> rw [h] at hrel <;> linear_combination hrel
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (pow_ne_zero 2 hκ.ne')
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  have h3 := mul_add_mul_eq_zero_of_eventually_sq_add_sq
    (T.toTangleB.hasDerivAt_comp_height κ' t₀) (hξ.differentiableAt (by simp)).hasDerivAt hev
  rw [hξ0, zero_mul, mul_zero, add_zero] at h3
  have hv : (deriv (T.comp κ') t₀).2.2 = 0 := (mul_eq_zero.1 h3).resolve_left hne
  have hx0 : (deriv (T.comp κ') t₀).1 ≠ 0 := fun h0 =>
    T.toTangleB.comp_deriv_ne_zero κ' ht₀ (Prod.ext h0 (Prod.ext hy hv))
  have hξ' : deriv ξ t₀ ≠ 0 := fun h0 => hx0 (by rw [hx, h0, mul_zero])
  refine ⟨hv, hx0, ?_⟩
  rw [iteratedDeriv_two_mul_eq_of_eventually_sq_add_sq (T.toTangleB.contDiff_comp_height κ')
    (hξ.of_le ENat.LEInfty.out) hev hξ0
    ((T.toTangleB.deriv_comp_height κ' t₀).trans hv)]
  have := mul_pos (pow_pos hκ 2) (pow_pos (abs_pos.2 hξ') 2)
  rw [sq_abs] at this
  linarith

/-! ### The window of the circle -/

/-- The points of a picture of the circle over the window of the column are the images of the
points of the circle. -/
theorem IsPictureOn.exists_ring_of_mem_window (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 ≤ u) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hx : j.1.1 ∈ Icc (f (-(1 / 8))) (f (1 / 8))) (hz : |j.1.2.2 - Z| ≤ κ * (1 / 8)) :
    ∃ ξ ζ : ℝ, |ξ| ≤ u ∧ |ζ| ≤ u ∧ ξ ^ 2 + ζ ^ 2 = u ^ 2 ∧ j.1 = (f ξ, g 0, Z + κ * ζ) :=
  hring.exists_ring_of_mem_jets hu hj (hc.mem_pictureColumn_of_mem_Icc (by norm_num) hx hz)

/-- No point of a picture of the circle lies over the sides of the window of the column. -/
theorem IsPictureOn.isClearLevel_ring (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 < u) (hu8 : u < 1 / 8) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T) {z : ℝ}
    (hz : |z - Z| ≤ κ * (1 / 8)) :
    T.toTangleB.IsClearLevel (f (-(1 / 8))) (f (1 / 8)) z := by
  have hmono := hc.strictMono
  have h18 : f (-(1 / 8)) ≤ f (1 / 8) := hmono.monotone (by norm_num)
  intro j hj hjz
  constructor
  · intro hx
    obtain ⟨ξ, ζ, hξ, -, -, e⟩ := hring.exists_ring_of_mem_window hc hu.le hj
      (by rw [hx]; exact ⟨le_rfl, h18⟩) (by rw [hjz]; exact hz)
    have h1 : ξ = -(1 / 8) := hmono.injective (by rw [← hx, e])
    rw [h1, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hξ
    linarith
  · intro hx
    obtain ⟨ξ, ζ, hξ, -, -, e⟩ := hring.exists_ring_of_mem_window hc hu.le hj
      (by rw [hx]; exact ⟨h18, le_rfl⟩) (by rw [hjz]; exact hz)
    have h1 : ξ = 1 / 8 := hmono.injective (by rw [← hx, e])
    rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hξ
    linarith

/-- The levels of the window of a picture of the circle other than those of the two poles are
regular. -/
theorem IsPictureOn.exists_isLevelWord_ring (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 < u) (hu8 : u < 1 / 8) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T) {z : ℝ}
    (hz : |z - Z| ≤ κ * (1 / 8)) (h1 : z ≠ Z - κ * u) (h2 : z ≠ Z + κ * u) :
    ∃ l, T.toTangleB.IsLevelWord (f (-(1 / 8))) (f (1 / 8)) z l := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hwin : ∀ j ∈ T.toTangleB.levelJets (f (-(1 / 8))) (f (1 / 8)) z, ∃ ξ ζ : ℝ, |ξ| ≤ u ∧
      |ζ| ≤ u ∧ ξ ^ 2 + ζ ^ 2 = u ^ 2 ∧ j.1 = (f ξ, g 0, Z + κ * ζ) := fun j hj =>
    hring.exists_ring_of_mem_window hc hu.le hj.1 ⟨hj.2.2.1.le, hj.2.2.2.le⟩
      (by rw [hj.2.1]; exact hz)
  have hfin : (T.toTangleB.levelJets (f (-(1 / 8))) (f (1 / 8)) z).Finite := by
    refine Set.Finite.of_finite_image (f := Prod.fst)
      ((Set.toFinite {(f (√(u ^ 2 - ((z - Z) / κ) ^ 2)), g 0, z),
        (f (-√(u ^ 2 - ((z - Z) / κ) ^ 2)), g 0, z)}).subset ?_)
      fun j hj j' hj' e => T.toTangleB.jets_ext hj.1 hj'.1 e
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨ξ, ζ, -, -, hr, e⟩ := hwin j hj
    have hzj : Z + κ * ζ = z := by
      have := hj.2.1
      rw [e] at this
      exact this
    have hζ : ζ = (z - Z) / κ := by
      rw [← hzj, add_sub_cancel_left, mul_div_cancel_left₀ _ hκ.ne']
    have hξ : ξ ^ 2 = √(u ^ 2 - ((z - Z) / κ) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by rw [← hζ]; nlinarith [sq_nonneg ξ]), ← hζ]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hξ with h | h
    · exact Or.inl (by rw [e, h, hzj])
    · exact Or.inr (by rw [e, h, hzj]; rfl)
  obtain ⟨l, hl⟩ := T.toTangleB.exists_isStrandWord hfin (fun j hj => by
    obtain ⟨κ', t, ht, rfl⟩ := T.toTangleB.mem_jets_iff_comp.1 hj.1
    have hzt : (T.comp κ' t).2.2 = z := hj.2.1
    exact hring.ring_deriv_height_ne_zero hc hu hu8 ht
      (hc.mem_pictureColumn_of_mem_Icc (by norm_num) ⟨hj.2.2.1.le, hj.2.2.2.le⟩
        (by rw [hzt]; exact hz)) (hzt ▸ h1) (hzt ▸ h2)) (fun j hj j' hj' hx => by
    obtain ⟨ξ, ζ, -, -, -, e⟩ := hwin j hj
    obtain ⟨ξ', ζ', -, -, -, e'⟩ := hwin j' hj'
    refine T.toTangleB.jets_ext hj.1 hj'.1 (Prod.ext hx (Prod.ext ?_ (hj.2.1.trans hj'.2.1.symm)))
    rw [e, e'])
  exact ⟨l, hring.isClearLevel_ring hc hu hu8 hz, hl⟩

/-- **The poles of the circle.**  The level of the upper pole of a picture of the circle reads,
in the window of the column, a cap alone, and the level of the lower pole a cup alone. -/
theorem IsPictureOn.exists_isLayerAt_ring (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 < u) (hu8 : u < 1 / 8) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T)
    (top : Bool) :
    ∃ s : Bool, T.toTangleB.IsLayerAt (f (-(1 / 8))) (f (1 / 8))
      (Z + κ * (if top then u else -u)) ⟨[], if top then .cap s else .cup s, []⟩ := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hmono := hc.strictMono
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀ : ℝ, ζ₀ = if top then u else -u := ⟨_, rfl⟩
  rw [← hζ₀]
  have hζabs : |ζ₀| = u := by
    cases top <;> simp [hζ₀, abs_of_pos hu]
  have hζsq : ζ₀ ^ 2 = u ^ 2 := by rw [← hζabs, sq_abs]
  have hzlev : |Z + κ * ζ₀ - Z| ≤ κ * (1 / 8) := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hκ, hζabs]
    exact mul_le_mul_of_nonneg_left hu8.le hκ.le
  -- the pole is a point of a component
  have hq : ((0 : ℝ), (0 : ℝ), ζ₀) ∈ ringCore u := ⟨by simp [hζsq], rfl⟩
  obtain ⟨l, -, hfr⟩ := hring.1 _ hq (by simp) (by rw [hζabs]; exact hu8.le)
  obtain ⟨j, hj, hj1, -, -⟩ := T.exists_mem_jets_of_mem_framing hfr
  obtain ⟨κ', t, ht, rfl⟩ := T.toTangleB.mem_jets_iff_comp.1 hj
  have hpt : T.comp κ' t = (f 0, g 0, Z + κ * ζ₀) := hj1
  have hcol : T.comp κ' t ∈ pictureColumn f Z κ (1 / 8) := by
    rw [hpt]
    exact ⟨0, ζ₀, by simp, by rw [hζabs]; exact hu8.le, rfl, rfl⟩
  obtain ⟨hv, hx, h2⟩ := hring.ring_pole hc hu hu8 ht hcol (by
    rw [hpt]
    cases top
    · exact Or.inl (by simp [hζ₀]; ring)
    · exact Or.inr (by simp [hζ₀]))
  -- the points of the level of the pole
  have hlev : ∀ j ∈ T.jets, j.1.1 ∈ Icc (f (-(1 / 8))) (f (1 / 8)) → j.1.2.2 = Z + κ * ζ₀ →
      j.1 = T.comp κ' t := by
    intro j hj hjx hjz
    obtain ⟨ξ, ζ, -, -, hr, e⟩ := hring.exists_ring_of_mem_window hc hu.le hj hjx
      (by rw [hjz]; exact hzlev)
    have hζ : ζ = ζ₀ := by
      rw [e] at hjz
      exact mul_left_cancel₀ hκ.ne' (add_left_cancel hjz)
    have hξ : ξ = 0 := by
      rw [hζ, hζsq] at hr
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [e, hpt, hξ, hζ]
  have h0 : f 0 ∈ Ioo (f (-(1 / 8))) (f (1 / 8)) := ⟨hmono (by norm_num), hmono (by norm_num)⟩
  have hturn : T.toTangleB.IsTurn (f 0, Z + κ * ζ₀) top
      (decide (0 < (deriv (T.comp κ') t).1)) := by
    refine ⟨κ', t, ?_, by rw [hpt]; rfl, hv, ?_, hx, by simp, fun j hj hp => ?_⟩
    · rcases κ' with i | k
      · exact ht
      · exact mem_univ t
    · have h3 : (T.comp κ' t).2.2 - Z = κ * ζ₀ := by rw [hpt]; ring
      rw [h3] at h2
      have h4 := mul_pos hκ hu
      cases top
      · simp only [Bool.false_eq_true, if_false] at hζ₀ ⊢
        rw [hζ₀] at h2
        nlinarith
      · simp only [if_true] at hζ₀ ⊢
        rw [hζ₀] at h2
        nlinarith
    · have hp1 : j.1.1 = f 0 := congrArg Prod.fst hp
      exact hlev j hj (by rw [hp1]; exact Ioo_subset_Icc_self h0) (congrArg Prod.snd hp)
  refine ⟨decide (0 < (deriv (T.comp κ') t).1), hring.isClearLevel_ring hc hu hu8 hzlev, f 0,
    h0.1, h0.2, ?_, ?_, ?_⟩
  · cases top
    · exact hturn
    · exact hturn
  · refine TangleB.isStrandWord_nil_of_forall_notMem fun j hj => ?_
    have h3 := hlev j hj.1 ⟨hj.2.2.1.le, hj.2.2.2.le.trans h0.2.le⟩ hj.2.1
    have h4 := hj.2.2.2
    rw [h3, hpt] at h4
    exact lt_irrefl _ h4
  · refine TangleB.isStrandWord_nil_of_forall_notMem fun j hj => ?_
    have h3 := hlev j hj.1 ⟨h0.1.le.trans hj.2.2.1.le, hj.2.2.2.le⟩ hj.2.1
    have h4 := hj.2.2.1
    rw [h3, hpt] at h4
    exact lt_irrefl _ h4

/-- **The window of a trivial loop.**  A framed tangle which is the circle of radius `u` in the
column of a picture chart reads, in the window of the column between two levels below and above
the circle, a cup below a cap. -/
theorem IsPictureOn.exists_isWordIn_ring (hc : IsPictureChart T.width T.height f g Z κ)
    (hu : 0 < u) (hu8 : u < 1 / 8) (hring : IsPictureOn f g Z κ (1 / 8) (ringCore u) T)
    {p q : ℝ} (hp : Z - κ / 8 ≤ p) (hpu : p < Z - κ * u) (huq : Z + κ * u < q)
    (hq : q ≤ Z + κ / 8) :
    ∃ s s' : Bool, T.toTangleB.IsWordIn (f (-(1 / 8))) (f (1 / 8)) p q []
      [⟨[], .cup s, []⟩, ⟨[], .cap s', []⟩] := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  obtain ⟨s, hs⟩ := hring.exists_isLayerAt_ring hc hu hu8 false
  obtain ⟨s', hs'⟩ := hring.exists_isLayerAt_ring hc hu hu8 true
  simp only [Bool.false_eq_true, if_false, if_true] at hs hs'
  have h4 := mul_pos hκ hu
  refine ⟨s, s', TangleB.isWordIn_pair (by linarith) (by linarith) huq hs hs'
    fun y hy h1 h2 => ?_⟩
  refine hring.exists_isLevelWord_ring hc hu hu8 ?_ (fun e => h1 (by rw [e]; ring)) h2
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

end Skein.Bigon
