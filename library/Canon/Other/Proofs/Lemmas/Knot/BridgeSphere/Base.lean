import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Closing
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.MonotoneArc
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Position

/-!
# A position without saddles

In a position whose height has at most two critical points on the sphere the punctures are joined
on the sphere by an arc of monotone height. Closed along it, the two sides have the types of the
summands and together at most one maximum more than the knot.

## Main statements

* `Canon.BridgeSphere.bridgeNumber_add_le_of_ncard_le_two`: the bound in such a position.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Function Filter

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The inverse of `toSphere`. -/
def fromSphere (x : E) : E := Tie.specialConformal 1 ((2 : ℝ)⁻¹ • (x - Tie.axis 1))

lemma conformalDen_half {x : E} (hx : ‖x‖ = 1) :
    Tie.conformalDen 1 ((2 : ℝ)⁻¹ • (x - Tie.axis 1)) = (1 + x 0) / 2 := by
  have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← Tie.norm_sq_coords, hx, one_pow]
  rw [Tie.conformalDen, Tie.norm_sq_coords]
  simp [Tie.axis]
  linear_combination (1 / 4 : ℝ) * h

lemma fromSphere_toSphere {y : E} (h : Tie.conformalDen (-1) y ≠ 0) :
    fromSphere (toSphere y) = y := by
  have h2 := (Tie.specialConformal_neg h).2
  rw [neg_neg] at h2
  rw [fromSphere, toSphere, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul, h2]

lemma toSphere_fromSphere {x : E} (hx : ‖x‖ = 1) (h : x 0 ≠ -1) :
    toSphere (fromSphere x) = x := by
  have hd : Tie.conformalDen 1 ((2 : ℝ)⁻¹ • (x - Tie.axis 1)) ≠ 0 := by
    rw [conformalDen_half hx]
    exact fun e => h (by linarith)
  rw [toSphere, fromSphere, (Tie.specialConformal_neg hd).2, smul_smul,
    mul_inv_cancel₀ two_ne_zero, one_smul, sub_add_cancel]

/-- The sphere less its pole is carried into the plane. -/
lemma fromSphere_zero {x : E} (hx : ‖x‖ = 1) : fromSphere x 0 = 0 := by
  have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← Tie.norm_sq_coords, hx, one_pow]
  have e : ((2 : ℝ)⁻¹ • (x - Tie.axis 1)) 0 + 1 * ‖(2 : ℝ)⁻¹ • (x - Tie.axis 1)‖ ^ 2 = 0 := by
    rw [Tie.norm_sq_coords]
    simp [Tie.axis]
    linear_combination (1 / 4 : ℝ) * h
  simp [fromSphere, Tie.specialConformal, Tie.axis] at e ⊢
  rw [← mul_add, e, mul_zero]

/-- A point of the slab is not carried to the pole. -/
lemma toSphere_ne_pole {y : E} (h : y 0 < 1) : toSphere y ≠ Tie.axis (-1) := fun e => by
  have hd := Tie.conformalDen_pos (u := -1) (x := y) (by linarith)
  have h2 := (Tie.specialConformal_neg hd.ne').1
  have he : Tie.specialConformal (-1) y = (2 : ℝ)⁻¹ • (toSphere y - Tie.axis 1) := by
    rw [toSphere, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [neg_neg, he, e, conformalDen_half (by simp [Tie.axis])] at h2
  simp [Tie.axis] at h2

lemma contDiffAt_toSphere {y : E} (h : y 0 < 1) : ContDiffAt ℝ ∞ toSphere y :=
  (((Tie.contDiffAt_specialConformal (p := (-1, y))
    (Tie.conformalDen_pos (by linarith)).ne').comp y (f := fun x => ((-1 : ℝ), x))
    (contDiff_const.prodMk contDiff_id).contDiffAt).const_smul (2 : ℝ)).add contDiffAt_const

/-- The arc on the sphere carried to the plane by a map keeping the first coordinate. -/
lemma exists_planeArc {h : E → ℝ} {χ : E → E} (hχs : ContDiff ℝ ∞ χ) (hχ : ∀ y, χ y 0 = y 0)
    {c : ℝ → E} (hcs : ContDiff ℝ ∞ c) (hcn : ∀ θ, ‖c θ‖ = 1)
    (hpole : ∀ θ ∈ Icc (-1 : ℝ) 1, c θ ≠ Tie.axis (-1)) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ (∀ θ, γ θ 0 = 0) ∧ ∀ θ ∈ Icc (-1 : ℝ) 1,
      γ θ = χ (fromSphere (c θ)) ∧
      ∀ f : E → ℝ, (∀ y, y 0 = 0 → f (χ y) = h (toSphere y)) →
        deriv (f ∘ γ) θ = deriv (h ∘ c) θ := by
  have hne : ∀ θ, c θ 0 = -1 → c θ = Tie.axis (-1) := fun θ e => by
    have hs : c θ 0 ^ 2 + c θ 1 ^ 2 + c θ 2 ^ 2 = 1 := by rw [← Tie.norm_sq_coords, hcn, one_pow]
    ext i; fin_cases i <;> simp [Tie.axis, e] <;> nlinarith
  have hcont : Continuous fun θ => c θ 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hcs.continuous
  obtain ⟨ε, hε, hε'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_cthickening_subset_open
    (isClosed_singleton.isOpen_compl.preimage hcont : IsOpen ((fun θ => c θ 0) ⁻¹' {-1}ᶜ))
    fun θ hθ e => hpole θ hθ (hne θ e)
  set k : ℝ → ℝ := fun θ => θ * Knot.plateau (1 + ε / 2) (1 + ε) θ
  have hk : ∀ θ, c (k θ) 0 ≠ -1 := fun θ => by
    have h1 : |k θ| ≤ 1 + ε := by
      rcases le_or_gt (1 + ε) |θ| with h' | h'
      · simp only [k, Knot.plateau_eq_zero (by linarith : (0 : ℝ) ≤ 1 + ε / 2) (by linarith) h',
          mul_zero, abs_zero]
        linarith
      · simp only [k, abs_mul, Knot.plateau]
        rw [abs_of_nonneg (smoothTransition.nonneg _)]
        nlinarith [smoothTransition.le_one (((1 + ε) ^ 2 - θ ^ 2) / ((1 + ε) ^ 2 - (1 + ε / 2) ^ 2)),
          abs_nonneg θ]
    refine hε' (Metric.mem_cthickening_of_dist_le (k θ) (max (-1) (min 1 (k θ))) _ _
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ ?_)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    rw [Real.dist_eq, abs_le]
    rcases le_total 1 (k θ) with h4 | h4
    · rw [min_eq_left h4, max_eq_right (by norm_num)]
      constructor <;> linarith
    · rw [min_eq_right h4]
      rcases le_total (-1) (k θ) with h5 | h5
      · rw [max_eq_right h5]; constructor <;> linarith
      · rw [max_eq_left h5]; constructor <;> linarith
  have hks : ContDiff ℝ ∞ k := contDiff_id.mul (Knot.contDiff_plateau _ _)
  refine ⟨fun θ => χ (fromSphere (c (k θ))), contDiff_iff_contDiffAt.2 fun θ => ?_,
    fun θ => by rw [hχ, fromSphere_zero (hcn _)], fun θ hθ => ?_⟩
  · refine hχs.contDiffAt.comp θ ((Tie.contDiffAt_specialConformal
      (p := (1, (2 : ℝ)⁻¹ • (c (k θ) - Tie.axis 1))) ?_).comp θ
        (f := fun θ => ((1 : ℝ), (2 : ℝ)⁻¹ • (c (k θ) - Tie.axis 1))) ?_)
    · rw [conformalDen_half (hcn _)]
      exact fun e => hk θ (by linarith)
    · exact (contDiff_const.prodMk (((hcs.comp hks).sub contDiff_const).const_smul _)).contDiffAt
  · have hid : ∀ᶠ u in 𝓝 θ, k u = u := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |θ| < 1 + ε / 2 from (abs_le.2 hθ).trans_lt (by linarith))] with u hu
      simp only [k]
      rw [Knot.plateau_eq_one (by linarith : (0 : ℝ) ≤ 1 + ε / 2) (by linarith) (le_of_lt hu),
        mul_one]
    refine ⟨congrArg (fun u => χ (fromSphere (c u))) hid.self_of_nhds,
      fun f hf => EventuallyEq.deriv_eq ?_⟩
    filter_upwards [hid] with u hu
    simp only [comp_apply]
    rw [hu, hf _ (fromSphere_zero (hcn u)), toSphere_fromSphere (hcn u) (by simpa [hu] using hk u)]

/-- A closed side of a position bounds the bridge number of its type by its maxima. -/
lemma bridgeNumber_le_of_slab {φ χ : AmbientIsotopy} (hχ : ∀ y, χ.invFun 1 y 0 = y 0)
    {J A : Knot} (hJ : J.1.IsIsotopic A.1)
    (hU : ∀ t, |A.curve t 0| < 1 ∧ radialHeight φ (toSphere (χ.invFun 1 (A.curve t))) ≠ 0)
    (hM : HasSimpleCriticalPoints fun t =>
      radialHeight φ (toSphere (χ.invFun 1 (A.curve t)))) :
    J.bridgeNumber ≤
      (peaks fun t => radialHeight φ (toSphere (χ.invFun 1 (A.curve t)))).ncard := by
  set A₁ := A.move χ.symm
  have hA₁ : ∀ t, A₁.curve t = χ.invFun 1 (A.curve t) := fun t => Knot.move_curve_apply ..
  obtain ⟨N, hN, hNt⟩ := exists_toSphere (P := A₁) fun t => by rw [hA₁, hχ]; exact (hU t).1
  have hNc : ∀ t, N.curve t = toSphere (χ.invFun 1 (A.curve t)) := fun t => by rw [hN, ← hA₁]; rfl
  have heq : (fun t => ‖(N.move φ).curve t‖ ^ 2) =
      fun t => radialHeight φ (toSphere (χ.invFun 1 (A.curve t))) := by
    rw [← radialHeight_curve]; exact funext fun t => by rw [hNc]
  rw [← heq]
  refine Knot.bridgeNumber_le_of_isRadialMorse
    (hJ.trans ((A.isIsotopic_move χ.symm).trans
      ((Knot.type_eq_iff.1 hNt).trans (N.isIsotopic_move φ))))
    ⟨fun t e => (hU t).2 ?_, by rwa [heq]⟩
  have := congrFun heq t
  rw [← this, e, norm_zero, zero_pow two_ne_zero]

/-- With at most two critical points on the sphere, a position has at least as many maxima as the
bridge numbers of the summands together, less one. -/
theorem bridgeNumber_add_le_of_ncard_le_two {M₁ M₂ M : Knot} {φ : AmbientIsotopy}
    (hs : IsSphereSum M₁ M₂ M) (hpos : IsPosition M φ)
    (hc : (sphereCritical (radialHeight φ)).ncard ≤ 2) :
    M₁.bridgeNumber + M₂.bridgeNumber ≤ maxima φ M + 1 := by
  obtain ⟨P, hP, hb, hMc⟩ := hs
  obtain ⟨A, B, L, δ, χ, g, hA, hB, hχ, hL, hN⟩ := Knot.exists_normalForm_of_isPlaneSum hP
  have hχi : ∀ y, χ.invFun 1 y 0 = y 0 := fun y => by
    conv_rhs => rw [← χ.right_inv 1 y, hχ]
  set h := radialHeight φ
  have hh : ContDiff ℝ ∞ h := contDiff_radialHeight φ
  set f : E → ℝ := fun y => h (toSphere (χ.invFun 1 y))
  have hfat : ∀ y : E, |y 0| < 1 → ContDiffAt ℝ ∞ f y := fun y hy => by
    have hi : ContDiffAt ℝ ∞ (χ.invFun 1) y := (χ.symm.smooth_at 1).contDiffAt
    exact hh.contDiffAt.comp y
      ((contDiffAt_toSphere (by rw [hχi]; exact (abs_lt.1 hy).2)).comp y hi)
  have hS : IsOpen {y : E | |y 0| < 1} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs continuous_const
  set U := {y : E | |y 0| < 1} ∩ f ⁻¹' {0}ᶜ
  have hU : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun y hy => (hfat y hy).continuousAt.continuousWithinAt) hS isClosed_singleton.isOpen_compl
  -- the height along the sum
  have hLP : ∀ t, χ.invFun 1 (L.curve t) = P.curve (g.toFun t) := fun t => by
    rw [hL, χ.left_inv]
  have hF : ∀ t, f (L.curve t) = h (M.curve (g.toFun t)) := fun t => by
    simp only [f, hLP, hMc]; rfl
  have hMp : Periodic (fun t => h (M.curve t)) 1 := M.periodic_curve.comp h
  have hMs : HasSimpleCriticalPoints fun t => h (M.curve t) := by
    rw [radialHeight_curve]; exact hpos.knot.simple
  have hMd : Differentiable ℝ fun t => h (M.curve t) :=
    (hh.comp M.contDiff_curve).differentiable (by simp)
  have hLU : ∀ t, L.curve t ∈ U := fun t => by
    refine ⟨?_, fun e => ?_⟩
    · show |L.curve t 0| < 1
      rw [← hχi, hLP]; exact hb _
    · have e' : h (M.curve (g.toFun t)) = 0 := (hF t).symm.trans e
      rw [show h (M.curve (g.toFun t)) = ‖(M.move φ).curve (g.toFun t)‖ ^ 2 from
        congrFun (radialHeight_curve φ M) _, sq_eq_zero_iff, norm_eq_zero] at e'
      exact hpos.knot.ne_zero _ e'
  -- the two punctures
  have hend : ∀ s, |s| = 1 / 4 → L.curve s = Knot.unknot.curve s := fun s hs' => by
    have hn := Tie.norm_coe_of_abs_le (s := s) (by linarith)
    rw [hN.eq_left s (by linarith), hN.left_circle s (by linarith [hN.pos])]
  have hLq : L.curve (1 / 4) = !₂[0, 1, 0] :=
    (hend _ (abs_of_pos (by norm_num))).trans Knot.unknot_quarter.1
  have hLp : L.curve (-(1 / 4)) = !₂[0, -1, 0] :=
    (hend _ (by rw [abs_neg, abs_of_pos (by norm_num)])).trans Knot.unknot_quarter.2
  have hpunct : ∀ s, L.curve s 0 = 0 → ‖M.curve (g.toFun s)‖ = 1 ∧
      M.curve (g.toFun s) ≠ Tie.axis (-1) ∧
      χ.toFun 1 (fromSphere (M.curve (g.toFun s))) = L.curve s := fun s hs' => by
    have hP0 : P.curve (g.toFun s) 0 = 0 := by rw [← hLP, hχi, hs']
    have hlt := (abs_lt.1 (hb (g.toFun s))).2
    refine ⟨(norm_eq_one_iff hb hMc _).2 hP0, by rw [hMc]; exact toSphere_ne_pole hlt, ?_⟩
    rw [hMc, comp_apply, fromSphere_toSphere (Tie.conformalDen_pos (by linarith)).ne', hL]
  set p := M.curve (g.toFun (-(1 / 4)))
  set q := M.curve (g.toFun (1 / 4))
  obtain ⟨hp1, hpp, hpχ⟩ := hpunct (-(1 / 4)) (by rw [hLp]; rfl)
  obtain ⟨hq1, hqp, hqχ⟩ := hpunct (1 / 4) (by rw [hLq]; rfl)
  have hpq : h p ≠ h q := fun e => by
    have e' := hpos.injOn_punctures ⟨mem_range_self _, hp1⟩ ⟨mem_range_self _, hq1⟩ e
    have e₂ : L.curve (-(1 / 4)) = L.curve (1 / 4) :=
      hpχ.symm.trans ((congrArg (fun x => χ.toFun 1 (fromSphere x)) e').trans hqχ)
    rw [hLp, hLq] at e₂
    have := congrArg (fun x : E => x 1) e₂
    norm_num at this
  have hfin := hpos.morse.finite_sphereCritical hh
  obtain ⟨c, e, he, hcs, hcn, hcp, hcq, hcm⟩ : ∃ (c : ℝ → E) (e : ℝ), (e = 1 ∨ e = -1) ∧
      ContDiff ℝ ∞ c ∧ (∀ θ, ‖c θ‖ = 1) ∧ c (-1) = p ∧ c 1 = q ∧
      ∀ θ ∈ Icc (-1 : ℝ) 1, 0 < e * deriv (h ∘ c) θ ∧ c θ ≠ Tie.axis (-1) := by
    rcases hpq.lt_or_gt with hlt | hlt
    · obtain ⟨c, hcs, hcn, hcp, hcq, hcm⟩ := exists_monotone_arc hh hfin hc hp1 hq1
        (hpos.regular _ hp1) (hpos.regular _ hq1) hlt hpp.symm hqp.symm
      exact ⟨c, 1, .inl rfl, hcs, hcn, hcp, hcq, fun θ hθ => by simpa using hcm θ hθ⟩
    · obtain ⟨c, hcs, hcn, hcp, hcq, hcm⟩ := exists_monotone_arc hh hfin hc hq1 hp1
        (hpos.regular _ hq1) (hpos.regular _ hp1) hlt hqp.symm hpp.symm
      refine ⟨fun θ => c (-θ), -1, .inr rfl, hcs.comp contDiff_neg, fun θ => hcn _,
        (congrArg c (neg_neg 1)).trans hcq, hcp, fun θ hθ => ?_⟩
      rw [show h ∘ (fun θ => c (-θ)) = fun θ => (h ∘ c) (-θ) from rfl, deriv_comp_neg, neg_mul_neg,
        one_mul]
      exact hcm _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  obtain ⟨γ, hγs, hγ0, hγ⟩ := exists_planeArc (h := h) (χ.smooth_at 1) hχ hcs hcn
    fun θ hθ => (hcm θ hθ).2
  have hfχ : ∀ y : E, y 0 = 0 → f (χ.toFun 1 y) = h (toSphere y) := fun y _ => by
    simp only [f, χ.left_inv]
  obtain ⟨A', B', hA', hB', hAU, hBU, hAM, hBM, hsum⟩ := exists_closings hN hU hLU
    (fun y hy => (hfat y hy.1).contDiffWithinAt) hγs hγ0
    (by rw [(hγ _ (by norm_num)).1, hcp, hpχ, hLp])
    (by rw [(hγ _ (by norm_num)).1, hcq, hqχ, hLq])
    (fun θ hθ => ⟨by show |γ θ 0| < 1; rw [hγ0, abs_zero]; exact one_pos, fun e => by
      have e' : f (γ θ) = 0 := e
      rw [(hγ θ hθ).1, hfχ _ (fromSphere_zero (hcn θ)), toSphere_fromSphere (hcn θ) ?_] at e'
      · exact hpos.ne_zero _ (hcn θ) (by simpa [h, radialHeight] using e')
      · intro h0
        refine (hcm θ hθ).2 ?_
        have hs : c θ 0 ^ 2 + c θ 1 ^ 2 + c θ 2 ^ 2 = 1 := by
          rw [← Tie.norm_sq_coords, hcn, one_pow]
        ext i; fin_cases i <;> simp [Tie.axis, h0] <;> nlinarith⟩)
    he (fun θ hθ => by rw [(hγ θ hθ).2 f hfχ]; exact (hcm θ hθ).1)
    (by rw [funext hF]; exact hMs.comp (hh.comp M.contDiff_curve) g.smooth g.deriv_pos)
    (by
      rw [funext hF, ← Function.comp_def (fun t => h (M.curve t)) g.toFun, deriv_comp _
        (hMd _) (g.differentiable _)]
      exact mul_ne_zero (hpos.deriv_ne_zero _ hq1) (g.deriv_pos _).ne')
    (by
      rw [funext hF, ← Function.comp_def (fun t => h (M.curve t)) g.toFun, deriv_comp _
        (hMd _) (g.differentiable _)]
      exact mul_ne_zero (hpos.deriv_ne_zero _ hp1) (g.deriv_pos _).ne')
  refine (add_le_add (bridgeNumber_le_of_slab hχi (hA.trans hA') (fun t => ⟨(hAU t).1, (hAU t).2⟩)
    hAM) (bridgeNumber_le_of_slab hχi (hB.trans hB') (fun t => ⟨(hBU t).1, (hBU t).2⟩) hBM)).trans
    (hsum.trans (le_of_eq ?_))
  rw [funext hF, maxima]
  exact congrArg (· + 1) (ncard_peaks_comp hMp g.toOrderIso g.map_add_one)

end Canon.BridgeSphere
