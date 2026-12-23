/-
Contraction of the turning part of a loop of diffeomorphisms near a boundary circle.
-/
import Canon.Lemmas.Manifold.CollarGermRel
import Canon.Lemmas.StatementNotions.OpenModuli.CircleAngle
import Canon.Lemmas.StatementNotions.OpenModuli.CollarMoves

/-!
# The turning part of a loop near a boundary circle

A loop of families of diffeomorphisms of the levels of a short collar of a circle, without twist,
is near the end the last member of a contractible family of turnings of the whole collar.

## Main results

* `StatementNotions.OpenModuli.exists_levelPart`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- An angle `v` for which `exp (v y) * y` is an immersion of the circle turns it positively. -/
theorem deriv_pos_of_injective {v : Circle → ℝ} (hv : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ v)
    (h : ∀ y, Injective (mfderiv (𝓡 1) (𝓡 1) (fun y => Circle.exp (v y) * y) y)) (θ : ℝ) :
    0 < deriv (fun θ => θ + v (Circle.exp θ)) θ := by
  set L : ℝ → ℝ := fun θ => θ + v (Circle.exp θ) with hL
  set F : Circle → Circle := fun y => Circle.exp (v y) * y with hF
  have hFL : F ∘ Circle.exp = Circle.exp ∘ L := funext fun θ => by
    simp only [hF, hL, comp_apply, Circle.exp_add]
    rw [mul_comm]
  have hLs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ L :=
    contMDiff_id.add (hv.comp isLocalDiffeomorph_circleExp.contMDiff)
  have hFs : ContMDiff (𝓡 1) (𝓡 1) ∞ F :=
    (isLocalDiffeomorph_circleExp.contMDiff.comp hv).mul contMDiff_id
  have he : ∀ θ, MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp θ := fun θ =>
    (isLocalDiffeomorph_circleExp (n := ∞) θ).mdifferentiableAt (by simp)
  have hne : ∀ θ, deriv L θ ≠ 0 := fun θ h0 => by
    have h1 := mfderiv_comp θ (hFs.mdifferentiableAt (by simp)) (he θ)
    have h2 := mfderiv_comp θ (he (L θ)) (hLs.mdifferentiableAt (by simp))
    rw [hFL, h2] at h1
    have hb := ((isLocalDiffeomorph_circleExp (n := ∞) θ).mfderivToContinuousLinearEquiv
      (by simp)).injective
    have hz : mfderiv 𝓘(ℝ) 𝓘(ℝ) L θ (1 : ℝ) = (0 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact h0
    have h3 : mfderiv (𝓡 1) (𝓡 1) F (Circle.exp θ) (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp θ (1 : ℝ)) =
        mfderiv (𝓡 1) (𝓡 1) F (Circle.exp θ) (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp θ (0 : ℝ)) :=
      (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans
        ((congrArg (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (L θ)) hz).trans
          ((map_zero (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (L θ))).trans
            ((congrArg (mfderiv (𝓡 1) (𝓡 1) F (Circle.exp θ))
              (map_zero (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp θ))).trans (map_zero _)).symm))
    exact one_ne_zero (α := ℝ) (hb (h _ h3))
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt L (deriv L x) univ x := fun x _ =>
    (differentiableAt_of_deriv_ne_zero (hne x)).hasDerivAt.hasDerivWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ hd
    (fun x _ => hne x) with h' | h'
  · have h1 : L (2 * Real.pi) < L 0 :=
      strictAnti_of_deriv_neg (fun x => h' x (mem_univ x)) Real.two_pi_pos
    simp only [hL, Circle.exp_two_pi, Circle.exp_zero] at h1
    linarith [Real.two_pi_pos]
  · exact h' θ (mem_univ θ)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A family of maps of a collar to the circle, smooth below the height `δ`, has an angle on the
whole collar up to a change of heights, with given values at the end. The angle vanishes at the
points over which the maps are the second coordinate. -/
theorem exists_strip_angle {g : P × (EuclideanHalfSpace 1 × Circle) → Circle} {δ : ℝ}
    (hg : ∀ w : P × (EuclideanHalfSpace 1 × Circle), halfLineCoord w.2.1 < δ →
      ContMDiffAt (𝓘(ℝ, P).prod ((𝓡∂ 1).prod (𝓡 1))) (𝓡 1) ∞ g w)
    {v : P × Circle → ℝ} (hv : Continuous v)
    (hvg : ∀ p y, g (p, (halfLineMk 0, y)) = Circle.exp (v (p, y)) * y)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ0 : τ 0 = 0) (hτnn : ∀ s, 0 ≤ s → 0 ≤ τ s)
    (hτs : ∀ s, 0 ≤ s → τ s ≤ s) (hτδ : ∀ s, τ s < δ) :
    ∃ u : P × (EuclideanHalfSpace 1 × Circle) → ℝ,
      ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ) ∞ u ∧
      (∀ p t y, Circle.exp (u (p, (t, y))) * y = g (p, (halfLineMk (τ (halfLineCoord t)), y))) ∧
      (∀ p y, u (p, (halfLineMk 0, y)) = v (p, y)) ∧
      ∀ p t y, v (p, y) = 0 → (∀ t', halfLineCoord t' ≤ halfLineCoord t → halfLineCoord t' < δ →
        g (p, (t', y)) = y) → u (p, (t, y)) = 0 := by
  have hc := Circle.isCoveringMap_exp
  -- the maps on the way from the end
  set κ : unitInterval × (P × (EuclideanHalfSpace 1 × Circle)) →
      P × (EuclideanHalfSpace 1 × Circle) :=
    fun a => (a.2.1, (halfLineMk (τ (a.1 * halfLineCoord a.2.2.1)), a.2.2.2)) with hκ
  have hnn : ∀ a : unitInterval × (P × (EuclideanHalfSpace 1 × Circle)),
      0 ≤ (a.1 : ℝ) * halfLineCoord a.2.2.1 := fun a =>
    mul_nonneg a.1.2.1 (halfLineCoord_nonneg _)
  have hκc : ∀ a, halfLineCoord (κ a).2.1 = τ (a.1 * halfLineCoord a.2.2.1) := fun a =>
    halfLineCoord_mk_of_nonneg (hτnn _ (hnn a))
  have hκδ : ∀ a, halfLineCoord (κ a).2.1 < δ := fun a => (hκc a).trans_lt (hτδ _)
  have hκcont : Continuous κ := by
    have h1 : Continuous fun a : unitInterval × (P × (EuclideanHalfSpace 1 × Circle)) =>
        (a.1 : ℝ) * halfLineCoord a.2.2.1 :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_halfLineCoord.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact (continuous_fst.comp continuous_snd).prodMk
      ((continuous_halfLineMk.comp (hτ.continuous.comp h1)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  let h : C(unitInterval × (P × (EuclideanHalfSpace 1 × Circle)), Circle) :=
    ⟨fun a => g (κ a) * a.2.2.2⁻¹, (continuous_iff_continuousAt.2 fun a =>
      ContinuousAt.comp (g := g) (hg _ (hκδ a)).continuousAt hκcont.continuousAt).mul
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).inv⟩
  let f : C(P × (EuclideanHalfSpace 1 × Circle), ℝ) :=
    ⟨fun w => v (w.1, w.2.2), hv.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩
  have hh : ∀ a, h (0, a) = Circle.exp (f a) := fun a => by
    show g (a.1, (halfLineMk (τ ((0 : unitInterval) * halfLineCoord a.2.1)), a.2.2)) * a.2.2⁻¹ =
      Circle.exp (v (a.1, a.2.2))
    rw [Icc.coe_zero, zero_mul, hτ0, hvg, mul_inv_cancel_right]
  set L := hc.liftHomotopy h f hh with hL
  have hLlift : ∀ a, Circle.exp (L a) = h a := fun a => congrFun (hc.liftHomotopy_lifts h f hh) a
  have hL0 : ∀ w, L (0, w) = f w := fun w => hc.liftHomotopy_zero h f hh w
  have hconst : ∀ w : P × (EuclideanHalfSpace 1 × Circle), (∀ s : unitInterval,
      h (s, w) = Circle.exp (f w)) → L (1, w) = f w := fun w hw => by
    have hcont : Continuous fun s : unitInterval => L (s, w) :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    exact congrFun (hc.eq_of_comp_eq hcont (continuous_const (y := f w)) (funext fun s => by
      show Circle.exp (L (s, w)) = Circle.exp (f w)
      rw [hLlift, hw]) 0 (hL0 w)) 1
  have hexp : ∀ w : P × (EuclideanHalfSpace 1 × Circle), Circle.exp (L (1, w)) =
      g (w.1, (halfLineMk (τ (halfLineCoord w.2.1)), w.2.2)) * w.2.2⁻¹ := fun w => by
    rw [hLlift]
    show g (w.1, (halfLineMk (τ ((1 : unitInterval) * halfLineCoord w.2.1)), w.2.2)) * w.2.2⁻¹ = _
    rw [Icc.coe_one, one_mul]
  have hκ1 : ∀ w : P × (EuclideanHalfSpace 1 × Circle),
      halfLineCoord (halfLineMk (τ (halfLineCoord w.2.1))) < δ := fun w =>
    (halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _))).trans_lt (hτδ _)
  refine ⟨fun w => L (1, w), contMDiff_of_circleExp
    (L.continuous.comp (continuous_const.prodMk continuous_id)) ?_, fun p t y => ?_, fun p y => ?_,
    fun p t y hy hty => ?_⟩
  · have hsm : ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod (𝓡 1))) (𝓘(ℝ, P).prod ((𝓡∂ 1).prod (𝓡 1))) ∞
        fun w : P × (EuclideanHalfSpace 1 × Circle) =>
          (w.1, (halfLineMk (τ (halfLineCoord w.2.1)), w.2.2)) :=
      contMDiff_fst.prodMk ((contMDiff_halfLineMk_comp (hτ.contMDiff.comp
        (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd)))
          fun w => hτnn _ (halfLineCoord_nonneg _)).prodMk (contMDiff_snd.comp contMDiff_snd))
    rw [funext hexp]
    exact fun w => (ContMDiffAt.comp (g := g) w (hg _ (hκ1 w)) (hsm w)).mul
      (contMDiff_snd.comp contMDiff_snd).inv.contMDiffAt
  · rw [hexp, inv_mul_cancel_right]
  · refine hconst (p, (halfLineMk 0, y)) fun s => ?_
    show g (p, (halfLineMk (τ (s * halfLineCoord (halfLineMk 0))), y)) * y⁻¹ =
      Circle.exp (v (p, y))
    rw [halfLineCoord_mk_of_nonneg le_rfl, mul_zero, hτ0, hvg, mul_inv_cancel_right]
  · refine (hconst (p, (t, y)) fun s => ?_).trans hy
    show g (κ (s, (p, (t, y)))) * y⁻¹ = Circle.exp (v (p, y))
    rw [hy, Circle.exp_zero]
    have h1 : g (κ (s, (p, (t, y)))) = y := hty (κ (s, (p, (t, y)))).2.1
      ((hκc _).trans_le ((hτs _ (hnn _)).trans
        (mul_le_of_le_one_left (halfLineCoord_nonneg _) s.2.2))) (hκδ _)
    rw [h1, mul_inv_cancel]

variable [FiniteDimensional ℝ P]

/-- **The turning part.** -/
theorem exists_levelPart {g : P × (EuclideanHalfSpace 1 × Circle) → Circle} {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ w : P × (EuclideanHalfSpace 1 × Circle), halfLineCoord w.2.1 < δ →
      ContMDiffAt (𝓘(ℝ, P).prod ((𝓡∂ 1).prod (𝓡 1))) (𝓡 1) ∞ g w)
    (hd : ∀ p t y, halfLineCoord t < δ →
      Injective (mfderiv (𝓡 1) (𝓡 1) (fun y => g (p, (t, y))) y))
    {v : P × Circle → ℝ} (hv : Continuous v)
    (hvg : ∀ p y, g (p, (halfLineMk 0, y)) = Circle.exp (v (p, y)) * y) :
    ∃ (Φ : Move ((𝓡∂ 1).prod (𝓡 1)) (ℝ × P) (EuclideanHalfSpace 1 × Circle)) (ε : ℝ), 0 < ε ∧
      (∀ p z, Φ.toFun ((0, p), z) = z) ∧
      (∀ p (z : EuclideanHalfSpace 1 × Circle), halfLineCoord z.1 < ε →
        Φ.toFun ((1, p), z) = (z.1, g (p, z))) ∧
      (∀ s p y, Φ.toFun ((s, p), (halfLineMk 0, y)) =
        (halfLineMk 0, Circle.exp (SmoothReparam.step 0 1 s * v (p, y)) * y)) ∧
      ∀ p t y, v (p, y) = 0 → (∀ t', halfLineCoord t' ≤ halfLineCoord t → halfLineCoord t' < δ →
        g (p, (t', y)) = y) → ∀ s, Φ.toFun ((s, p), (t, y)) = (t, y) := by
  set c : ℝ := δ / 4 with hcdef
  have hc : 0 < c := by positivity
  have hcδ : 2 * c < δ := by linarith
  obtain ⟨τ, hτsm, hτid, hτ01, -, -, hτnn, hτle⟩ := exists_plateau hc
  have hτs : ∀ s, 0 ≤ s → τ s ≤ s := fun s hs => by
    have := image_sub_le_mul_sub_of_deriv_le (hτsm.differentiable (by simp))
      (fun s => (hτ01 s).2) hs
    rw [hτid 0 hc.le] at this
    linarith
  obtain ⟨u, hu, hug, hu0, hufix⟩ := exists_strip_angle hg hv hvg hτsm (hτid 0 hc.le) hτnn hτs
    fun s => lt_of_le_of_lt (hτle s) hcδ
  have hupos : ∀ p t θ, 0 < deriv (fun θ => θ + u (p, (t, Circle.exp θ))) θ := fun p t =>
    deriv_pos_of_injective (v := fun y => u (p, (t, y)))
      (hu.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))) fun y => by
        rw [show (fun y => Circle.exp (u (p, (t, y))) * y) = _ from funext fun y => hug p t y]
        exact hd p _ y ((halfLineCoord_mk_of_nonneg
          (hτnn _ (halfLineCoord_nonneg _))).trans_lt (lt_of_le_of_lt (hτle _) hcδ))
  -- the turning, cut off in time and height
  set χ : ℝ → ℝ := fun s => 1 - SmoothReparam.step c (2 * c) s with hχ
  have hlt : c < 2 * c := by linarith
  have hχsm : ContDiff ℝ ∞ χ := contDiff_const.sub (SmoothReparam.contDiff_step _ _)
  have hχ01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s =>
    ⟨sub_nonneg.2 (SmoothReparam.step_le_one _ _ _),
      sub_le_self _ (SmoothReparam.step_nonneg _ _ _)⟩
  set σ : ℝ → ℝ := SmoothReparam.step 0 1 with hσdef
  have hσ01 : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨SmoothReparam.step_nonneg _ _ _, SmoothReparam.step_le_one _ _ _⟩
  set w : (ℝ × P) × (EuclideanHalfSpace 1 × Circle) → ℝ :=
    fun q => σ q.1.1 * χ (halfLineCoord q.2.1) * u (q.1.2, q.2) with hw
  have hwsm : ContMDiff (𝓘(ℝ, ℝ × P).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ) ∞ w := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × P).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ) ∞
        fun q : (ℝ × P) × (EuclideanHalfSpace 1 × Circle) => q.1.1 :=
      contDiff_fst.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × P).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ, P) ∞
        fun q : (ℝ × P) × (EuclideanHalfSpace 1 × Circle) => q.1.2 :=
      contDiff_snd.contMDiff.comp contMDiff_fst
    exact (((SmoothReparam.contDiff_step 0 1).contMDiff.comp h1).mul
      (hχsm.contMDiff.comp (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd)))).mul
      (hu.comp (h2.prodMk contMDiff_snd))
  obtain ⟨Φ, hΦ⟩ := exists_levelMove hwsm (R := 2 * c)
    (fun q z hz => by
      simp only [hw, hχ, SmoothReparam.step_of_ge hlt hz, sub_self, mul_zero, zero_mul])
    (fun q t θ => by
      set l : ℝ := σ q.1 * χ (halfLineCoord t) with hl
      have hl0 : 0 ≤ l := mul_nonneg (hσ01 _).1 (hχ01 _).1
      have hl1 : l ≤ 1 := mul_le_one₀ (hσ01 _).2 (hχ01 _).1 (hχ01 _).2
      have hpos := hupos q.2 t θ
      have h1 : HasDerivAt (fun θ => θ + w (q, (t, Circle.exp θ)))
          ((1 - l) * 1 + l * deriv (fun θ => θ + u (q.2, (t, Circle.exp θ))) θ) θ := by
        refine (((hasDerivAt_id θ).const_mul (1 - l)).add
          ((differentiableAt_of_deriv_ne_zero
            hpos.ne').hasDerivAt.const_mul l)).congr_of_eventuallyEq
          (Eventually.of_forall fun θ => ?_)
        simp only [hw, Pi.add_apply, id]
        ring
      rw [h1.deriv]
      rcases hl0.eq_or_lt with h | h
      · rw [← h]; simp
      · have := mul_pos h hpos
        linarith)
  refine ⟨Φ, c, hc, fun p z => ?_, fun p z hz => ?_, fun s p y => ?_, fun p t y hy hty s => ?_⟩
  · rw [hΦ]
    simp only [hw, hσdef, SmoothReparam.step_of_le zero_lt_one le_rfl, zero_mul, Circle.exp_zero,
      one_mul]
  · rw [hΦ]
    simp only [hw, hσdef, hχ, SmoothReparam.step_of_ge zero_lt_one le_rfl,
      SmoothReparam.step_of_le hlt hz.le, sub_zero, one_mul]
    rw [hug, hτid _ hz.le, halfLineMk_coord]
  · rw [hΦ]
    simp only [hw, hχ, halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ)),
      SmoothReparam.step_of_le hlt hc.le, sub_zero, mul_one, hu0]
  · rw [hΦ]
    simp only [hw, hufix p t y hy hty, mul_zero, Circle.exp_zero, one_mul]

end StatementNotions.OpenModuli
