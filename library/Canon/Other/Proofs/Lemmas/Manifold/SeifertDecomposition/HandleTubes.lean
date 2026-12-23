import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Tubes
import Canon.Other.Proofs.Manifold.Tube
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The tubes of a handle inside a solid torus

The plane times the circle, with the circle first and the plane shrunk by four, is a neighbourhood
of the core of the solid torus. There the planar tubes of radius at most a tenth about the two
ellipses of a handle are disjoint tubes inside the open solid torus.

## Main definitions

* `Canon.SeifertHandle.placing`: the coordinates;
* `Canon.SeifertHandle.handleTube`: the two tubes.

## Main results

* `Canon.isTube_of_isOpenEmbedding`: an embedding of a thicker open solid torus gives a tube.
* `Canon.SeifertHandle.isTubeFamily_handleTube`.
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- The map of the plane onto the disc of radius two which keeps the closed unit disc. -/
def thicken (x : ℂ) : ℂ := (if ‖x‖ ≤ 1 then 1 else (2 - ‖x‖⁻¹) * ‖x‖⁻¹ : ℝ) • x

theorem thicken_of_le {x : ℂ} (h : ‖x‖ ≤ 1) : thicken x = x := by simp [thicken, h]

theorem norm_thicken (x : ℂ) : ‖thicken x‖ = if ‖x‖ ≤ 1 then ‖x‖ else 2 - ‖x‖⁻¹ := by
  unfold thicken
  split_ifs with h
  · simp
  · have h1 : 1 < ‖x‖ := not_le.1 h
    have h2 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
    rw [norm_smul, Real.norm_of_nonneg (by have := inv_pos.2 (one_pos.trans h1); nlinarith)]
    field_simp

/-- An open embedding of the open solid torus of radius two gives a tube on the closed unit
solid torus. -/
theorem isTube_of_isOpenEmbedding {X : Type*} [TopologicalSpace X] {f : Circle × ℂ → X}
    (hc : ContinuousOn f (univ ×ˢ ball (0 : ℂ) 2)) (hi : InjOn f (univ ×ˢ ball (0 : ℂ) 2))
    (ho : ∀ U : Set (Circle × ℂ), IsOpen U → U ⊆ univ ×ˢ ball (0 : ℂ) 2 → IsOpen (f '' U)) :
    IsTube fun p : SolidTorus => f (p.1, p.2) := by
  have hT : Continuous thicken := by
    have e : thicken = fun x : ℂ => if ‖x‖ ≤ 1 then x else ((2 - ‖x‖⁻¹) * ‖x‖⁻¹) • x := by
      funext x; unfold thicken; split_ifs <;> simp
    rw [e]
    refine continuous_if_le continuous_norm continuous_const continuousOn_id ?_ fun x hx => ?_
    · have hinv : ContinuousOn (fun x : ℂ => ‖x‖⁻¹) {x | 1 ≤ ‖x‖} :=
        continuous_norm.continuousOn.inv₀ fun x hx =>
          (zero_lt_one.trans_le (show (1 : ℝ) ≤ ‖x‖ from hx)).ne'
      exact ((continuousOn_const.sub hinv).mul hinv).smul continuousOn_id
    · simp only [hx]; norm_num
  have hlt : ∀ x, thicken x ∈ ball (0 : ℂ) 2 := fun x => by
    rw [mem_ball_zero_iff, norm_thicken]
    split_ifs with h
    · linarith
    · have := inv_pos.2 (one_pos.trans (not_le.1 h))
      linarith
  let back : ℂ → ℂ := fun y => (if ‖y‖ ≤ 1 then 1 else ((2 - ‖y‖) * ‖y‖)⁻¹ : ℝ) • y
  have hback : ∀ x, back (thicken x) = x := fun x => by
    by_cases h : ‖x‖ ≤ 1
    · simp [back, thicken_of_le h, h]
    · have h1 : 1 < ‖x‖ := not_le.1 h
      have h2 : ‖x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      have hn := norm_thicken x
      rw [if_neg h] at hn
      simp only [back, hn, if_neg (show ¬ 2 - ‖x‖⁻¹ ≤ 1 by linarith)]
      rw [thicken, if_neg h, smul_smul]
      convert one_smul ℝ x using 2
      rw [sub_sub_cancel, mul_comm ‖x‖⁻¹, inv_mul_cancel₀]
      exact mul_ne_zero (by linarith) (inv_ne_zero (by linarith))
  have hback' : ∀ y ∈ ball (0 : ℂ) 2, thicken (back y) = y := fun y hy => by
    rw [mem_ball_zero_iff] at hy
    by_cases h : ‖y‖ ≤ 1
    · simp [back, thicken_of_le, h]
    · have h1 : 1 < ‖y‖ := not_le.1 h
      have hpos : 0 < (2 - ‖y‖) * ‖y‖ := mul_pos (by linarith) (by linarith)
      have hn : ‖back y‖ = (2 - ‖y‖)⁻¹ := by
        simp only [back, if_neg h]
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hpos).le]
        field_simp
      rw [thicken, hn, if_neg (show ¬ (2 - ‖y‖)⁻¹ ≤ 1 by
        rw [not_le, one_lt_inv₀ (by linarith)]; linarith), inv_inv]
      simp only [back, if_neg h]
      rw [smul_smul]
      convert one_smul ℝ y using 2
      have : 2 - ‖y‖ ≠ 0 := by linarith
      field_simp
      ring
  have hbackc : ContinuousOn back (ball (0 : ℂ) 2) := by
    have e : back = fun y : ℂ => if ‖y‖ ≤ 1 then y else (((2 - ‖y‖) * ‖y‖)⁻¹) • y := by
      funext y; simp only [back]; split_ifs <;> simp
    rw [e]
    refine ContinuousOn.if (fun y hy => ?_) continuousOn_id ?_
    · have := frontier_le_subset_eq continuous_norm continuous_const hy.2
      simp only [mem_ofPred_eq] at this
      simp [this]; norm_num
    · refine ContinuousOn.smul (ContinuousOn.inv₀
        ((continuous_const.sub continuous_norm).mul continuous_norm).continuousOn fun y hy => ?_)
          continuousOn_id
      have h1 : 1 ≤ ‖y‖ :=
        closure_lt_subset_le continuous_const continuous_norm
          (closure_mono (fun w hw => not_le.1 hw) hy.2)
      have h2 := mem_ball_zero_iff.1 hy.1
      exact (mul_pos (show 0 < 2 - ‖y‖ by linarith) (show 0 < ‖y‖ by linarith)).ne'
  have hg : IsOpenMap fun q : Circle × ℂ => f (q.1, thicken q.2) := fun U hU => by
    rw [← image_image f]
    refine ho _ ?_ ?_
    · have : (fun q : Circle × ℂ => (q.1, thicken q.2)) '' U =
          univ ×ˢ ball (0 : ℂ) 2 ∩ (fun q : Circle × ℂ => (q.1, back q.2)) ⁻¹' U := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨⟨mem_univ _, hlt _⟩, by simpa [hback] using hp⟩
        · rintro ⟨⟨-, hq⟩, hp⟩
          exact ⟨_, hp, by simp [hback' _ hq]⟩
      rw [this]
      exact (continuous_fst.continuousOn.prodMk (hbackc.comp continuous_snd.continuousOn
        fun q hq => hq.2)).isOpen_inter_preimage (isOpen_univ.prod isOpen_ball) hU
    · rintro _ ⟨p, -, rfl⟩
      exact ⟨mem_univ _, hlt _⟩
  refine ⟨fun q => f (q.1, thicken q.2), .of_continuous_injective_isOpenMap
    (hc.comp_continuous (continuous_fst.prodMk (hT.comp continuous_snd))
      fun q => ⟨mem_univ _, hlt _⟩) (fun p q e => ?_) hg, fun p => ?_⟩
  · have := hi ⟨mem_univ _, hlt _⟩ ⟨mem_univ _, hlt _⟩ e
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (by rw [← hback p.2, this.2, hback])
  · simp [thicken_of_le (mem_closedBall_zero_iff.1 p.2.2)]

namespace SeifertHandle

/-- The plane times the circle in the solid torus: the circle first and the plane shrunk by four. -/
def placing : ℂ × Circle ≃ₜ Circle × ℂ :=
  (Homeomorph.prodComm ℂ Circle).trans
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft₀ (4⁻¹ : ℂ) (by norm_num)))

theorem placing_apply (p : ℂ × Circle) : placing p = (p.2, 4⁻¹ * p.1) := rfl

/-- The tubes of radius `r` about the two ellipses inside the solid torus. -/
def handleTube (r : ℝ) (i : Fin 2) (q : Circle × ℂ) : Circle × ℂ :=
  placing (tube i (q.1, r * q.2))

variable {r : ℝ}

theorem norm_radius_mul (hr : 0 ≤ r) (x : ℂ) : ‖(r : ℂ) * x‖ = r * ‖x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]

theorem norm_handleTube_snd_lt (hr : 0 < r) (hr' : r ≤ 1 / 10) (i : Fin 2) {q : Circle × ℂ}
    (hq : ‖q.2‖ < 2) : ‖(handleTube r i q).2‖ < 1 := by
  rw [handleTube, placing_apply, norm_mul, norm_inv, Complex.norm_ofNat]
  have := norm_tube_fst_le i (q.1, (r : ℂ) * q.2)
  rw [norm_radius_mul hr.le] at this
  nlinarith [norm_nonneg q.2]

/-- The closed tube of radius `r` in the solid torus. -/
def closedHandleTube (hr : 0 < r) (hr' : r ≤ 1 / 10) (i : Fin 2) (p : SolidTorus) : SolidTorus :=
  ((handleTube r i (p.1, p.2)).1, ⟨(handleTube r i (p.1, p.2)).2, mem_closedBall_zero_iff.2
    (norm_handleTube_snd_lt hr hr' i
      ((mem_closedBall_zero_iff.1 p.2.2).trans_lt one_lt_two)).le⟩)

theorem closedHandleTube_mem_openPart (hr : 0 < r) (hr' : r ≤ 1 / 10) (i : Fin 2)
    (p : SolidTorus) : closedHandleTube hr hr' i p ∈ SolidTorus.openPart :=
  norm_handleTube_snd_lt hr hr' i ((mem_closedBall_zero_iff.1 p.2.2).trans_lt one_lt_two)

/-- The two closed tubes of radius at most a tenth are tubes inside the solid torus. -/
theorem isTubeFamily_handleTube (hr : 0 < r) (hr' : r ≤ 1 / 10) :
    IsTubeFamily (closedHandleTube hr hr') where
  isTube i := by
    let f : Circle × ℂ → SolidTorus := fun q =>
      if h : ‖(handleTube r i q).2‖ ≤ 1 then
        ((handleTube r i q).1, ⟨(handleTube r i q).2, mem_closedBall_zero_iff.2 h⟩)
      else (1, ⟨0, by simp⟩)
    have hf : ∀ q : Circle × ℂ, ‖q.2‖ < 2 →
        ((f q).1, ((f q).2 : ℂ)) = handleTube r i q := fun q hq => by
      simp [f, dif_pos (norm_handleTube_snd_lt hr hr' i hq).le]
    have hincl : IsEmbedding fun p : SolidTorus => ((p.1, (p.2 : ℂ)) : Circle × ℂ) :=
      IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    have hT : Continuous (handleTube r i) :=
      placing.continuous.comp ((continuous_tube i).comp (by fun_prop))
    have hball : ∀ {q : Circle × ℂ}, ‖q.2‖ < 2 → ‖(r : ℂ) * q.2‖ < 1 / 5 := fun {q} hq => by
      rw [norm_radius_mul hr.le]
      nlinarith [norm_nonneg q.2]
    have key := isTube_of_isOpenEmbedding (f := f) ?_ ?_ ?_
    · convert key using 1
      funext p
      exact hincl.injective ((hf (p.1, (p.2 : ℂ))
        ((mem_closedBall_zero_iff.1 p.2.2).trans_lt one_lt_two)).symm)
    · rw [hincl.continuousOn_iff]
      exact hT.continuousOn.congr fun q hq => hf q (mem_ball_zero_iff.1 hq.2)
    · intro p hp q hq e
      have e' := congrArg (fun s : SolidTorus => ((s.1, (s.2 : ℂ)) : Circle × ℂ)) e
      simp only [hf p (mem_ball_zero_iff.1 hp.2), hf q (mem_ball_zero_iff.1 hq.2)] at e'
      have := injOn_tube i ⟨mem_univ _, mem_ball_zero_iff.2 (hball (mem_ball_zero_iff.1 hp.2))⟩
        ⟨mem_univ _, mem_ball_zero_iff.2 (hball (mem_ball_zero_iff.1 hq.2))⟩ (placing.injective e')
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') this.2)
    · intro U hU hsub
      let S : Circle × ℂ ≃ₜ Circle × ℂ :=
        (Homeomorph.refl Circle).prodCongr
          (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne'))
      have hV : IsOpen (placing '' (tube i '' (S '' U))) := by
        refine placing.isOpenMap _ (isOpen_image_tube i (S.isOpenMap _ hU) ?_)
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨mem_univ _, mem_ball_zero_iff.2 (hball (mem_ball_zero_iff.1 (hsub hq).2))⟩
      have e : f '' U = (fun p : SolidTorus => ((p.1, (p.2 : ℂ)) : Circle × ℂ)) ⁻¹'
          (placing '' (tube i '' (S '' U))) := by
        ext p
        simp only [image_image, mem_preimage, mem_image]
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, hq, (hf q (mem_ball_zero_iff.1 (hsub hq).2)).symm⟩
        · rintro ⟨q, hq, e⟩
          exact ⟨q, hq, hincl.injective ((hf q (mem_ball_zero_iff.1 (hsub hq).2)).trans e)⟩
      rw [e]
      exact hV.preimage hincl.continuous
  disjoint := by
    have key : ∀ p q : SolidTorus,
        closedHandleTube hr hr' 0 p ≠ closedHandleTube hr hr' 1 q := fun p q e => by
      have e' := congrArg (fun s : SolidTorus => ((s.1, (s.2 : ℂ)) : Circle × ℂ)) e
      exact tube_zero_ne_tube_one (p := (p.1, (r : ℂ) * p.2)) (q := (q.1, (r : ℂ) * q.2))
        (by rw [norm_radius_mul hr.le]; nlinarith [mem_closedBall_zero_iff.1 p.2.2, norm_nonneg (p.2 : ℂ)])
        (by rw [norm_radius_mul hr.le]; nlinarith [mem_closedBall_zero_iff.1 q.2.2, norm_nonneg (q.2 : ℂ)])
        (placing.injective e')
    intro i k hik
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    fin_cases i <;> fin_cases k
    exacts [hik rfl, key p q e.symm, key q p e, hik rfl]

end SeifertHandle

end Canon

end
