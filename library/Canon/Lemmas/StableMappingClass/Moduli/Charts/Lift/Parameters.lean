/-
Parameters of model curves with given critical values and values at the marks.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.TotalSpace
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Parameters with given branch values

When the values at the special points and marks of a smooth model curve move holomorphically,
parameters follow them holomorphically: the cover by the model curve has the moved values, at
special points chosen continuously.

## Main results

* `CoverDiscs.Normalises.exists_parameters`
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- The special values at the two branches of a node are opposite. -/
theorem specialValue_not (w : Param F.crit C.nodes n) (k : Fin C.nodes) (c : Bool) :
    F.specialValue w (.inr (k, !c)) = -F.specialValue w (.inr (k, c)) := by
  cases c <;> simp [specialValue]

/-- **Parameters with given values at special points and marks.** -/
theorem Normalises.exists_parameters (hF : F.Normalises f P r) {w₁ : Param F.crit C.nodes n}
    (hw₁ : ‖w₁‖ < 1 / 8) (ht : ∀ k, (w₁.2.1 k).2 ≠ 0)
    {v : Cut F.crit C.nodes → (Fin d → ℂ) → ℂ} {u : Fin n → (Fin d → ℂ) → ℂ}
    {U : Set (Fin d → ℂ)} (hU : U ∈ 𝓝 0) (hv : ∀ s, DifferentiableOn ℂ (v s) U)
    (hu : ∀ j, DifferentiableOn ℂ (u j) U)
    (hv0 : ∀ s, v s 0 = F.coverFun f r w₁ hw₁ (F.specialPoint w₁ hw₁ s))
    (hu0 : ∀ j, u j 0 = F.coverFun f r w₁ hw₁ (F.markPoint w₁ hw₁ j)) :
    ∃ (w : (Fin d → ℂ) → Param F.crit C.nodes n), ∃ ρ ∈ Ioc (0 : ℝ) 1, ball 0 ρ ⊆ U ∧
      DifferentiableOn ℂ w (ball 0 ρ) ∧ w 0 = w₁ ∧
      F.IsSmoothingFamily (fun b => w ((ρ : ℂ) • b)) ∧
      (∀ b ∈ ball (0 : Fin d → ℂ) ρ, ∀ (hw : ‖w b‖ < 1 / 8) j,
        F.coverFun f r (w b) hw (F.markPoint (w b) hw j) = u j b) ∧
      ∀ s, ∃ (p : Cut F.crit C.nodes) (root : (Fin d → ℂ) → ℂ)
        (s' : (Fin d → ℂ) → Cut F.crit C.nodes), ContinuousAt root 0 ∧ s' 0 = s ∧
        ∀ b ∈ ball (0 : Fin d → ℂ) ρ, pieceSource (w b) (s' b) = p ∧
          F.specialValue (w b) (s' b) = root b ∧
          ∀ hw : ‖w b‖ < 1 / 8, F.coverFun f r (w b) hw (F.specialPoint (w b) hw (s' b)) =
            v s b := by
  classical
  have hr : r ≠ 0 := hF.scale_ne_zero
  set fc : Fin F.crit → ℂ := fun j => f (F.center (.inl (.inl j)))
  set fk : Fin C.nodes → ℂ := fun k => f (F.center (.inl (.inr (k, false))))
  set fm : Fin n → ℂ := fun i => f (F.center (.inr i))
  set σ : Fin C.nodes → (Fin d → ℂ) → ℂ :=
    fun k b => (v (.inr (k, false)) b - v (.inr (k, true)) b) / (4 * r)
  set w : (Fin d → ℂ) → Param F.crit C.nodes n := fun b =>
    (fun j => (v (.inl j) b - fc j) / r ^ 2,
      fun k => (((v (.inr (k, false)) b + v (.inr (k, true)) b) / 2 - fk k) / r, σ k b ^ 2),
      fun i => (u i b - fm i) / r)
  have hdiv : ∀ {φ : (Fin d → ℂ) → ℂ} (c : ℂ), DifferentiableOn ℂ φ U →
      DifferentiableOn ℂ (fun b => φ b / c) U := fun c hφ => by
    simp only [div_eq_mul_inv]
    exact hφ.mul_const c⁻¹
  have hσd : ∀ k, DifferentiableOn ℂ (σ k) U := fun k => hdiv _ ((hv _).sub (hv _))
  have hwd : DifferentiableOn ℂ w U := by
    refine DifferentiableOn.prodMk (differentiableOn_pi.2 fun j => ?_) (DifferentiableOn.prodMk
      (differentiableOn_pi.2 fun k => ?_) (differentiableOn_pi.2 fun i => ?_))
    · exact hdiv _ ((hv _).sub_const _)
    · exact (hdiv _ ((hdiv _ ((hv _).add (hv _))).sub_const _)).prodMk ((hσd k).pow 2)
    · exact hdiv _ ((hu _).sub_const _)
  -- at the centre
  have hsrc : ∀ k c, pieceSource w₁ (.inr (k, c) : Cut F.crit C.nodes) = .inr (k, false) :=
    fun k c => by simp [pieceSource, ht k]
  have hval : ∀ k c, v (.inr (k, c)) 0 =
      fk k + r * (2 * F.specialValue w₁ (.inr (k, c)) + (w₁.2.1 k).1) := fun k c => by
    set z := F.specialValue w₁ (.inr (k, c))
    have hz : z ^ 2 = (w₁.2.1 k).2 := F.specialValue_inr w₁ k c
    have hz0 : z ≠ 0 := fun h => ht k (by rw [← hz, h]; simp)
    rw [hv0, hF.coverFun_specialPoint hw₁, hsrc]
    simp only [pieceFun, fk]
    rw [← hz, sq, mul_div_assoc, div_self hz0, mul_one]
    ring
  have hσ0 : ∀ k, σ k 0 = F.specialValue w₁ (.inr (k, false)) := fun k => by
    simp only [σ, hval, show (true : Bool) = !false from rfl, specialValue_not]
    field_simp
    ring
  have hw0 : w 0 = w₁ := by
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun k => Prod.ext ?_ ?_)
      (funext fun i => ?_))
    · show (v (.inl j) 0 - fc j) / r ^ 2 = _
      rw [hv0, hF.coverFun_specialPoint hw₁]
      simp only [pieceSource, pieceFun, specialValue, fc]
      field_simp
      ring
    · show ((v (.inr (k, false)) 0 + v (.inr (k, true)) 0) / 2 - fk k) / r = _
      simp only [hval, show (true : Bool) = !false from rfl, specialValue_not]
      field_simp
      ring
    · show σ k 0 ^ 2 = _
      rw [hσ0, F.specialValue_inr]
    · show (u i 0 - fm i) / r = _
      rw [hu0, markPoint, coverFun_ofCore,
        hF.mark_eq i _ ((Param.norm_mark_lt hw₁ i).le.trans (by norm_num))]
      simp only [fm]
      field_simp
      ring
  have hcont : ContinuousAt w 0 := hwd.continuousOn.continuousAt hU
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (Filter.inter_mem
    (hcont.preimage_mem_nhds (isOpen_lt continuous_norm continuous_const |>.mem_nhds
      (show w 0 ∈ {x | ‖x‖ < (1 / 8 : ℝ)} by rw [hw0]; exact hw₁)))
    (eventually_all.2 fun k => (ContinuousAt.comp (g := fun x : Param F.crit C.nodes n =>
      (x.2.1 k).2) (f := w) (by fun_prop) hcont).eventually_ne
        (show ((w 0).2.1 k).2 ≠ 0 by rw [hw0]; exact ht k))))
  set ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  have hsub : ball (0 : Fin d → ℂ) ρ ⊆ ball 0 ρ₀ := ball_subset_ball (min_le_left _ _)
  have hwd' : DifferentiableOn ℂ w (ball 0 ρ) := hwd.mono fun b hb => (hball (hsub hb)).1
  have hnorm : ∀ b ∈ ball (0 : Fin d → ℂ) ρ, ‖w b‖ < 1 / 8 := fun b hb => (hball (hsub hb)).2.1
  have hne : ∀ b ∈ ball (0 : Fin d → ℂ) ρ, ∀ k, ((w b).2.1 k).2 ≠ 0 := fun b hb k =>
    (hball (hsub hb)).2.2 k
  have hscale : MapsTo (fun b : Fin d → ℂ => (ρ : ℂ) • b) (ball 0 1) (ball 0 ρ) := fun b hb => by
    rw [mem_ball_zero_iff] at hb ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_lt_of_lt_one_right hρ hb
  refine ⟨w, ρ, ⟨hρ, min_le_right _ _⟩, fun b hb => (hball (hsub hb)).1, hwd', hw0,
    ⟨analyticOnNhd_of_differentiableOn isOpen_ball
      (hwd'.comp (differentiableOn_id.const_smul (ρ : ℂ)) hscale),
      fun b hb => hnorm _ (hscale hb), fun b hb => hne _ (hscale hb)⟩,
    fun b hb hw j => ?_, fun s => ?_⟩
  · rw [markPoint, coverFun_ofCore, hF.mark_eq j _
      ((Param.norm_mark_lt hw j).le.trans (by norm_num))]
    show f (F.center (.inr j)) + r * ((u j b - fm j) / r) = _
    simp only [fm]
    field_simp
    ring
  rcases s with j | ⟨k, c⟩
  · refine ⟨.inl j, fun _ => 0, fun _ => .inl j, continuousAt_const, rfl,
      fun b hb => ⟨rfl, rfl, fun hw => ?_⟩⟩
    rw [hF.coverFun_specialPoint hw]
    show f (F.center (.inl (.inl j))) + r ^ 2 * ((0 : ℂ) ^ 2 + (v (.inl j) b - fc j) / r ^ 2) = _
    simp only [fc]
    field_simp
    ring
  · set root : (Fin d → ℂ) → ℂ := fun b => if c then -σ k b else σ k b
    have hsq : ∀ b, root b ^ 2 = ((w b).2.1 k).2 := fun b => by
      cases c <;> simp [root, w]
    set s' : (Fin d → ℂ) → Cut F.crit C.nodes := fun b =>
      if F.specialValue (w b) (.inr (k, c)) = root b then .inr (k, c) else .inr (k, !c)
    have hroot : ContinuousAt root 0 := by
      have hσ : ContinuousAt (σ k) 0 := (hσd k).continuousOn.continuousAt hU
      cases c
      · simpa [root] using hσ
      · simpa [root] using hσ.fun_neg
    have hs' : ∀ b, F.specialValue (w b) (s' b) = root b := fun b => by
      simp only [s']
      split_ifs with h
      · exact h
      · rw [specialValue_not]
        exact neg_eq_iff_eq_neg.2 ((sq_eq_sq_iff_eq_or_eq_neg.1
          ((F.specialValue_inr (w b) k c).trans (hsq b).symm)).resolve_left h)
    have hsrc' : ∀ b ∈ ball (0 : Fin d → ℂ) ρ,
        pieceSource (w b) (s' b) = (.inr (k, false) : Cut F.crit C.nodes) := fun b hb => by
      simp only [s']
      split_ifs <;> simp [pieceSource, hne b hb k]
    refine ⟨.inr (k, false), root, s', hroot, ?_, fun b hb => ⟨hsrc' b hb, hs' b, fun hw => ?_⟩⟩
    · simp only [s']
      rw [if_pos]
      cases c <;> simp only [root, hw0, hσ0, if_true, Bool.false_eq_true, if_false]
      rw [show (true : Bool) = !false from rfl, specialValue_not]
    · rw [hF.coverFun_specialPoint hw, hsrc' b hb, hs' b]
      simp only [pieceFun]
      have h0 : root b ≠ 0 := fun h => hne b hb k (by rw [← hsq, h]; simp)
      rw [← hsq b, sq, mul_div_assoc, div_self h0, mul_one]
      show f (F.center (.inl (.inr (k, false)))) + r * (root b + root b +
        ((v (.inr (k, false)) b + v (.inr (k, true)) b) / 2 - fk k) / r) = _
      cases c <;> simp only [root, σ, fk, if_true, Bool.false_eq_true, if_false] <;>
        field_simp <;> ring

end StableMappingClass.Moduli.CoverDiscs
