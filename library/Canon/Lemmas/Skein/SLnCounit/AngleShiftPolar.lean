/-
Pictures of legs in polar coordinates.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftDeform

/-!
# Pictures in polar coordinates

Curves given by increasing distances from the vertex and by angles form a good picture when the
angles at equal distances increase with the legs within one turn.  The legs of a spider form such
a picture, and the resolved drawing is the drawing bent by it.

## Main definitions

* `Skein.SLnCounit.polarPoint`: the point with a distance and an angle.
* `Skein.SLnCounit.spiderPicture`: the picture of a spider.

## Main results

* `Skein.SLnCounit.isGood_of_polar`: the criterion.
* `Skein.SLnCounit.bentVal_spiderPicture`: the resolved drawing is bent by the spider's picture.
-/

open CategoryTheory MonoidalCategory Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The point at the distance `R` with the angle `T`. -/
def polarPoint (R T : ℝ) : ℝ × ℝ :=
  (R * cos T, R * sin T)

/-- Its distance. -/
theorem sq_add_sq_polarPoint (R T : ℝ) :
    (polarPoint R T).1 ^ 2 + (polarPoint R T).2 ^ 2 = R ^ 2 := by
  simp only [polarPoint]
  linear_combination R ^ 2 * sin_sq_add_cos_sq T

/-- Its coordinates are bounded by the distance. -/
theorem norm_polarPoint_le {R : ℝ} (hR : 0 ≤ R) (T : ℝ) : ‖polarPoint R T‖ ≤ R := by
  rw [polarPoint, Prod.norm_def, norm_eq_abs, norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hR]
  exact max_le (mul_le_of_le_one_right hR (abs_cos_le_one T))
    (mul_le_of_le_one_right hR (abs_sin_le_one T))

/-- The point at a positive distance determines the angle up to full turns. -/
theorem eq_of_polarPoint_eq {R R' T T' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (h : polarPoint R T = polarPoint R' T') :
    R = R' ∧ ∃ k : ℤ, T - T' = 2 * π * k := by
  have e := sq_add_sq_polarPoint R T
  rw [h, sq_add_sq_polarPoint] at e
  obtain rfl : R = R' := ((pow_left_inj₀ hR'.le hR.le two_ne_zero).1 e).symm
  refine ⟨rfl, Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj ?_ ?_)⟩
  · exact mul_left_cancel₀ hR.ne' (congrArg Prod.fst h)
  · exact mul_left_cancel₀ hR.ne' (congrArg Prod.snd h)

/-- Angles in one open turn are different. -/
theorem ne_of_mem_turn {T T' : ℝ} (h1 : T < T') (h2 : T' < T + 2 * π) (k : ℤ) :
    T - T' ≠ 2 * π * k := by
  intro e
  have hk0 : (k : ℝ) < 0 := by
    by_contra hk
    nlinarith [pi_pos]
  have hk1 : (-1 : ℝ) < k := by
    by_contra hk
    nlinarith [pi_pos]
  have a : k < 0 := by exact_mod_cast hk0
  have b : (-1 : ℤ) < k := by exact_mod_cast hk1
  omega

/-- The derivative of a moving polar point. -/
theorem hasDerivAt_polarPoint {R T : ℝ → ℝ} {R' T' s : ℝ} (hR : HasDerivAt R R' s)
    (hT : HasDerivAt T T' s) :
    HasDerivAt (fun s => polarPoint (R s) (T s))
      (R' * cos (T s) - R s * sin (T s) * T', R' * sin (T s) + R s * cos (T s) * T') s :=
  HasDerivAt.congr_deriv ((hR.mul hT.cos).prodMk (hR.mul hT.sin))
    (Prod.ext (by simp only; ring) (by simp only; ring))

variable {n : ℕ}

/-- **A criterion for good pictures in polar coordinates**, with legs that may turn back. -/
theorem isGood_of_polar_of_injective {P : LegPicture n} {θ : Fin n → ℝ} {R T : Fin n → ℝ → ℝ}
    (hw : 0 < P.width) (hh : 0 < P.height) (hplace : ∀ k, P.place k ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono P.place) (hstart : ∀ k, |P.start k| ≤ 4)
    (hcurve : ∀ k s, P.curve k s = polarPoint (R k s) (T k s))
    (hsmooth : ∀ k, ContDiff ℝ ∞ (R k) ∧ ContDiff ℝ ∞ (T k))
    (hfirst : ∀ k, P.curve k (P.start k) = P.box (P.place k, 0))
    (hdown : ∀ k, (deriv (P.curve k) (P.start k)).2 < 0)
    (hfar : ∀ k s, 5 ≤ s → R k s = s ∧ ∃ m : ℤ, T k s = θ k + 2 * π * m)
    (hpos : ∀ k s, P.start k ≤ s → 0 < R k s ∧ (deriv (R k) s ≠ 0 ∨ deriv (T k) s ≠ 0))
    (hself : ∀ k s t, P.start k ≤ s → P.start k ≤ t → P.curve k s = P.curve k t → s = t)
    (horder : ∀ k l s t, k < l → P.start k ≤ s → P.start l ≤ t → R k s = R l t →
      T k s < T l t ∧ T l t < T k s + 2 * π)
    (hoff : ∀ k s q, P.start k ≤ s → q ∈ unitSquare → P.curve k s = P.box q → s = P.start k)
    (hbound : ∀ k, ∀ s ∈ Icc (P.start k) 5, R k s ≤ 5)
    (hbox : ∀ q ∈ unitSquare, ‖P.box q‖ ≤ 5) : P.IsGood θ := by
  refine
    { width_pos := hw
      height_pos := hh
      place_mem := hplace
      place_strictMono := hmono
      start_le := hstart
      curve_contDiff := fun k => ?_
      curve_start := hfirst
      descends := hdown
      ray := fun k s hs => ?_
      regular := fun k s hs h0 => ?_
      disjoint := fun k l s t hs ht e => ?_
      off_box := hoff
      curve_bound := fun k s hs => ?_
      box_bound := hbox }
  · rw [show P.curve k = fun s => polarPoint (R k s) (T k s) from funext (hcurve k)]
    exact ((hsmooth k).1.mul (hsmooth k).2.cos).prodMk ((hsmooth k).1.mul (hsmooth k).2.sin)
  · obtain ⟨e1, m, e2⟩ := hfar k s hs
    rw [hcurve, e1, e2, polarPoint]
    simp [mul_comm (2 * π) (m : ℝ), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · rw [show P.curve k = fun s => polarPoint (R k s) (T k s) from funext (hcurve k),
      (hasDerivAt_polarPoint ((hsmooth k).1.differentiable (by simp) s).hasDerivAt
        ((hsmooth k).2.differentiable (by simp) s).hasDerivAt).deriv] at h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    obtain ⟨hR, hne⟩ := hpos k s hs
    have e : deriv (R k) s * (sin (T k s) ^ 2 + cos (T k s) ^ 2) = 0 := by
      linear_combination cos (T k s) * h1 + sin (T k s) * h2
    have e' : R k s * deriv (T k) s * (sin (T k s) ^ 2 + cos (T k s) ^ 2) = 0 := by
      linear_combination cos (T k s) * h2 - sin (T k s) * h1
    rw [sin_sq_add_cos_sq, mul_one] at e e'
    exact hne.elim (· e) (· ((mul_eq_zero.1 e').resolve_left hR.ne'))
  · rcases eq_or_ne k l with rfl | hne
    · exact ⟨rfl, hself k s t hs ht e⟩
    rw [hcurve, hcurve] at e
    obtain ⟨hR, m, hm⟩ := eq_of_polarPoint_eq (hpos k s hs).1 (hpos l t ht).1 e
    rcases lt_or_gt_of_ne hne with hkl | hkl
    · obtain ⟨h1, h2⟩ := horder k l s t hkl hs ht hR
      exact absurd hm (ne_of_mem_turn h1 h2 m)
    · obtain ⟨h1, h2⟩ := horder l k t s hkl ht hs hR.symm
      refine absurd ?_ (ne_of_mem_turn h1 h2 (-m))
      push_cast
      linarith
  · rw [hcurve]
    exact (norm_polarPoint_le (hpos k s hs.1).1.le _).trans (hbound k s hs)

/-- **A criterion for good pictures in polar coordinates**, with increasing distances. -/
theorem isGood_of_polar {P : LegPicture n} {θ : Fin n → ℝ} {R T : Fin n → ℝ → ℝ}
    (hw : 0 < P.width) (hh : 0 < P.height) (hplace : ∀ k, P.place k ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono P.place) (hstart : ∀ k, |P.start k| ≤ 4)
    (hcurve : ∀ k s, P.curve k s = polarPoint (R k s) (T k s))
    (hsmooth : ∀ k, ContDiff ℝ ∞ (R k) ∧ ContDiff ℝ ∞ (T k))
    (hfirst : ∀ k, P.curve k (P.start k) = P.box (P.place k, 0))
    (hdown : ∀ k, (deriv (P.curve k) (P.start k)).2 < 0)
    (hfar : ∀ k s, 5 ≤ s → R k s = s ∧ ∃ m : ℤ, T k s = θ k + 2 * π * m)
    (hpos : ∀ k s, P.start k ≤ s → 0 < R k s ∧ 0 < deriv (R k) s)
    (horder : ∀ k l s t, k < l → P.start k ≤ s → P.start l ≤ t → R k s = R l t →
      T k s < T l t ∧ T l t < T k s + 2 * π)
    (hoff : ∀ k s q, P.start k ≤ s → q ∈ unitSquare → P.curve k s = P.box q → s = P.start k)
    (hbox : ∀ q ∈ unitSquare, ‖P.box q‖ ≤ 5) : P.IsGood θ := by
  have hinc : ∀ k, StrictMonoOn (R k) (Ici (P.start k)) := fun k =>
    strictMonoOn_of_deriv_pos (convex_Ici _) (hsmooth k).1.continuous.continuousOn
      fun s hs => (hpos k s (interior_subset hs)).2
  refine isGood_of_polar_of_injective hw hh hplace hmono hstart hcurve hsmooth hfirst hdown hfar
    (fun k s hs => ⟨(hpos k s hs).1, .inl (hpos k s hs).2.ne'⟩) (fun k s t hs ht e => ?_) horder
    hoff (fun k s hs => ?_) hbox
  · rw [hcurve, hcurve] at e
    exact (hinc k).injOn hs ht (eq_of_polarPoint_eq (hpos k s hs).1 (hpos k t ht).1 e).1
  · exact ((hinc k).monotoneOn hs.1 (mem_Ici.2 (hs.1.trans hs.2)) hs.2).trans
      (hfar k 5 le_rfl).1.le

/-- The picture of a spider for the directions `θ`. -/
def spiderPicture (θ : Fin n → ℝ) : LegPicture n where
  corner := (-1 / 2, -2)
  width := 1
  height := 1
  place k := spiderSlope n k + 1 / 2
  start k := spiderArm (spiderSlope n k)
  curve k s := polarPoint s (spiderTurn 1 (spiderSlope n k) (θ k) s)

variable {R : Type u} [CommRing R] [NeZero n] (v : Rˣ) {N : Net n}

/-- **The resolved drawing is bent by the picture of a spider.** -/
theorem bentVal_spiderPicture {D : Drawing N} {C : Choice N} {η δ : ℝ} {c : Fin N.vertices}
    {r : Fin N.vertices → ℝ} (h : BentFits D C η c δ r) :
    bentVal v D C η c (spiderPicture (C.legDirection c)) 0 = shapeVal v D C η := by
  have hη := h.fits.pos
  have hpiece : ∀ x, N.attach x = .inr c → ∀ u,
      bentPiece D C η c (spiderPicture (C.legDirection c)) 0 x u = endPiece D C η x u := by
    intro x hx u
    rw [bentPiece_of_attach hx, h.fits.endPiece_vertex hx]
    congr 1
    have hT : ∀ a, legTime η (legSpeed D C c x) a u * η ^ 2 =
        η ^ 2 * a * (1 - smoothStep 0 η u) + legSpeed D C c x * u := fun a => by
      rw [legTime]
      field_simp
    simp only [LegPicture.leg, spiderPicture, polarPoint, spiderPoint, spiderRadius, legRise,
      Choice.legDirection, Choice.slope, Equiv.apply_symm_apply, spiderTurn, ← hT]
    have e : ∀ τ : ℝ, τ * η ^ 2 / η ^ 2 = τ := fun τ => by field_simp
    simp only [e, one_pow, div_one]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hedge : ∀ j, bentEdge D C η c (spiderPicture (C.legDirection c)) 0 j =
      resolvedEdge D C η j := fun j => funext fun s => by
    unfold bentEdge
    split_ifs with h1 h2
    · rw [hpiece _ h1.1, resolvedEdge, if_pos h1.2]
    · rw [hpiece _ h2.1, resolvedEdge, if_neg, if_pos h2.2]
      intro h3
      linarith [h.fits.margin, h.fits.margin_le, h2.2]
    · rfl
  have hplaque : bentPlaque D C η c (spiderPicture (C.legDirection c)) =
      resolvedPlaque D C η := funext fun c' => funext fun q => by
    unfold bentPlaque
    split_ifs with hc
    · subst hc
      simp only [spiderPicture, LegPicture.box, resolvedPlaque]
      congr 1
      refine Prod.ext (by ring) (Prod.ext (by ring) rfl)
    · rfl
  obtain ⟨T, hT⟩ := h.fits.exists_diagram v
  have hT' : T.shape = bentShape v D C η c (spiderPicture (C.legDirection c)) 0 := by
    rw [hT, resolvedShape, bentShape, hplaque]
    simp only [hedge]
  rw [bentVal_eq v hT', shapeVal_eq v hT]

end Skein.SLnCounit

end
