import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.HandleCorner
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusGenerators
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleCircle

/-!
# The sign of the punctured torus of the first handle

A punctured torus in the standard surface whose circles through the base point are the curve
across the first hole and, backwards, the middle circle about it has, there, the sign of the
crossing charts of all handles.

## Main results

* `Canon.CassonHeegaard.isPositiveAt_torusChart_iff`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon.CassonHeegaard

open StandardSurface HandlebodyProfile RegularFunction

/-- A torus carried to the curve across the first hole and the circle about it has the sign of
every crossing chart. -/
theorem isPositiveAt_torusChart_iff {g : ℕ} (hg : 0 < g) {ι : Circle × Circle → Surface g}
    (hι : IsOpenEmbedding fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z) {t u : ℝ}
    (h0 : arcCurve g true hg t = rangeCurve g zero_lt_one hg u)
    (ha : ∀ x : ℝ, ι (Circle.exp (Real.pi + 2 * Real.pi * x), Circle.exp Real.pi) =
      arcCurve g true hg (x + t))
    (hb : ∀ x : ℝ, ι (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * x)) =
      rangeCurve g zero_lt_one hg (-x + u))
    (o : SurfaceOrientation (Surface g)) {k : ℕ} (hk : k < g) :
    o.IsPositiveAt (ι ∘ torusChart) 0 ↔ o.IsPositiveAt (crossingChart g k (5 / 4)) 0 := by
  have h32 : (3 / 2 : ℝ) ∈ Icc (5 / 4 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
  refine Iff.trans ?_ (isPositiveAt_crossingChart_iff o (k := 0) hg hk h32 ⟨le_rfl, by norm_num⟩)
  set A := arcCurve g true hg
  set R := rangeCurve g zero_lt_one hg
  -- the meeting point is the top of the circle
  obtain ⟨hx, hy⟩ := arcCurve_coord (s := true) hg (p := A t) ⟨t, rfl⟩
  have hRc : incl (R u) 0 = 3 - 3 / 2 * Real.cos (2 * Real.pi * u) ∧
      incl (R u) 1 = -(3 / 2 * Real.sin (2 * Real.pi * u)) ∧ 0 < incl (R u) 2 := by
    simp [R, incl_rangeCurve, rangePoint, profile_rangePlane_pos zero_lt_one hg]
    simp [rangePlane, middleRadius_zero_one.1, middleRadius_zero_one.2]
  rw [h0, holeAbscissa_zero, hRc.1] at hx
  rw [h0, hRc.2.1] at hy
  simp [StandardSurface.sign] at hy
  have hcu : Real.cos (2 * Real.pi * u) = 0 := by linarith
  have hsu : Real.sin (2 * Real.pi * u) = -1 := by
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    rw [hcu] at h1
    have : (Real.sin (2 * Real.pi * u) - 1) * (Real.sin (2 * Real.pi * u) + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 this with e | e <;> linarith
  set t' := Int.fract t with ht'
  have hA : ∀ x, A (x + t) = A (t' + x) := fun x => by
    show A.toFun (x + t) = A.toFun (t' + x)
    rw [show x + t = t' + x + (⌊t⌋ : ℤ) * (1 : ℝ) by simp only [t', ← Int.self_sub_floor]; ring]
    exact A.periodic.int_mul _ _
  have hyt : (arcPlane g 0 (t', 0)).2 = 3 / 2 := by
    have e : incl (A t') 1 = 3 / 2 := by
      rw [show A t' = A (0 + t) by rw [hA 0, add_zero], zero_add, h0, hRc.2.1, hsu]
      ring
    simpa [A, arcCurve, incl_arcBand hg, arcPoint, StandardSurface.sign] using e
  have htI : t' ∈ Ioo (0 : ℝ) (1 / 2) := by
    have e : 0 < incl (A t') 2 := by
      rw [show A t' = A (0 + t) by rw [hA 0, add_zero], zero_add, h0]
      exact hRc.2.2
    simp [A, arcCurve, incl_arcBand hg, arcPoint] at e
    obtain ⟨-, -, hrad, -⟩ := arcPlane_mem hg (t', 0)
    have hsin : 0 < Real.sin (2 * Real.pi * t') := lt_of_not_ge fun h => by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hrad.le h)
        (Real.sqrt_nonneg (arcStretch g 0 (arcPlane g 0 (t', 0))))]
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg t) fun h => ?_, lt_of_not_ge fun h => ?_⟩
    · rw [← h, mul_zero, Real.sin_zero] at hsin
      exact lt_irrefl _ hsin
    · exact hsin.not_ge (sin_turn_nonpos ⟨h, (Int.fract_lt_one t).le⟩)
  have hη : ∀ x, R (-x + u) = handleCircle g 0 (3 / 2) x := fun x => by
    have hz : 0 ≤ StandardSurface.sign true * incl (R (-x + u)) 2 := by
      simp [R, incl_rangeCurve, rangePoint, StandardSurface.sign, Real.sqrt_nonneg]
    rw [← lift_plane hz]
    have e : 2 * Real.pi * (-x + u) = 2 * Real.pi * u - 2 * Real.pi * x := by ring
    show lift g true _ = lift g true (_, _)
    congr 1
    simp [StandardSurface.plane, R, incl_rangeCurve, rangePoint, rangePlane,
      middleRadius_zero_one.1, middleRadius_zero_one.2, holeAbscissa, e, Real.cos_sub,
      Real.sin_sub, hcu, hsu]
  refine o.isPositiveAt_iff_of_axes (isOpenEmbedding_comp_torusChart hι)
    (isOpenEmbedding_crossingChart hg h32) ?_ ?_ ?_
  · have hct : torusChart 0 = (Circle.exp (Real.pi + 2 * Real.pi * 0), Circle.exp Real.pi) := by
      simp [torusChart]
    rw [Function.comp_apply, hct, ha, hA, add_zero]
    show A t' = _
    rw [show A t' = A (0 + t) by rw [hA 0, add_zero], zero_add, h0, ← zero_add u, ← neg_zero, hη]
    rw [crossingChart, crossingPlane_zero (by norm_num)]
    simp [handleCircle]
  all_goals
    have hscale : Tendsto (fun s : ℝ => Real.arctan s / (2 * Real.pi)) (𝓝 0) (𝓝 0) :=
      (Real.continuous_arctan.div_const _).tendsto' 0 0 (by simp)
    have hsame : ∀ {s r : ℝ}, 0 < r * (Real.arctan s / (2 * Real.pi)) → 0 < r * s := by
      intro s r h
      rw [← mul_div_assoc] at h
      have h' := (div_pos_iff_of_pos_right Real.two_pi_pos).1 h
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_pos h1 (Real.arctan_pos.1 h2)
      · exact mul_pos_of_neg_of_neg h1 (Real.arctan_lt_zero.1 h2)
  · filter_upwards [hscale.eventually (eventually_arcCurve_eq hg (by norm_num) htI hyt)]
      with s hs hne
    obtain ⟨r, hr, e⟩ := hs (div_ne_zero (Real.arctan_eq_zero_iff.not.2 hne) Real.two_pi_pos.ne')
    refine ⟨r, hsame hr, ?_⟩
    rw [← e, ← hA, ← ha]
    simp [torusChart, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · filter_upwards [hscale.eventually (eventually_handleCircle_eq g 0 (r := 3 / 2) (by norm_num))]
      with s hs hne
    obtain ⟨r, hr, e⟩ := hs (div_ne_zero (Real.arctan_eq_zero_iff.not.2 hne) Real.two_pi_pos.ne')
    refine ⟨r, hsame hr, ?_⟩
    rw [← e, ← hη, ← hb]
    simp [torusChart, mul_div_cancel₀ _ Real.two_pi_pos.ne']

end Canon.CassonHeegaard

end
