/-
The band with the full kinks has an immersed shadow along its cores.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Window
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Knot.StandardCurves

/-!
# The kinked band is a blackboard band

Let `Ξ` put kinks into the windows of a family of bands `b` which realises a marked diagram on
the base surface of an `I`-bundle.  The framing of the band `Ξ 1 ∘ b` with the full kinks is the
horizontal normal of its core, so the shadow of this band on the surface is immersed at the
points of the cores.  This is what is needed to cut thin bands out of it whose shadows are
immersed everywhere.

In a window the shadow is read in the chart of the base: it is the plane strip
`(t, r) ↦ γ(t) + r τ ν(t)` about the kink `γ`, where `ν` is the velocity `γ'` turned by a right
angle, and its Jacobian determinant at `r = 0` is `τ |γ'|²`.  The chart of the base is a
homeomorphism only; its inverse is an immersion of the plane because the zero section gives it a
smooth left inverse.

## Main results

* `Skein.Fibred.IsFibreChart.injective_mfderiv_symm`: the inverse of the base chart of a fibre
  chart of a smooth map with a smooth section is an immersion.
* `Skein.FramedKink.deriv_kinkX_ne_zero_or_deriv_bump_ne_zero`: the kink is immersed.
* `Skein.FramedKink.injective_fderiv_add_smul`: a strip about a plane curve is immersed at the
  points of the curve where the velocity and the direction of the strip are independent.
* `Skein.FramedKink.IsKinkFamily.injective_mfderiv_proj`: the shadow of the band with the full
  kinks is immersed at the points of its cores.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {p : M → F} {s : F → M} [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The inverse of the base chart of a fibre chart of a smooth map to a surface with a smooth
section, both preserving interior points, is an immersion of the plane: the vertical projection
of the fibre chart read along the section is a smooth left inverse. -/
theorem IsFibreChart.injective_mfderiv_symm (h : IsFibreChart o p e ψ)
    (hps : IsSectioned I J p s) (hE' : Module.finrank ℝ E' = 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm v) := by
  have hsrc : ∀ v, e.symm v ∈ e.source := fun v =>
    e.map_target (by rw [h.target_eq]; exact mem_univ _)
  have hr : ∀ y ∈ e.source, s y ∈ range ψ := fun y hy =>
    h.mem_range (s y) (hps.isInteriorPoint_section (h.isInteriorPoint_of_mem_source hps hy))
      (by rw [hps.proj_section]; exact hy)
  have hg : ∀ v, (fun y => Reidemeister.shadowL (fibreInv ψ (s y))) (e.symm v) = v := by
    intro v
    show Reidemeister.shadowL (fibreInv ψ (s (e.symm v))) = v
    rw [← h.chart_proj_fibreInv (hr _ (hsrc v)), hps.proj_section,
      e.right_inv (by rw [h.target_eq]; exact mem_univ _)]
  have hfin : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by rw [hE']; norm_num)
  have hd : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y => Reidemeister.shadowL (fibreInv ψ (s y))) (e.symm v) := by
    have h2 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun y => fibreInv ψ (s y))
        (e.symm v) :=
      (h.contMDiffAt_fibreInv (hr _ (hsrc v))).comp _ hps.contMDiff_section.contMDiffAt
    exact (Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp _ h2).mdifferentiableAt
      (by simp)
  exact (bijective_mfderiv_of_leftInverse (by rw [hE']; simp)
    ((h.contMDiff_symm hps.contMDiff_proj).mdifferentiableAt (by simp)) hd hg).1

end Skein.Fibred

namespace Skein.FramedKink

open Diagram Diagram.MarkedDiagram

/-! ### The plane strip about the kink -/

/-- The derivative of the bump is differentiable. -/
theorem differentiable_deriv_bump : Differentiable ℝ (deriv bump) :=
  (contDiff_infty_iff_deriv.1 contDiff_bump).2.differentiable (by simp)

/-- The derivative of the first coordinate of the kink is differentiable. -/
theorem differentiable_deriv_kinkX : Differentiable ℝ (deriv kinkX) :=
  (contDiff_infty_iff_deriv.1 contDiff_kinkX).2.differentiable (by simp)

/-- **The kink is immersed.**  Where the derivative of the bump vanishes, the derivative of the
first coordinate of the kink does not. -/
theorem deriv_kinkX_ne_zero_or_deriv_bump_ne_zero (t : ℝ) :
    deriv kinkX t ≠ 0 ∨ deriv bump t ≠ 0 := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · by_cases h1 : -1 < t
    · exact Or.inr (deriv_bump_pos h1 h).ne'
    · have ht : 1 ≤ |t| := by rw [abs_of_neg h]; linarith
      left
      rw [deriv_kinkX, bump_of_one_le_abs ht, deriv_bump_of_one_le_abs ht]
      norm_num
  · left
    rw [deriv_kinkX, bump_zero, deriv_bump_zero]
    norm_num
  · by_cases h1 : t < 1
    · exact Or.inr (deriv_bump_neg h h1).ne
    · have ht : 1 ≤ |t| := by rw [abs_of_pos h]; linarith
      left
      rw [deriv_kinkX, bump_of_one_le_abs ht, deriv_bump_of_one_le_abs ht]
      norm_num

/-- A strip about a plane curve, `(s, v) ↦ A s + v • B s`, is immersed at the points `(u, 0)` of
the curve at which the velocity of the curve and the vector `B u` are linearly independent. -/
theorem injective_fderiv_add_smul {A B : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A' : EuclideanSpace ℝ (Fin 2)} {u : ℝ} (hA : HasDerivAt A A' u)
    (hB : DifferentiableAt ℝ B u) (hdet : A' 0 * B u 1 - A' 1 * B u 0 ≠ 0) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => A q.1 + q.2 • B q.1) (u, 0) ∧
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => A q.1 + q.2 • B q.1) (u, 0)) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => A q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A') (u, 0) := by
    have h := hA.hasFDerivAt.comp (u, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := (u, (0 : ℝ))))
    refine h.congr_fderiv ?_
    ext q <;> simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 • B q.1)
      ((0 : ℝ) • (fderiv ℝ B u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (B u)) (u, 0) := by
    have hB' : HasFDerivAt (fun q : ℝ × ℝ => B q.1)
        ((fderiv ℝ B u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (u, 0) :=
      hB.hasFDerivAt.comp (u, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := (u, (0 : ℝ))))
    exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, (0 : ℝ)))).smul hB'
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => A q.1 + q.2 • B q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A' +
        ((0 : ℝ) • (fderiv ℝ B u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (B u))) (u, 0) := h1.add h2
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv, injective_iff_map_eq_zero]
  intro q hq
  have e0 : q.1 * A' 0 + q.2 * B u 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hq
    simpa using this
  have e1 : q.1 * A' 1 + q.2 * B u 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hq
    simpa using this
  have d1 : q.1 * (A' 0 * B u 1 - A' 1 * B u 0) = 0 := by
    linear_combination B u 1 * e0 - B u 0 * e1
  have d2 : q.2 * (A' 0 * B u 1 - A' 1 * B u 0) = 0 := by
    linear_combination A' 0 * e1 - A' 1 * e0
  exact Prod.ext ((mul_eq_zero.1 d1).resolve_right hdet) ((mul_eq_zero.1 d2).resolve_right hdet)

/-- The first two coordinates of the band with a full kink of sign `h ≠ 0`, read with the
parameters `t = (s - c) / a` and `r = e v / a`, form a plane strip which is immersed at the
points `(u, 0)` of its core: the Jacobian determinant there is `τ e / a²` times the square of the
speed of the kink. -/
theorem injective_fderiv_kinkBand_shadow {h τ e a : ℝ} (hh : h ≠ 0) (hτ : τ ≠ 0) (he : e ≠ 0)
    (ha : a ≠ 0) (c u : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => (!₂[kinkBand h 1 τ ((q.1 - c) / a) (e * q.2 / a) 0,
        kinkBand h 1 τ ((q.1 - c) / a) (e * q.2 / a) 1] : EuclideanSpace ℝ (Fin 2))) (u, 0) ∧
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ =>
        (!₂[kinkBand h 1 τ ((q.1 - c) / a) (e * q.2 / a) 0,
          kinkBand h 1 τ ((q.1 - c) / a) (e * q.2 / a) 1] : EuclideanSpace ℝ (Fin 2))) (u, 0)) := by
  set A : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => !₂[kinkX ((s - c) / a), h * bump ((s - c) / a)]
    with hAdef
  set B : ℝ → EuclideanSpace ℝ (Fin 2) := fun s =>
    !₂[-(τ * e / a) * h * deriv bump ((s - c) / a), τ * e / a * deriv kinkX ((s - c) / a)]
    with hBdef
  have hfun : (fun q : ℝ × ℝ => (!₂[kinkBand h 1 τ ((q.1 - c) / a) (e * q.2 / a) 0,
      kinkBand h 1 τ ((q.1 - c) / a) (e * q.2 / a) 1] : EuclideanSpace ℝ (Fin 2))) =
      fun q : ℝ × ℝ => A q.1 + q.2 • B q.1 := by
    funext q
    ext j
    fin_cases j
    · simp [hAdef, hBdef, kinkBand, kinkX]
      ring
    · simp [hAdef, hBdef, kinkBand, deriv_kinkX]
      ring
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ => (s - c) / a) (1 / a) u :=
    ((hasDerivAt_id u).sub_const c).div_const a
  have hA : HasDerivAt A !₂[deriv kinkX ((u - c) / a) * (1 / a),
      h * (deriv bump ((u - c) / a) * (1 / a))] u := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro j
    fin_cases j
    · exact (contDiff_kinkX.differentiable (by simp) _).hasDerivAt.comp u hlin
    · exact ((differentiable_bump _).hasDerivAt.comp u hlin).const_mul h
  have hB : DifferentiableAt ℝ B u := by
    rw [differentiableAt_euclidean]
    intro j
    fin_cases j
    · exact ((differentiable_deriv_bump _).comp u hlin.differentiableAt).const_mul _
    · exact ((differentiable_deriv_kinkX _).comp u hlin.differentiableAt).const_mul _
  refine injective_fderiv_add_smul hA hB ?_
  have hsq : deriv kinkX ((u - c) / a) ^ 2 + (h * deriv bump ((u - c) / a)) ^ 2 ≠ 0 := by
    rcases deriv_kinkX_ne_zero_or_deriv_bump_ne_zero ((u - c) / a) with h1 | h1
    · have := pow_pos (abs_pos.2 h1) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 (mul_ne_zero hh h1)) 2
      rw [sq_abs] at this
      positivity
  have hval : (!₂[deriv kinkX ((u - c) / a) * (1 / a), h * (deriv bump ((u - c) / a) * (1 / a))] :
        EuclideanSpace ℝ (Fin 2)) 0 * B u 1 -
      (!₂[deriv kinkX ((u - c) / a) * (1 / a), h * (deriv bump ((u - c) / a) * (1 / a))] :
        EuclideanSpace ℝ (Fin 2)) 1 * B u 0 =
      τ * e / a ^ 2 * (deriv kinkX ((u - c) / a) ^ 2 + (h * deriv bump ((u - c) / a)) ^ 2) := by
    simp [hBdef]
    field_simp
  rw [hval]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hτ he) (pow_ne_zero 2 ha)) hsq

/-! ### The shadow of the kinked band -/

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- **The band with the full kinks is a blackboard band along its cores.**  Let `b` realise a
marked diagram on the base of an `I`-bundle with zero section and let `Ξ` put kinks of signs
`±1` into the windows of a system of windows of `b`.  Then the shadow of the band `Ξ 1 ∘ b i` is
immersed at every point of its core.  At a parameter of a window, or of one of its translates by
a multiple of `2π`, the shadow is the immersed plane strip about the kink read in the chart of
the base; at the other parameters the band is `b i` near the core. -/
theorem IsKinkFamily.injective_mfderiv_proj {W : Type*} (hE' : Module.finrank ℝ E' = 2)
    {o : Manifold.Orientation I M} {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D : MarkedDiagram J F n}
    {b : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b) {win : W → Window n M F}
    (hw : IsWindowSystem o p b win) {h : W → ℤ} (hh : ∀ w, h w = 1 ∨ h w = -1)
    {Ξ : ℝ → M → M} (hΞ : IsKinkFamily I b win h Ξ) (i : Fin n) (u : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (Ξ 1 (b i x))) (u, 0)) := by
  by_cases hwin : ∃ w, (win w).comp = i ∧ ∃ m : ℤ,
      |(u - (win w).mid - m * (2 * Real.pi)) / (win w).scale| < 2
  · obtain ⟨w, rfl, m, hm⟩ := hwin
    have ha := hw.scale_pos w
    obtain ⟨e, he, hper⟩ := exists_sign_forall_apply_add_int_mul (hb.1.2.1 (win w).comp) m
    have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    have hτ0 : (win w).side ≠ 0 := by rcases hw.side_eq w with h1 | h1 <;> rw [h1] <;> norm_num
    have hh0 : (h w : ℝ) ≠ 0 := by rcases hh w with h1 | h1 <;> rw [h1] <;> norm_num
    obtain ⟨hPd, hPi⟩ := injective_fderiv_kinkBand_shadow hh0 hτ0 he0 ha.ne'
      ((win w).mid + m * (2 * Real.pi)) u
    have hev : (fun x => p (Ξ 1 (b (win w).comp x))) =ᶠ[𝓝 ((u, 0) : ℝ × ℝ)]
        (win w).base.symm ∘ fun q : ℝ × ℝ =>
          (!₂[kinkBand (h w) 1 (win w).side ((q.1 - ((win w).mid + m * (2 * Real.pi))) /
              (win w).scale) (e * q.2 / (win w).scale) 0,
            kinkBand (h w) 1 (win w).side ((q.1 - ((win w).mid + m * (2 * Real.pi))) /
              (win w).scale) (e * q.2 / (win w).scale) 1] : EuclideanSpace ℝ (Fin 2)) := by
      have hc1 : Continuous fun q : ℝ × ℝ =>
          |(q.1 - ((win w).mid + m * (2 * Real.pi))) / (win w).scale| := by fun_prop
      have hc2 : Continuous fun q : ℝ × ℝ => |e * q.2 / (win w).scale| := by fun_prop
      have hopen : IsOpen {q : ℝ × ℝ |
          |(q.1 - ((win w).mid + m * (2 * Real.pi))) / (win w).scale| < 2 ∧
            |e * q.2 / (win w).scale| < 1 / 2} :=
        (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)
      have hmem : ((u, 0) : ℝ × ℝ) ∈ {q : ℝ × ℝ |
          |(q.1 - ((win w).mid + m * (2 * Real.pi))) / (win w).scale| < 2 ∧
            |e * q.2 / (win w).scale| < 1 / 2} := by
        refine ⟨?_, by simp⟩
        show |(u - ((win w).mid + m * (2 * Real.pi))) / (win w).scale| < 2
        rwa [← sub_sub]
      filter_upwards [hopen.mem_nhds hmem] with q hq
      have hq1 : q.1 = (win w).mid + (win w).scale *
          ((q.1 - ((win w).mid + m * (2 * Real.pi))) / (win w).scale) + m * (2 * Real.pi) := by
        rw [mul_div_cancel₀ _ ha.ne']
        ring
      have hq2 : e * q.2 = (win w).scale * (e * q.2 / (win w).scale) :=
        (mul_div_cancel₀ _ ha.ne').symm
      have e1 : b (win w).comp q = b (win w).comp ((win w).mid + (win w).scale *
          ((q.1 - ((win w).mid + m * (2 * Real.pi))) / (win w).scale),
          (win w).scale * (e * q.2 / (win w).scale)) := by
        have h1 := hper ((win w).mid + (win w).scale *
          ((q.1 - ((win w).mid + m * (2 * Real.pi))) / (win w).scale)) q.2
        rw [← hq1, hq2] at h1
        exact h1
      show p (Ξ 1 (b (win w).comp q)) = (win w).base.symm _
      rw [e1, hΞ.apply_window 1 w _ _ hq.1 hq.2.le, (hw.isFibreChart w).proj]
    rw [hev.mfderiv_eq, mfderiv_comp (u, (0 : ℝ))
      (((hw.isFibreChart w).contMDiff_symm hps.contMDiff_proj).mdifferentiableAt (by simp))
      hPd.mdifferentiableAt, mfderiv_eq_fderiv]
    exact ((hw.isFibreChart w).injective_mfderiv_symm hps.isSectioned hE' _).comp hPi
  · have hev : (fun x => p (Ξ 1 (b i x))) =ᶠ[𝓝 ((u, 0) : ℝ × ℝ)] fun x => p (b i x) := by
      filter_upwards [hΞ.eventually_eq 1 i u fun w hwi m =>
        not_lt.1 fun hlt => hwin ⟨w, hwi, m, hlt⟩] with q hq
      rw [hq]
    rw [hev.mfderiv_eq]
    exact hb.2.2.1 i u 0 (by simp)

end Skein.FramedKink
