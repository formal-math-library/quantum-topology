/-
The bands with kinks of size zero make full turns relative to the given bands.
-/
import Canon.Lemmas.Skein.RelTwist.Period
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Angle
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Glue

/-!
# The twist of the bands with kinks of size zero

Let `Ξ` be a family of self-maps of a three-manifold which puts kinks into the windows of a
system of windows of the bands `b` (`Skein.FramedKink.IsKinkFamily`).  At the size `0` the cores
are those of `b`, but in every window the framing is the horizontal normal of the kink, which
makes one full turn, in the direction given by the sign of the kink, relative to the band `b`.

## Main definitions and results

* `Skein.FramedKink.Window.thickening`: the thickening of the band in a window: the chart of
  the window after a linear change of coordinates
  (`Skein.FramedKink.IsWindowSystem.isThickeningAt`).
* `Skein.FramedKink.IsKinkFamily.mfderiv_zero_window`: the direction in which the band with
  the kinks of size zero leaves the core in a window.
* `Skein.FramedKink.IsKinkFamily.exists_angle`: along one period of every core there is a
  continuous angle, from `0` to `2π` times the sum of the signs of the kinks of the band, which
  records the direction of the band with the kinks of size zero relative to the given band.
-/

open Set Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedKink

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {n : ℕ}

/-- The linear map `(x, y, z) ↦ (x / a, τ y / a, x / a + τ z)` of `ℝ³`. -/
def thickLin (a τ : ℝ) : E3 →L[ℝ] E3 :=
  ((1 / a) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
    ((τ / a) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (τ • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The coordinates of the image of a point under `Skein.FramedKink.thickLin`. -/
theorem thickLin_apply (a τ : ℝ) (q : E3) :
    thickLin a τ q = !₂[q 0 / a, τ * q 1 / a, q 0 / a + τ * q 2] := by
  ext j
  fin_cases j <;> simp [thickLin] <;> ring

/-- The derivative of the affine map `q ↦ thickLin a τ (q - c)`. -/
theorem hasFDerivAt_thickLin_sub (a τ : ℝ) (c x : E3) :
    HasFDerivAt (fun q : E3 => thickLin a τ (q - c)) (thickLin a τ) x := by
  have h := (thickLin a τ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

/-- For `τ = ±1` and `a ≠ 0` the affine map `q ↦ thickLin a τ (q - c)` preserves the
orientation of `ℝ³`. -/
theorem preservesAt_thickLin {a τ : ℝ} (ha : a ≠ 0) (hτ : τ = 1 ∨ τ = -1) (c x : E3) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun q : E3 => thickLin a τ (q - c)) x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (fun q : E3 => thickLin a τ (q - c)) x
        (EuclideanSpace.single j (1 : ℝ))) =
      !![1 / a, 0, 0; 0, τ / a, 0; 1 / a, 0, τ] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [(hasFDerivAt_thickLin_sub a τ c x).fderiv, thickLin_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [Module.Basis.det_apply, hM, Matrix.det_fin_three]
  have h2 : τ * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have h3 : 0 < 1 / a * (1 / a) := mul_self_pos.2 (one_div_ne_zero ha)
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  have h4 : 1 / a * (τ / a) * τ = 1 / a * (1 / a) * (τ * τ) := by ring
  nlinarith

/-- The thickening of the band in a window: the chart of the window after the affine change of
coordinates `(s, u, v) ↦ ((s - s₀) / a, τ u / a, (s - s₀) / a + τ v)`, which carries the plane
of the first two coordinates to the sloped strip of the band. -/
def Window.thickening (win : Window n M F) (q : E3) : M :=
  win.chart (thickLin win.scale win.side (q - !₂[win.mid, 0, 0]))

/-- The point of the chart over the point `(s, u, 0)` of the thickening. -/
theorem thickLin_sub_plane (a τ m s u : ℝ) :
    thickLin a τ (!₂[s, u, 0] - !₂[m, 0, 0]) = !₂[(s - m) / a, τ * (u / a), (s - m) / a] := by
  rw [thickLin_apply]
  ext j
  fin_cases j
  · simp
  · simp
    ring
  · simp

section

variable {o : Manifold.Orientation I M} {p : M → F} {b : Fin n → ℝ × ℝ → M} {W : Type*}
  {win : W → Window n M F}

/-- The thickening of a window is smooth. -/
theorem IsWindowSystem.contMDiff_thickening (hw : IsWindowSystem o p b win) (w : W) :
    ContMDiff (𝓡 3) I ∞ (win w).thickening := by
  have h1 : ContDiff ℝ ∞ fun q : E3 => thickLin (win w).scale (win w).side
      (q - !₂[(win w).mid, 0, 0]) :=
    (thickLin _ _).contDiff.comp (contDiff_id.sub contDiff_const)
  exact (hw.isFibreChart w).contMDiff.comp h1.contMDiff

/-- The differential of the thickening of a window is the differential of the chart after the
linear change of coordinates. -/
theorem IsWindowSystem.mfderiv_thickening (hw : IsWindowSystem o p b win) (w : W) (x v : E3) :
    (mfderiv (𝓡 3) I (win w).thickening x v : E) =
      mfderiv (𝓡 3) I (win w).chart
        (thickLin (win w).scale (win w).side (x - !₂[(win w).mid, 0, 0]))
        (thickLin (win w).scale (win w).side v) := by
  have hd := hasFDerivAt_thickLin_sub (win w).scale (win w).side !₂[(win w).mid, 0, 0] x
  have h := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := I) x (g := (win w).chart)
    (f := fun q : E3 => thickLin (win w).scale (win w).side (q - !₂[(win w).mid, 0, 0]))
    ((hw.isFibreChart w).contMDiff.mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt
  have e : (win w).thickening = (win w).chart ∘
      fun q : E3 => thickLin (win w).scale (win w).side (q - !₂[(win w).mid, 0, 0]) := rfl
  rw [e, h, mfderiv_eq_fderiv, hd.fderiv]
  rfl

/-- The thickening of a window is a thickening of its band at every parameter of the window. -/
theorem IsWindowSystem.isThickeningAt (hw : IsWindowSystem o p b win) (w : W) {s : ℝ}
    (hs : |s - (win w).mid| < 2 * (win w).scale) :
    IsThickeningAt o (b (win w).comp) (win w).thickening s := by
  have ha := hw.scale_pos w
  refine ⟨(hw.contMDiff_thickening w).contMDiffAt, ?_, ?_⟩
  · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |(q.1 - (win w).mid) / (win w).scale| < 2 := by
      have hc : ContinuousAt (fun q : ℝ × ℝ => |(q.1 - (win w).mid) / (win w).scale|) (s, 0) := by
        fun_prop
      refine hc.eventually_lt continuousAt_const ?_
      show |(s - (win w).mid) / (win w).scale| < 2
      rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
      exact hs
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2 / (win w).scale| < 2 := by
      have hc : ContinuousAt (fun q : ℝ × ℝ => |q.2 / (win w).scale|) (s, 0) := by fun_prop
      refine hc.eventually_lt continuousAt_const ?_
      show |(0 : ℝ) / (win w).scale| < 2
      simp
    filter_upwards [h1, h2] with q hq1 hq2
    have hb := hw.band_eq w _ _ hq1 hq2
    rw [Window.thickening, thickLin_sub_plane, ← hb]
    congr 2
    · field_simp
      ring
    · field_simp
  · have h1 := (hw.isFibreChart w).preserves
      (thickLin (win w).scale (win w).side (!₂[s, 0, 0] - !₂[(win w).mid, 0, 0]))
    exact Manifold.Orientation.PreservesAt.comp h1
      (preservesAt_thickLin ha.ne' (hw.side_eq w) _ _)
      ((hw.isFibreChart w).contMDiff.mdifferentiableAt (by simp))
      (hasFDerivAt_thickLin_sub _ _ _ _).differentiableAt.mdifferentiableAt

/-- The band with a kink of size zero is affine, in the chart, along the lines across the
core. -/
theorem kinkBand_zero_eq_add_smul (h τ t r a : ℝ) :
    kinkBand h 0 τ t (r / a) = !₂[t, 0, t] +
      r • !₂[-(τ * h * deriv bump t) / a, τ * (1 - 2 * bump t - 2 * t * deriv bump t) / a, 0] := by
  ext j
  fin_cases j
  · simp [kinkBand]
    ring
  · simp [kinkBand]
    ring
  · simp [kinkBand]

/-- The direction in which the band with the kinks of size zero leaves the core at a parameter
of a window, read in the chart of the window. -/
theorem IsKinkFamily.mfderiv_zero_window [T2Space M] {h : W → ℤ} {Ξ : ℝ → M → M}
    (hΞ : IsKinkFamily I b win h Ξ) (hw : IsWindowSystem o p b win) (w : W) {t : ℝ}
    (ht : |t| < 2) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Ξ 0 (b (win w).comp q))
        ((win w).mid + (win w).scale * t, 0) ((0, 1) : ℝ × ℝ) : E) =
      mfderiv (𝓡 3) I (win w).chart !₂[t, 0, t]
        (!₂[-((win w).side * h w * deriv bump t) / (win w).scale,
          (win w).side * (1 - 2 * bump t - 2 * t * deriv bump t) / (win w).scale, 0] : E3) := by
  have ha := hw.scale_pos w
  set a := (win w).scale with haa
  set τ := (win w).side with hτ
  set s := (win w).mid + a * t with hs
  set v : E3 := !₂[-(τ * h w * deriv bump t) / a,
    τ * (1 - 2 * bump t - 2 * t * deriv bump t) / a, 0] with hv
  set g : ℝ × ℝ → M := fun q => Ξ 0 (b (win w).comp q) with hg
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g (s, 0) :=
    ((hΞ.isTwistedBandGerm 0 ⟨le_rfl, zero_le_one⟩).1 (win w).comp).mdifferentiableAt (by simp)
  -- the line across the core
  have hline : HasDerivAt (fun r : ℝ => ((s, r) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (g ∘ fun r : ℝ => ((s, r) : ℝ × ℝ)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0, 1) : ℝ × ℝ) := by
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) (0 : ℝ) hgd hline.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) (fderiv ℝ (fun r : ℝ => ((s, r) : ℝ × ℝ)) 0 1) = _
    rw [fderiv_apply_one_eq_deriv, hline.deriv]
  -- in the chart the band is affine along the line
  have hκ : HasDerivAt (fun r : ℝ => (!₂[t, 0, t] : E3) + r • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (!₂[t, 0, t] : E3)
    simpa using this
  have hev : (g ∘ fun r : ℝ => ((s, r) : ℝ × ℝ)) =ᶠ[𝓝 0]
      (win w).chart ∘ fun r : ℝ => (!₂[t, 0, t] : E3) + r • v := by
    have hc : ContinuousAt (fun r : ℝ => |r / a|) 0 := by fun_prop
    have h2 : ∀ᶠ r : ℝ in 𝓝 0, |r / a| < 1 / 2 := by
      refine hc.eventually_lt continuousAt_const ?_
      show |(0 : ℝ) / a| < 1 / 2
      simp
    filter_upwards [h2] with r hr
    have h3 := hΞ.apply_window 0 w t (r / a) ht hr.le
    rw [kinkBand_zero_eq_add_smul] at h3
    show Ξ 0 (b (win w).comp (s, r)) = _
    rw [show a * (r / a) = r by field_simp] at h3
    exact h3
  have h4 : mfderiv 𝓘(ℝ, ℝ) I ((win w).chart ∘ fun r : ℝ => (!₂[t, 0, t] : E3) + r • v) 0
      (1 : ℝ) = mfderiv (𝓡 3) I (win w).chart !₂[t, 0, t] v := by
    have hcd : MDifferentiableAt (𝓡 3) I (win w).chart
        ((fun r : ℝ => (!₂[t, 0, t] : E3) + r • v) 0) :=
      (hw.isFibreChart w).contMDiff.mdifferentiableAt (by simp)
    rw [mfderiv_comp (I' := 𝓡 3) (0 : ℝ) hcd hκ.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv]
    show mfderiv (𝓡 3) I (win w).chart ((!₂[t, 0, t] : E3) + (0 : ℝ) • v)
      (fderiv ℝ (fun r : ℝ => (!₂[t, 0, t] : E3) + r • v) 0 1) = _
    rw [fderiv_apply_one_eq_deriv, hκ.deriv, zero_smul, add_zero]
  have h5 : (mfderiv 𝓘(ℝ, ℝ) I (g ∘ fun r : ℝ => ((s, r) : ℝ × ℝ)) 0 (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) I ((win w).chart ∘ fun r : ℝ => (!₂[t, 0, t] : E3) + r • v) 0 (1 : ℝ) :=
    congrArg (fun L : ℝ →L[ℝ] E => L 1) hev.mfderiv_eq
  have h6 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0, 1) : ℝ × ℝ) : E) =
      mfderiv (𝓡 3) I (win w).chart !₂[t, 0, t] v := (h1.symm.trans h5).trans h4
  rw [h6, hv]

/-- **The window clause.**  At a parameter of a window at which the velocity of the plane kink,
read in the frame of the window, has the angle `θ`, the band with the kinks of size zero leaves
the core in the direction of angle `θ` in the thickening of the window. -/
theorem IsKinkFamily.exists_isThickeningAt [T2Space M] {h : W → ℤ} {Ξ : ℝ → M → M}
    (hΞ : IsKinkFamily I b win h Ξ) (hw : IsWindowSystem o p b win) (w : W) {t ρ θ : ℝ}
    (ht : |t| < 2) (hρ : 0 < ρ)
    (hcos : 1 - 2 * bump t - 2 * t * deriv bump t = ρ * Real.cos θ)
    (hsin : (h w : ℝ) * deriv bump t / (win w).scale = ρ * Real.sin θ) :
    ∃ N, IsThickeningAt o (b (win w).comp) N ((win w).mid + (win w).scale * t) ∧
      ∃ a r : ℝ, 0 < r ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Ξ 0 (b (win w).comp q))
          ((win w).mid + (win w).scale * t, 0) ((0, 1) : ℝ × ℝ) : E) =
        mfderiv (𝓡 3) I N !₂[(win w).mid + (win w).scale * t, 0, 0]
          (!₂[a, r * Real.cos θ, r * Real.sin θ] : E3) := by
  have ha := hw.scale_pos w
  have hτ : (win w).side * (win w).side = 1 := by
    rcases hw.side_eq w with h | h <;> rw [h] <;> norm_num
  have hs : |(win w).mid + (win w).scale * t - (win w).mid| < 2 * (win w).scale := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ha]
    nlinarith
  refine ⟨(win w).thickening, hw.isThickeningAt w hs,
    -((win w).side * h w * deriv bump t), ρ, hρ, ?_⟩
  rw [hΞ.mfderiv_zero_window hw w ht, hw.mfderiv_thickening, thickLin_sub_plane, thickLin_apply]
  have e1 : ((win w).mid + (win w).scale * t - (win w).mid) / (win w).scale = t := by
    field_simp
    ring
  have e2 : (!₂[-((win w).side * h w * deriv bump t), ρ * Real.cos θ, ρ * Real.sin θ] : E3) 0 =
      -((win w).side * h w * deriv bump t) := rfl
  have e3 : (!₂[-((win w).side * h w * deriv bump t), ρ * Real.cos θ, ρ * Real.sin θ] : E3) 1 =
      ρ * Real.cos θ := rfl
  have e4 : (!₂[-((win w).side * h w * deriv bump t), ρ * Real.cos θ, ρ * Real.sin θ] : E3) 2 =
      ρ * Real.sin θ := rfl
  rw [e1, e2, e3, e4, ← hcos, ← hsin]
  have hpt : (!₂[t, (win w).side * (0 / (win w).scale), t] : E3) = !₂[t, 0, t] := by simp
  have hvec : (!₂[-((win w).side * h w * deriv bump t) / (win w).scale,
      (win w).side * (1 - 2 * bump t - 2 * t * deriv bump t) / (win w).scale,
      -((win w).side * h w * deriv bump t) / (win w).scale +
        (win w).side * (h w * deriv bump t / (win w).scale)] : E3) =
      !₂[-((win w).side * h w * deriv bump t) / (win w).scale,
        (win w).side * (1 - 2 * bump t - 2 * t * deriv bump t) / (win w).scale, 0] := by
    have e5 : -((win w).side * h w * deriv bump t) / (win w).scale +
        (win w).side * (h w * deriv bump t / (win w).scale) = 0 := by ring
    rw [e5]
  rw [hpt, hvec]

/-- At the parameters of a window outside the support of the kink the band with the kinks of
size zero is the given band near the core. -/
theorem IsKinkFamily.eventuallyEq_zero_of_one_lt [T2Space M] {h : W → ℤ} {Ξ : ℝ → M → M}
    (hΞ : IsKinkFamily I b win h Ξ) (hw : IsWindowSystem o p b win) (w : W) {t : ℝ}
    (ht1 : 1 < |t|) (ht : |t| < 2) :
    (fun q => Ξ 0 (b (win w).comp q)) =ᶠ[𝓝 ((win w).mid + (win w).scale * t, 0)]
      b (win w).comp := by
  have ha := hw.scale_pos w
  have e1 : ((win w).mid + (win w).scale * t - (win w).mid) / (win w).scale = t := by
    field_simp
    ring
  have hc : ContinuousAt (fun q : ℝ × ℝ => |(q.1 - (win w).mid) / (win w).scale|)
      ((win w).mid + (win w).scale * t, 0) := by fun_prop
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 ((win w).mid + (win w).scale * t, 0),
      |(q.1 - (win w).mid) / (win w).scale| < 2 := by
    refine hc.eventually_lt continuousAt_const ?_
    show |((win w).mid + (win w).scale * t - (win w).mid) / (win w).scale| < 2
    rwa [e1]
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 ((win w).mid + (win w).scale * t, 0),
      1 < |(q.1 - (win w).mid) / (win w).scale| := by
    refine continuousAt_const.eventually_lt hc ?_
    show 1 < |((win w).mid + (win w).scale * t - (win w).mid) / (win w).scale|
    rwa [e1]
  have hc' : ContinuousAt (fun q : ℝ × ℝ => |q.2 / (win w).scale|)
      ((win w).mid + (win w).scale * t, 0) := by fun_prop
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 ((win w).mid + (win w).scale * t, 0),
      |q.2 / (win w).scale| < 1 / 2 := by
    refine hc'.eventually_lt continuousAt_const ?_
    show |(0 : ℝ) / (win w).scale| < 1 / 2
    simp
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  have e2 : ((win w).mid + (win w).scale * ((q.1 - (win w).mid) / (win w).scale),
      (win w).scale * (q.2 / (win w).scale)) = q := by
    refine Prod.ext ?_ ?_
    · show (win w).mid + (win w).scale * ((q.1 - (win w).mid) / (win w).scale) = q.1
      field_simp
      ring
    · show (win w).scale * (q.2 / (win w).scale) = q.2
      field_simp
  have h4 := hΞ.apply_window 0 w _ _ hq1 hq3.le
  have h5 := hw.band_eq w _ _ hq1 (hq3.trans (by norm_num))
  rw [kinkBand_of_one_le_abs _ _ _ hq2.le, ← h5, e2] at h4
  exact h4

omit [IsManifold I ∞ M] in
/-- A band which agrees near a point of the core with a band immersed there does not leave
the core in the direction opposite to that band, up to the direction of the core. -/
theorem not_exists_neg_of_eventuallyEq {g c : ℝ × ℝ → M} {s : ℝ}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (s, 0)))
    (hgc : g =ᶠ[𝓝 (s, 0)] c) :
    ¬ ∃ a r : ℝ, 0 < r ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0, 1) : ℝ × ℝ) : E) =
        a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (s, 0) ((1, 0) : ℝ × ℝ) : E) -
          r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (s, 0) ((0, 1) : ℝ × ℝ) : E) := by
  rintro ⟨a, r, hr, he⟩
  have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0, 1) : ℝ × ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I c (s, 0) ((0, 1) : ℝ × ℝ) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] E => L ((0, 1) : ℝ × ℝ)) hgc.mfderiv_eq
  rw [h1] at he
  set L : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I c (s, 0) with hL
  have h2 : L ((-a, 1 + r) : ℝ × ℝ) = L 0 := by
    have e : ((-a, 1 + r) : ℝ × ℝ) = (0, 1) - a • (1, 0) + r • (0, 1) := by
      refine Prod.ext ?_ ?_ <;> simp
    have he' : L ((0, 1) : ℝ × ℝ) = a • L ((1, 0) : ℝ × ℝ) - r • L ((0, 1) : ℝ × ℝ) := he
    rw [e, map_add, map_sub, map_smul, map_smul, map_zero]
    calc L ((0, 1) : ℝ × ℝ) - a • L ((1, 0) : ℝ × ℝ) + r • L ((0, 1) : ℝ × ℝ)
        = a • L ((1, 0) : ℝ × ℝ) - r • L ((0, 1) : ℝ × ℝ) - a • L ((1, 0) : ℝ × ℝ) +
          r • L ((0, 1) : ℝ × ℝ) := by rw [← he']
      _ = 0 := by abel
  have h3 := hinj h2
  have h4 : (1 : ℝ) + r = 0 := congrArg Prod.snd h3
  linarith

/-- Two windows of one band have no parameter in common. -/
theorem IsWindowSystem.eq_of_abs_sub_lt (hw : IsWindowSystem o p b win) {w w' : W}
    (hc : (win w).comp = (win w').comp) {s : ℝ} (hs : |s - (win w).mid| < 2 * (win w).scale)
    (hs' : |s - (win w').mid| < 2 * (win w').scale) : w = w' := by
  by_contra hne
  have ha := hw.scale_pos w
  have ha' := hw.scale_pos w'
  have ht : |(s - (win w).mid) / (win w).scale| < 2 := by
    rwa [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
  have ht' : |(s - (win w').mid) / (win w').scale| < 2 := by
    rwa [abs_div, abs_of_pos ha', div_lt_iff₀ ha']
  have h1 := hw.band_eq w _ 0 ht (by norm_num)
  have h2 := hw.band_eq w' _ 0 ht' (by norm_num)
  rw [show (win w).mid + (win w).scale * ((s - (win w).mid) / (win w).scale) = s by
    field_simp; ring, mul_zero] at h1
  rw [show (win w').mid + (win w').scale * ((s - (win w').mid) / (win w').scale) = s by
    field_simp; ring, mul_zero, ← hc, h1] at h2
  refine hw.disjoint w w' hne _ _ ?_ ?_ ?_ ?_ (congrArg p h2)
  · simpa using ht
  · simp
  · simpa using ht'
  · simp

/-- A finite sum of integer multiples of `2π` is an integer multiple of `2π`. -/
theorem exists_int_sum_eq_two_pi_mul {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ x ∈ S, ∃ m : ℤ, f x = 2 * Real.pi * m) : ∃ m : ℤ, ∑ x ∈ S, f x = 2 * Real.pi * m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨m, hm⟩ := hf a (Finset.mem_insert_self a S)
    obtain ⟨m', hm'⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    refine ⟨m + m', ?_⟩
    rw [Finset.sum_insert ha, hm, hm']
    push_cast
    ring

/-- **The bands with the kinks of size zero turn with the kinks.**  For every band there is a
continuous angle along one period of the core, from `0` to `2π` times the sum of the signs of
the kinks of the band, such that at every parameter either the band with the kinks of size
zero leaves the core in the direction of this angle in a thickening of the given band, or the
angle is a multiple of `2π` and the band with the kinks of size zero does not leave the core
in the direction opposite to the given band. -/
theorem IsKinkFamily.exists_angle [T2Space M] [Fintype W] {h : W → ℤ} {Ξ : ℝ → M → M}
    (hΞ : IsKinkFamily I b win h Ξ) (hw : IsWindowSystem o p b win)
    (hb : IsTwistedBandGerm I b) (hh : ∀ w, h w = 1 ∨ h w = -1) (i : Fin n) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧
      θ (2 * Real.pi) = 2 * Real.pi * ((∑ w, if (win w).comp = i then h w else 0 : ℤ) : ℝ) ∧
      ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        (∃ N, IsThickeningAt o (b i) N s ∧ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Ξ 0 (b i q)) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
            mfderiv (𝓡 3) I N !₂[s, 0, 0]
              (!₂[a, r * Real.cos (θ s), r * Real.sin (θ s)] : E3)) ∨
        ((∃ m : ℤ, θ s = 2 * Real.pi * m) ∧ ¬ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Ξ 0 (b i q)) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
            a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((1, 0) : ℝ × ℝ) : E) -
              r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0, 1) : ℝ × ℝ) : E)) := by
  classical
  have hh' : ∀ w, (h w : ℝ) = 1 ∨ (h w : ℝ) = -1 := fun w => by
    rcases hh w with h1 | h1 <;> rw [h1] <;> simp
  choose Θ hΘc hΘ0 hΘ1 hΘ using fun w => exists_kinkAngle (hw.scale_pos w) (hh' w)
  -- the angle: the sum of the angles of the windows of the band
  set S : Finset W := Finset.univ.filter fun w => (win w).comp = i with hS
  set θ : ℝ → ℝ := fun s => ∑ w ∈ S, Θ w ((s - (win w).mid) / (win w).scale) with hθ
  have hval : ∀ w s, 1 ≤ |(s - (win w).mid) / (win w).scale| →
      ∃ m : ℤ, Θ w ((s - (win w).mid) / (win w).scale) = 2 * Real.pi * m := by
    intro w s hs
    rcases le_abs'.1 hs with h1 | h1
    · exact ⟨0, by rw [hΘ0 w _ h1]; simp⟩
    · exact ⟨h w, hΘ1 w _ h1⟩
  refine ⟨θ, continuous_finsetSum _ fun w _ => (hΘc w).comp (by fun_prop), ?_, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun w _ => hΘ0 w _ ?_
    have ha := hw.scale_pos w
    rw [div_le_iff₀ ha]
    linarith [(hw.pos_lt w).1]
  · have e1 : ∀ w ∈ S, Θ w ((2 * Real.pi - (win w).mid) / (win w).scale) =
        2 * Real.pi * (h w : ℝ) := fun w _ => by
      refine hΘ1 w _ ?_
      have ha := hw.scale_pos w
      rw [le_div_iff₀ ha]
      linarith [(hw.pos_lt w).2]
    show ∑ w ∈ S, Θ w ((2 * Real.pi - (win w).mid) / (win w).scale) = _
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, hS, Finset.sum_filter]
    push_cast
    rfl
  · intro s hs
    by_cases hex : ∃ w, (win w).comp = i ∧ |s - (win w).mid| < 2 * (win w).scale
    · obtain ⟨w, hwi, hsw⟩ := hex
      subst hwi
      have ha := hw.scale_pos w
      set t := (s - (win w).mid) / (win w).scale with ht
      have hst : (win w).mid + (win w).scale * t = s := by
        rw [ht]
        field_simp
        ring
      have ht2 : |t| < 2 := by rwa [ht, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
      have hwS : w ∈ S := by simp [hS]
      -- the other windows of the band contribute multiples of `2π`
      have hother : ∀ w' ∈ S.erase w, ∃ m : ℤ,
          Θ w' ((s - (win w').mid) / (win w').scale) = 2 * Real.pi * m := by
        intro w' hw'
        obtain ⟨hne, hw'S⟩ := Finset.mem_erase.1 hw'
        have hc : (win w').comp = (win w).comp := by simpa [hS] using hw'S
        have ha' := hw.scale_pos w'
        refine hval w' s ?_
        by_contra hlt
        rw [not_le, abs_div, abs_of_pos ha', div_lt_iff₀ ha'] at hlt
        exact hne (hw.eq_of_abs_sub_lt hc (by linarith) hsw)
      obtain ⟨m, hm⟩ := exists_int_sum_eq_two_pi_mul _ hother
      have hsum : θ s = Θ w t + 2 * Real.pi * m := by
        show ∑ w' ∈ S, Θ w' ((s - (win w').mid) / (win w').scale) = _
        rw [← Finset.add_sum_erase S _ hwS, hm]
      by_cases ht1 : |t| ≤ 1
      · -- inside the kink: the window clause
        left
        obtain ⟨ρ, hρ, hcos, hsin⟩ := hΘ w t
        have e2 : Real.cos (θ s) = Real.cos (Θ w t) := by
          rw [hsum, mul_comm, Real.cos_add_int_mul_two_pi]
        have e3 : Real.sin (θ s) = Real.sin (Θ w t) := by
          rw [hsum, mul_comm, Real.sin_add_int_mul_two_pi]
        have key := hΞ.exists_isThickeningAt hw w (θ := θ s) ht2 hρ (by rw [e2]; exact hcos)
          (by rw [e3]; exact hsin)
        rw [hst] at key
        exact key
      · -- outside the kink: the band is unchanged near the core
        right
        rw [not_le] at ht1
        refine ⟨?_, ?_⟩
        · obtain ⟨m', hm'⟩ := hval w s ht1.le
          exact ⟨m' + m, by rw [hsum, hm']; push_cast; ring⟩
        · have hev := hΞ.eventuallyEq_zero_of_one_lt hw w ht1 ht2
          rw [hst] at hev
          exact not_exists_neg_of_eventuallyEq (hb.2.2.1 _ s) hev
    · -- outside all windows of the band
      right
      rw [not_exists] at hex
      have hfar : ∀ w, (win w).comp = i → 2 * (win w).scale ≤ |s - (win w).mid| := fun w hwi => by
        have := hex w
        rw [not_and, not_lt] at this
        exact this hwi
      refine ⟨?_, ?_⟩
      · refine exists_int_sum_eq_two_pi_mul _ fun w hwS => hval w s ?_
        have hwi : (win w).comp = i := by simpa [hS] using hwS
        have ha := hw.scale_pos w
        rw [abs_div, abs_of_pos ha, le_div_iff₀ ha]
        linarith [hfar w hwi]
      · refine not_exists_neg_of_eventuallyEq (hb.2.2.1 i s) (hΞ.eventually_eq 0 i s ?_)
        intro w hwi m
        have ha := hw.scale_pos w
        have hpos := hw.pos_lt w
        rw [abs_div, abs_of_pos ha, le_div_iff₀ ha]
        rcases lt_trichotomy m 0 with hm | hm | hm
        · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
          rw [le_abs]
          left
          nlinarith [hs.1, Real.pi_pos]
        · rw [hm]
          simpa using hfar w hwi
        · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
          rw [le_abs]
          right
          nlinarith [hs.2, Real.pi_pos]

end

end Skein.FramedKink
