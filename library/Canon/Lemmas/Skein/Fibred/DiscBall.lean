/-
A coordinate ball over a small round disc of the base of an `I`-bundle, off the zero section.
-/
import Canon.Lemmas.Skein.Fibred.BallOfLeftInverse
import Canon.Lemmas.Skein.Fibred.SectionHeight
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Knot.FlatDisc

/-!
# A coordinate ball over a small round disc

Let `p : M → F` be a smooth `I`-bundle over a surface with zero section `s`, the total space `M`
being an oriented three-manifold, and let `e` be a system of smooth local coordinates of `F`
around the point of coordinates `0`.  This file builds an oriented coordinate ball of `M` which
lies over a small round disc of the coordinates `e`, high above the zero section, and in which
the core of the standard flat annulus lies over a round circle of the coordinates.

The ball is read in a fibre chart `ψ₀` over a base chart `e₀` around the centre: it is the map
`(x, y, z) ↦ ψ₀ (e₀ (e⁻¹ (k (x, y))), h + z)`, where `k v = r • v / √(1 + ‖v‖²)` maps the plane
diffeomorphically onto the open disc of radius `r`, a disc which `e⁻¹` maps into the domain of
`e₀`, and where the height `h` is so large that the ball misses the zero section.  The map `k`
sends the circle of radius `3/2`, the core of the standard annulus, to the circle of radius
`r (3 / √13)`.

The statements are made for a smooth map `p` with a smooth section `s`, both preserving interior
points (`Skein.Fibred.IsSectioned`): the projection and the zero section of a smooth `I`-bundle,
or the first projection of a thickened surface with its section at the height `0`.  The image of
`s` is called the zero section throughout.

## Main results

* `Skein.Fibred.exists_leftInverse_over_disc`: the chart over the disc is smooth and has a left
  inverse which is differentiable at the points of its image.
* `Skein.Fibred.exists_isOrientedBall_over_disc`: the oriented coordinate ball over a small
  round disc, off the zero section, with the lift of the coordinate circle onto the image of
  the core of the standard annulus.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### The plane: the map onto a round disc and its circles -/

/-- The map `v ↦ r • v / √(1 + ‖v‖²)` of the plane into the open disc of radius `r` sends the
point `(3/2 cos θ, τ (3/2) sin θ)` of the circle of radius `3/2`, for a sign `τ`, to the point
`r (3 / √13) (cos θ, τ sin θ)`. -/
theorem smul_univUnitBall_circle (r : ℝ) {τ : ℝ} (hτ : |τ| = 1) (θ : ℝ) :
    r • OpenPartialHomeomorph.univUnitBall
        (!₂[3 / 2 * Real.cos θ, τ * (3 / 2 * Real.sin θ)] : EuclideanSpace ℝ (Fin 2)) =
      (r * (3 / Real.sqrt 13)) • (!₂[Real.cos θ, τ * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) := by
  have hτ2 : τ ^ 2 = 1 := by rw [← sq_abs, hτ, one_pow]
  have hn : ‖(!₂[3 / 2 * Real.cos θ, τ * (3 / 2 * Real.sin θ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2
      = 9 / 4 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq θ
    simp
    nlinarith
  rw [OpenPartialHomeomorph.univUnitBall_apply, hn]
  have h13 : Real.sqrt (1 + 9 / 4) = Real.sqrt 13 / 2 := by
    rw [show (1 + 9 / 4 : ℝ) = 13 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h13]
  have hs : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  ext i
  fin_cases i
  · simp
    field_simp
  · simp
    field_simp

/-- The point `ρ (cos θ, τ sin θ)` of the plane, for a sign `τ` and `ρ ≥ 0`, lies on the circle
of radius `ρ`. -/
theorem smul_cos_sin_mem_sphere {ρ : ℝ} (hρ : 0 ≤ ρ) {τ : ℝ} (hτ : |τ| = 1) (θ : ℝ) :
    ρ • (!₂[Real.cos θ, τ * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
  have hτ2 : τ ^ 2 = 1 := by rw [← sq_abs, hτ, one_pow]
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 : (!₂[Real.cos θ, τ * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      (!₂[Real.cos θ, τ * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
    have h2 := Real.cos_sq_add_sin_sq θ
    simp
    nlinarith
  rw [h1, Real.sqrt_one, mul_one]

/-- Every point of the circle of radius `ρ > 0` of the plane is `ρ (cos 2πt, τ sin 2πt)` for
some `t`, for a sign `τ`. -/
theorem exists_eq_smul_cos_sin {ρ : ℝ} (hρ : 0 < ρ) {τ : ℝ} (hτ : |τ| = 1)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ρ) :
    ∃ t : ℝ, w = ρ • (!₂[Real.cos (2 * Real.pi * t), τ * Real.sin (2 * Real.pi * t)] :
      EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hw
  simp only [Real.norm_eq_abs, sq_abs] at hw
  have hsq : w 0 ^ 2 + w 1 ^ 2 = ρ ^ 2 := by
    rw [← hw, Real.sq_sqrt (by positivity)]
  have hunit : (w 0 / ρ) ^ 2 + (w 1 / ρ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_pos hρ 2).ne']
  obtain ⟨θ, hc, hs⟩ := Knot.exists_cos_sin_of_sq_add_sq_eq_one hunit
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rcases eq_or_eq_neg_of_abs_eq hτ with rfl | rfl
  · refine ⟨θ / (2 * Real.pi), ?_⟩
    rw [mul_div_cancel₀ _ hπ, hc, hs]
    ext i
    fin_cases i
    · simp
      field_simp
    · simp
      field_simp
  · refine ⟨-θ / (2 * Real.pi), ?_⟩
    rw [mul_div_cancel₀ _ hπ, Real.cos_neg, Real.sin_neg, hc, hs]
    ext i
    fin_cases i
    · simp
      field_simp
    · simp
      field_simp

/-! ### The chart over the disc and its left inverse -/

/-- The third coordinate of the point of `ℝ³` over a point of the plane at the height `z`
is `z`. -/
theorem planeLift_add_heightLift_apply_two (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    (planeLift v + heightLift z) 2 = z := by
  simp [planeLift, heightLift, ContinuousLinearMap.toSpanSingleton_apply]

/-- The map `v ↦ r • v / √(1 + ‖v‖²)` sends the plane into the open disc of radius `r`. -/
theorem smul_univUnitBall_mem_ball {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 2)) :
    r • OpenPartialHomeomorph.univUnitBall v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
  have h : OpenPartialHomeomorph.univUnitBall v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v)
  rw [mem_ball_zero_iff] at h ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  calc r * ‖(OpenPartialHomeomorph.univUnitBall v : EuclideanSpace ℝ (Fin 2))‖ < r * 1 :=
        mul_lt_mul_of_pos_left h hr
    _ = r := mul_one r

variable {o : Manifold.Orientation I M} {p : M → F} {s : F → M}
  {e e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ₀ : EuclideanSpace ℝ (Fin 3) → M}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The chart over a round disc.**  Let `ψ₀` be a fibre chart over the base chart `e₀`, and
let `e` be a system of smooth local coordinates of the surface such that the closed disc of
radius `r` of its image is mapped by `e⁻¹` into the domain of `e₀`.  The map of `ℝ³` into `M`
which in the fibre chart is `(x, y, z) ↦ (e₀ (e⁻¹ (k (x, y))), h + z)`, where `k` maps the plane
onto the open disc of radius `r`, is smooth, lies over `e⁻¹ (k (x, y))`, and has a left inverse
which is differentiable at the points of its image. -/
theorem exists_leftInverse_over_disc (hψ₀ : IsFibreChart o p e₀ ψ₀)
    (hps : IsSectioned I (𝓡∂ 2) p s)
    (he : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target)
    (he₀ : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e₀ e₀.source) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      e.target ∩ e.symm ⁻¹' e₀.source) (h : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ (fun q : EuclideanSpace ℝ (Fin 3) =>
        ψ₀ (planeLift (e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall (planeCoordinates q)))) +
          heightLift (h + q 2))) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3),
        p (ψ₀ (planeLift (e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall
          (planeCoordinates q)))) + heightLift (h + q 2))) =
          e.symm (r • OpenPartialHomeomorph.univUnitBall (planeCoordinates q))) ∧
      ∃ g : M → EuclideanSpace ℝ (Fin 3),
        (∀ q : EuclideanSpace ℝ (Fin 3), MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g
          (ψ₀ (planeLift (e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall
            (planeCoordinates q)))) + heightLift (h + q 2)))) ∧
        ∀ q : EuclideanSpace ℝ (Fin 3),
          g (ψ₀ (planeLift (e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall
            (planeCoordinates q)))) + heightLift (h + q 2))) = q := by
  -- the map of the plane onto the disc
  have hkmem : ∀ v : EuclideanSpace ℝ (Fin 2), r • OpenPartialHomeomorph.univUnitBall v ∈
      e.target ∩ e.symm ⁻¹' e₀.source := fun v =>
    hsub (Metric.ball_subset_closedBall (smul_univUnitBall_mem_ball hr v))
  have hk0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      r • (OpenPartialHomeomorph.univUnitBall (planeCoordinates q) : EuclideanSpace ℝ (Fin 2)) :=
    ((OpenPartialHomeomorph.contDiff_univUnitBall (n := ⊤)).comp
      planeCoordinates.contDiff).const_smul r
  have hk : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) ∞
      fun q : EuclideanSpace ℝ (Fin 3) =>
        r • (OpenPartialHomeomorph.univUnitBall (planeCoordinates q) :
          EuclideanSpace ℝ (Fin 2)) := hk0.contMDiff
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 2) ∞
      fun q : EuclideanSpace ℝ (Fin 3) =>
        e.symm (r • OpenPartialHomeomorph.univUnitBall (planeCoordinates q)) :=
    he'.comp_contMDiff hk fun q => (hkmem _).1
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) ∞
      fun q : EuclideanSpace ℝ (Fin 3) =>
        e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall (planeCoordinates q))) :=
    he₀.comp_contMDiff h1 fun q => (hkmem _).2
  have h3 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun q : EuclideanSpace ℝ (Fin 3) => heightLift (h + q 2) :=
    (heightLift.contDiff.comp (contDiff_const.add
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)).contMDiff
  have hproj : ∀ q : EuclideanSpace ℝ (Fin 3),
      p (ψ₀ (planeLift (e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall
        (planeCoordinates q)))) + heightLift (h + q 2))) =
        e.symm (r • OpenPartialHomeomorph.univUnitBall (planeCoordinates q)) := by
    intro q
    rw [hψ₀.proj, shadow_planeLift_add_heightLift, e₀.left_inv (hkmem _).2]
  refine ⟨hψ₀.contMDiff.comp ((planeLift.contDiff.contMDiff.comp h2).add h3), hproj,
    fun x => planeLift (OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • e (p x))) +
      heightLift (fibreInv ψ₀ x 2 - h), fun q => ?_, fun q => ?_⟩
  · -- the left inverse is differentiable at the points of the image
    have hx : p (ψ₀ (planeLift (e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall
        (planeCoordinates q)))) + heightLift (h + q 2))) =
        e.symm (r • OpenPartialHomeomorph.univUnitBall (planeCoordinates q)) := hproj q
    set x₀ : M := ψ₀ (planeLift (e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall
        (planeCoordinates q)))) + heightLift (h + q 2)) with hx₀
    have hpe : ContMDiffAt I (𝓡 2) ∞ (fun x => e (p x)) x₀ := by
      have h4 : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ e (p x₀) := by
        rw [hx]
        exact he.contMDiffAt (e.open_source.mem_nhds (e.map_target (hkmem _).1))
      exact h4.comp x₀ hps.contMDiff_proj.contMDiffAt
    have hsm : ContMDiffAt I (𝓡 2) ∞ (fun x => r⁻¹ • e (p x)) x₀ :=
      (contDiff_const_smul r⁻¹).contMDiff.contMDiffAt.comp x₀ hpe
    have hval : r⁻¹ • e (p x₀) = OpenPartialHomeomorph.univUnitBall (planeCoordinates q) := by
      rw [hx, e.right_inv (hkmem _).1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hsy : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univUnitBall.symm :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r⁻¹ • e (p x₀)) := by
      rw [hval]
      exact (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
        (Metric.isOpen_ball.mem_nhds
          (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)))
    have h4 : ContMDiffAt I (𝓡 2) ∞
        (fun x => OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • e (p x))) x₀ :=
      ContMDiffAt.comp (g := (OpenPartialHomeomorph.univUnitBall.symm :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) (f := fun x => r⁻¹ • e (p x)) x₀
        hsy.contMDiffAt hsm
    have h5 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun x => planeLift (OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • e (p x)))) x₀ :=
      planeLift.contDiff.contMDiff.contMDiffAt.comp x₀ h4
    have h6 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fibreInv ψ₀) x₀ :=
      hψ₀.contMDiffAt_fibreInv (mem_range_self _)
    have h7 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 3) => heightLift (w 2 - h) :=
      heightLift.contDiff.comp
        ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.sub
          contDiff_const)
    have h8 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun x => heightLift (fibreInv ψ₀ x 2 - h)) x₀ :=
      h7.contMDiff.contMDiffAt.comp x₀ h6
    exact (h5.add h8).mdifferentiableAt (by simp)
  · -- it is a left inverse
    beta_reduce
    rw [hproj q, hψ₀.fibreInv_apply, e.right_inv (hkmem _).1, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul, OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _),
      planeLift_add_heightLift_apply_two, add_sub_cancel_left]
    exact planeLift_add_heightLift q

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **A coordinate ball over a small round disc, off the zero section.**  Let
`p : M → F` be a fibred smooth map to a surface with a smooth section `s`, the total space being an
oriented three-manifold, and let `e` be a system of smooth local coordinates of `F` with values
in the plane, defined around the point of coordinates `0`.  Then there are a radius
`0 < ρ ≤ 1`, an oriented coordinate ball `φ` of `M` and a smooth lift `ℓ` of a set `U` of
the surface into the interior of `M` (`p (ℓ y) = y`) such that: the image under `φ` of the
standard ball misses the zero section; the image under the inverse coordinates of the circle of
radius `ρ` lies in `U`; and `ℓ` maps it onto the image under `φ` of the core of the standard flat
annulus, the circle `t ↦ tiltedBand 0 (t, 0)` of radius `3/2` in the plane `z = 0`. -/
theorem exists_isOrientedBall_over_disc [T2Space M] [T2Space F] (hE : Module.finrank ℝ E = 3)
    {p : M → F} {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I M) (hfib : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target) :
    ∃ (ρ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M) (U : Set F) (ℓ : F → M), 0 < ρ ∧ ρ ≤ 1 ∧
      IsOrientedBall o φ ∧ (∀ y, s y ∉ φ '' standardBall) ∧
      e.symm '' Metric.sphere 0 ρ ⊆ U ∧ ContMDiffOn (𝓡∂ 2) I ∞ ℓ U ∧
      (∀ y ∈ U, p (ℓ y) = y ∧ I.IsInteriorPoint (ℓ y)) ∧
      ℓ '' (e.symm '' Metric.sphere 0 ρ) = Set.range fun t : ℝ => φ (tiltedBand 0 (t, 0)) := by
  have hp := isSmoothlyFibred_of_isSectioned hfib hps
  -- the centre of the disc is an interior point of the surface, under a fibre chart
  have hy₀ : e.symm 0 ∈ e.source := e.map_target h0
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ e (e.symm 0) :=
    ⟨{ toPartialEquiv := e.toPartialEquiv
       open_source := e.open_source
       open_target := e.open_target
       contMDiffOn_toFun := he
       contMDiffOn_invFun := he' }, hy₀, fun _ _ => rfl⟩
  have hint₀ : (𝓡∂ 2).IsInteriorPoint (e.symm 0) :=
    (hloc.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint
  obtain ⟨e₀, ψ₀, hψ₀, hy₀e⟩ := hp.1 (s (e.symm 0)) (hps.isInteriorPoint_section hint₀)
  rw [hps.proj_section] at hy₀e
  obtain ⟨he₀, -⟩ := hp.2 e₀ ψ₀ hψ₀
  -- a small closed disc around the centre
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1
    (e.isOpen_inter_preimage_symm e₀.open_source) 0 ⟨h0, hy₀e⟩
  set r : ℝ := min (ε / 2) 1 with hr_def
  have hr : 0 < r := lt_min (half_pos hε) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      e.target ∩ e.symm ⁻¹' e₀.source :=
    (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hεsub
  -- the zero section is bounded over the disc
  have hK : IsCompact (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    (isCompact_closedBall 0 r).image_of_continuousOn
      (e.continuousOn_symm.mono fun v hv => (hsub hv).1)
  obtain ⟨Z, hZ⟩ := hψ₀.exists_forall_section_ne hps hK (by
    rintro _ ⟨v, hv, rfl⟩
    exact (hsub hv).2)
  -- the chart
  obtain ⟨hφ₀, hproj, g, hg, hgφ⟩ :=
    exists_leftInverse_over_disc hψ₀ hps he he' he₀ hr hsub (Z + 4)
  obtain ⟨τ, hτ, hball⟩ := exists_isOrientedBall_of_leftInverse o hE hφ₀ hg hgφ
  have hs13 : (3 : ℝ) < Real.sqrt 13 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hρ0 : 0 < r * (3 / Real.sqrt 13) := by positivity
  have hρr : r * (3 / Real.sqrt 13) ≤ r := by
    have h1 : 3 / Real.sqrt 13 ≤ 1 := (div_le_one (by positivity)).2 hs13.le
    nlinarith
  have hsph : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (r * (3 / Real.sqrt 13)) ⊆
      Metric.closedBall 0 r :=
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρr)
  -- the image of the core of the standard annulus
  have hcirc : ∀ t : ℝ,
      ψ₀ (planeLift (e₀ (e.symm (r • OpenPartialHomeomorph.univUnitBall (planeCoordinates
        (!₂[tiltedBand 0 (t, 0) 0, τ * tiltedBand 0 (t, 0) 1, tiltedBand 0 (t, 0) 2] :
          EuclideanSpace ℝ (Fin 3)))))) + heightLift (Z + 4 +
        (!₂[tiltedBand 0 (t, 0) 0, τ * tiltedBand 0 (t, 0) 1, tiltedBand 0 (t, 0) 2] :
          EuclideanSpace ℝ (Fin 3)) 2)) =
      ψ₀ (planeLift (e₀ (e.symm ((r * (3 / Real.sqrt 13)) •
        (!₂[Real.cos (2 * Real.pi * t), τ * Real.sin (2 * Real.pi * t)] :
          EuclideanSpace ℝ (Fin 2))))) + heightLift (Z + 4)) := by
    intro t
    have hq0 : tiltedBand 0 (t, 0) 0 = 3 / 2 * Real.cos (2 * Real.pi * t) := by
      simp [tiltedBand]
    have hq1 : tiltedBand 0 (t, 0) 1 = 3 / 2 * Real.sin (2 * Real.pi * t) := by
      simp [tiltedBand]
    have hq2 : tiltedBand 0 (t, 0) 2 = 0 := by
      simp [tiltedBand]
    have hpc : planeCoordinates
        (!₂[tiltedBand 0 (t, 0) 0, τ * tiltedBand 0 (t, 0) 1, tiltedBand 0 (t, 0) 2] :
          EuclideanSpace ℝ (Fin 3)) =
        !₂[3 / 2 * Real.cos (2 * Real.pi * t), τ * (3 / 2 * Real.sin (2 * Real.pi * t))] := by
      rw [planeCoordinates_apply, hq0, hq1]
      ext i
      fin_cases i <;> simp
    have h2 : (!₂[tiltedBand 0 (t, 0) 0, τ * tiltedBand 0 (t, 0) 1, tiltedBand 0 (t, 0) 2] :
        EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      simpa using hq2
    rw [hpc, h2, smul_univUnitBall_circle r hτ, add_zero]
  refine ⟨r * (3 / Real.sqrt 13), _, e₀.source,
    fun y => ψ₀ (planeLift (e₀ y) + heightLift (Z + 4)), hρ0, hρr.trans hr1, hball,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the ball misses the zero section
    rintro y ⟨q, hq, hqy⟩
    refine hZ _ ?_ ?_ y hqy.symm
    · rw [hproj]
      exact mem_image_of_mem _
        (Metric.ball_subset_closedBall (smul_univUnitBall_mem_ball hr _))
    · have h2 : (!₂[q 0, τ * q 1, q 2] : EuclideanSpace ℝ (Fin 3)) 2 = q 2 := by simp
      rw [planeLift_add_heightLift_apply_two, h2]
      have h3 := (abs_le.1 (hq 2)).1
      linarith
  · -- the circle lies in the domain of the lift
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub (hsph hw)).2
  · -- the lift is smooth
    exact hψ₀.contMDiff.comp_contMDiffOn
      ((planeLift.contDiff.contMDiff.comp_contMDiffOn he₀).add contMDiffOn_const)
  · intro y hy
    refine ⟨?_, hψ₀.isInteriorPoint _⟩
    rw [hψ₀.proj, shadow_planeLift_add_heightLift, e₀.left_inv hy]
  · -- the lift maps the circle onto the image of the core
    ext x
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨t, rfl⟩ := exists_eq_smul_cos_sin hρ0 hτ hw
      exact ⟨t, hcirc t⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, smul_cos_sin_mem_sphere hρ0.le hτ _, rfl⟩, (hcirc t).symm⟩

end Skein.Fibred
