/-
Loops on smooth surfaces: parametrisations, the topological and the interior forms, examples.
-/
import Canon.Surface.SmoothLoop
import Canon.Surface.SmoothMulticurve
import Canon.Lemmas.Surface.CircleImmersion
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Loops on smooth surfaces

Facts about `Surface.IsSmoothLoop`, the image of a smooth embedding of the circle.

## Main statements

* `Surface.IsSmoothLoop.isSimpleClosedCurve`: a loop is a simple closed curve.
* `Surface.isSmoothLoop_range_of_periodic`, `Surface.IsSmoothLoop.exists_periodic`: the loops are
  the images of the smooth closed curves of period `2π` on the line with nowhere vanishing
  velocity that take the same value only at parameters differing by a multiple of `2π`.
* `Surface.isSmoothSimpleClosedCurve_iff_isSmoothLoop`: on a surface modelled on the half-plane,
  the smooth simple closed curves of `Surface.IsSmoothSimpleClosedCurve` are the loops in the
  interior.
* `Surface.IsSmoothLoop.image_diffeomorph`: diffeomorphisms carry loops to loops.
* `Surface.isSmoothLoop_sphere`, `Surface.isSmoothLoop_torus_meridian`,
  `Surface.isSmoothLoop_range_holeLoop`: round circles in the plane, the meridians of the torus
  and the boundary circles of the holes of the standard closed surfaces are loops.
* `Surface.not_isSmoothLoop_of_re_im_min`: a subset of the plane with a corner is not a loop.
-/

open scoped Manifold ContDiff
open Set Function

namespace Surface

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  [T2Space S] [IsManifold I ∞ S] [T2Space S'] [IsManifold I' ∞ S']

/-- A loop is a simple closed curve: a smooth embedding of the circle is a topological
embedding. -/
theorem IsSmoothLoop.isSimpleClosedCurve {C : Set S} (h : IsSmoothLoop I C) :
    IsSimpleClosedCurve C := by
  obtain ⟨γ, hsm, hinj, -, rfl⟩ := h
  exact ⟨γ, (hsm.continuous.isClosedEmbedding hinj).isEmbedding, rfl⟩

/-- The image of a smooth closed curve of period `2π` on the line, with nowhere vanishing
velocity, which takes the same value at two parameters only if they differ by a multiple of
`2π`, is a loop. -/
theorem isSmoothLoop_range_of_periodic {γ : ℝ → S} (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : Periodic γ (2 * Real.pi)) (hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    IsSmoothLoop I (range γ) := by
  obtain ⟨e, he, hd', hr, hexp⟩ := CircleImmersion.exists_of_periodic hsm hper hd
  refine ⟨e, he, fun z w hzw => ?_, hd', hr⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  rw [hexp, hexp] at hzw
  obtain ⟨k, hk⟩ := hinj s t hzw
  exact Circle.exp_eq_exp.mpr ⟨k, by linarith⟩

/-- Every loop is the image of a smooth closed curve of period `2π` on the line, with nowhere
vanishing velocity, which takes the same value at two parameters only if they differ by a
multiple of `2π`. -/
theorem IsSmoothLoop.exists_periodic {C : Set S} (h : IsSmoothLoop I C) :
    ∃ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ range γ = C := by
  obtain ⟨e, hsm, hinj, hd, rfl⟩ := h
  refine ⟨e ∘ Circle.exp, hsm.comp contMDiff_circleExp, Circle.periodic_exp.comp e,
    fun t => Manifold.mfderiv_comp_circleExp_ne_zero (hsm.mdifferentiableAt (by simp)) (hd _),
    fun s t hst => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hinj hst)
    exact ⟨m, by linarith⟩
  · rw [range_comp, Circle.exp_surjective.range_eq, image_univ]

/-- A diffeomorphism carries loops to loops. -/
theorem IsSmoothLoop.image_diffeomorph {C : Set S} (h : IsSmoothLoop I C)
    (φ : S ≃ₘ^∞⟮I, I'⟯ S') : IsSmoothLoop I' (φ '' C) := by
  obtain ⟨γ, hsm, hinj, hd, rfl⟩ := h
  refine ⟨φ ∘ γ, φ.contMDiff.comp hsm, φ.injective.comp hinj, fun z => ?_, range_comp φ γ⟩
  have hφγ : MDifferentiableAt (𝓡 1) I' (φ ∘ γ) z :=
    (φ.contMDiff.comp hsm).mdifferentiableAt (by simp)
  have hsymm : MDifferentiableAt I' I φ.symm ((φ ∘ γ) z) :=
    φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hcomp : φ.symm ∘ (φ ∘ γ) = γ := by
    funext w
    simp
  have h1 := mfderiv_comp z hsymm hφγ
  rw [hcomp] at h1
  have h2 := hd z
  rw [h1] at h2
  exact Injective.of_comp (f := mfderiv I' I φ.symm ((φ ∘ γ) z)) h2

/-- A diffeomorphism preserves and reflects loops. -/
theorem isSmoothLoop_image_diffeomorph_iff (φ : S ≃ₘ^∞⟮I, I'⟯ S') {C : Set S} :
    IsSmoothLoop I' (φ '' C) ↔ IsSmoothLoop I C := by
  refine ⟨fun h => ?_, fun h => h.image_diffeomorph φ⟩
  have h1 := h.image_diffeomorph φ.symm
  have h2 : φ.symm '' (φ '' C) = C := by
    rw [← image_comp]
    convert image_id C
    simp
  rwa [h2] at h1

end General

section HalfPlane

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- On a surface modelled on the half-plane, the smooth simple closed curves of
`Surface.IsSmoothSimpleClosedCurve`, given by curves of period `1` on the line, are the loops
that lie in the interior of the surface. -/
theorem isSmoothSimpleClosedCurve_iff_isSmoothLoop {C : Set F} :
    IsSmoothSimpleClosedCurve C ↔
      IsSmoothLoop (𝓡∂ 2) C ∧ ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x := by
  constructor
  · rintro ⟨γ, hsm, hper, himm, hinj, hint, rfl⟩
    refine ⟨?_, ?_⟩
    · have hsm' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ (t / (2 * Real.pi)) :=
        hsm.comp (contDiff_id.div_const (2 * Real.pi)).contMDiff
      have h := isSmoothLoop_range_of_periodic hsm' (periodic_comp_div_two_pi hper)
        (mfderiv_comp_div_two_pi_ne_zero hsm himm)
        (fun s t hst => exists_sub_eq_of_comp_div_two_pi hinj hst)
      rwa [range_comp_div_two_pi] at h
    · rintro x ⟨t, rfl⟩
      exact hint t
  · rintro ⟨h, hint⟩
    obtain ⟨γ, hsm, hper, hd, hinj, rfl⟩ := h.exists_periodic
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    refine ⟨fun t => γ (2 * Real.pi * t), hsm.comp (contDiff_const.mul contDiff_id).contMDiff,
      fun t => ?_, fun t => ?_, fun t t' htt' => ?_, fun t => hint _ ⟨_, rfl⟩, ?_⟩
    · show γ (2 * Real.pi * (t + 1)) = γ (2 * Real.pi * t)
      rw [mul_add, mul_one, hper]
    · have h1 := CircleImmersion.mfderiv_comp_mul_ne_zero hsm hpi (hd (2 * Real.pi * t))
      exact Manifold.injective_of_ne_zero_of_finrank_eq_one (V := ℝ)
        (W := EuclideanSpace ℝ (Fin 2))
        (A := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (2 * Real.pi * t)) t) (by simp) h1
    · obtain ⟨k, hk⟩ := hinj _ _ htt'
      refine ⟨-k, ?_⟩
      have h1 : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
      have h2 := mul_left_cancel₀ hpi h1
      push_cast
      linarith
    · ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨t, rfl⟩
        refine ⟨t / (2 * Real.pi), ?_⟩
        show γ (2 * Real.pi * (t / (2 * Real.pi))) = γ t
        rw [mul_div_cancel₀ _ hpi]

/-- A curve that bounds a smooth disc, a trivial loop, is a loop. -/
theorem BoundsSmoothDisk.isSmoothLoop {C : Set F} (h : BoundsSmoothDisk C) :
    IsSmoothLoop (𝓡∂ 2) C :=
  (isSmoothSimpleClosedCurve_iff_isSmoothLoop.1 h.isSmoothSimpleClosedCurve).1

end HalfPlane

/-! ### The plane -/

/-- The round circle of centre `c` and radius `r > 0` in the plane is a loop. -/
theorem isSmoothLoop_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSmoothLoop 𝓘(ℝ, ℂ) (Metric.sphere c r) := by
  have hf : ContDiff ℝ ∞ fun t : ℝ => c + r * Complex.exp (t * Complex.I) :=
    contDiff_const.add (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  have hper : Periodic (fun t : ℝ => c + r * Complex.exp (t * Complex.I)) (2 * Real.pi) := by
    intro t
    show c + r * Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      c + r * Complex.exp (t * Complex.I)
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c + r * Complex.exp (t * Complex.I))
      (r * (Complex.exp (t * Complex.I) * Complex.I)) t := by
    intro t
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact (((Complex.hasDerivAt_exp _).comp t h3).const_mul (r : ℂ)).const_add c
  have hne : ∀ t : ℝ, (r : ℂ) * (Complex.exp (t * Complex.I) * Complex.I) ≠ 0 := fun t =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
      (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  have h := isSmoothLoop_range_of_periodic (I := 𝓘(ℝ, ℂ)) hf.contMDiff hper
    (fun t => CircleImmersion.mfderiv_ne_zero_of_hasDerivAt (hd t) (hne t)) (fun s t hst => ?_)
  · convert h using 1
    ext w
    simp only [mem_sphere_iff_norm, mem_range]
    constructor
    · intro hw
      have hw' : ‖(w - c) / r‖ = 1 := by
        rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
      obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 hw'
      refine ⟨θ, ?_⟩
      rw [hθ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]
    · rintro ⟨t, rfl⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  · have h1 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := by
      have h2 : (r : ℂ) * Complex.exp (s * Complex.I) = r * Complex.exp (t * Complex.I) :=
        add_left_cancel hst
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have h3 : ((s - t : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [sub_mul, hn]
      ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3

/-- A subset of the plane on which both coordinates take their least value at one of its
points, a corner, is not a loop: a smooth curve through the corner has zero velocity there. -/
theorem not_isSmoothLoop_of_re_im_min {C : Set ℂ} {p : ℂ} (hp : p ∈ C)
    (hre : ∀ z ∈ C, p.re ≤ z.re) (him : ∀ z ∈ C, p.im ≤ z.im) : ¬ IsSmoothLoop 𝓘(ℝ, ℂ) C := by
  rintro ⟨γ, hsm, -, hd, hr⟩
  exact CircleImmersion.not_exists_of_re_im_min hp hre him ⟨γ, hsm, hd, hr⟩

/-! ### The torus and the standard closed surfaces -/

/-- A meridian `Circle × {w}` of the torus is a loop. -/
theorem isSmoothLoop_torus_meridian (w : Circle) :
    IsSmoothLoop ((𝓡 1).prod (𝓡 1)) (range fun z : Circle => (z, w)) := by
  have hsm : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ fun z : Circle => (z, w) :=
    contMDiff_id.prodMk contMDiff_const
  have hfst : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (Prod.fst : Circle × Circle → Circle) :=
    contMDiff_fst
  refine ⟨fun z => (z, w), hsm, fun z z' h => (Prod.mk.inj h).1, fun z => ?_, rfl⟩
  refine CircleImmersion.injective_mfderiv_of_comp (I' := 𝓡 1) (φ := Prod.fst)
    (hfst.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp)) ?_
  have hcomp : (Prod.fst ∘ fun z : Circle => (z, w)) = id := rfl
  rw [hcomp, mfderiv_id]
  exact injective_id

/-- On the standard closed surface of genus `g`, the boundary circle of the `i`-th hole is a
loop. -/
theorem isSmoothLoop_range_holeLoop (g : ℕ) (i : Fin g) :
    IsSmoothLoop (𝓡 2) (range (holeLoop g i)) := by
  have hr := holeRadius_pos i
  have hpar : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (holeParam g i) := by
    have h1 : ContDiff ℝ ∞ fun w : ℂ =>
        (!₂[holeCentre g i + holeRadius g * w.re, holeRadius g * w.im, 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
      have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
      rw [contDiff_euclidean]
      intro k
      fin_cases k
      · change ContDiff ℝ ∞ fun w : ℂ => holeCentre g i + holeRadius g * w.re
        exact contDiff_const.add (contDiff_const.mul hre)
      · change ContDiff ℝ ∞ fun w : ℂ => holeRadius g * w.im
        exact contDiff_const.mul him
      · change ContDiff ℝ ∞ fun _ : ℂ => (0 : ℝ)
        exact contDiff_const
    exact h1.contMDiff.comp Manifold.contMDiff_circle_coe
  have hsm : ContMDiff (𝓡 1) (𝓡 2) ∞ (holeLoop g i) :=
    contMDiff_standard_of_comp_val g hpar
  refine ⟨holeLoop g i, hsm, holeLoop_injective g i, fun z => ?_, rfl⟩
  refine CircleImmersion.injective_mfderiv_of_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (φ := (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)))
    ((contMDiff_standard_val g).mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp)) ?_
  have hφ : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      ((((q 0 - holeCentre g i) / holeRadius g : ℝ) : ℂ) +
        ((q 1 / holeRadius g : ℝ) : ℂ) * Complex.I) := by
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    exact (Complex.ofRealCLM.contDiff.comp ((h0.sub contDiff_const).div_const _)).add
      ((Complex.ofRealCLM.contDiff.comp (h1.div_const _)).mul contDiff_const)
  refine CircleImmersion.injective_mfderiv_of_comp (I' := 𝓘(ℝ, ℂ)) (γ := holeParam g i)
    (hφ.contMDiff.mdifferentiableAt (by simp)) (hpar.mdifferentiableAt (by simp)) ?_
  have hcomp : ((fun q : EuclideanSpace ℝ (Fin 3) =>
      ((((q 0 - holeCentre g i) / holeRadius g : ℝ) : ℂ) +
        ((q 1 / holeRadius g : ℝ) : ℂ) * Complex.I)) ∘ holeParam g i) =
      fun z : Circle => (z : ℂ) := by
    funext z
    apply Complex.ext
    · simp [holeParam, hr.ne']
    · simp [holeParam, hr.ne']
  rw [hcomp]
  exact CircleImmersion.injective_mfderiv_coe z

end Surface
