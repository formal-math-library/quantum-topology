/-
The band over an arc in the product of a surface with the circle.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Manifold.CircleExp

/-!
# The product of an arc with the circle as a framed link

For a smooth embedded arc in the interior of a manifold `F` the product of the arc with the circle
is an embedded annulus in `F × S¹`, hence a framed link with one component.

## Main results

* `Published3.ArcTimesCircle.isBandFamily_band`: the annulus.
* `Published3.ArcTimesCircle.exists_framedLink`: the framed link.
* `Published3.ArcTimesCircle.exists_framedLink_segment`: the case of a segment of the plane.
-/

open Set Real
open scoped Manifold ContDiff

namespace Published3.ArcTimesCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The band over the arc `c` in the product with the circle: the first parameter runs round the
circle, the second along the arc. -/
noncomputable def band (c : ℝ → F) (_ : Fin 1) (q : ℝ × ℝ) : F × Circle :=
  (c q.2, Circle.exp (2 * π * q.1))

omit [TopologicalSpace F] in
/-- The band over an arc sweeps out the product of the arc with the circle. -/
theorem bandSet_band (c : ℝ → F) : Skein.bandSet (band c) = (c '' Icc (-1) 1) ×ˢ univ := by
  ext ⟨x, z⟩
  constructor
  · rintro ⟨i, s, t, ht, h⟩
    exact ⟨⟨t, abs_le.1 ht, congrArg Prod.fst h⟩, trivial⟩
  · rintro ⟨⟨t, ht, rfl⟩, -⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    exact ⟨0, s / (2 * π), t, abs_le.2 ht, by simp only [band, mul_div_cancel₀ s two_pi_pos.ne']⟩

/-- The band over a smooth arc is smooth, and its differential is that of the arc and of the turn
round the circle. -/
theorem mfderiv_band {c : ℝ → F} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (i : Fin 1) (s t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 1)) ∞ (band c i) ∧
      ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 1)) (band c i) (s, t) v =
        (mfderiv 𝓘(ℝ, ℝ) I c t v.2,
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (2 * π * s)) s v.1) := by
  have he := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) two_pi_pos.ne'
  refine ⟨(hc.comp contDiff_snd.contMDiff).prodMk (he.contMDiff.comp contDiff_fst.contMDiff),
    fun v => ?_⟩
  exact DFunLike.congr_fun (((hc.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt.comp (s, t)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t))).hasMFDerivAt).prodMk
      ((he.contMDiff.mdifferentiableAt (x := s) (by simp)).hasMFDerivAt.comp (s, t)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, t))).hasMFDerivAt)).mfderiv v

/-- **The band over an arc.** The band over a smooth embedded arc in the interior of a manifold is
an embedded annulus. -/
theorem isBandFamily_band {c : ℝ → F} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hinj : InjOn c (Icc (-1) 1))
    (hne : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I c t ≠ 0)
    (hint : ∀ t ∈ Icc (-1 : ℝ) 1, I.IsInteriorPoint (c t)) :
    Skein.IsBandFamily (I.prod (𝓡 1)) (band c) := by
  have hπ : 2 * π ≠ 0 := two_pi_pos.ne'
  refine ⟨fun i => (mfderiv_band hc i 0 0).1, fun _ s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩
  · simp only [band, mul_add, mul_one, Circle.exp_add_two_pi]
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' := ((mfderiv_band hc i s t).2 v).symm.trans hv
    have hv₁ : mfderiv 𝓘(ℝ, ℝ) I c t v.2 = 0 := congrArg Prod.fst hv'
    have hv₂ : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (2 * π * s)) s v.1 = 0 :=
      congrArg Prod.snd hv'
    refine Prod.ext ?_ ?_
    · have he := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) hπ s
      exact (he.mfderivToContinuousLinearEquiv (by simp)).injective
        (hv₂.trans (ContinuousLinearMap.map_zero _).symm)
    · by_contra h0
      have h₃ : v.2 • mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ) = 0 := by
        refine (ContinuousLinearMap.map_smul _ v.2 (1 : ℝ)).symm.trans ?_
        rw [smul_eq_mul, mul_one]
        exact hv₁
      exact hne t (abs_le.1 ht) (ContinuousLinearMap.ext_ring ((smul_eq_zero.1 h₃).resolve_left h0))
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    refine ⟨Subsingleton.elim _ _, hinj (abs_le.1 ht) (abs_le.1 ht') (congrArg Prod.fst h),
      -m, mul_left_cancel₀ hπ ?_⟩
    push_cast
    linarith
  · have h : band c i (s, t) ∈ I.interior F ×ˢ (𝓡 1).interior Circle :=
      ⟨hint t (abs_le.1 ht), BoundarylessManifold.isInteriorPoint⟩
    rwa [← ModelWithCorners.interior_prod] at h

/-- The product of the circle with a smooth embedded arc in the interior of a manifold is a framed
link. -/
theorem exists_framedLink [IsManifold I ∞ F] [T2Space F] {c : ℝ → F}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hinj : InjOn c (Icc (-1) 1))
    (hne : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I c t ≠ 0)
    (hint : ∀ t ∈ Icc (-1 : ℝ) 1, I.IsInteriorPoint (c t)) :
    ∃ L : Skein.FramedLink (I.prod (𝓡 1)) (F × Circle),
      (L : Set (F × Circle)) = (c '' Icc (-1) 1) ×ˢ univ :=
  ⟨⟨_, 1, _, isBandFamily_band hc hinj hne hint, rfl⟩, bandSet_band c⟩

/-- The differential of the segment of the plane through `x` with the direction `v`. -/
theorem hasMFDerivAt_segment (x v : ℂ) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => x + t * v) t
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
  have h : HasDerivAt (fun t : ℝ => x + t * v) v t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const v).const_add x
  exact h.hasFDerivAt.hasMFDerivAt

/-- A segment of the plane is a regular curve. -/
theorem mfderiv_segment_ne_zero (x : ℂ) {v : ℂ} (hv : v ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => x + t * v) t ≠ 0 := fun h0 => hv (by
  rw [(hasMFDerivAt_segment x v t).mfderiv] at h0
  exact (one_smul ℝ v).symm.trans (DFunLike.congr_fun h0 (1 : ℝ)))

/-- The product of the circle with a segment of the plane is a framed link. -/
theorem exists_framedLink_segment (x : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ∃ L : Skein.FramedLink (𝓘(ℝ, ℂ).prod (𝓡 1)) (ℂ × Circle),
      (L : Set (ℂ × Circle)) = ((fun t : ℝ => x + t * v) '' Icc (-1) 1) ×ˢ univ :=
  exists_framedLink (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff
    (fun t _ t' _ h => by simpa [hv] using h) (fun t _ => mfderiv_segment_ne_zero x hv t)
    fun _ _ => BoundarylessManifold.isInteriorPoint

end Published3.ArcTimesCircle
