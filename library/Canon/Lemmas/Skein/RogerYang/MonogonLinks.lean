/-
Bands in polar coordinates of the thickened plane, around a moving centre.
-/
import Canon.Lemmas.Skein.RogerYang.PlaneLinks
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Bands in polar coordinates

A band of the thickened plane over the polar graph `r = R t + α s`, `θ = 2 π t + θ₀` around the
centre `(0, c)`, at the height `Z t + β s`.  These bands carry the monogon at a puncture, its two
resolutions and their isotopies to round loops.

## Main results

* `Skein.RogerYang.Monogon.isLinkParam_band`: a closed polar band off the puncture `(0, 0)` is a
  generalized framed link.
* `Skein.RogerYang.Monogon.isLinkParam_monogon`: the polar band over one full turn from the
  puncture back to it, at the heights `-1` and `1`, is a generalized framed link.
* `Skein.RogerYang.Monogon.isOrientedBall_chart`: the exponential polar chart around the centre
  `(0, 1)` is an oriented coordinate ball.
-/

noncomputable section

namespace Skein.RogerYang.Monogon

open scoped Manifold ContDiff
open Set Real Plane

/-- The point at the distance `r` from `(0, c)` at the angle `θ`, counted anticlockwise from the
downward direction. -/
def pos (c r θ : ℝ) : E2 :=
  point (r * sin θ) (c - r * cos θ)

/-- The polar coordinates are periodic in the angle. -/
theorem pos_add_int_mul_two_pi (c r θ : ℝ) (k : ℤ) : pos c r (θ + k * (2 * π)) = pos c r θ := by
  simp [pos, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

/-- Two points with positive radii are equal only if the radii are equal and the angles differ by
a multiple of a full turn. -/
theorem exists_int_of_pos_eq {c r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : pos c r θ = pos c r' θ') : r = r' ∧ ∃ k : ℤ, θ' = θ + k * (2 * π) := by
  obtain ⟨h1, h2⟩ := point_eq_iff.1 h
  have h3 : r * cos θ = r' * cos θ' := by linarith
  have hsq : (r - r') * (r + r') = 0 := by
    linear_combination (r * sin θ + r' * sin θ') * h1 + (r * cos θ + r' * cos θ') * h3 -
      r ^ 2 * sin_sq_add_cos_sq θ + r' ^ 2 * sin_sq_add_cos_sq θ'
  have e : r = r' := sub_eq_zero.1 ((mul_eq_zero.1 hsq).resolve_right (by linarith))
  subst e
  have h4 : cos (θ' - θ) = 1 := by
    rw [cos_sub, ← mul_left_cancel₀ hr.ne' h1, ← mul_left_cancel₀ hr.ne' h3]
    linear_combination sin_sq_add_cos_sq θ
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h4
  exact ⟨rfl, k, by linarith⟩

/-- The point `(0, 0)` is reached only at the angle of the downward direction, when the radius is
the height of the centre. -/
theorem exists_int_of_pos_eq_zero {c r θ : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (h : pos c r θ = point 0 0) : r = c ∧ ∃ k : ℤ, θ = k * (2 * π) := by
  obtain ⟨h1, h2⟩ := point_eq_iff.1 h
  have hs : sin θ = 0 := (mul_eq_zero.1 h1).resolve_left hr.ne'
  rcases sin_eq_zero_iff_cos_eq.1 hs with h3 | h3
  · obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h3
    exact ⟨by rw [h3] at h2; linarith, k, hk.symm⟩
  · rw [h3] at h2
    linarith

/-- The polar band of the radius `R t + α s` at the height `Z t + β s` around `(0, c)`. -/
def band (c θ₀ α β : ℝ) (R Z : ℝ → ℝ) (p : ℝ × ℝ) : E2 × ℝ :=
  (pos c (R p.1 + α * p.2) (2 * π * p.1 + θ₀), Z p.1 + β * p.2)

/-- A family of points with smooth polar coordinates and height is smooth. -/
theorem contMDiff_pos_prodMk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c r θ h : X → ℝ} (hc : ContDiff ℝ ∞ c) (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ)
    (hh : ContDiff ℝ ∞ h) :
    ContMDiff 𝓘(ℝ, X) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun x => (pos (c x) (r x) (θ x), h x) := by
  refine ContMDiff.prodMk (contMDiff_iff_contDiff.2 ?_) (contMDiff_iff_contDiff.2 hh)
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [pos, point] using hr.mul hθ.sin
  · simpa [pos, point] using hc.sub (hr.mul hθ.cos)

variable {c θ₀ α β : ℝ} {R Z : ℝ → ℝ}

/-- A polar band is smooth. -/
theorem contMDiff_band (hR : ContDiff ℝ ∞ R) (hZ : ContDiff ℝ ∞ Z) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (band c θ₀ α β R Z) :=
  contMDiff_pos_prodMk contDiff_const ((hR.comp contDiff_fst).add (by fun_prop)) (by fun_prop)
    ((hZ.comp contDiff_fst).add (by fun_prop))

/-- A polar band with positive radius and one of `α`, `β` nonzero is an immersion. -/
theorem injective_mfderiv_band (hR : ContDiff ℝ ∞ R) (hZ : ContDiff ℝ ∞ Z)
    (hne : α ≠ 0 ∨ β ≠ 0) {p : ℝ × ℝ} (hp : 0 < R p.1 + α * p.2) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (band c θ₀ α β R Z) p) := by
  set f := band c θ₀ α β R Z
  set Lr : ℝ × ℝ →L[ℝ] ℝ :=
    deriv R p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + α • ContinuousLinearMap.snd ℝ ℝ ℝ with hLr
  set Lh : ℝ × ℝ →L[ℝ] ℝ :=
    deriv Z p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ with hLh
  set Lt : ℝ × ℝ →L[ℝ] ℝ := (2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ with hLt
  have hlin : ∀ (F : ℝ → ℝ) (γ : ℝ), ContDiff ℝ ∞ F →
      HasFDerivAt (fun q : ℝ × ℝ => F q.1 + γ * q.2)
        (deriv F p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + γ • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun F γ hF => ((hF.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_fst).add (hasFDerivAt_snd.const_mul γ)
  have hr : HasFDerivAt (fun q : ℝ × ℝ => R q.1 + α * q.2) Lr p := hlin R α hR
  have hh : HasFDerivAt (fun q : ℝ × ℝ => Z q.1 + β * q.2) Lh p := hlin Z β hZ
  have ht : HasFDerivAt (fun q : ℝ × ℝ => 2 * π * q.1 + θ₀) Lt p :=
    ((hasFDerivAt_fst (p := p)).const_mul (2 * π)).add_const θ₀
  have hfd : DifferentiableAt ℝ f p := by
    refine DifferentiableAt.prodMk (differentiableAt_euclidean.2 fun i => ?_) hh.differentiableAt
    fin_cases i
    · exact (hr.mul ht.sin).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [pos, point])
    · exact ((hr.mul ht.cos).const_sub c).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [pos, point])
  have hM : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p (fderiv ℝ f p) := by
    rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hfd.hasFDerivAt.hasMFDerivAt
  rw [hM.mfderiv]
  refine (injective_iff_map_eq_zero (fderiv ℝ f p)).2 fun v hv => ?_
  set r := R p.1 + α * p.2
  set θ := 2 * π * p.1 + θ₀
  have hx : (r • (cos θ • Lt) + sin θ • Lr) v = 0 := by
    have h := ((((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp p hfd.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [f, band, pos, point])).unique
          (hr.mul ht.sin)
    rw [← h]
    simp [hv]
  have hy : (-(r • (-sin θ • Lt) + cos θ • Lr)) v = 0 := by
    have h := ((((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp p hfd.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [f, band, pos, point])).unique
          ((hr.mul ht.cos).const_sub c)
    rw [← h]
    simp [hv]
  have hz : Lh v = 0 := by
    have h := (((ContinuousLinearMap.snd ℝ E2 ℝ).hasFDerivAt.comp p
      hfd.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [f, band])).unique hh
    rw [← h]
    simp [hv]
  simp only [add_apply, neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hx hy
  have h1 : r * Lt v = 0 := by
    linear_combination cos θ * hx + sin θ * hy - r * Lt v * sin_sq_add_cos_sq θ
  have h2 : Lr v = 0 := by
    linear_combination sin θ * hx - cos θ * hy - Lr v * sin_sq_add_cos_sq θ
  have h3 : v.1 = 0 := by
    simpa [hLt, hp.ne', pi_ne_zero] using h1
  simp [hLr, h3] at h2
  simp [hLh, h3] at hz
  rcases hne with h | h
  · exact Prod.ext h3 (h2.resolve_left h)
  · exact Prod.ext h3 (hz.resolve_left h)

/-- Two points of a polar band with positive radii coincide only if their band variables agree up
to the period. -/
theorem band_eq_band {t s t' s' : ℝ} (hp : 0 < R t + α * s) (hp' : 0 < R t' + α * s')
    (h : band c θ₀ α β R Z (t, s) = band c θ₀ α β R Z (t', s')) :
    ∃ k : ℤ, t' = t + k ∧ R t + α * s = R t' + α * s' ∧ Z t + β * s = Z t' + β * s' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨hr, k, hk⟩ := exists_int_of_pos_eq hp hp' h1
  refine ⟨k, ?_, hr, h2⟩
  have : 2 * π * (t' - t - k) = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]

/-- A polar band of periodic radius and height is periodic. -/
theorem band_add_one (hR : Function.Periodic R 1) (hZ : Function.Periodic Z 1) (t s : ℝ) :
    band c θ₀ α β R Z (t + 1, s) = band c θ₀ α β R Z (t, s) := by
  have e : 2 * π * (t + 1) + θ₀ = 2 * π * t + θ₀ + ((1 : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  simp only [band, e, pos_add_int_mul_two_pi, hR t, hZ t]

/-- A closed polar band around a centre of nonnegative height, which passes below the centre at
another radius than that height, is a generalized framed link of the once punctured plane. -/
theorem isLinkParam_band (hR : ContDiff ℝ ∞ R) (hZ : ContDiff ℝ ∞ Z)
    (hR1 : Function.Periodic R 1) (hZ1 : Function.Periodic Z 1) (hne : α ≠ 0 ∨ β ≠ 0)
    (hpos : ∀ t s, |s| ≤ 1 → 0 < R t + α * s) (hc : 0 ≤ c)
    (hV : ∀ s, |s| ≤ 1 → R (1 / 2) + α * s ≠ c) :
    IsLinkParam ({point 0 0} : Set E2) (fun _ : Fin 1 => band c (-π) α β R Z)
      (fun j : Fin 0 => j.elim0) := by
  refine ⟨⟨fun _ => contMDiff_band hR hZ, fun _ => band_add_one hR1 hZ1,
    fun _ t s hs => injective_mfderiv_band hR hZ hne (hpos t s hs),
    fun i j t s t' s' hs hs' h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩, ?_, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp [arcBandSet]⟩
  · obtain ⟨k, rfl, hr, hh⟩ := band_eq_band (hpos t s hs) (hpos t' s' hs') h
    have e1 : R (t + k) = R t := by simpa using hR1.int_mul k t
    have e2 : Z (t + k) = Z t := by simpa using hZ1.int_mul k t
    rw [e1] at hr
    rw [e2] at hh
    refine ⟨Subsingleton.elim i j, ?_, k, rfl⟩
    rcases hne with h' | h'
    · exact mul_left_cancel₀ h' (by linarith)
    · exact mul_left_cancel₀ h' (by linarith)
  · rintro q ⟨i, t, s, hs, e⟩ hq
    subst e
    obtain ⟨hr, k, hk⟩ := exists_int_of_pos_eq_zero hc (hpos t s hs) hq
    have ht : t = 1 / 2 + k := by
      have : π * (2 * t - 1 - 2 * k) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left pi_ne_zero]
    rw [ht, show R (1 / 2 + k) = R (1 / 2) by simpa using hR1.int_mul k (1 / 2)] at hr
    exact hV s hs hr

/-- The height of the middle of the monogon at the angle `θ`. -/
def monogonHeight (θ : ℝ) : ℝ :=
  -1 + 2 * smoothTransition (θ - 2)

/-- The monogon: one turn around the centre `(0, 1)` from the puncture `(0, 0)` back to it. -/
def monogon : ℝ × ℝ → E2 × ℝ :=
  band 1 0 0 (1 / 4) (fun _ => 1) fun t => monogonHeight (2 * π * t)

/-- The height of the monogon is smooth. -/
theorem contDiff_monogonHeight : ContDiff ℝ ∞ fun t => monogonHeight (2 * π * t) :=
  contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))

/-- The monogon is a generalized framed link of the once punctured plane. -/
theorem isLinkParam_monogon :
    IsLinkParam ({point 0 0} : Set E2) (fun j : Fin 0 => j.elim0)
      (fun _ : Fin 1 => monogon) := by
  have h0 : monogonHeight 0 = -1 := by
    simp [monogonHeight, smoothTransition.zero_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
  have h3 : monogonHeight (2 * π) = 1 := by
    rw [monogonHeight, smoothTransition.one_of_one_le (by linarith [pi_gt_three])]
    norm_num
  refine ⟨⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩, by simp [bandSet], fun _ =>
      (contMDiff_band contDiff_const contDiff_monogonHeight).contMDiffOn, fun _ p hp => ?_,
    fun j j' p hp p' hp' h => ⟨Subsingleton.elim j j', ?_⟩, fun _ p hp => ?_,
    fun _ t _ s _ => by simp [monogon, band], fun _ t _ s _ s' _ hs => ?_, by simp [bandSet]⟩
  · simp only [monogon]
    rw [mfderivWithin_eq_mfderiv (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
      ((contMDiff_band contDiff_const contDiff_monogonHeight).mdifferentiableAt (by simp))]
    exact injective_mfderiv_band contDiff_const contDiff_monogonHeight
      (.inr (by norm_num)) (by simp)
  · obtain ⟨t, s⟩ := p
    obtain ⟨t', s'⟩ := p'
    obtain ⟨k, rfl, -, hh⟩ := band_eq_band (by simp) (by simp) h
    obtain ⟨⟨ha, hb⟩, hs1, hs2⟩ := hp
    obtain ⟨⟨ha', hb'⟩, hs1', hs2'⟩ := hp'
    simp only at ha hb hs1 hs2 ha' hb' hs1' hs2'
    have hk : k = -1 ∨ k = 0 ∨ k = 1 := by
      have l1 : ((-2 : ℤ) : ℝ) < k := by push_cast; linarith
      have l2 : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      omega
    rcases hk with rfl | rfl | rfl
    · have et : t = 1 := by push_cast at ha'; linarith
      subst et
      norm_num [h0, h3] at hh
      linarith
    · norm_num at hh ⊢
      linarith
    · have et : t = 0 := by push_cast at hb'; linarith
      subst et
      norm_num [h0, h3] at hh
      linarith
  · simp only [mem_singleton_iff, monogon, band, zero_mul, add_zero]
    constructor
    · intro h
      obtain ⟨-, k, hk⟩ := exists_int_of_pos_eq_zero zero_le_one one_pos h
      have e : p.1 = k := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
      obtain ⟨⟨ha, hb⟩, -⟩ := hp
      rw [e] at ha hb ⊢
      have h1' : (0 : ℤ) ≤ k := by exact_mod_cast ha
      have h2' : k ≤ (1 : ℤ) := by exact_mod_cast hb
      have : k = 0 ∨ k = 1 := by omega
      exact_mod_cast this
    · rintro (h | h) <;> simp [h, pos]
  · simp only [monogon, band]
    linarith

/-- The exponential polar chart around `(0, 1)`, with the puncture `(0, 0)` in the middle. -/
def chart (p : E3) : E2 × ℝ :=
  (pos 1 (exp (-p 1 / 2)) (p 0 / 2), p 2)

/-- The chart is an oriented coordinate ball. -/
theorem isOrientedBall_chart :
    IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) chart := by
  have he : chart = fun p : E3 =>
      ((fun q : E2 => pos 1 (exp (-q 1 / 2)) (q 0 / 2)) !₂[p 0, p 1], p 2) := by
    funext p
    simp [chart]
  rw [he]
  have hP : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : E2 => q i := fun i =>
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff
  have hψ : ContDiff ℝ ∞ fun q : E2 => pos 1 (exp (-q 1 / 2)) (q 0 / 2) :=
    (contDiff_piLp 2).2 fun i => by
      fin_cases i
      · simpa [pos, point] using (((hP 1).neg.div_const 2).exp).mul (((hP 0).div_const 2).sin)
      · simpa [pos, point] using contDiff_const.sub
          ((((hP 1).neg.div_const 2).exp).mul (((hP 0).div_const 2).cos))
  refine isOrientedBall_surfaceChart hψ.contMDiff (fun x => ?_) fun p hp q hq h => ?_
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    set r := exp (-x 1 / 2) with hr
    set a := x 0 / 2 with ha
    let π₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let π₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let L : E2 →L[ℝ] E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![(r * cos a / 2) • π₀ + (-(r * sin a) / 2) • π₁,
        (r * sin a / 2) • π₀ + (r * cos a / 2) • π₁])
    have hrd : HasFDerivAt (fun q : E2 => exp (-q 1 / 2)) (r • ((-1 / 2 : ℝ) • π₁)) x := by
      refine HasFDerivAt.exp ?_
      refine (((-1 / 2 : ℝ) • π₁).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => ?_)
      simp [π₁]
      ring
    have had : HasFDerivAt (fun q : E2 => q 0 / 2) ((1 / 2 : ℝ) • π₀) x := by
      refine (((1 / 2 : ℝ) • π₀).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => ?_)
      simp [π₀]
      ring
    have hL : HasFDerivAt (fun q : E2 => pos 1 (exp (-q 1 / 2)) (q 0 / 2)) L x := by
      refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
      rw [hasFDerivWithinAt_univ]
      fin_cases i
      · refine ((hrd.mul had.sin).congr_fderiv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => by simp [pos, point])
        ext v
        simp [L, π₀, π₁, hr, ha]
        ring
      · refine (((hrd.mul had.cos).const_sub 1).congr_fderiv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => by simp [pos, point])
        ext v
        simp [L, π₀, π₁, hr, ha]
        ring
    rw [hL.fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, π₀, π₁]
    have hr2 : 0 < r * r := mul_pos (exp_pos _) (exp_pos _)
    nlinarith [congrArg (fun z => r * r * z) (sin_sq_add_cos_sq a)]
  · obtain ⟨h1, k, hk⟩ := exists_int_of_pos_eq (exp_pos _) (exp_pos _) h
    have hk0 : k = 0 := by
      have := abs_le.1 (hp 0)
      have := abs_le.1 (hq 0)
      have l1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [pi_gt_three]
      have l2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [pi_gt_three]
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      omega
    subst hk0
    ext i
    fin_cases i
    · simp at hk ⊢
      linarith
    · simp at h1 ⊢
      linarith

end Skein.RogerYang.Monogon

end
