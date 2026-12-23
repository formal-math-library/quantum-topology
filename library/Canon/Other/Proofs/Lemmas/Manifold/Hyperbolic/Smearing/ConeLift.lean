import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Degree
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.GramVolume

/-!
# Maps of hyperbolic space as maps of the cone of forms

A map of hyperbolic space lifts to the map of the open cone of forms that keeps the determinant.
When a second map undoes it up to a bounded distance the lift is proper, and then it has degree
one or minus one, as the composition is properly homotopic to the identity along segments.

## Main results

* `Canon.UpperHalfSpace3.exists_degree_coneLift`
-/

noncomputable section

open MeasureTheory Matrix Set Topology Filter
open scoped MatrixGroups ContDiff

namespace Canon.UpperHalfSpace3

/-- The point on the ray of a form. -/
def rayPoint (x : Fin 4 → ℝ) : UpperHalfSpace3 := IdealTetrahedron.formPoint (coordForm x)

/-- The product is symmetric. -/
theorem formInner_comm (x y : Fin 4 → ℝ) : formInner x y = formInner y x := by
  simp only [formInner]; ring

/-- The product of multiples. -/
theorem formInner_smul_smul (a b : ℝ) (x y : Fin 4 → ℝ) :
    formInner (a • x) (b • y) = a * b * formInner x y := by
  simp only [formInner, Pi.smul_apply, smul_eq_mul]; ring

/-- The product of the forms of two points is the hyperbolic cosine of their distance. -/
theorem formInner_lorentzPoint (p q : UpperHalfSpace3) :
    formInner (lorentzPoint p) (lorentzPoint q) = Real.cosh (dist p q) := by
  have h := congrArg Complex.re (trace_toHermitian_mul_adjugate p q)
  rw [Complex.ofReal_re] at h
  have hH : ∀ r : UpperHalfSpace3, r.toHermitian.IsHermitian := fun r => by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [toHermitian, mul_comm]
  have hp := hH p
  have hq := hH q
  simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, ← hp.apply 1 0, ← hq.apply 1 0,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_eq_iff_im.1 (hp.apply 0 0),
    Complex.conj_eq_iff_im.1 (hq.apply 0 0), Complex.conj_eq_iff_im.1 (hp.apply 1 1),
    Complex.conj_eq_iff_im.1 (hq.apply 1 1)] at h
  simp [formInner, lorentzPoint, formCoords]
  linarith

/-- A form of the interior has a positive square. -/
theorem formInner_self_pos {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) : 0 < formInner x x :=
  formInner_pos hx (isConeForm_of_timelike hx)

/-- The square is continuous. -/
theorem contDiff_formInner_self : ContDiff ℝ ∞ fun x : (Fin 4 → ℝ) => formInner x x := by
  unfold formInner; fun_prop

/-- Positive multiples stay in the interior. -/
theorem smul_mem_timelike {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) {c : ℝ} (hc : 0 < c) :
    c • x ∈ timelike := by
  refine ⟨mul_pos hc hx.1, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_left hx.2 (pow_pos hc 2)]

/-- The interior is an open cone. -/
theorem isOpenCone_timelike : IsOpenCone timelike where
  isOpen := isOpen_timelike
  nonempty := ⟨_, lorentzPoint_timelike default⟩
  add_mem x hx y hy := by
    have h := smul_mem_timelike (convex_timelike hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) two_pos
    simpa [smul_add, smul_smul] using h
  smul_mem _ hx _ hc := smul_mem_timelike hx hc

/-- A form of the interior is the root of its square times the form of its point. -/
theorem eq_smul_lorentzPoint {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) :
    x = √(formInner x x) • lorentzPoint (rayPoint x) := by
  obtain ⟨c, hc, he⟩ := exists_point_of_timelike hx
  have h := formInner_lorentzPoint (rayPoint x) (rayPoint x)
  rw [dist_self, Real.cosh_zero, rayPoint, he, formInner_smul_smul] at h
  have hq := Real.mul_self_sqrt (formInner_self_pos hx).le
  have hcr : √(formInner x x) * c = 1 := by
    nlinarith [mul_pos (Real.sqrt_pos.2 (formInner_self_pos hx)) hc]
  rw [rayPoint, he, smul_smul, hcr, one_smul]

/-- The point of a multiple of the form of a point. -/
theorem rayPoint_smul_lorentzPoint {c : ℝ} (hc : 0 < c) (p : UpperHalfSpace3) :
    rayPoint (c • lorentzPoint p) = p :=
  formPoint_lorentzPoint hc p

/-- The square of a multiple of the form of a point. -/
theorem sqrt_formInner_smul_lorentzPoint {c : ℝ} (hc : 0 < c) (p : UpperHalfSpace3) :
    √(formInner (c • lorentzPoint p) (c • lorentzPoint p)) = c := by
  rw [formInner_smul_smul, formInner_lorentzPoint, dist_self, Real.cosh_zero, mul_one,
    Real.sqrt_mul_self hc.le]

/-- The product of two forms through the distance of their points. -/
theorem formInner_eq_cosh {x y : (Fin 4 → ℝ)} (hx : x ∈ timelike) (hy : y ∈ timelike) :
    formInner x y =
      √(formInner x x) * √(formInner y y) * Real.cosh (dist (rayPoint x) (rayPoint y)) := by
  conv_lhs => rw [eq_smul_lorentzPoint hx, eq_smul_lorentzPoint hy]
  rw [formInner_smul_smul, formInner_lorentzPoint]

/-- The point is continuous in the form. -/
theorem continuousOn_rayPoint : ContinuousOn rayPoint timelike := continuousOn_point

/-- The lift of a map of hyperbolic space to the cone of forms. -/
def coneLift (f : UpperHalfSpace3 → UpperHalfSpace3) (x : Fin 4 → ℝ) : (Fin 4 → ℝ) :=
  √(formInner x x) • lorentzPoint (f (rayPoint x))

/-- The lift on a multiple of the form of a point. -/
theorem coneLift_smul_lorentzPoint (f : UpperHalfSpace3 → UpperHalfSpace3) {c : ℝ} (hc : 0 < c)
    (p : UpperHalfSpace3) : coneLift f (c • lorentzPoint p) = c • lorentzPoint (f p) := by
  rw [coneLift, sqrt_formInner_smul_lorentzPoint hc, rayPoint_smul_lorentzPoint hc]

/-- The lift stays in the interior. -/
theorem coneLift_mem (f : UpperHalfSpace3 → UpperHalfSpace3) {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) :
    coneLift f x ∈ timelike :=
  smul_mem_timelike (lorentzPoint_timelike _) (Real.sqrt_pos.2 (formInner_self_pos hx))

/-- The lift keeps the square. -/
theorem formInner_coneLift (f : UpperHalfSpace3 → UpperHalfSpace3) {x : (Fin 4 → ℝ)} (hx : x ∈
    timelike) :
    formInner (coneLift f x) (coneLift f x) = formInner x x := by
  rw [coneLift, formInner_smul_smul, formInner_lorentzPoint, dist_self, Real.cosh_zero, mul_one,
    Real.mul_self_sqrt (formInner_self_pos hx).le]

/-- The point of the lift. -/
theorem rayPoint_coneLift (f : UpperHalfSpace3 → UpperHalfSpace3) {x : (Fin 4 → ℝ)} (hx : x ∈
    timelike) :
    rayPoint (coneLift f x) = f (rayPoint x) :=
  rayPoint_smul_lorentzPoint (Real.sqrt_pos.2 (formInner_self_pos hx)) _

/-- Lifts compose. -/
theorem coneLift_comp (f f' : UpperHalfSpace3 → UpperHalfSpace3) {x : (Fin 4 → ℝ)} (hx : x ∈
    timelike) :
    coneLift f' (coneLift f x) = coneLift (f' ∘ f) x := by
  conv_lhs => rw [coneLift, rayPoint_coneLift f hx, formInner_coneLift f hx]
  rfl

/-- The lift is a proper map when the preimages of compact sets are bounded. -/
theorem isProperConeMap_coneLift {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hd : ContDiffOn ℝ ∞ (coneLift f) timelike)
    (hp : ∀ K, IsCompact K → ∃ K', IsCompact K' ∧ ∀ p, f p ∈ K → p ∈ K') :
    IsProperConeMap timelike (coneLift f) := by
  refine ⟨hd, fun x hx => coneLift_mem f hx, fun K hKU hK => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, isCompact_empty, fun x _ h => h⟩
  obtain ⟨K', hK', hp'⟩ := hp _ (hK.image_of_continuousOn (continuousOn_rayPoint.mono hKU))
  have hc : ContinuousOn (fun x : (Fin 4 → ℝ) => √(formInner x x)) K :=
    (Real.continuous_sqrt.comp contDiff_formInner_self.continuous).continuousOn
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨y₁, -, hmax⟩ := hK.exists_isMaxOn hne hc
  refine ⟨(fun z : ℝ × UpperHalfSpace3 => z.1 • lorentzPoint z.2) ''
      (Icc √(formInner y₀ y₀) √(formInner y₁ y₁) ×ˢ K'), ?_,
    (isCompact_Icc.prod hK').image
      (continuous_fst.smul (continuous_lorentzPoint.comp continuous_snd)), fun x hx hxK => ?_⟩
  · rintro _ ⟨⟨r, p⟩, ⟨hr, -⟩, rfl⟩
    exact smul_mem_timelike (lorentzPoint_timelike p)
      ((Real.sqrt_pos.2 (formInner_self_pos (hKU hy₀))).trans_le hr.1)
  · have h0 : _ ≤ √(formInner (coneLift f x) (coneLift f x)) := hmin hxK
    have h1 : √(formInner (coneLift f x) (coneLift f x)) ≤ _ := hmax hxK
    simp only [formInner_coneLift f hx] at h0 h1
    exact ⟨(√(formInner x x), rayPoint x),
      ⟨⟨h0, h1⟩, hp' _ ⟨_, hxK, rayPoint_coneLift f hx⟩⟩, (eq_smul_lorentzPoint hx).symm⟩

/-- A composition within bounded distance of the identity gives a proper map. -/
theorem exists_compact_of_dist_comp_le {f f' : UpperHalfSpace3 → UpperHalfSpace3}
    (hf' : Continuous f') {R : ℝ} (hR : ∀ p, dist p (f' (f p)) ≤ R) {K : Set UpperHalfSpace3}
    (hK : IsCompact K) : ∃ K', IsCompact K' ∧ ∀ p, f p ∈ K → p ∈ K' :=
  ⟨Metric.cthickening R (f' '' K), (hK.image hf').cthickening,
    fun p hp => Metric.mem_cthickening_of_dist_le p _ R _ ⟨_, hp, rfl⟩ (hR p)⟩

/-- Mutual inverses up to bounded distance have degree one or minus one. -/
theorem exists_degree_coneLift {f f' : UpperHalfSpace3 → UpperHalfSpace3} (hf : Continuous f)
    (hf' : Continuous f') (hd : ContDiffOn ℝ ∞ (coneLift f) timelike)
    (hd' : ContDiffOn ℝ ∞ (coneLift f') timelike) {R : ℝ} (hR : ∀ p, dist p (f' (f p)) ≤ R)
    (hR' : ∀ p, dist p (f (f' p)) ≤ R) :
    IsProperConeMap timelike (coneLift f) ∧ ∃ k : ℤ, |(k : ℝ)| = 1 ∧
      ∀ η : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ timelike →
        pullbackIntegral timelike (coneLift f) η = k * ∫ y, η y := by
  have hU := isOpenCone_timelike
  have hH : IsProperConeMap timelike (coneLift f) :=
    isProperConeMap_coneLift hd fun K hK => exists_compact_of_dist_comp_le hf' hR hK
  have hH' : IsProperConeMap timelike (coneLift f') :=
    isProperConeMap_coneLift hd' fun K hK => exists_compact_of_dist_comp_le hf hR' hK
  obtain ⟨k, hk⟩ := hH.exists_degree hU
  obtain ⟨k', hk'⟩ := hH'.exists_degree hU
  set G : (Fin 4 → ℝ) → Fin 4 → ℝ := coneLift f' ∘ coneLift f
  have hG : ContDiffOn ℝ ∞ G timelike := (hH'.comp hH).contDiffOn
  have hGm : MapsTo G timelike timelike := (hH'.comp hH).mapsTo
  set F : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ := fun s x => (1 - s) • x + s • G x
  have hFm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ timelike, F s x ∈ timelike := fun s hs x hx =>
    convex_timelike hx (hGm hx) (by linarith [hs.2]) hs.1 (by ring)
  have hQ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ timelike,
      formInner x x ≤ formInner (F s x) (F s x) ∧
        formInner (F s x) (F s x) ≤ Real.cosh R * formInner x x ∧
          dist (rayPoint x) (rayPoint (F s x)) ≤ R := by
    intro s hs x hx
    have hq : formInner (G x) (G x) = formInner x x := by
      simp only [G, Function.comp_apply]
      rw [formInner_coneLift f' (coneLift_mem f hx), formInner_coneLift f hx]
    have hx0 := formInner_self_pos hx
    have hd : dist (rayPoint x) (rayPoint (G x)) ≤ R := by
      simp only [G, Function.comp_apply]
      rw [coneLift_comp f f' hx, rayPoint_coneLift _ hx]
      exact hR _
    have hR0 : 0 ≤ R := dist_nonneg.trans hd
    have hc : Real.cosh (dist (rayPoint x) (rayPoint (G x))) ≤ Real.cosh R :=
      Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hR0])
    have hc1 := Real.one_le_cosh (dist (rayPoint x) (rayPoint (G x)))
    have hxG := formInner_eq_cosh hx (hGm hx)
    rw [hq, Real.mul_self_sqrt hx0.le] at hxG
    have hFF : formInner (F s x) (F s x) = ((1 - s) ^ 2 + s ^ 2) * formInner x x +
        2 * (1 - s) * s * formInner x (G x) := by
      have e : ∀ (a b : ℝ) (u v : Fin 4 → ℝ), formInner (a • u + b • v) (a • u + b • v) =
          a ^ 2 * formInner u u + b ^ 2 * formInner v v + 2 * a * b * formInner u v := by
        intro a b u v
        simp only [formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [F, e, hq]
      ring
    have hxF : formInner x (F s x) = (1 - s) * formInner x x + s * formInner x (G x) := by
      simp only [F, formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hs0 : 0 ≤ 2 * (1 - s) * s := mul_nonneg (by linarith [hs.2]) hs.1
    set c := Real.cosh (dist (rayPoint x) (rayPoint (G x)))
    have hlow : formInner x x ≤ formInner (F s x) (F s x) := by
      rw [hFF, hxG]; nlinarith [mul_nonneg (mul_nonneg hs0 hx0.le) (sub_nonneg.2 hc1)]
    refine ⟨hlow, ?_, ?_⟩
    · rw [hFF, hxG]
      nlinarith [mul_nonneg (mul_nonneg hs0 hx0.le) (sub_nonneg.2 hc),
        mul_nonneg (add_nonneg (sq_nonneg (1 - s)) (sq_nonneg s))
          (mul_nonneg hx0.le (sub_nonneg.2 (Real.one_le_cosh R)))]
    · have h := formInner_eq_cosh hx (hFm s hs x hx)
      rw [hxF, hxG] at h
      set d := dist (rayPoint x) (rayPoint (F s x))
      have hsq : formInner x x ≤ √(formInner x x) * √(formInner (F s x) (F s x)) := by
        conv_lhs => rw [← Real.mul_self_sqrt hx0.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlow) (Real.sqrt_nonneg _)
      have hdR : Real.cosh d ≤ Real.cosh R := by
        have h1 : formInner x x * Real.cosh d ≤ formInner x x * Real.cosh R := by
          calc _ ≤ √(formInner x x) * √(formInner (F s x) (F s x)) * Real.cosh d :=
                mul_le_mul_of_nonneg_right hsq (Real.cosh_pos _).le
            _ = (1 - s) * formInner x x + s * (formInner x x * c) := h.symm
            _ ≤ _ := by
              nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hx0.le)
                (sub_nonneg.2 (Real.one_le_cosh R)),
                mul_nonneg (mul_nonneg hs.1 hx0.le) (sub_nonneg.2 hc)]
        exact le_of_mul_le_mul_left h1 hx0
      rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hR0] at hdR
  have hFs : ∀ s, ContDiffOn ℝ ∞ (F s) timelike := fun s =>
    (contDiffOn_id.const_smul (1 - s)).add (hG.const_smul s)
  have hFp : ∀ K ⊆ timelike, IsCompact K → ∃ K' ⊆ timelike, IsCompact K' ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ timelike, F s x ∈ K → x ∈ K' := by
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, isCompact_empty, fun s _ x _ h => h⟩
    have hc : ContinuousOn (fun x : (Fin 4 → ℝ) => √(formInner x x)) K :=
      (Real.continuous_sqrt.comp contDiff_formInner_self.continuous).continuousOn
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hc
    obtain ⟨y₁, -, hmax⟩ := hK.exists_isMaxOn hne hc
    have hr0 := Real.sqrt_pos.2 (formInner_self_pos (hKU hy₀))
    have hch := Real.sqrt_pos.2 (Real.cosh_pos R)
    refine ⟨(fun z : ℝ × UpperHalfSpace3 => z.1 • lorentzPoint z.2) ''
        (Icc (√(formInner y₀ y₀) / √(Real.cosh R)) √(formInner y₁ y₁) ×ˢ
          Metric.cthickening R (rayPoint '' K)), ?_,
      (isCompact_Icc.prod (hK.image_of_continuousOn
        (continuousOn_rayPoint.mono hKU)).cthickening).image
        (continuous_fst.smul (continuous_lorentzPoint.comp continuous_snd)),
      fun s hs x hx hxK => ?_⟩
    · rintro _ ⟨⟨r, p⟩, ⟨hr, -⟩, rfl⟩
      exact smul_mem_timelike (lorentzPoint_timelike p) ((div_pos hr0 hch).trans_le hr.1)
    · obtain ⟨h0, h1, h2⟩ := hQ s hs x hx
      refine ⟨(√(formInner x x), rayPoint x), ⟨⟨?_, ?_⟩, ?_⟩, (eq_smul_lorentzPoint hx).symm⟩
      · rw [div_le_iff₀ hch, mul_comm, ← Real.sqrt_mul (Real.cosh_pos R).le]
        exact (hmin hxK).trans (Real.sqrt_le_sqrt h1)
      · exact (Real.sqrt_le_sqrt h0).trans (hmax hxK)
      · exact Metric.mem_cthickening_of_dist_le _ _ R _ ⟨_, hxK, rfl⟩ h2
  have hFprop : ∀ s ∈ Icc (0 : ℝ) 1, IsProperConeMap timelike (F s) := fun s hs =>
    ⟨hFs s, hFm s hs, fun K hKU hK =>
      let ⟨K', h1, h2, h3⟩ := hFp K hKU hK
      ⟨K', h1, h2, h3 s hs⟩⟩
  have hFd : ∀ p : ℝ × (Fin 4 → ℝ), p.2 ∈ timelike → fderiv ℝ (F p.1) p.2 =
      (1 - p.1) • ContinuousLinearMap.id ℝ (Fin 4 → ℝ) + p.1 • fderiv ℝ G p.2 := fun p hp =>
    (((hasFDerivAt_id p.2).const_smul (1 - p.1)).add
      ((((hG.differentiableOn (by simp)).differentiableAt
        (isOpen_timelike.mem_nhds hp)).hasFDerivAt).const_smul p.1)).fderiv
  have hfam : ∀ η : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ timelike →
      pullbackIntegral timelike G η = ∫ y, η y := by
    intro η hη hc hs
    have h := IsProperConeMap.degree_eq_of_family hU hFprop hFp ?_ ?_ hη hc hs
    · rw [IsProperConeMap.pullbackIntegral_id (U := timelike) (H := F 0) hU (fun x _ => by
        simp [F]) hs, show F 1 = G from funext fun x => by simp [F]] at h
      exact h.symm
    · exact ((continuousOn_const.sub continuousOn_fst).smul continuousOn_snd).add
        (continuousOn_fst.smul (hG.continuousOn.comp continuousOn_snd fun p hp => hp.2))
    · refine ContinuousOn.congr ?_ fun p hp => hFd p hp.2
      exact ((continuousOn_const.sub continuousOn_fst).smul continuousOn_const).add
        (continuousOn_fst.smul ((hG.continuousOn_fderiv_of_isOpen isOpen_timelike (by simp)).comp
          continuousOn_snd fun p hp => hp.2))
  obtain ⟨ζ, hζs, hζc, hζd, hζr, hζ1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (isOpen_timelike.mem_nhds (lorentzPoint_timelike default))
  have hζpos : 0 < ∫ y, ζ y := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hζd.continuous hζc (fun y => (hζr ⟨y, rfl⟩).1) (x := lorentzPoint default) (by simp [hζ1])
  have h := hH.pullbackIntegral_comp hU hH' hk hk' hζd hζc hζs
  rw [hfam ζ hζd hζc hζs] at h
  have hkk : (k : ℝ) * k' = 1 := mul_right_cancel₀ hζpos.ne' (h.symm.trans (one_mul _).symm)
  refine ⟨hH, k, ?_, hk⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (show k * k' = 1 from mod_cast hkk) with rfl | rfl <;>
    simp

end Canon.UpperHalfSpace3

end
