/-
The resolutions of two strands at a puncture as bands of ℝ³.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# The band that resolves two strands at a puncture

The resolution of two standard strands at a puncture on the side `e` is the image of the band
`resBand e` over `[-3, 3] × [-1, 1]`.  It is joined to the strands through an increasing change
of its lengthwise variable which is linear on both sides of the origin, with different slopes.

## Main definitions and statements

* `Skein.RogerYang.Merge.resBand e`: the band of the resolution.
* `Skein.RogerYang.Merge.punctureResolution_inter_standardBall`: its image.
* `Skein.RogerYang.Merge.IsWindowScale`, `exists_isWindowScale`: the change of variable.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Merge

/-- The height of the middle line of the resolution over the first coordinate `x`. -/
def resHeight (x : ℝ) : ℝ :=
  1 - 2 * Real.smoothTransition ((x + 1) / 2)

theorem contDiff_resHeight : ContDiff ℝ ∞ resHeight :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem resHeight_of_le {x : ℝ} (hx : x ≤ -1) : resHeight x = 1 := by
  rw [resHeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem resHeight_of_ge {x : ℝ} (hx : 1 ≤ x) : resHeight x = -1 := by
  rw [resHeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem abs_resHeight_le (x : ℝ) : |resHeight x| ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg ((x + 1) / 2)
  have h₁ := Real.smoothTransition.le_one ((x + 1) / 2)
  rw [resHeight, abs_le]
  constructor <;> linarith

theorem hill_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : hill x = 0 :=
  hill_eq_zero_iff.2 hx

/-- The band of the resolution on the side `e` of two strands at a puncture. -/
def resBand (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, e * hill p.1, resHeight p.1 + p.2 / 4]

theorem resBand_of_le (e : ℝ) {x : ℝ} (s : ℝ) (hx : x ≤ -1) :
    resBand e (x, s) = !₂[x, 0, 1 + s / 4] := by
  simp [resBand, hill_eq_zero_of_one_le_abs (le_abs.2 (Or.inr (le_neg.2 hx))), resHeight_of_le hx]

theorem resBand_of_ge (e : ℝ) {x : ℝ} (s : ℝ) (hx : 1 ≤ x) :
    resBand e (x, s) = !₂[x, 0, -1 + s / 4] := by
  simp [resBand, hill_eq_zero_of_one_le_abs (le_abs.2 (Or.inl hx)), resHeight_of_ge hx]

theorem resBand_injective (e : ℝ) : Function.Injective (resBand e) := by
  rintro ⟨x, s⟩ ⟨x', s'⟩ h
  have h0 : x = x' := by simpa [resBand] using congrArg (fun q => q 0) h
  subst h0
  simpa [resBand] using congrArg (fun q => q 2) h

theorem resBand_mem_standardBall {e : ℝ} (he : |e| = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : resBand e p ∈ standardBall := by
  have hx : |p.1| ≤ 3 := abs_le.2 hp.1
  have hs : |p.2| ≤ 1 := abs_le.2 hp.2
  have hh : |hill p.1| ≤ 1 := by
    rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  intro k
  fin_cases k
  · simpa [resBand] using hx
  · simp [resBand, abs_mul, he]
    linarith
  · simp only [resBand]
    refine le_trans (by simpa using abs_add_le (resHeight p.1) (p.2 / 4)) ?_
    have h := abs_resHeight_le p.1
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith

/-- The part of a resolution in the standard ball is the image of its band. -/
theorem punctureResolution_inter_standardBall {e : ℝ} (he : |e| = 1) :
    punctureResolution e ∩ standardBall = resBand e '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨⟨h₁, h₂⟩, hq⟩
    change |q 2 - resHeight (q 0)| ≤ 1 / 4 at h₂
    refine ⟨(q 0, 4 * (q 2 - resHeight (q 0))), ⟨abs_le.1 (hq 0), abs_le.1 ?_⟩, ?_⟩
    · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith
    · ext k
      fin_cases k
      · simp [resBand]
      · simp [resBand, h₁]
      · simp [resBand]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨by simp [resBand], ?_⟩, resBand_mem_standardBall he hp⟩
    change |resBand e p 2 - resHeight (resBand e p 0)| ≤ 1 / 4
    simp only [resBand]
    simp [abs_div]
    linarith [abs_le.2 hp.2]

/-- A resolution does not meet the axis. -/
theorem resBand_ne_axis {e : ℝ} (he : |e| = 1) (p : ℝ × ℝ) :
    ¬(resBand e p 0 = 0 ∧ resBand e p 1 = 0) := by
  rintro ⟨h₀, h₁⟩
  have hx : p.1 = 0 := by simpa [resBand] using h₀
  have hy : e * hill p.1 = 0 := by simpa [resBand] using h₁
  rw [hx, hill_zero, mul_one] at hy
  simp [hy] at he

theorem contDiff_resBand (e : ℝ) : ContDiff ℝ ∞ (resBand e) := by
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [resBand] using contDiff_fst
  · simpa [resBand] using contDiff_const.mul (contDiff_hill.comp contDiff_fst)
  · simpa [resBand] using (contDiff_resHeight.comp contDiff_fst).add
      (contDiff_snd.div_const 4)

/-- The map `X` is an increasing diffeomorphism of the line which is the division by `c₁` left
of `-c₁` and the division by `c₂` right of `c₂`. -/
structure IsWindowScale (c₁ c₂ : ℝ) (X : ℝ → ℝ) : Prop where
  left_pos : 0 < c₁
  right_pos : 0 < c₂
  isIncrDiffeo : TangleB.IsIncrDiffeo X
  apply_of_le : ∀ u, u ≤ -c₁ → X u = u / c₁
  apply_of_ge : ∀ u, c₂ ≤ u → X u = u / c₂

/-- Changes of variable with two prescribed slopes exist, with the larger slope in the
middle. -/
theorem exists_isWindowScale {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∃ X : ℝ → ℝ, IsWindowScale c₁ c₂ X ∧
      ∀ x, |x| ≤ 9 / 10 → X (min c₁ c₂ * x) = x := by
  set γ := min c₁ c₂
  have hγ : 0 < γ := lt_min h₁ h₂
  have hγ₁ : γ ≤ c₁ := min_le_left _ _
  have hγ₂ : γ ≤ c₂ := min_le_right _ _
  have hdiv : ∀ {c : ℝ}, 0 < c → TangleB.IsIncrDiffeo fun u : ℝ => u / c := fun {c} hc =>
    ⟨contDiff_id.div_const c,
      fun u => by
        rw [show deriv (fun u => u / c) u = 1 / c from ((hasDerivAt_id u).div_const c).deriv]
        positivity,
      fun y => ⟨y * c, mul_div_cancel_right₀ y hc.ne'⟩⟩
  have hdiv' : ∀ x, γ * x / γ = x := fun x => mul_div_cancel_left₀ x hγ.ne'
  obtain ⟨f, hf, hfl, hfr⟩ := (hdiv h₁).exists_glue (hdiv hγ) (a := -c₁)
    (b := γ * -(9 / 10)) (by linarith) (by rw [neg_div, div_self h₁.ne', hdiv']; norm_num)
  have hab : γ * (9 / 10) < c₂ := by linarith
  obtain ⟨X, hX, hl, hr⟩ := hf.exists_glue (hdiv h₂) hab
    (by rw [hfr _ (by linarith), hdiv', div_self h₂.ne']; norm_num)
  refine ⟨X, ⟨h₁, h₂, hX, fun u hu => ?_, hr⟩, fun x hx => ?_⟩
  · rw [hl u (by linarith), hfl u hu]
  · obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
    rw [hl _ (mul_le_mul_of_nonneg_left hx₂ hγ.le), hfr _ (mul_le_mul_of_nonneg_left hx₁ hγ.le),
      hdiv']

variable {c₁ c₂ : ℝ} {X : ℝ → ℝ}

theorem IsWindowScale.strictMono (h : IsWindowScale c₁ c₂ X) : StrictMono X :=
  strictMono_of_deriv_pos h.isIncrDiffeo.2.1

theorem IsWindowScale.apply_neg_three_mul (h : IsWindowScale c₁ c₂ X) :
    X (-(3 * c₁)) = -3 := by
  rw [h.apply_of_le _ (by linarith [h.left_pos]), neg_div, mul_div_cancel_right₀ _ h.left_pos.ne']

theorem IsWindowScale.apply_three_mul (h : IsWindowScale c₁ c₂ X) : X (3 * c₂) = 3 := by
  rw [h.apply_of_ge _ (by linarith [h.right_pos]), mul_div_cancel_right₀ _ h.right_pos.ne']

/-- A change of variable carries its window onto `[-3, 3]`. -/
theorem IsWindowScale.image_Icc (h : IsWindowScale c₁ c₂ X) :
    X '' Icc (-(3 * c₁)) (3 * c₂) = Icc (-3) 3 := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨h.apply_neg_three_mul ▸ h.strictMono.monotone hu.1,
      h.apply_three_mul ▸ h.strictMono.monotone hu.2⟩
  · obtain ⟨u, rfl⟩ := h.isIncrDiffeo.2.2 y
    exact ⟨u, ⟨h.strictMono.le_iff_le.1 (h.apply_neg_three_mul.le.trans hy.1),
      h.strictMono.le_iff_le.1 (hy.2.trans h.apply_three_mul.ge)⟩, rfl⟩

/-- The band of a resolution is immersed. -/
theorem injective_fderiv_resBand (e : ℝ) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (resBand e) p) := by
  have hd : HasFDerivAt (resBand e) (fderiv ℝ (resBand e) p) p :=
    ((contDiff_resBand e).differentiable (by simp) p).hasFDerivAt
  have hproj : ∀ k, HasFDerivAt (fun q => resBand e q k)
      ((EuclideanSpace.proj k).comp (fderiv ℝ (resBand e) p)) p := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hd
  have h0 : (fun q => resBand e q 0) = fun q : ℝ × ℝ => q.1 :=
    funext fun q => by simp [resBand]
  have h2 : (fun q => resBand e q 2) = fun q : ℝ × ℝ => resHeight q.1 + q.2 / 4 :=
    funext fun q => by simp [resBand]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e0 := (hproj 0).unique ((hasFDerivAt_fst (p := p)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (congrFun h0)))
  have hH : HasFDerivAt (fun q : ℝ × ℝ => resHeight q.1 + q.2 / 4)
      (deriv resHeight p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((contDiff_resHeight.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_fst).add ?_
    simpa only [div_eq_inv_mul] using hasFDerivAt_snd.const_mul (4 : ℝ)⁻¹
  have e2 := (hproj 2).unique (h2 ▸ hH)
  have hv1 : v.1 = 0 := by simpa [hv] using (DFunLike.congr_fun e0 v).symm
  have hv2 : v.2 = 0 := by simpa [hv, hv1] using (DFunLike.congr_fun e2 v).symm
  exact Prod.ext hv1 hv2

end Skein.RogerYang.Merge
