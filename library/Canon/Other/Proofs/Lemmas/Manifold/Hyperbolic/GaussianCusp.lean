import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianGroup

/-!
# The cusps of the congruence quotient

Two translates of a point cannot both have height above one unless they differ by an element
fixing infinity, and those keep heights. So heights above one may be changed in all cusps at once.
-/

noncomputable section

open Set Topology Filter Metric Real
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

/-- The point with the same horizontal coordinate at height `max s 1`. -/
def withHeight (s : ℝ) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  ⟨p.base, max s 1, lt_max_of_lt_right one_pos⟩

@[simp]
theorem withHeight_base (s : ℝ) (p : UpperHalfSpace3) : (withHeight s p).base = p.base := rfl

@[simp]
theorem withHeight_height (s : ℝ) (p : UpperHalfSpace3) :
    (withHeight s p).height = max s 1 := rfl

theorem continuous_base : Continuous base :=
  Complex.equivRealProdCLM.symm.continuous.comp <|
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean).prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_toEuclidean)

theorem continuous_mk {X : Type*} [TopologicalSpace X] {z : X → ℂ} {t : X → ℝ}
    (hz : Continuous z) (ht : Continuous t) (hpos : ∀ x, 0 < t x) :
    Continuous fun x => (⟨z x, t x, hpos x⟩ : UpperHalfSpace3) := by
  refine isInducing_toEuclidean.continuous_iff.2 ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Complex.continuous_re.comp hz, Complex.continuous_im.comp hz, ht]

theorem height_le_exp_dist (p q : UpperHalfSpace3) :
    q.height ≤ exp (dist p q) * p.height := by
  have hp := p.height_pos
  have hq := q.height_pos
  set u := exp (dist p q) with hu
  have hu1 : 1 ≤ u := one_le_exp dist_nonneg
  by_contra hlt
  rw [not_le] at hlt
  have h := cosh_dist p q
  rw [cosh_eq, exp_neg, ← hu, sq_dist_toEuclidean] at h
  field_simp at h
  have hlt' : p.height < q.height * u :=
    ((le_mul_of_one_le_left hp.le hu1).trans_lt hlt).trans_le (le_mul_of_one_le_right hq.le hu1)
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt'),
    mul_nonneg (exp_pos (dist p q)).le (add_nonneg (sq_nonneg (p.base.re - q.base.re))
      (sq_nonneg (p.base.im - q.base.im)))]

namespace Gaussian

variable {p q : UpperHalfSpace3} {g h k : SL(2, GaussianInt)}

theorem one_le_normSq {x : GaussianInt} (hx : x ≠ 0) : 1 ≤ Complex.normSq x.toComplex := by
  have h : (1 : ℤ) ≤ x.re * x.re + x.im * x.im := by
    rcases eq_or_ne x.re 0 with hr | hr
    · have : x.im ≠ 0 := fun hi => hx (Zsqrtd.ext hr hi)
      nlinarith [Int.one_le_abs this, abs_mul_abs_self x.im]
    · nlinarith [Int.one_le_abs hr, abs_mul_abs_self x.re, mul_self_nonneg x.im]
  calc (1 : ℝ) ≤ ((x.re * x.re + x.im * x.im : ℤ) : ℝ) := by exact_mod_cast h
    _ = _ := by
      push_cast
      rw [GaussianInt.intCast_re, GaussianInt.intCast_im, ← Complex.normSq_apply]

/-- Only matrices fixing infinity relate two points of height above one. -/
theorem apply_one_zero_eq_zero (hp : 1 < p.height) (hg : 1 < (toSL g • p).height) :
    g 1 0 = 0 := by
  by_contra hc
  have h1 : (toSL g • p).height = p.height / p.heightFactor (toSL g) := rfl
  rw [h1, lt_div_iff₀ (p.heightFactor_pos _), one_mul] at hg
  have h2 : p.height ^ 2 ≤ p.heightFactor (toSL g) := by
    rw [heightFactor, toSL_apply g 1 0]
    nlinarith [Complex.normSq_nonneg ((g 1 0).toComplex * p.base + toSL g 1 1),
      one_le_normSq hc, sq_nonneg p.height]
  nlinarith

theorem normSq_apply_one_one (hg : g 1 0 = 0) : Complex.normSq (toSL g 1 1) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h
  have hm := congrArg (fun x : GaussianInt => Complex.normSq x.toComplex) h
  simp only [map_mul, map_one] at hm
  have h0 : g 0 0 ≠ 0 := fun h' => by simp [h'] at h
  have h1 : g 1 1 ≠ 0 := fun h' => by simp [h'] at h
  rw [toSL_apply]
  nlinarith [one_le_normSq h0, one_le_normSq h1]

theorem smul_height_of_fix (hg : g 1 0 = 0) (p : UpperHalfSpace3) :
    (toSL g • p).height = p.height := by
  rw [smul_def]
  simp [poincareExtension, heightFactor, toSL_apply g 1 0, hg, normSq_apply_one_one hg]

theorem withHeight_smul_of_fix (hg : g 1 0 = 0) (s : ℝ) (p : UpperHalfSpace3) :
    withHeight s (toSL g • p) = toSL g • withHeight s p := by
  ext1
  · rw [withHeight_base, smul_def, smul_def]
    simp [poincareExtension, heightFactor, toSL_apply g 1 0, hg]
  · rw [withHeight_height, smul_height_of_fix hg, withHeight_height]

theorem height_eq_of_one_lt (hg : 1 < (toSL g • p).height) (hh : 1 < (toSL h • p).height) :
    (toSL h • p).height = (toSL g • p).height := by
  have hc : (h * g⁻¹) 1 0 = 0 := apply_one_zero_eq_zero hg (by
    rwa [← mul_smul, ← map_mul, inv_mul_cancel_right])
  have := smul_height_of_fix hc (toSL g • p)
  rwa [← mul_smul, ← map_mul, inv_mul_cancel_right] at this

open scoped Classical in
/-- The height of `p` is changed by `f` in the coordinates of a cusp in which it is above one. -/
def cuspMap (f : ℝ → ℝ) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  if h : ∃ g : SL(2, GaussianInt), 1 < (toSL g • p).height then
    (toSL h.choose)⁻¹ • withHeight (f (toSL h.choose • p).height) (toSL h.choose • p)
  else p

theorem cuspMap_eq (f : ℝ → ℝ) (hg : 1 < (toSL g • p).height) :
    cuspMap f p = (toSL g)⁻¹ • withHeight (f (toSL g • p).height) (toSL g • p) := by
  have hex : ∃ g : SL(2, GaussianInt), 1 < (toSL g • p).height := ⟨g, hg⟩
  rw [cuspMap, dif_pos hex]
  have hh := hex.choose_spec
  set h := hex.choose
  have hc : (h * g⁻¹) 1 0 = 0 := apply_one_zero_eq_zero hg (by
    rwa [← mul_smul, ← map_mul, inv_mul_cancel_right])
  have hhp : toSL h • p = toSL (h * g⁻¹) • (toSL g • p) := by
    rw [← mul_smul, ← map_mul, inv_mul_cancel_right]
  rw [height_eq_of_one_lt hg hh, hhp, withHeight_smul_of_fix hc, ← mul_smul, map_mul, map_inv,
    ← mul_assoc, inv_mul_cancel, one_mul]

theorem cuspMap_of_forall (f : ℝ → ℝ) (hp : ∀ g, (toSL g • p).height ≤ 1) : cuspMap f p = p := by
  rw [cuspMap, dif_neg]
  exact fun ⟨g, hg⟩ => not_lt.2 (hp g) hg

theorem cuspMap_smul (f : ℝ → ℝ) (k : SL(2, GaussianInt)) (p : UpperHalfSpace3) :
    cuspMap f (toSL k • p) = toSL k • cuspMap f p := by
  by_cases h : ∀ g, (toSL g • p).height ≤ 1
  · rw [cuspMap_of_forall f h, cuspMap_of_forall f fun g => by
      rw [← mul_smul, ← map_mul]
      exact h _]
  · obtain ⟨g, hg⟩ := not_forall.1 h
    rw [not_le] at hg
    have hk : toSL (g * k⁻¹) • (toSL k • p) = toSL g • p := by
      rw [← mul_smul, ← map_mul, inv_mul_cancel_right]
    rw [cuspMap_eq f hg, cuspMap_eq f (g := g * k⁻¹) (by rwa [hk]), hk, map_mul, map_inv,
      mul_inv_rev, inv_inv, mul_smul]

/-- The height after the change, read in the same cusp. -/
theorem smul_cuspMap_height (f : ℝ → ℝ) (hg : 1 < (toSL g • p).height) :
    (toSL g • cuspMap f p).height = max (f (toSL g • p).height) 1 := by
  rw [cuspMap_eq f hg, smul_inv_smul, withHeight_height]

theorem cuspMap_cuspMap (f f' : ℝ → ℝ) (p : UpperHalfSpace3)
    (hf : ∀ g, 1 < (toSL g • p).height →
      1 < f (toSL g • p).height ∧ f' (f (toSL g • p).height) = (toSL g • p).height) :
    cuspMap f' (cuspMap f p) = p := by
  by_cases h : ∀ g, (toSL g • p).height ≤ 1
  · rw [cuspMap_of_forall f h, cuspMap_of_forall f' h]
  · obtain ⟨g, hg⟩ := not_forall.1 h
    rw [not_le] at hg
    obtain ⟨h1, h2⟩ := hf g hg
    have hh : (toSL g • cuspMap f p).height = f (toSL g • p).height := by
      rw [smul_cuspMap_height f hg, max_eq_left h1.le]
    rw [cuspMap_eq f' (g := g) (by rwa [hh]), hh, h2]
    conv_lhs => arg 2; rw [cuspMap_eq f hg, smul_inv_smul]
    refine inv_smul_eq_iff.2 ?_
    ext1 <;> simp [hg.le]

theorem continuousAt_cuspMap {f : ℝ → ℝ} (p : UpperHalfSpace3) (hf₁ : f 1 = 1)
    (hf : ContinuousAt f 1) (hp : ∀ g, 1 < (toSL g • p).height →
      ContinuousAt f (toSL g • p).height) :
    ContinuousAt (cuspMap f) p := by
  by_cases h : ∀ g, (toSL g • p).height ≤ 1
  · rw [ContinuousAt, cuspMap_of_forall f h]
    set F : ℝ → ℝ := fun t => 2 * arsinh (|max (f t) 1 - t| / (2 * √(max (f t) 1 * t))) with hF
    have hF1 : F 1 = 0 := by simp [hF, hf₁]
    have hFc : ContinuousAt F 1 := by
      have hm : ContinuousAt (fun t => max (f t) 1) 1 := hf.max continuousAt_const
      refine ContinuousAt.const_mul (Real.continuous_arsinh.continuousAt.comp ?_) _
      exact ((hm.sub continuousAt_id).abs).div
        (continuousAt_const.mul (hm.mul continuousAt_id).sqrt) (by simp [hf₁])
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hFc (ε / 2) (half_pos hε)
    obtain ⟨η, hη, hexp⟩ := Metric.continuousAt_iff.1
      (continuous_exp.continuousAt (x := (0 : ℝ))) δ hδ
    refine ⟨min η (ε / 2), lt_min hη (half_pos hε), fun {q} hq => ?_⟩
    rw [lt_min_iff] at hq
    refine lt_of_le_of_lt (dist_triangle _ q _) ?_
    have : dist (cuspMap f q) q < ε / 2 := by
      by_cases hq' : ∀ g, (toSL g • q).height ≤ 1
      · rw [cuspMap_of_forall f hq', dist_self]
        exact half_pos hε
      · obtain ⟨g, hg⟩ := not_forall.1 hq'
        rw [not_le] at hg
        have hle : (toSL g • q).height ≤ exp (dist q p) := by
          have h1 := height_le_exp_dist (toSL g • p) (toSL g • q)
          rw [dist_smul, dist_comm] at h1
          exact h1.trans (mul_le_of_le_one_right (exp_pos _).le (h g))
        have hnear : dist (toSL g • q).height 1 < δ := by
          have h1 := @hexp (dist q p) (by
            rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]; exact hq.1)
          rw [exp_zero, Real.dist_eq, abs_lt] at h1
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hval := hball hnear
        rw [hF1, Real.dist_0_eq_abs] at hval
        rw [cuspMap_eq f hg, ← dist_smul (toSL g), smul_inv_smul]
        refine lt_of_eq_of_lt ?_ ((le_abs_self _).trans_lt hval)
        set w := toSL g • q
        have hd : dist (withHeight (f w.height) w).toEuclidean w.toEuclidean =
            |max (f w.height) 1 - w.height| := by
          rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), sq_dist_toEuclidean, sq_abs]
          simp
        rw [dist_def, hd, hF, withHeight_height]
    linarith [hq.2]
  · obtain ⟨g, hg⟩ := not_forall.1 h
    rw [not_le] at hg
    have hev : ∀ᶠ q in 𝓝 p, 1 < (toSL g • q).height :=
      (isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))).mem_nhds hg
    refine ContinuousAt.congr ?_ (hev.mono fun q hq => (cuspMap_eq f hq).symm)
    refine (continuous_const_smul _).continuousAt.comp ?_
    have hh : ContinuousAt (fun q => f (toSL g • q).height) p :=
      (hp g hg).comp (f := fun q : UpperHalfSpace3 => (toSL g • q).height)
        (continuous_height.comp (continuous_const_smul _)).continuousAt
    have hw : Continuous fun x : UpperHalfSpace3 × ℝ => withHeight x.2 x.1 :=
      continuous_mk (continuous_base.comp continuous_fst) (continuous_snd.max continuous_const) _
    exact hw.continuousAt.comp ((continuous_const_smul (toSL g)).continuousAt.prodMk hh)

end Gaussian

end Canon.UpperHalfSpace3

end
