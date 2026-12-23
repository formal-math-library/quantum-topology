/-
The map of the thickened strip to the box, in coordinates.
-/
import Canon.Lemmas.Skein.BigonBoxProfile
import Canon.Lemmas.Manifold.IccCurve

/-!
# The box map in coordinates

The thickened strip `[0, 1] × ℝ × ℝ` has the three coordinates `Skein.Bigon.thickCoord`; they
form an injective immersion into `ℝ³`, boundary points included.  In these coordinates the map
`Skein.Bigon.boxMap` is the restriction of a smooth map `Skein.Bigon.boxPoint` of `ℝ³`, and the
framing vector `Skein.Bigon.boxFrame` is the value `Skein.Bigon.boxVector` of a smooth map at
the point of the core and the transversal vector.

## Main results

* `Skein.Bigon.injective_fderiv_thickCoord_comp`: an immersion into the thickened strip is an
  immersion in coordinates.
* `Skein.Bigon.boxPoint_eq_imp`: how far `boxPoint` is from being injective.
* `Skein.Bigon.boxPoint_mem_openBox`, `Skein.Bigon.boxPoint_mem_endLines`: the images of the
  points between the walls and of the points of the walls.
* `Skein.Bigon.boxStdVector_ne_smul`, `Skein.Bigon.boxVector_ne_smul_of_vertical`: the framing
  vector is not tangent.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

/-! ### The coordinates of the thickened strip -/

/-- The three coordinates of a point of the thickened strip: across the strip, along the walls,
and the height. -/
def thickCoord (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  ((p.1.1 : ℝ), p.1.2, p.2)

/-- The coordinates separate the points of the thickened strip. -/
theorem thickCoord_injective : Function.Injective thickCoord := fun p q hpq => by
  simp only [thickCoord, Prod.mk.injEq] at hpq
  exact Prod.ext (Prod.ext (Subtype.ext hpq.1) hpq.2.1) hpq.2.2

/-- The coordinates of the thickened strip are smooth. -/
theorem contMDiff_thickCoord :
    ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ thickCoord :=
  (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_fst)).prodMk_space
    ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- The coordinates of the thickened strip form an immersion, boundary points included: the
projection of the first coordinate onto `[0, 1]` gives a left inverse. -/
theorem injective_mfderiv_thickCoord (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    Function.Injective
      (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) thickCoord p) := by
  set inv : ℝ × ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
    fun q => ((projIcc 0 1 zero_le_one q.1, q.2.1), q.2.2) with hinv
  set T : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) 1} with hT
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ inv T :=
    ((contMDiffOn_projIcc.comp (contDiff_fst.contMDiff (n := ∞)).contMDiffOn fun q hq => hq).prodMk
      (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn).prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn
  have hmem : thickCoord p ∈ T := p.1.1.2
  have hval : MDifferentiableAt (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ)
      thickCoord p :=
    (contMDiff_thickCoord p).mdifferentiableAt (by simp)
  have hproj : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      inv T (thickCoord p) :=
    (h1 _ hmem).mdifferentiableWithinAt (by simp)
  have hcomp := mfderivWithin_comp p hproj hval.mdifferentiableWithinAt (fun w _ => w.1.1.2)
    (uniqueMDiffWithinAt_univ _)
  have hid : (inv ∘ thickCoord) = (id : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    funext fun w => Prod.ext (Prod.ext (projIcc_val zero_le_one w.1.1) rfl) rfl
  rw [hid, mfderivWithin_univ, mfderivWithin_univ, mfderiv_id] at hcomp
  intro v w hvw
  exact (DFunLike.congr_fun hcomp v).trans
    ((congrArg (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) inv T
      (thickCoord p)) hvw).trans (DFunLike.congr_fun hcomp w).symm)

/-- A map to the thickened strip which is an immersion at a point is an immersion in
coordinates. -/
theorem injective_fderiv_thickCoord_comp {b : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {x : ℝ × ℝ}
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b x)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b x)) :
    Function.Injective (fderiv ℝ (fun q => thickCoord (b q)) x) := by
  have hval : MDifferentiableAt (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ)
      thickCoord (b x) :=
    (contMDiff_thickCoord (b x)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (thickCoord ∘ b) x =
      (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) thickCoord (b x)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b x) :=
    mfderiv_comp x hval hb
  have hfun : (fun q => thickCoord (b q)) = thickCoord ∘ b := rfl
  rw [hfun, ← mfderiv_eq_fderiv, hcomp]
  exact (injective_mfderiv_thickCoord (b x)).comp hinj

/-- At a point where a map of the plane is an immersion, the two partial derivatives are
linearly independent. -/
theorem deriv_snd_ne_smul_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ × ℝ → E} {x : ℝ × ℝ} (hk : DifferentiableAt ℝ k x)
    (hinj : Function.Injective (fderiv ℝ k x)) (c : ℝ) :
    deriv (fun s => k (x.1, s)) x.2 ≠ c • deriv (fun t => k (t, x.2)) x.1 := by
  have h1 : HasDerivAt (fun t => k (t, x.2)) (fderiv ℝ k x (1, 0)) x.1 :=
    hk.hasFDerivAt.comp_hasDerivAt x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
  have h2 : HasDerivAt (fun s => k (x.1, s)) (fderiv ℝ k x (0, 1)) x.2 :=
    hk.hasFDerivAt.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
  rw [h1.deriv, h2.deriv, ← map_smul]
  intro h
  have := hinj h
  simp at this

/-- At a point where a map of the plane is an immersion, the first partial derivative is not
zero. -/
theorem deriv_fst_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ × ℝ → E} {x : ℝ × ℝ} (hk : DifferentiableAt ℝ k x)
    (hinj : Function.Injective (fderiv ℝ k x)) :
    deriv (fun t => k (t, x.2)) x.1 ≠ 0 := by
  have h1 : HasDerivAt (fun t => k (t, x.2)) (fderiv ℝ k x (1, 0)) x.1 :=
    hk.hasFDerivAt.comp_hasDerivAt x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
  rw [h1.deriv]
  intro h
  have := hinj (h.trans (map_zero _).symm)
  simp at this

/-! ### The box map in coordinates -/

/-- The map `boxStd` in the coordinates of the thickened strip. -/
def boxStdPoint (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (boxSigmoid q.2.1, -boxTanh q.2.2, q.1)

/-- The map `boxMap` in the coordinates of the thickened strip, on the whole space. -/
def boxPoint (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - boxCut q.1) * boxSigmoid q.2.1 + boxCut q.1 * boxSigmoid q.2.2,
    -((1 - boxCut q.1) * boxTanh q.2.2), q.1)

/-- The differential of `boxStdPoint` at the point `q`, applied to the vector `v`. -/
def boxStdVector (q v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (deriv boxSigmoid q.2.1 * v.2.1, -(deriv boxTanh q.2.2 * v.2.2), v.1)

/-- The framing vector `boxFrame` in coordinates: at the point `q`, for the transversal vector
`v`. -/
def boxVector (q v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - boxCut q.1) • boxStdVector q v + boxCut q.1 • ((0, -1, 0) : ℝ × ℝ × ℝ)

/-- `boxMap` is `boxPoint` in coordinates. -/
theorem boxMap_eq_boxPoint (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : boxMap p = boxPoint (thickCoord p) :=
  rfl

/-- `boxPoint` is smooth. -/
theorem contDiff_boxPoint : ContDiff ℝ ∞ boxPoint := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => boxCut q.1 := contDiff_boxCut.comp contDiff_fst
  have hy : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => boxSigmoid q.2.1 :=
    contDiff_boxSigmoid.comp (contDiff_fst.comp contDiff_snd)
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => boxSigmoid q.2.2 :=
    contDiff_boxSigmoid.comp (contDiff_snd.comp contDiff_snd)
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => boxTanh q.2.2 :=
    contDiff_boxTanh.comp (contDiff_snd.comp contDiff_snd)
  exact (((contDiff_const.sub hx).mul hy).add (hx.mul hz)).prodMk
    (((contDiff_const.sub hx).mul ht).neg.prodMk contDiff_fst)

/-- `boxVector` is smooth in the point and the vector. -/
theorem contDiff_boxVector :
    ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => boxVector w.1 w.2 := by
  have hx : ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => boxCut w.1.1 :=
    contDiff_boxCut.comp (contDiff_fst.comp contDiff_fst)
  have hy : ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => deriv boxSigmoid w.1.2.1 :=
    (contDiff_infty_iff_deriv.1 contDiff_boxSigmoid).2.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have hz : ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => deriv boxTanh w.1.2.2 :=
    (contDiff_infty_iff_deriv.1 contDiff_boxTanh).2.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hv1 : ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w.2.1 :=
    contDiff_fst.comp contDiff_snd
  have hv2 : ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hv3 : ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_const.sub hx).smul ((hy.mul hv2).prodMk ((hz.mul hv3).neg.prodMk hv1))).add
    (hx.smul contDiff_const)

/-- Where the cut-off vanishes, `boxPoint` is `boxStdPoint`. -/
theorem boxPoint_of_boxCut_eq_zero {q : ℝ × ℝ × ℝ} (h : boxCut q.1 = 0) :
    boxPoint q = boxStdPoint q := by
  simp [boxPoint, boxStdPoint, h]

/-- Where the cut-off vanishes, `boxVector` is `boxStdVector`. -/
theorem boxVector_of_boxCut_eq_zero {q : ℝ × ℝ × ℝ} (h : boxCut q.1 = 0) (v : ℝ × ℝ × ℝ) :
    boxVector q v = boxStdVector q v := by
  simp [boxVector, h]

/-- Where the cut-off is `1`, `boxVector` is the vector `(0, -1, 0)`. -/
theorem boxVector_of_boxCut_eq_one {q : ℝ × ℝ × ℝ} (h : boxCut q.1 = 1) (v : ℝ × ℝ × ℝ) :
    boxVector q v = (0, -1, 0) := by
  simp [boxVector, h]

/-- The derivative of `boxStdPoint` along a curve. -/
theorem hasDerivAt_boxStdPoint {P : ℝ → ℝ × ℝ × ℝ} {P' : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt P P' t) :
    HasDerivAt (fun t => boxStdPoint (P t)) (boxStdVector (P t) P') t := by
  have h1 : HasDerivAt (fun t => (P t).1) P'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h23 : HasDerivAt (fun t => (P t).2) P'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun t => (P t).2.1) P'.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h23
  have h3 : HasDerivAt (fun t => (P t).2.2) P'.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h23
  have hσ : HasDerivAt (fun t => boxSigmoid (P t).2.1) (deriv boxSigmoid (P t).2.1 * P'.2.1) t :=
    ((contDiff_boxSigmoid.differentiable (by simp)) _).hasDerivAt.comp t h2
  have hτ : HasDerivAt (fun t => boxTanh (P t).2.2) (deriv boxTanh (P t).2.2 * P'.2.2) t :=
    ((contDiff_boxTanh.differentiable (by simp)) _).hasDerivAt.comp t h3
  exact hσ.prodMk (hτ.neg.prodMk h1)

/-- `boxStdVector` is linear in the vector. -/
theorem boxStdVector_smul (q v : ℝ × ℝ × ℝ) (c : ℝ) :
    boxStdVector q (c • v) = c • boxStdVector q v := by
  simp only [boxStdVector, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, mul_neg,
    Prod.mk.injEq, neg_inj]
  exact ⟨by ring, by ring, trivial⟩

/-- `boxStdVector` is injective in the vector. -/
theorem boxStdVector_injective (q : ℝ × ℝ × ℝ) : Function.Injective (boxStdVector q) := by
  intro v w h
  simp only [boxStdVector, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.2.2 (Prod.ext (mul_left_cancel₀ (deriv_boxSigmoid_pos _).ne' h.1)
    (mul_left_cancel₀ (deriv_boxTanh_pos _).ne' h.2.1))

/-- `boxStdVector` sends non-zero vectors to non-zero vectors. -/
theorem boxStdVector_ne_zero {q v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : boxStdVector q v ≠ 0 := by
  intro h
  refine hv (boxStdVector_injective q (h.trans ?_))
  simp [boxStdVector, Prod.ext_iff]

/-- Vectors which are independent have independent images under `boxStdVector`. -/
theorem boxStdVector_ne_smul {q v w : ℝ × ℝ × ℝ} (h : ∀ c : ℝ, v ≠ c • w) (c : ℝ) :
    boxStdVector q v ≠ c • boxStdVector q w := by
  rw [← boxStdVector_smul]
  exact fun h' => h c (boxStdVector_injective q h')

/-- Two points with the same image under `boxPoint` have the same first and third coordinates,
and are equal unless the cut-off is `1` there. -/
theorem boxPoint_eq_imp {q q' : ℝ × ℝ × ℝ} (h : boxPoint q = boxPoint q') :
    q.1 = q'.1 ∧ q.2.2 = q'.2.2 ∧ (boxCut q.1 ≠ 1 → q = q') := by
  simp only [boxPoint, Prod.mk.injEq, neg_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [← h3] at h1 h2
  by_cases hχ : boxCut q.1 = 1
  · rw [hχ] at h1
    simp only [sub_self, zero_mul, one_mul, zero_add] at h1
    exact ⟨h3, strictMono_boxSigmoid.injective h1, fun h => absurd hχ h⟩
  · have hne : 1 - boxCut q.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hχ)
    have hz : q.2.2 = q'.2.2 := strictMono_boxTanh.injective (mul_left_cancel₀ hne h2)
    rw [← hz] at h1
    have hy : q.2.1 = q'.2.1 :=
      strictMono_boxSigmoid.injective (mul_left_cancel₀ hne (add_right_cancel h1))
    exact ⟨h3, hz, fun _ => Prod.ext h3 (Prod.ext hy hz)⟩

/-- The image under `boxPoint` of a point strictly between the walls lies in the open box. -/
theorem boxPoint_mem_openBox {q : ℝ × ℝ × ℝ} (hx : q.1 ∈ Ioo (0 : ℝ) 1) :
    boxPoint q ∈ TangleB.openBox 1 1 := by
  have hχ := boxCut_mem_Icc q.1
  have hy := boxSigmoid_mem_Ioo q.2.1
  have hz := boxSigmoid_mem_Ioo q.2.2
  have ht := abs_lt.1 (abs_boxTanh_lt_one q.2.2)
  refine ⟨?_, ?_, ?_, ?_, hx.1, hx.2⟩
  · show 0 < (1 - boxCut q.1) * boxSigmoid q.2.1 + boxCut q.1 * boxSigmoid q.2.2
    nlinarith [hχ.1, hχ.2, hy.1, hz.1, mul_nonneg (sub_nonneg.2 hχ.2) hy.1.le,
      mul_nonneg hχ.1 hz.1.le]
  · show (1 - boxCut q.1) * boxSigmoid q.2.1 + boxCut q.1 * boxSigmoid q.2.2 < 1
    nlinarith [hχ.1, hχ.2, hy.2, hz.2, mul_nonneg (sub_nonneg.2 hχ.2) (sub_nonneg.2 hy.2.le),
      mul_nonneg hχ.1 (sub_nonneg.2 hz.2.le)]
  · show -1 < -((1 - boxCut q.1) * boxTanh q.2.2)
    nlinarith [hχ.1, hχ.2, ht.1, ht.2, mul_nonneg (sub_nonneg.2 hχ.2) (sub_nonneg.2 ht.2.le)]
  · show -((1 - boxCut q.1) * boxTanh q.2.2) < 1
    nlinarith [hχ.1, hχ.2, ht.1, ht.2,
      mul_nonneg (sub_nonneg.2 hχ.2) (by linarith [ht.1] : (0 : ℝ) ≤ boxTanh q.2.2 + 1)]

/-- The image under `boxPoint` of a point of a wall lies on the line of the bottom or of the top
face. -/
theorem boxPoint_mem_endLines {q : ℝ × ℝ × ℝ} (hx : q.1 = 0 ∨ q.1 = 1) :
    boxPoint q ∈ TangleB.endLines 1 1 := by
  have hχ : boxCut q.1 = 1 := by
    rcases hx with h | h <;> rw [h]
    · exact boxCut_of_le (by norm_num)
    · exact boxCut_of_ge (by norm_num)
  have hz := boxSigmoid_mem_Ioo q.2.2
  refine ⟨?_, ?_, ?_, hx⟩
  · show 0 < (1 - boxCut q.1) * boxSigmoid q.2.1 + boxCut q.1 * boxSigmoid q.2.2
    rw [hχ]; linarith [hz.1]
  · show (1 - boxCut q.1) * boxSigmoid q.2.1 + boxCut q.1 * boxSigmoid q.2.2 < 1
    rw [hχ]; linarith [hz.2]
  · show -((1 - boxCut q.1) * boxTanh q.2.2) = 0
    rw [hχ]; ring

/-- The framing vector of an upward vertical transversal is not tangent to a curve which
crosses the levels between the walls. -/
theorem boxVector_ne_smul_of_vertical {q v w : ℝ × ℝ × ℝ} (hv1 : v.1 = 0)
    (hv3 : 0 < v.2.2) (hw : w.2.2 ≠ 0) (c : ℝ) : boxVector q v ≠ c • w := by
  intro h
  have hχ := boxCut_mem_Icc q.1
  have hT := deriv_boxTanh_pos q.2.2
  have h3 : (boxVector q v).2.2 = c * w.2.2 := by rw [h]; rfl
  have h2 : (boxVector q v).2.1 = c * w.2.1 := by rw [h]; rfl
  simp only [boxVector, boxStdVector, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
    add_zero, hv1] at h3 h2
  have hc : c = 0 := by
    rcases mul_eq_zero.1 h3.symm with h0 | h0
    · exact h0
    · exact absurd h0 hw
  rw [hc, zero_mul] at h2
  nlinarith [mul_pos hT hv3, hχ.1, hχ.2, mul_nonneg (sub_nonneg.2 hχ.2) (mul_pos hT hv3).le]

/-- The framing vector `boxFrame` in coordinates. -/
theorem boxFrame_eq_boxVector {a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ (fun s => thickCoord (a (t, s))) 0) :
    boxFrame a t =
      boxVector (thickCoord (a (t, 0))) (deriv (fun s => thickCoord (a (t, s))) 0) := by
  have h : deriv (fun s => boxStd (a (t, s))) 0 =
      boxStdVector (thickCoord (a (t, 0))) (deriv (fun s => thickCoord (a (t, s))) 0) :=
    (hasDerivAt_boxStdPoint hd.hasDerivAt).deriv
  rw [boxFrame, h]
  rfl

end Skein.Bigon
