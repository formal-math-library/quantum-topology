/-
The models which turn corners of a surface into boundary points.
-/
import Canon.Lemmas.OpenClosedTFT.Smoothing.HalfStrip
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The collar of a black interval and the quadrant, opened to the half plane

* `OpenClosedTFT.stripHomeomorph`: the homeomorphism of `[0, ∞) × [0, 1]` onto the half plane
  given by `-cos (π (s + i t))`; it is a diffeomorphism away from the two corners
  (`isLocalDiffeomorphAt_stripHomeomorph`).
* `OpenClosedTFT.squareHomeomorph`: the homeomorphism of the quadrant onto the half plane given
  by `z ↦ z ^ 2`; it is a diffeomorphism away from the corner
  (`isLocalDiffeomorphAt_squareHomeomorph`).

In the half plane `EuclideanHalfSpace 2` the first coordinate points inwards, as in collars, so a
point `(v, u)` of it is read as the complex number `u + i v`.
-/

open Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT

/-- The complex number `u + i v` of the point `(v, u)` of the half plane. -/
def planeCoord (x : EuclideanHalfSpace 2) : ℂ := ⟨x.1 1, x.1 0⟩

/-- The point of the half plane of a complex number, its imaginary part cut off at `0`. -/
def planePoint (w : ℂ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max w.im 0, w.re], by simp⟩

/-- The complex number `s + i t` of the point `(t, s)` of the collar of the unit interval. -/
def stripCoord (p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) : ℂ := ⟨p.2.1, p.1.1 0⟩

/-- The point of the collar of the unit interval of a complex number, cut off to the half
strip. -/
def stripPoint (z : ℂ) : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 :=
  (⟨!₂[max z.im 0], by simp⟩, projIcc 0 1 zero_le_one z.re)

/-- The complex number of a point of the half plane lies in the upper half plane. -/
theorem planeCoord_mem (x : EuclideanHalfSpace 2) : planeCoord x ∈ upperPlane := x.2

/-- The complex number of a collar point lies in the half strip. -/
theorem stripCoord_mem (p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) : stripCoord p ∈ halfStrip :=
  ⟨p.2.2.1, p.2.2.2, p.1.2⟩

/-- Back from the complex number of a point of the half plane to the point. -/
theorem planePoint_planeCoord (x : EuclideanHalfSpace 2) : planePoint (planeCoord x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact max_eq_left x.2
  · rfl

/-- The complex number of the point of a complex number in the upper half plane. -/
theorem planeCoord_planePoint {w : ℂ} (hw : w ∈ upperPlane) : planeCoord (planePoint w) = w :=
  Complex.ext rfl (max_eq_left hw)

/-- Back from the complex number of a collar point to the point. -/
theorem stripPoint_stripCoord (p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :
    stripPoint (stripCoord p) = p := by
  refine Prod.ext (Subtype.ext ?_) (projIcc_of_mem zero_le_one p.2.2)
  ext i
  fin_cases i
  exact max_eq_left p.1.2

/-- The complex number of the collar point of a complex number in the half strip. -/
theorem stripCoord_stripPoint {z : ℂ} (hz : z ∈ halfStrip) : stripCoord (stripPoint z) = z :=
  Complex.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hz.1, hz.2.1⟩))
    (max_eq_left hz.2.2)

/-- The complex coordinate of the half plane is continuous. -/
theorem continuous_planeCoord : Continuous planeCoord := by
  have h : Continuous fun x : EuclideanHalfSpace 2 =>
      Complex.equivRealProdCLM.symm (x.1 1, x.1 0) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))
  exact h

/-- The point of the half plane depends continuously on the complex number. -/
theorem continuous_planePoint : Continuous planePoint :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _

/-- The complex coordinate of the collar of the unit interval is continuous. -/
theorem continuous_stripCoord : Continuous stripCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)))

/-- The collar point depends continuously on the complex number. -/
theorem continuous_stripPoint : Continuous stripPoint :=
  (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i; simp; fun_prop)) _).prodMk
      (continuous_projIcc.comp Complex.continuous_re)

/-- **The opening of the collar of an interval**: a homeomorphism of `[0, ∞) × [0, 1]` onto the
half plane. -/
def stripHomeomorph : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := planePoint (openCorners (stripCoord p))
  invFun x := stripPoint (closeCorners (planeCoord x))
  left_inv p := by
    dsimp only
    rw [planeCoord_planePoint (mapsTo_openCorners (stripCoord_mem p)),
      closeCorners_openCorners (stripCoord_mem p), stripPoint_stripCoord]
  right_inv x := by
    dsimp only
    rw [stripCoord_stripPoint (mapsTo_closeCorners (planeCoord_mem x)),
      openCorners_closeCorners (planeCoord_mem x), planePoint_planeCoord]
  continuous_toFun := continuous_planePoint.comp
    ((contDiff_openCorners (n := 0)).continuous.comp continuous_stripCoord)
  continuous_invFun := continuous_stripPoint.comp
    (continuousOn_closeCorners.comp_continuous continuous_planeCoord planeCoord_mem)

/-- The complex coordinate of the half plane is smooth. -/
theorem contMDiff_planeCoord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ planeCoord := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => Complex.equivRealProdCLM.symm
      (y 1, y 0) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_piLp_apply 2).prodMk (contDiff_piLp_apply 2))
  exact (contMDiff_iff_contDiff.2 h).comp
    (ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞))

/-- A map into the half plane is smooth when its complex coordinate is. -/
theorem contMDiffAt_planePoint {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℂ} (hf : ∀ x, f x ∈ upperPlane) {x : M}
    (hs : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) :
    ContMDiffAt I (𝓡∂ 2) ∞ (fun y => planePoint (f y)) x := by
  rw [contMDiffAt_iff_target]
  refine ⟨continuous_planePoint.continuousAt.comp hs.continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ fun w : ℂ => (!₂[w.im, w.re] : EuclideanSpace ℝ (Fin 2)) :=
    (contDiff_piLp 2).2 fun i => by
      fin_cases i
      · exact Complex.imCLM.contDiff
      · exact Complex.reCLM.contDiff
  refine ((contMDiff_iff_contDiff.2 h).contMDiffAt.comp x hs).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)
  have e : max (f y).im 0 = (f y).im := max_eq_left (hf y)
  simp [planePoint, chartAt_self_eq, e]

/-- The complex coordinate of the collar of the unit interval is smooth. -/
theorem contMDiff_stripCoord :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ stripCoord := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 => Manifold.halfLineCoord p.1 :=
    Manifold.contMDiff_halfLineCoord.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 => (p.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  exact (contMDiff_iff_contDiff.2 Complex.equivRealProdCLM.symm.contDiff).comp
    (h2.prodMk_space h1)

/-- A map into the collar of the unit interval is smooth when its complex coordinate is. -/
theorem contMDiffAt_stripPoint {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℂ} (hf : ∀ x, f x ∈ halfStrip) {x : M}
    (hs : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) :
    ContMDiffAt I ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (fun y => stripPoint (f y)) x := by
  refine ContMDiffAt.prodMk ?_ ?_
  · rw [contMDiffAt_iff_target]
    refine ⟨(continuous_fst.comp continuous_stripPoint).continuousAt.comp hs.continuousAt, ?_⟩
    have h : ContDiff ℝ ∞ fun w : ℂ => (!₂[w.im] : EuclideanSpace ℝ (Fin 1)) :=
      (contDiff_piLp 2).2 fun i => by fin_cases i; exact Complex.imCLM.contDiff
    refine ((contMDiff_iff_contDiff.2 h).contMDiffAt.comp x hs).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    have e : max (f y).im 0 = (f y).im := max_eq_left (hf y).2.2
    simp [chartAt_self_eq, e]
  · have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (f y).re) x :=
      (contMDiff_iff_contDiff.2 Complex.reCLM.contDiff).contMDiffAt.comp x hs
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (Set.projIcc (0 : ℝ) 1 zero_le_one)
        (Icc 0 1) (f x).re :=
      contMDiffOn_projIcc _ (show (f x).re ∈ Icc (0 : ℝ) 1 from ⟨(hf x).1, (hf x).2.1⟩)
    have hmaps : MapsTo (fun y => (f y).re) univ (Icc 0 1) :=
      fun y _ => show (f y).re ∈ Icc (0 : ℝ) 1 from ⟨(hf y).1, (hf y).2.1⟩
    exact (h2.comp x h1.contMDiffWithinAt hmaps).contMDiffAt univ_mem

/-- The two corners of the collar of the unit interval. -/
def stripCorners : Set (EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :=
  {p | stripCoord p = 0 ∨ stripCoord p = 1}

/-- The set of corners of the collar is closed. -/
theorem isClosed_stripCorners : IsClosed stripCorners :=
  (isClosed_singleton.preimage continuous_stripCoord).union
    (isClosed_singleton.preimage continuous_stripCoord)

/-- The opened corners are the points `-1` and `1` of the edge. -/
theorem openCorners_mem_pair_iff {z : ℂ} (hz : z ∈ halfStrip) :
    openCorners z = -1 ∨ openCorners z = 1 ↔ z = 0 ∨ z = 1 := by
  have h0 : (0 : ℂ) ∈ halfStrip := by simp [halfStrip]
  have h1 : (1 : ℂ) ∈ halfStrip := by simp [halfStrip]
  exact or_congr (by rw [← openCorners_zero, injOn_openCorners.eq_iff hz h0])
    ((Eq.congr_right openCorners_one.symm).trans (injOn_openCorners.eq_iff hz h1))

/-- The opening of the collar is smooth. -/
theorem contMDiff_stripHomeomorph :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ stripHomeomorph := fun _ =>
  contMDiffAt_planePoint (fun q => mapsTo_openCorners (stripCoord_mem q))
    ((contMDiff_iff_contDiff.2 contDiff_openCorners).comp contMDiff_stripCoord).contMDiffAt

/-- The inverse of the opening of the collar is smooth away from the images of the corners. -/
theorem contMDiffAt_stripHomeomorph_symm {x : EuclideanHalfSpace 2}
    (h0 : planeCoord x ≠ -1) (h1 : planeCoord x ≠ 1) :
    ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ stripHomeomorph.symm x := by
  refine contMDiffAt_stripPoint (fun y => mapsTo_closeCorners (planeCoord_mem y)) ?_
  exact ((contDiffWithinAt_closeCorners (planeCoord_mem x) h0 h1).contMDiffWithinAt.comp x
    contMDiff_planeCoord.contMDiffAt.contMDiffWithinAt fun y _ => planeCoord_mem y).contMDiffAt
      univ_mem

/-- **The opening of the collar is a diffeomorphism away from the corners.** -/
theorem isLocalDiffeomorphAt_stripHomeomorph {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1}
    (hp : p ∉ stripCorners) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ stripHomeomorph p := by
  refine ⟨{ stripHomeomorph.toEquiv.toPartialEquiv.restr stripCornersᶜ with
    open_source := ?_
    open_target := ?_
    contMDiffOn_toFun := contMDiff_stripHomeomorph.contMDiffOn
    contMDiffOn_invFun := ?_ }, ?_, fun _ _ => rfl⟩
  · simpa using isClosed_stripCorners.isOpen_compl
  · simpa using isClosed_stripCorners.isOpen_compl.preimage stripHomeomorph.continuous_invFun
  · intro x hx
    have hx' : stripHomeomorph.symm x ∉ stripCorners := by simpa using hx
    have hw : openCorners (stripCoord (stripHomeomorph.symm x)) = planeCoord x := by
      change openCorners (stripCoord (stripPoint (closeCorners (planeCoord x)))) = _
      rw [stripCoord_stripPoint (mapsTo_closeCorners (planeCoord_mem x)),
        openCorners_closeCorners (planeCoord_mem x)]
    have hne : ¬(planeCoord x = -1 ∨ planeCoord x = 1) := by
      rw [← hw, openCorners_mem_pair_iff (stripCoord_mem _)]
      exact hx'
    exact (contMDiffAt_stripHomeomorph_symm (fun e => hne (Or.inl e))
      (fun e => hne (Or.inr e))).contMDiffWithinAt
  · simpa using hp

/-- A continuous right inverse `g` on a set `S` of a map with nonzero complex derivative at
`g w`, real smooth there, is real smooth within `S` at `w`, provided it undoes `f` near `g w`. -/
theorem contDiffWithinAt_of_rightInverse {f g : ℂ → ℂ} {f' : ℂ} {S : Set ℂ} {w : ℂ}
    (hf : ContDiffAt ℝ ∞ f (g w)) (hd : HasStrictDerivAt f f' (g w)) (hne : f' ≠ 0)
    (hg : ContinuousWithinAt g S w) (hfg : ∀ v ∈ S, f (g v) = v) (hw : w ∈ S) :
    ContDiffWithinAt ℝ ∞ g S w := by
  let L : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne)).restrictScalars ℝ
  have hL : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) (g w) := by
    refine (hd.hasStrictFDerivAt.restrictScalars ℝ).hasFDerivAt |>.congr_fderiv ?_
    ext v
    simp [L]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := (hf.to_localInverse hL hn).contDiffWithinAt (s := S)
  rw [hfg w hw] at hs
  refine hs.congr_of_eventuallyEq ?_ ?_
  · have hev : ∀ᶠ v in 𝓝[S] w, g v ∈ (hf.toOpenPartialHomeomorph f hL hn).source :=
      hg.tendsto.eventually ((hf.toOpenPartialHomeomorph f hL hn).open_source.mem_nhds
        (hf.mem_toOpenPartialHomeomorph_source hL hn))
    filter_upwards [hev, self_mem_nhdsWithin] with v hv hv'
    rw [ContDiffAt.localInverse]
    conv_rhs => rw [← hfg v hv']
    exact ((hf.toOpenPartialHomeomorph f hL hn).left_inv hv).symm
  · have h := hf.localInverse_apply_image hL hn
    rw [hfg w hw] at h
    exact h.symm

/-- The model space of surfaces with corners, two half lines. -/
abbrev QuarterSpace : Type := ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)

/-- The complex number `a + i b` of the point `(b, a)` of the quadrant. -/
def quadrantCoord (x : QuarterSpace) : ℂ :=
  ⟨halfLineCoord x.2, halfLineCoord x.1⟩

/-- The point of the quadrant of a complex number, cut off to the quadrant. -/
def quadrantPoint (z : ℂ) : QuarterSpace :=
  (halfLineMk z.im, halfLineMk z.re)

/-- The square root of a point of the upper half plane which lies in the first quadrant. -/
def planeRoot (w : ℂ) : ℂ := ⟨√((‖w‖ + w.re) / 2), √((‖w‖ - w.re) / 2)⟩

/-- The square root in the first quadrant squares to the point. -/
theorem planeRoot_sq {w : ℂ} (hw : w ∈ upperPlane) : planeRoot w ^ 2 = w := by
  have h1 := Complex.abs_re_le_norm w
  rw [abs_le] at h1
  have hb : 0 ≤ (‖w‖ - w.re) / 2 := by linarith
  have ha : 0 ≤ (‖w‖ + w.re) / 2 := by linarith
  rw [pow_two]
  refine Complex.ext ?_ ?_
  · simp only [planeRoot, Complex.mul_re, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    ring
  · simp only [planeRoot, Complex.mul_im]
    rw [mul_comm √((‖w‖ - w.re) / 2), ← two_mul, ← Real.sqrt_mul ha]
    have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [show (‖w‖ + w.re) / 2 * ((‖w‖ - w.re) / 2) = (w.im / 2) ^ 2 by nlinarith,
      Real.sqrt_sq (by have : 0 ≤ w.im := hw; linarith)]
    ring

/-- The square root in the first quadrant is continuous. -/
theorem continuous_planeRoot : Continuous planeRoot :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((((continuous_norm.add Complex.continuous_re).div_const 2).sqrt).prodMk
      (((continuous_norm.sub Complex.continuous_re).div_const 2).sqrt))

/-- A point of the quadrant is the square root of its square. -/
theorem planeRoot_quadrantCoord_sq (x : QuarterSpace) :
    planeRoot (quadrantCoord x ^ 2) = quadrantCoord x := by
  have h0 := halfLineCoord_nonneg x.1
  have h1 := halfLineCoord_nonneg x.2
  have hn : ‖quadrantCoord x ^ 2‖ =
      halfLineCoord x.2 * halfLineCoord x.2 + halfLineCoord x.1 * halfLineCoord x.1 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
    rfl
  have hre : (quadrantCoord x ^ 2).re =
      halfLineCoord x.2 * halfLineCoord x.2 - halfLineCoord x.1 * halfLineCoord x.1 := by
    rw [pow_two, Complex.mul_re]
    rfl
  refine Complex.ext ?_ ?_
  · simp only [planeRoot, hn, hre]
    rw [show ∀ a b : ℝ, (a + b + (a - b)) / 2 = a from fun a b => by ring]
    exact Real.sqrt_mul_self h1
  · simp only [planeRoot, hn, hre]
    rw [show ∀ a b : ℝ, (a + b - (a - b)) / 2 = b from fun a b => by ring]
    exact Real.sqrt_mul_self h0

/-- The square of a point of the quadrant lies in the upper half plane. -/
theorem quadrantCoord_sq_mem (x : QuarterSpace) : quadrantCoord x ^ 2 ∈ upperPlane := by
  have h0 := halfLineCoord_nonneg x.1
  have h1 := halfLineCoord_nonneg x.2
  show 0 ≤ (quadrantCoord x ^ 2).im
  rw [pow_two, Complex.mul_im]
  simp only [quadrantCoord]
  positivity

/-- Back from the complex number of a point of the quadrant to the point. -/
theorem quadrantPoint_quadrantCoord (x : QuarterSpace) :
    quadrantPoint (quadrantCoord x) = x := by
  exact Prod.ext (halfLineMk_coord x.1) (halfLineMk_coord x.2)

/-- The complex number of the point of the quadrant of a complex number in the quadrant. -/
theorem quadrantCoord_quadrantPoint {z : ℂ} (hre : 0 ≤ z.re) (him : 0 ≤ z.im) :
    quadrantCoord (quadrantPoint z) = z :=
  Complex.ext (halfLineCoord_mk_of_nonneg hre) (halfLineCoord_mk_of_nonneg him)

/-- The complex coordinate of the quadrant is smooth. -/
theorem contMDiff_quadrantCoord :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ quadrantCoord := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      Complex.equivRealProdCLM.symm (y.2 0, y.1 0) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (((contDiff_piLp_apply 2).comp contDiff_snd).prodMk
        ((contDiff_piLp_apply 2).comp contDiff_fst))
  exact (contMDiff_iff_contDiff.2 h).comp
    (ModelWithCorners.contMDiff (I := (𝓡∂ 1).prod (𝓡∂ 1)) (n := ∞))

/-- The point of the quadrant depends continuously on the complex number. -/
theorem continuous_quadrantPoint : Continuous quadrantPoint :=
  (continuous_halfLineMk.comp Complex.continuous_im).prodMk
    (continuous_halfLineMk.comp Complex.continuous_re)

/-- **The opening of a corner**: the homeomorphism `z ↦ z ^ 2` of the quadrant onto the half
plane. -/
def squareHomeomorph : QuarterSpace ≃ₜ EuclideanHalfSpace 2 where
  toFun x := planePoint (quadrantCoord x ^ 2)
  invFun y := quadrantPoint (planeRoot (planeCoord y))
  left_inv x := by
    dsimp only
    rw [planeCoord_planePoint (quadrantCoord_sq_mem x), planeRoot_quadrantCoord_sq,
      quadrantPoint_quadrantCoord]
  right_inv y := by
    dsimp only
    rw [quadrantCoord_quadrantPoint (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      planeRoot_sq (planeCoord_mem y), planePoint_planeCoord]
  continuous_toFun := continuous_planePoint.comp
    ((continuous_pow 2).comp contMDiff_quadrantCoord.continuous)
  continuous_invFun := continuous_quadrantPoint.comp
    (continuous_planeRoot.comp continuous_planeCoord)

/-- **The opening of a corner is a diffeomorphism away from the corner.** -/
theorem isLocalDiffeomorphAt_squareHomeomorph {x : QuarterSpace}
    (hx : quadrantCoord x ≠ 0) :
    IsLocalDiffeomorphAt (((𝓡∂ 1).prod (𝓡∂ 1))) (𝓡∂ 2) ∞ squareHomeomorph x := by
  have hpow : ContDiff ℝ ∞ fun z : ℂ => z ^ 2 := contDiff_id.pow 2
  have hto : ContMDiff (((𝓡∂ 1).prod (𝓡∂ 1))) (𝓡∂ 2) ∞ squareHomeomorph :=
    fun _ => contMDiffAt_planePoint quadrantCoord_sq_mem
      ((contMDiff_iff_contDiff.2 hpow).comp contMDiff_quadrantCoord).contMDiffAt
  have hopen : IsOpen {y : QuarterSpace | quadrantCoord y ≠ 0} :=
    isOpen_ne_fun contMDiff_quadrantCoord.continuous continuous_const
  refine ⟨{ squareHomeomorph.toEquiv.toPartialEquiv.restr {y | quadrantCoord y ≠ 0} with
    open_source := ?_
    open_target := ?_
    contMDiffOn_toFun := hto.contMDiffOn
    contMDiffOn_invFun := ?_ }, ?_, fun _ _ => rfl⟩
  · simpa using hopen
  · simpa using hopen.preimage squareHomeomorph.continuous_invFun
  · intro y hy
    have hy' : quadrantCoord (squareHomeomorph.symm y) ≠ 0 := by simpa using hy
    have hyr : planeRoot (planeCoord y) ≠ 0 := by
      intro e
      apply hy'
      change quadrantCoord (quadrantPoint (planeRoot (planeCoord y))) = 0
      rw [quadrantCoord_quadrantPoint (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), e]
    have hroot : ContDiffWithinAt ℝ ∞ planeRoot upperPlane (planeCoord y) :=
      contDiffWithinAt_of_rightInverse hpow.contDiffAt (hasStrictDerivAt_pow 2 _)
        (by simp [hyr]) continuous_planeRoot.continuousWithinAt (fun v hv => planeRoot_sq hv)
        (planeCoord_mem y)
    have hsm : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun q => planeRoot (planeCoord q)) y :=
      (hroot.contMDiffWithinAt.comp y contMDiff_planeCoord.contMDiffAt.contMDiffWithinAt
        fun q _ => planeCoord_mem q).contMDiffAt univ_mem
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hre : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun q => (planeRoot (planeCoord q)).re) y :=
      (contMDiff_iff_contDiff.2 Complex.reCLM.contDiff).contMDiffAt.comp y hsm
    have him : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun q => (planeRoot (planeCoord q)).im) y :=
      (contMDiff_iff_contDiff.2 Complex.imCLM.contDiff).contMDiffAt.comp y hsm
    have h := (contMDiffAt_iff_halfLineCoord_comp.2 (him.congr_of_eventuallyEq
        (Eventually.of_forall fun q => halfLineCoord_mk_of_nonneg (Real.sqrt_nonneg _)))).prodMk
      (contMDiffAt_iff_halfLineCoord_comp.2 (hre.congr_of_eventuallyEq
        (Eventually.of_forall fun q => halfLineCoord_mk_of_nonneg (Real.sqrt_nonneg _))))
    rw [chartedSpaceSelf_prod] at h
    exact h
  · simpa using hx

end OpenClosedTFT
