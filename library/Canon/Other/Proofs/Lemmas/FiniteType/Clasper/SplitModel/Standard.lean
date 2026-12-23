import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Oval
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.EdgeSlamDunk
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Placement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeStraightening

/-!
# A chain of four curves and its slam-dunk

In space a tube about the unit circle of the plane `y = 0` is given whose punctured real discs
sweep that plane outside the circle, with the coordinate `w` there equal to `p / 8` once
`|w| ≥ 1/4`. A slam-dunk in it, on the circle and a meridian circle, moves a hairpin about the
point `8` of the plane back by `8`, about the circle, and fixes a hairpin through the hole. The
chain may be placed in any oriented manifold.

## Main results

* `Canon.SplitModel.coreCircle_false`, `Canon.SplitModel.coreCircle_true`
* `Canon.SplitModel.exists_chainGluing`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SplitModel

open UnknotTube (V)
open ClaspModel (clamp)

/-- The step between the two formulas for the radius. -/
def radiusStep (r : ℝ) : ℝ := Real.smoothTransition (12 * r - 2)

/-- The distance from the axis of the tube's points over a real part: `1 + 3r/13` near `[-1, 0]`,
`8 r` from `1/4` on, and at least `38/65` everywhere. -/
def radius (r : ℝ) : ℝ :=
  (1 - radiusStep r) * (1 + 3 / 13 * clamp (7 / 5) (9 / 5) r) + radiusStep r * (8 * r)

theorem radiusStep_eq_zero {r : ℝ} (h : r ≤ 1 / 6) : radiusStep r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem radiusStep_eq_one {r : ℝ} (h : 1 / 4 ≤ r) : radiusStep r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem clamp_eq {r : ℝ} (h : |r| ≤ 7 / 5) : clamp (7 / 5) (9 / 5) r = r :=
  (ClaspModel.clamp_props (by norm_num) (by norm_num) r).1 h

theorem radius_eq_affine {r : ℝ} (h₁ : -7 / 5 ≤ r) (h₂ : r ≤ 1 / 6) :
    radius r = 1 + 3 / 13 * r := by
  rw [radius, radiusStep_eq_zero h₂, clamp_eq (abs_le.2 ⟨by linarith, by linarith⟩)]
  ring

theorem radius_eq_eight {r : ℝ} (h : 1 / 4 ≤ r) : radius r = 8 * r := by
  rw [radius, radiusStep_eq_one h]
  ring

theorem contDiff_radius : ContDiff ℝ ∞ radius := by
  have hs : ContDiff ℝ ∞ radiusStep := Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.sub hs).mul
      (contDiff_const.add (contDiff_const.mul ClaspModel.contDiff_clamp))).add
    (hs.mul (contDiff_const.mul contDiff_id))

theorem lt_radius (r : ℝ) : 38 / 65 < radius r := by
  have hb := abs_lt.1 (ClaspModel.clamp_props (by norm_num) (by norm_num) r (b := 7 / 5)
    (B := 9 / 5)).2
  have h0 : 0 ≤ radiusStep r := Real.smoothTransition.nonneg _
  have h1 : radiusStep r ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt r (1 / 6) with h | h
  · rw [radius, radiusStep_eq_zero h]
    linarith
  · rw [radius]
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2]
      linarith
    · nlinarith [mul_pos h2 (sub_pos.2 h), mul_nonneg (sub_nonneg.2 h1)
        (show (0 : ℝ) ≤ 1 + 3 / 13 * clamp (7 / 5) (9 / 5) r - 38 / 65 by linarith)]

theorem radius_pos (r : ℝ) : 0 < radius r := lt_trans (by norm_num) (lt_radius r)

theorem deriv_radius_pos (r : ℝ) : 0 < deriv radius r := by
  obtain ⟨c, hc, hd⟩ := ClaspModel.exists_hasDerivAt_clamp (b := 7 / 5) (B := 9 / 5) (by norm_num)
    (by norm_num) r
  have hs' : HasDerivAt radiusStep (deriv radiusStep r) r :=
    (((Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)).differentiable
      one_ne_zero r).hasDerivAt
  have hd' : HasDerivAt radius _ r :=
    ((hs'.const_sub 1).mul ((hd.const_mul (3 / 13)).const_add 1)).add
    (hs'.mul ((hasDerivAt_id r).const_mul 8))
  rw [hd'.deriv]
  have h0 : 0 ≤ deriv radiusStep r :=
    (Real.smoothTransition.monotone.comp fun a b h => by linarith).deriv_nonneg
  have h1 : radiusStep r ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ radiusStep r := Real.smoothTransition.nonneg _
  have key : 0 ≤ deriv radiusStep r * (8 * r - 1 - 3 / 13 * clamp (7 / 5) (9 / 5) r) := by
    by_cases hr : r < 1 / 6 ∨ 1 / 4 < r
    · have : deriv radiusStep r = 0 := by
        rcases hr with hr | hr
        · rw [(show radiusStep =ᶠ[𝓝 r] fun _ => (0 : ℝ) from
            (gt_mem_nhds hr).mono fun x hx => radiusStep_eq_zero (le_of_lt hx)).deriv_eq,
            deriv_const]
        · rw [(show radiusStep =ᶠ[𝓝 r] fun _ => (1 : ℝ) from
            (lt_mem_nhds hr).mono fun x hx => radiusStep_eq_one (le_of_lt hx)).deriv_eq,
            deriv_const]
      rw [this, zero_mul]
    · push Not at hr
      rw [clamp_eq (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact mul_nonneg h0 (by linarith)
  have hpos : 0 < (1 - radiusStep r) * (3 / 13 * c) + radiusStep r * 8 := by
    rcases h2.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) hc.le]
  nlinarith

theorem radius_zero : radius 0 = 1 := by
  rw [radius_eq_affine (by norm_num) (by norm_num)]; norm_num

theorem strictMono_radius : StrictMono radius := strictMono_of_deriv_pos deriv_radius_pos

/-- The tube about the unit circle of the plane `y = 0`, flattened by `η`. -/
def sweptTube (η : ℝ) (p : Circle × ℂ) : V :=
  !₂[radius p.2.re * (p.1 : ℂ).re, η * p.2.im, radius p.2.re * (p.1 : ℂ).im]

theorem sweptTube_injective {η : ℝ} (hη : η ≠ 0) : Injective (sweptTube η) := by
  intro p q h
  have h0 : radius p.2.re * (p.1 : ℂ).re = radius q.2.re * (q.1 : ℂ).re := by
    simpa [sweptTube] using congrArg (fun v : V => v 0) h
  have h1 : η * p.2.im = η * q.2.im := by
    simpa [sweptTube] using congrArg (fun v : V => v 1) h
  have h2 : radius p.2.re * (p.1 : ℂ).im = radius q.2.re * (q.1 : ℂ).im := by
    simpa [sweptTube] using congrArg (fun v : V => v 2) h
  have hp : 0 < radius p.2.re := radius_pos _
  have hq : 0 < radius q.2.re := radius_pos _
  have hc : (radius p.2.re : ℂ) * (p.1 : ℂ) = (radius q.2.re : ℂ) * (q.1 : ℂ) :=
    Complex.ext (by simpa using h0) (by simpa using h2)
  have hr : radius p.2.re = radius q.2.re := by
    simpa [abs_of_pos hp, abs_of_pos hq, Circle.norm_coe] using congrArg norm hc
  refine Prod.ext (Circle.ext ?_) (Complex.ext (strictMono_radius.injective hr)
    (mul_left_cancel₀ hη h1))
  rw [hr] at hc
  exact mul_left_cancel₀ (by simpa using hq.ne') hc

/-- The tube is an oriented tube about the unit circle. -/
theorem isOrientedTube_sweptTube {η : ℝ} (hη : 0 < η) :
    IsOrientedTube (standardOrientation 3) (coreCircle (sweptTube η)) (sweptTube η) := by
  set F : V → V := fun v => !₂[radius (v 1) * Real.cos (v 0), η * v 2,
    radius (v 1) * Real.sin (v 0)] with hFdef
  have hF : sweptTube η ∘ solidTorusCoord = F := funext fun v => by
    simp [sweptTube, solidTorusCoord, hFdef, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  let D : V → V →L[ℝ] V := fun v => LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[deriv radius (v 1) * u 1 * Real.cos (v 0) -
          radius (v 1) * Real.sin (v 0) * u 0, η * u 2,
          deriv radius (v 1) * u 1 * Real.sin (v 0) + radius (v 1) * Real.cos (v 0) * u 0]
      map_add' := fun u w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp <;> ring }
  have hd : ∀ v, HasFDerivAt F (D v) v := fun v => by
    have h0 : HasFDerivAt (fun u : V => u 0) (UnknotTube.coord 0) v :=
      (UnknotTube.coord 0).hasFDerivAt
    have h1 : HasFDerivAt (fun u : V => u 1) (UnknotTube.coord 1) v :=
      (UnknotTube.coord 1).hasFDerivAt
    have h2 : HasFDerivAt (fun u : V => u 2) (UnknotTube.coord 2) v :=
      (UnknotTube.coord 2).hasFDerivAt
    have hr := ((contDiff_radius.differentiable (by simp) (v 1)).hasDerivAt).comp_hasFDerivAt v h1
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((hr.mul h0.cos).congr_fderiv ?_).congr_of_eventuallyEq
        (.of_forall fun u => by simp [hFdef])
      ext u; simp [D]; ring
    · refine ((h2.const_mul η).congr_fderiv ?_).congr_of_eventuallyEq
        (.of_forall fun u => by simp [hFdef])
      ext u; simp [D]
    · refine ((hr.mul h0.sin).congr_fderiv ?_).congr_of_eventuallyEq
        (.of_forall fun u => by simp [hFdef])
      ext u; simp [D]; ring
  have hdet : ∀ v, 0 < LinearMap.det (D v).toLinearMap := fun v => by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    have := mul_pos (mul_pos (deriv_radius_pos (v 1)) (radius_pos (v 1))) hη
    simp [D, LinearMap.toMatrix_apply]
    nlinarith [Real.sin_sq_add_cos_sq (v 0)]
  have hFs : ContDiff ℝ ∞ F := by
    rw [contDiff_euclidean]
    intro i
    have c := fun j : Fin 3 => UnknotTube.contDiff_coord j
    fin_cases i <;> simp only [hFdef, PiLp.toLp_apply]
    · exact (contDiff_radius.comp (c 1)).mul (Real.contDiff_cos.comp (c 0))
    · exact contDiff_const.mul (c 2)
    · exact (contDiff_radius.comp (c 1)).mul (Real.contDiff_sin.comp (c 0))
  have hFl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F := fun v =>
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hFs.contMDiff.contMDiffOn (mem_univ v)
      (by rw [mfderiv_eq_fderiv, (hd v).fderiv]
          exact (LinearMap.equivOfDetNeZero _ (hdet v).ne').bijective)
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (sweptTube η) := fun q => by
    obtain ⟨x, rfl⟩ := SolidTorus.surjective_cover q
    obtain ⟨v, rfl⟩ := UnknotTube.splitEquiv.surjective x
    refine (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).of_comp_right ?_
    rw [hF]
    exact hFl v
  refine ⟨IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph
    (sweptTube_injective hη.ne'), hl, rfl, fun v => ⟨finrank_euclideanSpace_fin, ?_⟩⟩
  refine isPositiveFrame_differential_single (f := sweptTube η ∘ solidTorusCoord) ?_
  rw [hF]
  exact Clasper.preservesOrientationAt_affine (hd v) (hdet v)

/-- The point of the plane `y = 0` with coordinate `w` outside the circle. -/
def planePoint (w : ℂ) : V := !₂[8 * w.re, 0, 8 * w.im]

/-- Far enough out the real discs of the tube are the plane in the coordinate `w`. -/
theorem sweptTube_exchangeCircles (η : ℝ) {w : ℂ} (hw : 1 / 4 ≤ ‖w‖) :
    sweptTube η (exchangeCircles (1, w)) = planePoint w := by
  ext i
  fin_cases i <;>
    simp [sweptTube, exchangeCircles, planePoint, radius_eq_eight hw, Circle.coe_exp, mul_assoc]

/-- A point of the plane outside the unit circle is on a real disc, at positive radius. -/
theorem exists_real_of_plane (η : ℝ) {p : V} (h1 : p 1 = 0) (hp : 1 < p 0 ^ 2 + p 2 ^ 2) :
    ∃ (z : Circle) (r : ℝ), 0 < r ∧ sweptTube η (z, (r : ℂ)) = p := by
  set w : ℂ := ⟨p 0, p 2⟩ with hwdef
  have hw : 1 < ‖w‖ := by
    have : ‖w‖ ^ 2 = p 0 ^ 2 + p 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hwdef]; ring
    nlinarith [norm_nonneg w]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ ‖w‖ + 1 by positivity)
    contDiff_radius.continuous.continuousOn (show ‖w‖ ∈ Icc (radius 0) (radius (‖w‖ + 1)) from
      ⟨by rw [radius_zero]; exact hw.le, by
        rw [radius_eq_eight (by linarith)]; linarith⟩)
  have hr0 : 0 < r := by
    rcases hr.1.lt_or_eq with h | h
    · exact h
    · rw [← h, radius_zero] at he; linarith
  refine ⟨Circle.exp w.arg, r, hr0, ?_⟩
  ext i
  fin_cases i
  · simp [sweptTube, he, Circle.coe_exp, hwdef]
  · simp [sweptTube, h1]
  · simp [sweptTube, he, Circle.coe_exp, hwdef]

/-- The squared height of the moving hairpin in the coordinate `w`. -/
def armProfile (u : ℝ) : ℝ := Clasper.hairpinProfile (13 * u / 2 - 5) / 4

/-- The hairpin of the plane whose turn has the coordinate `7/13 + s`. -/
def arm (s : ℝ) : Set V :=
  planePoint '' {w : ℂ | w.im ^ 2 = armProfile (w.re - s)}

/-- The hairpin through the hole of the circle, in the plane `z = 0`, with its turn at
`-7/13`. -/
def throughHairpin : Set V :=
  {p | p 2 = 0 ∧ p 1 ^ 2 = Clasper.hairpinProfile (-(13 * p 0 / 2 + 5))}

theorem turn_le_of_mem {u v : ℝ} (h : v ^ 2 = armProfile u) : 7 / 13 ≤ u := by
  by_contra hu
  push Not at hu
  have : Clasper.hairpinProfile (13 * u / 2 - 5) = 13 * u / 2 - 5 + 3 / 2 :=
    Clasper.profile_eq_of_le (by linarith)
  nlinarith [sq_nonneg v,
    show armProfile u = Clasper.hairpinProfile (13 * u / 2 - 5) / 4 from rfl]

theorem armProfile_eq {u : ℝ} (h : 9 / 13 ≤ u) : armProfile u = 1 / 4 := by
  rw [armProfile, Clasper.profile_eq_one (by linarith)]

theorem quarter_le_norm {w : ℂ} {s : ℝ} (hs : s = 0 ∨ s = -1)
    (h : w.im ^ 2 = armProfile (w.re - s)) : 1 / 4 ≤ ‖w‖ := by
  have hu := turn_le_of_mem h
  rcases le_or_gt (9 / 13) (w.re - s) with h5 | h5
  · rw [armProfile_eq h5] at h
    have : |w.im| = 1 / 2 := by
      nlinarith [sq_abs w.im, abs_nonneg w.im]
    linarith [Complex.abs_im_le_norm w]
  · rcases hs with rfl | rfl
    · linarith [Complex.re_le_norm w]
    · linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]

/-- The first knot is the unit circle of the plane `y = 0`. -/
theorem coreCircle_false (η : ℝ) :
    coreCircle (sweptTube η ∘ SlamDunk.pairTube false) =
      {p : V | p 1 = 0 ∧ p 0 ^ 2 + p 2 ^ 2 = 1} := by
  have h : ∀ z : Circle, sweptTube η (z, 0) = !₂[(z : ℂ).re, 0, (z : ℂ).im] := fun z => by
    simp [sweptTube, radius_zero]
  ext p
  simp only [coreCircle, mem_range, comp_apply, (SlamDunk.pairTube_props.1 _).1, h]
  constructor
  · rintro ⟨z, rfl⟩
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    exact ⟨by simp, by simp; linarith⟩
  · rintro ⟨h1, h02⟩
    refine ⟨⟨⟨p 0, p 2⟩, ?_⟩, ?_⟩
    · rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm, Complex.norm_def,
        Complex.normSq_mk, ← sq, ← sq, h02, Real.sqrt_one]
    · ext i; fin_cases i <;> simp [h1]

/-- The second knot is an oval of the plane `z = 0` about the point `1` of the first. -/
theorem coreCircle_true {η : ℝ} (hη : η ≠ 0) :
    coreCircle (sweptTube η ∘ SlamDunk.pairTube true) =
      {p : V | p 2 = 0 ∧ ∃ r, p 0 = radius r ∧ p 1 ^ 2 = η ^ 2 * (1 - r ^ 2)} := by
  have h : ∀ z : Circle,
      sweptTube η (1, (z : ℂ)) = !₂[radius (z : ℂ).re, η * (z : ℂ).im, 0] := fun z => by
    simp [sweptTube]
  ext p
  simp only [coreCircle, mem_range, comp_apply, (SlamDunk.pairTube_props.1 _).2, h]
  constructor
  · rintro ⟨z, rfl⟩
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    exact ⟨by simp, (z : ℂ).re, by simp, by simp; rw [mul_pow]; congr 1; linarith⟩
  · rintro ⟨h2, r, h0, h1⟩
    refine ⟨⟨⟨r, p 1 / η⟩, ?_⟩, ?_⟩
    · rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm, Complex.norm_def,
        Complex.normSq_mk, ← sq, ← sq, div_pow, h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hη),
        add_sub_cancel, Real.sqrt_one]
    · ext i; fin_cases i <;> simp [h0, h2, mul_div_cancel₀ _ hη]

/-- The real annulus of the first knot lies in the plane `y = 0`, that of the second in
`z = 0`. -/
theorem pairTube_real (η : ℝ) (b : Bool) (z : Circle) (t : ℝ) :
    sweptTube η (SlamDunk.pairTube b (z, (t : ℂ))) (bif b then 2 else 1) = 0 := by
  cases b
  · obtain ⟨s, hs⟩ := SlamDunk.pairTube_props.2.1 z t
    simp [hs, sweptTube]
  · simp [sweptTube, SlamDunk.pairTube_props.2.2.1 z t]

/-- A bijection of the plane which keeps horizontal lines and translates a disc of radius two is
increasing on each line that meets the disc. -/
theorem strictMono_re {g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} (him : ∀ x, (g x).im = x.im)
    (hg : ∀ x, ‖x‖ ≤ 2 → g x = x - 1) {v : ℝ} (hv : |v| ≤ 1) :
    StrictMono fun u : ℝ => (g ⟨u, v⟩).re := by
  have hc : Continuous fun u : ℝ => (g ⟨u, v⟩).re :=
    Complex.continuous_re.comp (g.contMDiff.continuous.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have hinj : Injective fun u : ℝ => (g ⟨u, v⟩).re := fun a b h => by
    have : g ⟨a, v⟩ = g ⟨b, v⟩ := Complex.ext h (by rw [him, him])
    exact congrArg Complex.re (g.injective this)
  refine (hc.strictMono_of_inj hinj).resolve_right fun ha => ?_
  have h0 : ∀ u : ℝ, |u| ≤ 1 → (g ⟨u, v⟩).re = u - 1 := fun u hu => by
    rw [hg _ ((Complex.norm_le_abs_re_add_abs_im _).trans (by simpa using by linarith))]
    simp
  have := ha (show (0 : ℝ) < 1 by norm_num)
  simp only [h0 0 (by norm_num), h0 1 (by norm_num)] at this
  linarith

section Placed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : ManifoldOrientation (𝓡 3) M} {P : V → M}

/-- The slam-dunk in the flattened tube, placed in a manifold, moves the hairpin about `8` back by
`8`, fixes the one through the hole and keeps the plane outside the circle. -/
theorem exists_chainGluing (hP : Clasper.IsPositiveEmbeddingOn o univ P) :
    ∃ (η B : ℝ) (σ : Bool → Circle × ℂ → M) (ψ : M → M), 0 < η ∧ η ≤ 1 / 20 ∧
      IsFramedSurgeryGluing o o (fun b => P ∘ sweptTube η ∘ SlamDunk.pairTube b) σ ψ ∧
      (∀ b q, ‖sweptTube η (SlamDunk.pairTube b q)‖ ≤ B) ∧
      (∀ p ∉ P '' Metric.closedBall 0 B, ψ p = p) ∧
      (∀ᶠ p in 𝓝ˢ (P '' throughHairpin), ψ p = p) ∧ ψ '' (P '' arm 0) = P '' arm (-1) ∧
      ∀ q : V, q 1 = 0 → 1 < q 0 ^ 2 + q 2 ^ 2 → ∃ q' : V, q' 1 = 0 ∧ ψ (P q) = P q' := by
  obtain ⟨g, R, hR, hg, him, hfar, -⟩ := SlamDunk.exists_discShift
  have hR0 : 0 < R := two_pos.trans_le hR
  set η := 1 / (10 * R) with hη
  have hη0 : 0 < η := by positivity
  have hT := isOrientedTube_sweptTube hη0
  have hl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P x := fun x =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hP.2.1 hP.injOn
      (fun y hy => PreservesOrientation.bijective (E := V) (F := V)
        (hP.preservesOrientationAt hy)) (mem_univ x)
  have hTM := hT.comp_of_subset (o₁ := o) (ψ := P) (subset_univ _) hP.injOn (fun x _ => hl x)
    fun x hx => hP.preservesOrientationAt hx
  obtain ⟨ψ, hglue, hψ, hfix⟩ :=
    SlamDunk.exists_isFramedSurgeryGluing_shiftMap hTM hR hg hfar
  simp only [comp_apply] at hψ
  set C := sweptTube η '' {q : Circle × ℂ | ‖q.2‖ ≤ R}
  have hcpt : IsCompact C := by
    refine IsCompact.image ?_ hT.isOpenEmbedding.continuous
    rw [show {q : Circle × ℂ | ‖q.2‖ ≤ R} = univ ×ˢ Metric.closedBall (0 : ℂ) R by ext q; simp]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  have hfixP : ∀ p ∉ P '' C, ψ p = p := fun p hp => hfix p fun ⟨q, hq, e⟩ =>
    hp ⟨_, mem_image_of_mem _ hq, e⟩
  obtain ⟨B, hB⟩ := hcpt.isBounded.exists_norm_le
  have hmove : ∀ {w : ℂ}, 1 / 4 ≤ ‖w‖ → 1 / 4 ≤ ‖g w‖ →
      ψ (P (planePoint w)) = P (planePoint (g w)) := by
    intro w h1 h2
    have hw : w ≠ 0 := fun h => by rw [h, norm_zero] at h1; norm_num at h1
    rw [← sweptTube_exchangeCircles η h1, hψ, SlamDunk.shiftMap,
      exchangeCircles_exchangeCircles (p := (1, w)) hw, sweptTube_exchangeCircles η h2]
  have h21 : ∀ u v : ℝ, |u| ≤ 3 / 2 → |v| ≤ 1 / 2 → g ⟨u, v⟩ = ⟨u - 1, v⟩ := fun u v hu hv => by
    rw [hg _ ((Complex.norm_le_abs_re_add_abs_im _).trans (by simpa using by linarith))]
    exact Complex.ext (by simp) (by simp)
  have hP1 : ∀ u : ℝ, armProfile u ≤ 1 / 4 := fun u =>
    div_le_div_of_nonneg_right (Clasper.profile_le_one _) (by norm_num)
  have habs : ∀ {w : ℂ} {s : ℝ}, w.im ^ 2 = armProfile (w.re - s) → |w.im| ≤ 1 / 2 :=
    fun {w s} h => abs_le_of_sq_le_sq (by nlinarith [hP1 (w.re - s)]) (by norm_num)
  have hline : ∀ {w : ℂ}, |w.im| ≤ 1 / 2 → (3 / 2 ≤ w.re ↔ 1 / 2 ≤ (g w).re) := fun {w} hv => by
    have hm := strictMono_re him hg (v := w.im) (by linarith)
    have he : (g ⟨3 / 2, w.im⟩).re = 1 / 2 := by
      rw [h21 _ _ (by norm_num) hv]; norm_num
    rw [← he]
    exact hm.le_iff_le.symm
  refine ⟨η, B, _, ψ, hη0, by rw [hη]; exact one_div_le_one_div_of_le (by norm_num) (by linarith),
    hglue, fun b q => hB _ (mem_image_of_mem _ ?_), fun p hp => hfixP p ?_,
    ?_, ?_, fun q h1 hq => ?_⟩
  · exact (SlamDunk.pairTube_props.2.2.2 b q).trans hR
  · exact fun h => hp (image_mono (fun x hx => mem_closedBall_zero_iff.2 (hB x hx)) h)
  · refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    refine Filter.mem_of_superset ((hcpt.image_of_continuousOn (hP.2.1.continuousOn.mono
      (subset_univ _))).isClosed.isOpen_compl.mem_nhds ?_) fun x hx => hfixP x hx
    rw [mem_compl_iff, hP.injOn.mem_image_iff (subset_univ _) (mem_univ p)]
    rintro ⟨⟨z, x⟩, hx, rfl⟩
    obtain ⟨hz, hy⟩ := hp
    simp [sweptTube] at hz hy
    have hr := lt_radius x.re
    have hzim : (z : ℂ).im = 0 := hz.resolve_left (radius_pos _).ne'
    have hzre : (z : ℂ).re ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply, hzim] at this
      linarith
    have hi : (η * x.im) ^ 2 ≤ 1 / 100 := by
      have h' : |x.im| ≤ R := (Complex.abs_im_le_norm x).trans hx
      have he : η * R = 1 / 10 := by rw [hη]; field_simp
      have : |η * x.im| ≤ 1 / 10 := by
        rw [abs_mul, abs_of_pos hη0, ← he]
        exact mul_le_mul_of_nonneg_left h' hη0.le
      rw [← sq_abs]
      nlinarith [abs_nonneg (η * x.im)]
    rw [hy] at hi
    rcases sq_eq_one_iff.1 hzre with e | e <;> rw [e] at hy hi <;> ring_nf at hy hi
    · rw [Clasper.profile_eq_of_le (by linarith)] at hy
      nlinarith [mul_self_nonneg (η * x.im)]
    · rcases le_or_gt (-5 + radius x.re * (13 / 2)) (-1) with h | h
      · rw [Clasper.profile_eq_of_le h] at hi
        linarith
      · have := Clasper.half_le_profile h.le
        linarith
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      simp only [mem_ofPred_eq, sub_zero] at hw
      have hv := habs (s := 0) (by simpa using hw)
      have hu := turn_le_of_mem hw
      have hgw : (g w).im ^ 2 = armProfile ((g w).re - -1) := by
        rw [him]
        rcases le_or_gt w.re (3 / 2) with h | h
        · rw [show g w = ⟨w.re - 1, w.im⟩ from h21 _ _ (abs_le.2 ⟨by linarith, h⟩) hv]
          simpa using hw
        · rw [hw, armProfile_eq (by linarith),
            armProfile_eq (by linarith [(hline hv).1 h.le])]
      exact ⟨planePoint (g w), ⟨g w, hgw, rfl⟩, (hmove (quarter_le_norm (.inl rfl)
        (by simpa using hw)) (quarter_le_norm (.inr rfl) hgw)).symm⟩
    · rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
      simp only [mem_ofPred_eq, sub_neg_eq_add] at hw'
      have hu := turn_le_of_mem hw'
      have hv := habs (s := -1) (by simpa using hw')
      obtain ⟨w, rfl⟩ := g.surjective w'
      change (g w).im ^ 2 = armProfile ((g w).re + 1) at hw'
      change |(g w).im| ≤ 1 / 2 at hv
      change 7 / 13 ≤ (g w).re + 1 at hu
      rw [him] at hv hw'
      have hw : w.im ^ 2 = armProfile w.re := by
        rcases le_or_gt ((g w).re) (1 / 2) with h | h
        · have he : g w = g ⟨(g w).re + 1, w.im⟩ := by
            rw [h21 ((g w).re + 1) _ (abs_le.2 ⟨by linarith, by linarith⟩) hv]
            exact Complex.ext (by simp) (by simp [him])
          rw [show w.re = (g w).re + 1 from congrArg Complex.re (g.injective he)]
          exact hw'
        · rw [hw', armProfile_eq (by linarith),
            armProfile_eq (by linarith [(hline hv).2 h.le])]
      refine ⟨P (planePoint w), ⟨_, ⟨w, by simpa using hw, rfl⟩, rfl⟩, ?_⟩
      exact hmove (quarter_le_norm (.inl rfl) (by simpa using hw))
        (quarter_le_norm (.inr rfl) (by rw [him]; simpa using hw'))
  · obtain ⟨z, r, hr, rfl⟩ := exists_real_of_plane η h1 hq
    refine ⟨_, ?_, hψ _⟩
    rw [SlamDunk.shiftMap]
    simp [exchangeCircles, Complex.arg_ofReal_of_nonneg hr.le, sweptTube]

end Placed

end Canon.SplitModel
