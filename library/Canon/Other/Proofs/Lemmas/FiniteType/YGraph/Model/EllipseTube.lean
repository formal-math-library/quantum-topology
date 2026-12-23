import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.LineFamily
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk
import Mathlib.Analysis.Convex.Contractible

/-!
# Tubes about the ellipses of a Y-graph

A tube about each ellipse in which the leaf is the meridian circle of radius one in the fibre at
`1` and the plane of the ellipse is the imaginary axis of the disc. The three tubes are disjoint,
so the slam-dunks in them have disjoint supports.

## Main definitions

* `Canon.YGraphModel.ellipseTube`: the tubes.

## Main results

* `Canon.YGraphModel.disjoint_ellipseTube`
* `Canon.YGraphModel.coreCircle_slamTube`: the core and its meridian circle are the ellipse and
  the leaf.
* `Canon.YGraphModel.isSeifertFramedTube_ellipse`: squeezed, the tube is zero-framed.
-/

noncomputable section

open Complex Set Function Topology Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.YGraphModel

open UnknotTube (V)
open BorromeanTubes (squeeze)
open SlamDunk (pairTube)

/-- The place in the normal plane of a point of the disc: the unit circle goes to the circle of
radius `1/4`, the whole disc into the one of radius `25/96`. -/
def discSqueeze (w : ℂ) : ℂ := squeeze (25 / 96) ((24 / 7 : ℝ) • w)

theorem norm_discSqueeze_lt (w : ℂ) : ‖discSqueeze w‖ < 25 / 96 :=
  BorromeanTubes.norm_squeeze_lt (by norm_num) _

theorem injective_discSqueeze : Injective discSqueeze :=
  (BorromeanTubes.injective_squeeze (by norm_num)).comp (smul_right_injective ℂ (by norm_num))

theorem isLocalDiffeomorph_discSqueeze :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ discSqueeze := fun w =>
  ((LinearEquiv.smulOfUnit (Units.mk0 (24 / 7 : ℝ) (by norm_num)) : ℂ ≃ₗ[ℝ] ℂ)
    |>.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph w).comp _ _
      (BorromeanTubes.isLocalDiffeomorph_squeeze (by norm_num) _)

/-- The factor by which a point of the disc is shrunk. -/
def discFactor (w : ℂ) : ℝ := 25 / 4 / √(49 + 576 * ‖w‖ ^ 2)

theorem discSqueeze_eq (w : ℂ) : discSqueeze w = discFactor w • w := by
  have h : √(1 + ‖(24 / 7 : ℝ) • w‖ ^ 2) = √(49 + 576 * ‖w‖ ^ 2) / 7 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      show 1 + (24 / 7 * ‖w‖) ^ 2 = (49 + 576 * ‖w‖ ^ 2) / 7 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  rw [discSqueeze, squeeze, OpenPartialHomeomorph.univUnitBall_apply, h, smul_smul, smul_smul,
    discFactor]
  congr 1
  field_simp
  ring

theorem discFactor_pos (w : ℂ) : 0 < discFactor w :=
  div_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))

theorem abs_discSqueeze (w : ℂ) :
    |(discSqueeze w).re| < 25 / 96 ∧ |(discSqueeze w).im| < 25 / 96 :=
  ⟨(abs_re_le_norm _).trans_lt (norm_discSqueeze_lt w),
    (abs_im_le_norm _).trans_lt (norm_discSqueeze_lt w)⟩

/-- The disc coordinate of the tube about the unit circle at a place in the normal plane. -/
def fibreCoord (q : ℂ) : ℂ :=
  ⟨q.re / (1 + q.im), ((1 + q.im) ^ 2 + q.re ^ 2 - 1) / (2 * (1 + q.im))⟩

theorem den_fibreCoord {q : ℂ} (h : 0 < 1 + q.im) :
    UnknotTube.den (fibreCoord q) = (1 + q.im)⁻¹ := by
  have hne := h.ne'
  have e : 1 + ‖fibreCoord q‖ ^ 2 =
      (((1 + q.im) ^ 2 + q.re ^ 2 + 1) / (2 * (1 + q.im))) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, fibreCoord]
    field_simp
    ring
  rw [UnknotTube.den, e, Real.sqrt_sq (by positivity), fibreCoord]
  field_simp
  ring

/-- The fibre map of the tubes. -/
def fibreMap (w : ℂ) : ℂ := fibreCoord (discSqueeze w)

theorem one_add_im_pos (w : ℂ) : 0 < 1 + (discSqueeze w).im := by
  linarith [(abs_lt.1 (abs_discSqueeze w).2).1]

theorem tube_fibreMap (z : Circle) (w : ℂ) :
    UnknotTube.tube (z, fibreMap w) =
      UnknotTube.point ((1 + (discSqueeze w).im) • (z : ℂ)) (discSqueeze w).re := by
  have h := one_add_im_pos w
  rw [UnknotTube.tube, UnknotTube.tubeMap, fibreMap, den_fibreCoord h, inv_inv]
  ext i
  fin_cases i <;> simp [UnknotTube.point, fibreCoord]
  field_simp

theorem contDiff_discSqueeze : ContDiff ℝ ∞ discSqueeze :=
  isLocalDiffeomorph_discSqueeze.contMDiff.contDiff

theorem contDiff_fibreMap : ContDiff ℝ ∞ fibreMap := by
  have hX : ContDiff ℝ ∞ fun w => 1 + (discSqueeze w).im :=
    contDiff_const.add (imCLM.contDiff.comp contDiff_discSqueeze)
  have hb : ContDiff ℝ ∞ fun w => (discSqueeze w).re := reCLM.contDiff.comp contDiff_discSqueeze
  exact UnknotTube.contDiff_mk (hb.div hX fun w => (one_add_im_pos w).ne')
    ((((hX.pow 2).add (hb.pow 2)).sub contDiff_const).div (contDiff_const.mul hX)
      fun w => (mul_pos two_pos (one_add_im_pos w)).ne')

/-- Back from the disc coordinate to the place in the normal plane. -/
def normalPlace (h : ℂ) : ℂ := ⟨h.re / UnknotTube.den h, 1 / UnknotTube.den h - 1⟩

theorem normalPlace_fibreMap (w : ℂ) : normalPlace (fibreMap w) = discSqueeze w := by
  have h := (one_add_im_pos w).ne'
  simp only [normalPlace, fibreMap, den_fibreCoord (one_add_im_pos w)]
  apply Complex.ext <;> simp [fibreCoord]
  field_simp

theorem injective_fibreMap : Injective fibreMap := fun a b h =>
  injective_discSqueeze (by rw [← normalPlace_fibreMap, h, normalPlace_fibreMap])

theorem isLocalDiffeomorphAt_fibreMap (w : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fibreMap w := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    contDiff_fibreMap.contMDiff.contMDiffOn (mem_univ w) ?_
  rw [mfderiv_eq_fderiv]
  have hN : ContDiff ℝ ∞ normalPlace :=
    UnknotTube.contDiff_mk (reCLM.contDiff.div UnknotTube.contDiff_den
      fun h => (UnknotTube.den_pos h).ne')
      ((contDiff_const.div UnknotTube.contDiff_den
        fun h => (UnknotTube.den_pos h).ne').sub contDiff_const)
  have hbij : Bijective (fderiv ℝ discSqueeze w) := by
    have := bijective_differential (isLocalDiffeomorph_discSqueeze w) (by simp)
    rwa [differential, mfderiv_eq_fderiv] at this
  have hc : (fderiv ℝ normalPlace (fibreMap w)).comp (fderiv ℝ fibreMap w) =
      fderiv ℝ discSqueeze w := by
    rw [← fderiv_comp w (hN.differentiable (by simp) _) (contDiff_fibreMap.differentiable (by simp)
        _),
      show normalPlace ∘ fibreMap = discSqueeze from funext normalPlace_fibreMap]
  have hinj : Injective (fderiv ℝ fibreMap w) := fun u v e =>
    hbij.1 (by rw [← hc]; simp [e])
  exact ⟨hinj, (fderiv ℝ fibreMap w).toLinearMap.injective_iff_surjective.1 hinj⟩

theorem hasFDerivAt_fibreMap :
    HasFDerivAt fibreMap ((25 / 28 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hS : HasFDerivAt discSqueeze ((25 / 28 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hf : ContDiff ℝ ∞ discFactor :=
      contDiff_const.div ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt
        fun w => by positivity) fun w => (Real.sqrt_pos.2 (by positivity)).ne'
    rw [show discSqueeze = fun w => discFactor w • w from funext discSqueeze_eq]
    refine ((hf.differentiable (by simp) 0).hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv
        ?_
    have : discFactor 0 = 25 / 28 := by
      rw [discFactor, norm_zero, show (49 : ℝ) + 576 * 0 ^ 2 = 7 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    ext v
    simp [this]
  have h0 : discSqueeze 0 = 0 := by simp [discSqueeze_eq]
  have hre : HasFDerivAt (fun q : ℂ => q.re) reCLM 0 := reCLM.hasFDerivAt
  have him : HasFDerivAt (fun q : ℂ => 1 + q.im) imCLM 0 := imCLM.hasFDerivAt.const_add 1
  have hC : HasFDerivAt fibreCoord (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h1 := hre.mul ((hasDerivAt_inv (𝕜 := ℝ) (x := 1 + (0 : ℂ).im) (by simp)).comp_hasFDerivAt
      (0 : ℂ) him)
    have h2 := (((him.pow 2).add (hre.pow 2)).sub_const 1).mul
      ((hasDerivAt_inv (𝕜 := ℝ) (x := 2 * (1 + (0 : ℂ).im)) (by simp)).comp_hasFDerivAt (0 : ℂ)
        (him.const_mul 2))
    have h := equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : ℂ) (h1.prodMk h2)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun q => ?_)
    · ext v
      simp
      exact equivRealProdCLM.symm_apply_apply v
    · simp only [comp_apply, Pi.mul_apply, Pi.add_apply]
      refine ((ContinuousLinearEquiv.eq_symm_apply _).2 ?_)
      simp [fibreCoord, equivRealProdCLM_apply, div_eq_mul_inv]
  refine ((h0.symm ▸ hC).comp (0 : ℂ) hS).congr_fderiv ?_
  simp

/-- The affine map that carries the unit circle onto an ellipse and the fibres' circles of radius
`1/4` onto circles of radius `1/2`. -/
def axisMap (j : Fin 3) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => if i = j then 2 * v 0 else if i = j + 1 then v 1
        else 2 * v 2
      invFun := fun p => !₂[p j / 2, p (j + 1), p (j + 2) / 2]
      map_add' := fun v w => by ext i; fin_cases j <;> fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases j <;> fin_cases i <;> simp <;> ring
      left_inv := fun v => by ext i; fin_cases j <;> fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases j <;> fin_cases i <;> simp <;> ring }

/-- The tube about the ellipse in the plane of the axes `j` and `j + 1`. -/
def ellipseTube (j : Fin 3) : Circle × ℂ → V :=
  (axisMap j ∘ UnknotTube.tube) ∘ Prod.map id fibreMap

theorem ellipseTube_apply (j : Fin 3) (p : Circle × ℂ) :
    ellipseTube j p j = 2 * (1 + (discSqueeze p.2).im) * (p.1 : ℂ).re ∧
      ellipseTube j p (j + 1) = (1 + (discSqueeze p.2).im) * (p.1 : ℂ).im ∧
      ellipseTube j p (j + 2) = 2 * (discSqueeze p.2).re := by
  simp only [ellipseTube, comp_apply, Prod.map, id, tube_fibreMap]
  fin_cases j <;> simp [axisMap, UnknotTube.point] <;> ring

theorem isOrientedTube_ellipseTube (j : Fin 3) :
    IsOrientedTube (standardOrientation 3) (coreCircle (ellipseTube j)) (ellipseTube j) := by
  have hdet : 0 < LinearMap.det (axisMap j).toLinearEquiv.toLinearMap := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    fin_cases j <;> simp [axisMap, LinearMap.toMatrix_apply]
  have hA := UnknotTube.isOrientedTube_tube.comp_of_subset (o₁ := standardOrientation 3)
    (subset_univ _) (axisMap j).injective.injOn
    (fun p _ => (axisMap j).toDiffeomorph.isLocalDiffeomorph p)
    (fun p _ => by
      unfold PreservesOrientationAt
      rw [show differential (𝓡 3) (𝓡 3) (axisMap j) p = (axisMap j : V →L[ℝ] V) from
        (axisMap j : V →L[ℝ] V).hasFDerivAt.hasMFDerivAt.mfderiv]
      exact (preservesOrientation_self_iff_det_pos _ _).2 hdet)
  refine SlamDunk.isOrientedTube_comp hA
    (fun p => ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorphAt_fibreMap p.2))
    (fun p q e => Prod.ext (congrArg Prod.fst e :) (injective_fibreMap (congrArg Prod.snd e :)))
    (L := fun v => !₂[v 0, (fibreMap ⟨v 1, v 2⟩).re, (fibreMap ⟨v 1, v 2⟩).im])
    (L' := BorromeanTubes.diagonal (25 / 28)) (fun v => ?_) ?_ ?_
  · simp [solidTorusCoord, Complex.eta]
  · let P : V →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((UnknotTube.coord 1).prod (UnknotTube.coord 2))
    have e : ∀ v : V, P v = ⟨v 1, v 2⟩ := fun v => by
      exact (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp [equivRealProdCLM_apply,
          UnknotTube.coord])
    have hm : HasFDerivAt (fun v : V => fibreMap ⟨v 1, v 2⟩)
        (((25 / 28 : ℝ) • ContinuousLinearMap.id ℝ ℂ).comp P) 0 := by
      have := (show P 0 = 0 by simp).symm ▸ hasFDerivAt_fibreMap
      exact (this.comp (0 : V) P.hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun v => by simp [e])
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · exact ((UnknotTube.coord 0).hasFDerivAt.congr_fderiv
        (by ext v; simp [BorromeanTubes.diagonal, UnknotTube.coord]))
    · exact (reCLM.hasFDerivAt.comp (0 : V) hm).congr_fderiv
        (by ext v; simp [BorromeanTubes.diagonal, e])
    · exact (imCLM.hasFDerivAt.comp (0 : V) hm).congr_fderiv
        (by ext v; simp [BorromeanTubes.diagonal, e])
  · rw [BorromeanTubes.det_diagonal]; norm_num

theorem ellipseTube_zero (j : Fin 3) (z : Circle) :
    ellipseTube j (z, 0) = planar j (2 * (z : ℂ).re) (z : ℂ).im := by
  obtain ⟨a, b, c⟩ := ellipseTube_apply j (z, 0)
  have h0 : discSqueeze 0 = 0 := by simp [discSqueeze_eq]
  ext i
  have key : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  rcases key j i with rfl | rfl | rfl
  · rw [a, planar_apply_self]; simp [h0]
  · rw [b, planar_apply_one]; simp [h0]
  · rw [c, planar_apply_two]; simp [h0]

/-- The three tubes are disjoint. -/
theorem disjoint_ellipseTube {j k : Fin 3} (h : j ≠ k) :
    Disjoint (range (ellipseTube j)) (range (ellipseTube k)) := by
  suffices ∀ j, Disjoint (range (ellipseTube j)) (range (ellipseTube (j + 1))) by
    have key : ∀ j k : Fin 3, j ≠ k → k = j + 1 ∨ j = k + 1 := by decide
    rcases key j k h with rfl | rfl
    exacts [this j, (this k).symm]
  clear h j k
  intro j
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨z, w⟩, rfl⟩ ⟨⟨z', w'⟩, e⟩
  obtain ⟨a₀, a₁, a₂⟩ := ellipseTube_apply j (z, w)
  obtain ⟨b₀, b₁, b₂⟩ := ellipseTube_apply (j + 1) (z', w')
  rw [show j + 1 + 1 = j + 2 by fin_cases j <;> rfl] at b₁
  rw [show j + 1 + 2 = j by fin_cases j <;> rfl] at b₂
  rw [e] at b₀ b₁ b₂
  simp only at a₀ a₁ a₂ b₀ b₁ b₂
  have hq : (discSqueeze w).re ^ 2 + (discSqueeze w).im ^ 2 < (25 / 96) ^ 2 := by
    have := pow_lt_pow_left₀ (norm_discSqueeze_lt w) (norm_nonneg _) two_ne_zero
    rwa [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at this
  obtain ⟨hm, -⟩ := abs_lt.1 (abs_discSqueeze w').2
  have hz := Circle.normSq_coe z
  have hz' := Circle.normSq_coe z'
  rw [normSq_apply] at hz hz'
  set a := (discSqueeze w).im
  set b := (discSqueeze w).re
  set a' := (discSqueeze w').im
  set b' := (discSqueeze w').re
  have e₁ : (1 + a) * (z : ℂ).re = b' := by linarith
  have e₂ : (1 + a) * (z : ℂ).im = 2 * (1 + a') * (z' : ℂ).re := by linarith
  have e₃ : (1 + a') * (z' : ℂ).im = 2 * b := by linarith
  have key : (1 + a) ^ 2 - b' ^ 2 = 4 * (1 + a') ^ 2 - 16 * b ^ 2 := by
    have p₁ : ((1 + a) * (z : ℂ).re) ^ 2 = b' ^ 2 := by rw [e₁]
    have p₂ : ((1 + a) * (z : ℂ).im) ^ 2 = (2 * (1 + a') * (z' : ℂ).re) ^ 2 := by rw [e₂]
    have p₃ : ((1 + a') * (z' : ℂ).im) ^ 2 = (2 * b) ^ 2 := by rw [e₃]
    linear_combination p₁ + p₂ - 4 * p₃ - (1 + a) ^ 2 * hz + 4 * (1 + a') ^ 2 * hz'
  nlinarith [sq_nonneg b', sq_nonneg (a - 1 / 15)]

/-! ### The two curves in a tube -/

/-- A squeezed tube is Seifert framed when its positive real annulus lies in a contractible set
off the core. -/
theorem isSeifertFramedTube_squeeze {τ : Circle × ℂ → V} {D : Set V} {ε : ℝ} (hε : 0 < ε)
    (h : IsOrientedTube (standardOrientation 3)
      (coreCircle (τ ∘ fun q => (q.1, squeeze ε q.2))) (τ ∘ fun q => (q.1, squeeze ε q.2)))
    [ContractibleSpace D] (hD : ∀ z (t : ℝ), 0 < t → τ (z, (t : ℂ)) ∈ D)
    (hcore : ∀ p ∈ coreCircle τ, p ∉ D) :
    IsSeifertFramedTube (standardOrientation 3) (coreCircle τ)
      (τ ∘ fun q => (q.1, squeeze ε q.2)) := by
  have hc : coreCircle (τ ∘ fun q => (q.1, squeeze ε q.2)) = coreCircle τ := by
    simp only [coreCircle, comp_apply, BorromeanTubes.squeeze_zero]
  rw [hc] at h
  refine ⟨h, ?_⟩
  have hs : squeeze ε 1 = ((ε * (√2)⁻¹ : ℝ) : ℂ) := by
    simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, one_add_one_eq_two]
  have hmem : ∀ z : Circle, τ (z, squeeze ε 1) ∈ D := fun z => hs ▸ hD z _ (by positivity)
  let f : C(↥D, ↥((coreCircle τ)ᶜ)) :=
    ⟨fun p => ⟨p.1, fun hp => hcore _ hp p.2⟩, by fun_prop⟩
  let γ : C(Circle, ↥D) :=
    ⟨fun z => ⟨τ (z, squeeze ε 1), hmem z⟩,
      (h.isOpenEmbedding.continuous.comp (by fun_prop :
        Continuous fun z : Circle => (z, (1 : ℂ)))).subtype_mk hmem⟩
  exact isNullHomologousCurve_of_factor γ f

theorem squeeze_ofReal (ε t : ℝ) :
    squeeze ε (t : ℂ) = ((ε * (√(1 + t ^ 2))⁻¹ * t : ℝ) : ℂ) := by
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, norm_real]
  ring

/-- A point of the unit circle of the disc, in the fibre at `1`, and its image. -/
theorem pairTube_true_ofReal (z : Circle) (s : ℝ) (hs : 0 < 1 + s) :
    exchangeCircles (z, (1 : ℂ) + (s : ℂ)) = ((1 : Circle), ((1 + s : ℝ) : ℂ) * (z : ℂ)) := by
  rw [show (1 : ℂ) + (s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; rfl]
  simp only [exchangeCircles, norm_real, Real.norm_of_nonneg hs.le, arg_ofReal_of_nonneg hs.le,
    Circle.exp_zero]

/-- In the fibre at `1` the squeezed disc lies in the plane of the leaf. -/
theorem ellipseTube_fibre (j : Fin 3) (v : ℂ) :
    ellipseTube j (1, v) (j + 1) = 0 ∧ (ellipseTube j (1, v) j - 2) ^ 2 +
      ellipseTube j (1, v) (j + 2) ^ 2 = 4 * ‖discSqueeze v‖ ^ 2 := by
  obtain ⟨a, b, c⟩ := ellipseTube_apply j (1, v)
  refine ⟨by simp [b], ?_⟩
  rw [a, c, ← normSq_eq_norm_sq, normSq_apply]
  simp only [Circle.coe_one, one_re, mul_one]
  ring

/-- The core of the tube is the ellipse and the meridian circle is the leaf. -/
theorem coreCircle_slamTube (j : Fin 3) (b : Bool) :
    coreCircle (ellipseTube j ∘ pairTube b) = yGraphComponent (b, j) := by
  cases b
  · ext p
    simp only [coreCircle, comp_apply, pairTube, SlamDunk.coreTube, BorromeanTubes.squeeze_zero,
      ellipseTube_zero, mem_range, yGraphComponent, mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩
      have := Circle.normSq_coe z
      rw [normSq_apply] at this
      rw [planar_apply_self, planar_apply_one, planar_apply_two]
      exact ⟨by linarith, rfl⟩
    · rintro ⟨h, h2⟩
      refine ⟨⟨⟨p j / 2, p (j + 1)⟩, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [Complex.norm_def, Real.sqrt_eq_one, normSq_mk]
        linear_combination h
      · ext i
        have key : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
        rcases key j i with rfl | rfl | rfl
        · rw [planar_apply_self]; simp; ring
        · rw [planar_apply_one]
        · rw [planar_apply_two, h2]
  · have e : ∀ z : Circle, (ellipseTube j ∘ pairTube true) (z, 0) = ellipseTube j (1, (z : ℂ)) :=
      fun z => by
        have := pairTube_true_ofReal z 0 (by norm_num)
        simp [pairTube, SlamDunk.meridianTube, BorromeanTubes.squeeze_zero] at this ⊢
        rw [this]
    have hq : ∀ v : ℂ, ‖v‖ = 1 → discSqueeze v = (1 / 4 : ℝ) • v := fun v hv => by
      rw [discSqueeze_eq, discFactor, hv, show (49 : ℝ) + 576 * 1 ^ 2 = 25 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    ext p
    simp only [coreCircle, e, mem_range, yGraphComponent, mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨h0, h1⟩ := ellipseTube_fibre j (z : ℂ)
      refine ⟨?_, h0⟩
      rw [h1, hq _ (Circle.norm_coe z), norm_smul, Circle.norm_coe]
      norm_num
    · rintro ⟨h, h2⟩
      have hn : ‖(⟨2 * p (j + 2), 2 * (p j - 2)⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one, normSq_mk]
        linear_combination 4 * h
      refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
      obtain ⟨a, b, c⟩ := ellipseTube_apply j (1, (⟨2 * p (j + 2), 2 * (p j - 2)⟩ : ℂ))
      simp only [hq _ hn] at a b c
      ext i
      have key : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
      rcases key j i with rfl | rfl | rfl
      · rw [a]; simp; ring
      · rw [b, h2]; simp
      · rw [c]; simp; ring

/-- The core of a tube, thinned, is zero-framed: the longitude is above the plane. -/
theorem isSeifertFramedTube_ellipse (j : Fin 3) {ε : ℝ} (hε : 0 < ε)
    (h : IsOrientedTube (standardOrientation 3)
      (coreCircle ((ellipseTube j ∘ pairTube false) ∘ fun q => (q.1, squeeze ε q.2)))
      ((ellipseTube j ∘ pairTube false) ∘ fun q => (q.1, squeeze ε q.2))) :
    IsSeifertFramedTube (standardOrientation 3) (yGraphComponent (false, j))
      ((ellipseTube j ∘ pairTube false) ∘ fun q => (q.1, squeeze ε q.2)) := by
  rw [← coreCircle_slamTube]
  let D : Set V := {p | 0 < p (j + 2)}
  have hD : Convex ℝ D := convex_halfSpace_gt (UnknotTube.coord (j + 2)).toLinearMap.isLinear 0
  have := hD.contractibleSpace ⟨EuclideanSpace.single (j + 2) 1, by simp [D]⟩
  refine isSeifertFramedTube_squeeze hε h (D := D) (fun z t ht => ?_) fun p hp => ?_
  · simp only [comp_apply, pairTube, SlamDunk.coreTube, squeeze_ofReal, D, mem_ofPred_eq]
    rw [(ellipseTube_apply j _).2.2, discSqueeze_eq]
    simp only [smul_re, smul_eq_mul, ofReal_re]
    exact mul_pos two_pos (mul_pos (discFactor_pos _) (by positivity))
  · rw [coreCircle_slamTube] at hp
    exact fun h' => (ne_of_gt h') hp.2

/-- The real annulus at the meridian circle lies in the plane of the leaf. -/
theorem ellipseTube_meridian (j : Fin 3) (z : Circle) (t : ℝ) :
    ellipseTube j (pairTube true (z, (t : ℂ))) (j + 1) = 0 := by
  have hs : 0 < 1 + 1 / 4 * (√(1 + t ^ 2))⁻¹ * t := by
    have h := SlamDunk.norm_squeeze (t : ℂ)
    rw [squeeze_ofReal, norm_real, Real.norm_eq_abs] at h
    linarith [(abs_lt.1 h).1]
  simp only [pairTube, SlamDunk.meridianTube, conj_ofReal, squeeze_ofReal]
  rw [pairTube_true_ofReal z _ hs]
  exact (ellipseTube_fibre j _).1

end Canon.YGraphModel
