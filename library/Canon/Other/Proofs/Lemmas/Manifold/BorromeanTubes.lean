import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.SeifertTube
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Twist
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Tubes about affine images of the unit circle

Squeezed affine images of the tube about the unit circle are Seifert-framed tubes. Six of them,
about the Borromean ellipses and the circles linking these, are disjoint. With one turn more of
the framing such a tube is no longer Seifert framed.
-/

noncomputable section

namespace Canon.BorromeanTubes

open Canon Topology Module Set Function
open Canon.UnknotTube (V knot tube lift coord den den_pos)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

/-! ### Tubes about affine images of the unit circle -/

/-- The plane squeezed into the open disc of radius `δ`. -/
def squeeze (δ : ℝ) (w : ℂ) : ℂ := δ • OpenPartialHomeomorph.univUnitBall w

theorem norm_squeeze_lt {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : ‖squeeze δ w‖ < δ := by
  have h : ‖OpenPartialHomeomorph.univUnitBall w‖ < 1 :=
    mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))
  rw [squeeze, norm_smul, Real.norm_of_nonneg hδ.le]
  exact (mul_lt_mul_of_pos_left h hδ).trans_eq (mul_one δ)

theorem isLocalDiffeomorph_squeeze {δ : ℝ} (hδ : δ ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squeeze δ) := fun w => by
  have hball : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) w :=
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
       open_source := isOpen_univ
       open_target := Metric.isOpen_ball
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
      mem_univ _, fun _ _ ↦ rfl⟩
  exact hball.comp _ _
    ((LinearEquiv.smulOfUnit (Units.mk0 δ hδ) : ℂ ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv
      |>.toDiffeomorph.isLocalDiffeomorph _)

theorem injective_squeeze {δ : ℝ} (hδ : δ ≠ 0) : Injective (squeeze δ) := fun _ _ h =>
  OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
    (smul_right_injective ℂ hδ h)

theorem squeeze_zero (δ : ℝ) : squeeze δ 0 = 0 := by
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply_zero]

/-- The tube about the image of the unit circle under an affine map, with disc factor squeezed. -/
def affineTube (δ : ℝ) (b : V) (A : V ≃L[ℝ] V) (p : Circle × ℂ) : V :=
  b + A (tube (p.1, squeeze δ p.2))

section AffineTube

variable {δ : ℝ} (hδ : 0 < δ) (b : V) (A : V ≃L[ℝ] V)

include hδ in
theorem isLocalDiffeomorph_affineTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (affineTube δ b A) := fun p => by
  have h₁ : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id (squeeze δ)) (p.1, p.2) :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorph_squeeze hδ.ne' p.2)
  have h₂ := h₁.comp _ _ (UnknotTube.isLocalDiffeomorph_tube _)
  have h₃ := h₂.comp _ _ (A.toDiffeomorph.isLocalDiffeomorph _)
  exact h₃.comp _ _ (({
    toEquiv := Equiv.addLeft b
    contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
    contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } :
      V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V).isLocalDiffeomorph _)

include hδ in
theorem injective_affineTube : Injective (affineTube δ b A) := fun p q h => by
  have := UnknotTube.isOpenEmbedding_tube.injective (A.injective (add_left_cancel h))
  exact Prod.ext (congrArg Prod.fst this :) (injective_squeeze hδ.ne' (congrArg Prod.snd this :))

theorem range_core_affineTube :
    (Set.range fun z : Circle => affineTube δ b A (z, 0)) = {p | A.symm (p - b) ∈ knot} := by
  ext p
  simp only [affineTube, squeeze_zero, mem_range, mem_ofPred_eq]
  rw [← UnknotTube.range_core, mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by simp⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz]; simp⟩

/-- The squeezing of the disc factor in coordinates. -/
def squeezeCoord (δ : ℝ) (v : V) : V :=
  !₂[v 0, δ * ((√(1 + (v 1 ^ 2 + v 2 ^ 2)))⁻¹ * v 1),
    δ * ((√(1 + (v 1 ^ 2 + v 2 ^ 2)))⁻¹ * v 2)]

theorem affineTube_solidTorusCoord (v : V) :
    affineTube δ b A (solidTorusCoord v) = b + A (lift (squeezeCoord δ v)) := by
  rw [UnknotTube.lift_eq]
  simp only [affineTube, solidTorusCoord, Function.comp_apply, squeezeCoord, squeeze,
    OpenPartialHomeomorph.univUnitBall_apply]
  congr 4
  apply Complex.ext <;>
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] <;> simp [sq]

theorem contDiff_squeezeCoord (δ : ℝ) : ContDiff ℝ ∞ (squeezeCoord δ) := by
  have hs : ContDiff ℝ ∞ fun v : V => (√(1 + (v 1 ^ 2 + v 2 ^ 2)))⁻¹ :=
    ((contDiff_const.add (((UnknotTube.contDiff_coord 1).pow 2).add
      ((UnknotTube.contDiff_coord 2).pow 2))).sqrt fun v => by positivity).inv
      fun v => (Real.sqrt_pos.2 (by positivity)).ne'
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [squeezeCoord] using UnknotTube.contDiff_coord 0
  · simpa [squeezeCoord] using contDiff_const.mul (hs.mul (UnknotTube.contDiff_coord 1))
  · simpa [squeezeCoord] using contDiff_const.mul (hs.mul (UnknotTube.contDiff_coord 2))

/-- The derivative of the squeezing at the origin. -/
def diagonal (δ : ℝ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, δ * v 1, δ * v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

theorem det_diagonal (δ : ℝ) : LinearMap.det (diagonal δ).toLinearMap = δ ^ 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [diagonal, LinearMap.toMatrix_apply, sq]

theorem hasFDerivAt_squeezeCoord (δ : ℝ) : HasFDerivAt (squeezeCoord δ) (diagonal δ) 0 := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun v : V => v i) (coord i) 0 := fun i =>
    (coord i).hasFDerivAt
  have hsq := ((((hc 1).pow 2).add ((hc 2).pow 2)).const_add 1).sqrt (by simp)
  have hs := (hasDerivAt_inv (𝕜 := ℝ) (x := √(1 + ((0 : V) 1 ^ 2 + (0 : V) 2 ^ 2)))
    (by simp)).comp_hasFDerivAt (0 : V) hsq
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp [squeezeCoord]
    exact (hc 0).congr_fderiv (by ext v; simp [diagonal])
  · simp [squeezeCoord]
    exact ((hs.mul (hc 1)).const_mul δ).congr_fderiv (by ext v; simp [diagonal])
  · simp [squeezeCoord]
    exact ((hs.mul (hc 2)).const_mul δ).congr_fderiv (by ext v; simp [diagonal])

variable (hA : 0 < LinearMap.det A.toLinearEquiv.toLinearMap)

include hδ hA in
theorem isOrientedTube_affineTube : IsOrientedTube (standardOrientation 3)
    {p | A.symm (p - b) ∈ knot} (affineTube δ b A) where
  isOpenEmbedding :=
    IsLocalHomeomorph.isOpenEmbedding_of_injective
      (isLocalDiffeomorph_affineTube hδ b A).isLocalHomeomorph (injective_affineTube hδ b A)
  isLocalDiffeomorph := isLocalDiffeomorph_affineTube hδ b A
  range_core := range_core_affineTube b A
  orientation := by
    set f : V → V := affineTube δ b A ∘ solidTorusCoord with hf
    have heq : f = fun v => b + A (lift (squeezeCoord δ v)) :=
      funext (affineTube_solidTorusCoord b A)
    have hsmooth : ContDiff ℝ ∞ f := by
      rw [heq]
      exact contDiff_const.add ((A : V →L[ℝ] V).contDiff.comp
        (UnknotTube.contDiff_lift.comp (contDiff_squeezeCoord δ)))
    have hbij : ∀ v, Bijective (differential (𝓡 3) (𝓡 3) f v) := by
      intro v
      have e : f = (affineTube δ b A ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := rfl
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
          (UnknotTube.splitEquiv v) :=
        SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
      have h2 := (isLocalDiffeomorph_affineTube hδ b A
        (SolidTorus.cover (UnknotTube.splitEquiv v))).mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v :=
        (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
      rw [e, differential_comp (h2.comp _ h1) h3, differential_comp h2 h1,
        ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
      refine ((bijective_differential (isLocalDiffeomorph_affineTube hδ b A _) (by simp)).comp
        (SolidTorus.bijective_differential_cover _)).comp ?_
      have : differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v =
          (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ) :=
        (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt.mfderiv
      rw [this]
      exact UnknotTube.splitEquiv.bijective
    have h0 : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) f 0 := by
      have hz : squeezeCoord δ 0 = 0 := by
        ext i; fin_cases i <;> simp [squeezeCoord]
      have hd : HasFDerivAt f
          ((A : V →L[ℝ] V).comp (UnknotTube.cycle.comp (diagonal δ))) 0 := by
        rw [heq]
        refine (((A : V →L[ℝ] V).hasFDerivAt.comp (0 : V) ?_)).const_add b
        exact (hz.symm ▸ UnknotTube.hasFDerivAt_lift).comp (0 : V) (hasFDerivAt_squeezeCoord δ)
      unfold PreservesOrientationAt
      rw [show differential (𝓡 3) (𝓡 3) f 0 = _ from hd.hasMFDerivAt.mfderiv]
      refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, LinearMap.det_comp, UnknotTube.det_cycle, det_diagonal, one_mul]
      exact mul_pos hA (sq_pos_of_pos hδ)
    intro v
    refine ⟨finrank_euclideanSpace_fin, ?_⟩
    obtain ⟨_, h⟩ := PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
      (fun y _ => (hsmooth.contMDiff y).of_le (by simp)) (fun y _ => hbij y) (mem_univ (0 : V)) h0
      (mem_univ v)
    exact (h _).1 (UnknotTube.isPositiveFrame_standard_single v)

include hδ hA in
/-- The tube is Seifert framed: its longitude lies in a half-space off the curve. -/
theorem isSeifertFramedTube_affineTube : IsSeifertFramedTube (standardOrientation 3)
    {p | A.symm (p - b) ∈ knot} (affineTube δ b A) := by
  refine ⟨isOrientedTube_affineTube hδ b A hA, ?_⟩
  let H : Set V := {p | 0 < p 2}
  have hH : Convex ℝ H := convex_halfSpace_gt (coord 2).toLinearMap.isLinear 0
  have := hH.contractibleSpace ⟨UnknotTube.point 0 1, by simp [H]⟩
  let f : C(↥H, ↥({p : V | A.symm (p - b) ∈ knot}ᶜ)) :=
    ⟨fun p => ⟨b + A p.1, fun h => (ne_of_gt p.2) (by simpa using h.1)⟩, by fun_prop⟩
  have hs : Continuous (squeeze δ) :=
    (isLocalDiffeomorph_squeeze hδ.ne').contMDiff.continuous
  have hpos : ∀ z : Circle, tube (z, squeeze δ 1) ∈ H := fun z => by
    show 0 < tube (z, squeeze δ 1) 2
    rw [UnknotTube.tube_two]
    refine mul_pos (inv_pos.2 (den_pos _)) ?_
    simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply]
    positivity
  let γ : C(Circle, ↥H) :=
    ⟨fun z => ⟨tube (z, squeeze δ 1), hpos z⟩,
      (UnknotTube.contMDiff_tube.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk hpos⟩
  exact isNullHomologousCurve_of_factor γ f

end AffineTube

/-- Points near the unit circle of the horizontal plane. -/
def nearCircle : Set V :=
  {q | 9 / 10 < q 0 ^ 2 + q 1 ^ 2 ∧ q 0 ^ 2 + q 1 ^ 2 < 11 / 10 ∧ -1 / 20 < q 2 ∧ q 2 < 1 / 20}

theorem tube_mem_nearCircle (z : Circle) {w : ℂ} (hw : ‖w‖ < 1 / 100) :
    tube (z, w) ∈ nearCircle := by
  have hi := (Complex.abs_im_le_norm w).trans_lt hw
  have hr := (Complex.abs_re_le_norm w).trans_lt hw
  rw [abs_lt] at hi hr
  have hlo : 1 ≤ √(1 + ‖w‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hhi : √(1 + ‖w‖ ^ 2) < 1 + 1 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [norm_nonneg w]
  have hd : 99 / 100 < den w ∧ den w < 51 / 50 := by
    constructor <;> rw [den] <;> linarith [hi.1, hi.2]
  have hinv : 50 / 51 < (den w)⁻¹ ∧ (den w)⁻¹ < 100 / 99 := by
    constructor
    · rw [lt_inv_comm₀ (by norm_num) (den_pos w)]; norm_num; linarith [hd.2]
    · rw [inv_lt_comm₀ (den_pos w) (by norm_num)]; norm_num; linarith [hd.1]
  have hsq : tube (z, w) 0 ^ 2 + tube (z, w) 1 ^ 2 = ((den w)⁻¹) ^ 2 := by
    have := congrArg (· ^ 2) (UnknotTube.norm_horiz_tube (z, w))
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, UnknotTube.horiz] at this
    linarith [this]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq]; nlinarith [hinv.1]
  · rw [hsq]; nlinarith [hinv.1, hinv.2]
  · rw [UnknotTube.tube_two]
    constructor <;> nlinarith [hinv.1, hinv.2, hr.1, hr.2]

theorem range_affineTube_subset (b : V) (A : V ≃L[ℝ] V) :
    range (affineTube (1 / 100) b A) ⊆ {p | A.symm (p - b) ∈ nearCircle} := by
  rintro _ ⟨⟨z, w⟩, rfl⟩
  simpa [affineTube] using tube_mem_nearCircle z (norm_squeeze_lt (by norm_num) w)

/-! ### The standard tubes -/

/-- The linear map carrying the unit circle to the ellipse of a cyclic shift. -/
def ellipseMap (j : Fin 3) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => if i = j then 2 * v 0 else if i = j + 1 then v 1
        else v 2
      invFun := fun p => !₂[p j / 2, p (j + 1), p (j + 2)]
      map_add' := fun v w => by ext i; simp; split_ifs <;> ring
      map_smul' := fun c v => by ext i; simp; split_ifs <;> ring
      left_inv := fun v => by ext i; fin_cases i <;> fin_cases j <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> fin_cases j <;> simp <;> ring }

/-- The linear map carrying the unit circle to a leaf about the origin. -/
def leafMap (j : Fin 3) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => if i = j then v 1 / 2 else if i = j + 1 then v 2 / 2
        else v 0 / 2
      invFun := fun p => !₂[2 * p (j + 2), 2 * p j, 2 * p (j + 1)]
      map_add' := fun v w => by ext i; simp; split_ifs <;> ring
      map_smul' := fun c v => by ext i; simp; split_ifs <;> ring
      left_inv := fun v => by ext i; fin_cases i <;> fin_cases j <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> fin_cases j <;> simp }

/-- The linear part of the map to a component. -/
def componentMap : Bool × Fin 3 → (V ≃L[ℝ] V)
  | (false, j) => ellipseMap j
  | (true, j) => leafMap j

/-- The centre of a component. -/
def componentCentre : Bool × Fin 3 → V
  | (false, _) => 0
  | (true, j) => EuclideanSpace.single j 2

/-- The standard tubes. -/
def standardTubes (c : Bool × Fin 3) : Circle × ℂ → V :=
  affineTube (1 / 100) (componentCentre c) (componentMap c)

theorem det_componentMap_pos (c : Bool × Fin 3) :
    0 < LinearMap.det (componentMap c).toLinearEquiv.toLinearMap := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  obtain ⟨b, j⟩ := c
  cases b <;> fin_cases j <;>
    simp [componentMap, ellipseMap, leafMap, LinearMap.toMatrix_apply]

theorem mem_knot_iff' (q : V) : q ∈ knot ↔ q 0 ^ 2 + q 1 ^ 2 = 1 ∧ q 2 = 0 := by
  show q 2 = 0 ∧ ‖q‖ = 1 ↔ _
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨by rw [h] at h'; linarith, h⟩
  · rintro ⟨h, h'⟩; exact ⟨h', by rw [h']; linarith⟩

theorem standardTubes_mem {c : Bool × Fin 3} {p : V} (hp : p ∈ range (standardTubes c)) :
    (componentMap c).symm (p - componentCentre c) ∈ nearCircle :=
  range_affineTube_subset _ _ hp


set_option maxHeartbeats 1600000 in
-- thirty pairs of curves, each separated by its own polynomial inequality
theorem standardTubes_disjoint :
    Pairwise fun c d => Disjoint (range (standardTubes c)) (range (standardTubes d)) := by
  intro c d hne
  rw [Set.disjoint_left]
  intro p hc hd
  have h := standardTubes_mem hc
  have h' := standardTubes_mem hd
  obtain ⟨b, j⟩ := c
  obtain ⟨b', j'⟩ := d
  cases b <;> cases b' <;> fin_cases j <;> fin_cases j' <;> first
    | exact absurd rfl hne
    | (simp [componentMap, componentCentre, ellipseMap, leafMap, nearCircle] at h h'
       obtain ⟨u₁, u₂, u₃, u₄⟩ := h
       obtain ⟨v₁, v₂, v₃, v₄⟩ := h'
       nlinarith [u₁, u₂, u₃, u₄, v₁, v₂, v₃, v₄, sq_nonneg (p 0), sq_nonneg (p 1),
         sq_nonneg (p 2)])

/-! ### A wrong framing -/

/-- One turn of the disc factor for each turn of the circle. -/
def shear : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, p.2 * (p.1 : ℂ))
  invFun p := (p.1, p.2 * ((p.1⁻¹ : Circle) : ℂ))
  left_inv p := Prod.ext rfl (by dsimp only; rw [mul_assoc, ← Circle.coe_mul]; simp)
  right_inv p := Prod.ext rfl (by dsimp only; rw [mul_assoc, ← Circle.coe_mul]; simp)
  contMDiff_toFun := contMDiff_fst.prodMk <|
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (contMDiff_snd.prodMk_space ((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst))
  contMDiff_invFun := contMDiff_fst.prodMk <|
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (contMDiff_snd.prodMk_space ((contMDiff_coe_sphere (n := 1)).comp
        ((contMDiff_id (I := 𝓡 1) (M := Circle)).inv.comp contMDiff_fst)))

theorem shear_apply (p : Circle × ℂ) : shear p = (p.1, p.2 * (p.1 : ℂ)) := rfl

/-- The turn in coordinates. -/
def shearCoord (v : V) : V :=
  !₂[v 0, v 1 * Real.cos (v 0) - v 2 * Real.sin (v 0),
    v 1 * Real.sin (v 0) + v 2 * Real.cos (v 0)]

theorem shear_solidTorusCoord (v : V) :
    shear (solidTorusCoord v) = solidTorusCoord (shearCoord v) := by
  rw [shear_apply]
  refine Prod.ext (by simp [solidTorusCoord, shearCoord]) (Complex.ext ?_ ?_) <;>
    simp [solidTorusCoord, shearCoord, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The derivative of the turn. -/
def shearDeriv (v : V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w 0,
        w 1 * Real.cos (v 0) - w 2 * Real.sin (v 0) -
          w 0 * (v 1 * Real.sin (v 0) + v 2 * Real.cos (v 0)),
        w 1 * Real.sin (v 0) + w 2 * Real.cos (v 0) +
          w 0 * (v 1 * Real.cos (v 0) - v 2 * Real.sin (v 0))]
      map_add' := fun w u => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r w => by ext i; fin_cases i <;> simp <;> ring }

theorem hasFDerivAt_shearCoord (v : V) : HasFDerivAt shearCoord (shearDeriv v) v := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun w : V => w i) (coord i) v := fun i =>
    (coord i).hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp [shearCoord]
    exact (hc 0).congr_fderiv (by ext w; simp [shearDeriv])
  · simp [shearCoord]
    exact (((hc 1).mul (hc 0).cos).sub ((hc 2).mul (hc 0).sin)).congr_fderiv
      (by ext w; simp [shearDeriv]; ring)
  · simp [shearCoord]
    exact (((hc 1).mul (hc 0).sin).add ((hc 2).mul (hc 0).cos)).congr_fderiv
      (by ext w; simp [shearDeriv]; ring)

theorem det_shearDeriv (v : V) : LinearMap.det (shearDeriv v).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [shearDeriv, LinearMap.toMatrix_apply]
  linear_combination Real.cos_sq_add_sin_sq (v 0)

section Turned

variable {δ : ℝ} (hδ : 0 < δ) (b : V) (A : V ≃L[ℝ] V)
  (hA : 0 < LinearMap.det A.toLinearEquiv.toLinearMap)

include hδ hA in
/-- The turned tube is an oriented tube about the same circle. -/
theorem isOrientedTube_turned : IsOrientedTube (standardOrientation 3)
    {p | A.symm (p - b) ∈ knot} (affineTube δ b A ∘ shear) := by
  have hτ := isOrientedTube_affineTube hδ b A hA
  have h := hτ.reparametrise shear shearCoord
    (fun v => (hasFDerivAt_shearCoord v).differentiableAt) shear_solidTorusCoord
    fun v => by rw [(hasFDerivAt_shearCoord v).fderiv, det_shearDeriv]; exact one_pos
  rw [← hτ.range_core]
  simpa [shear_apply] using h

include hδ in
/-- The direction about the circle turns once along the longitude of the turned tube. -/
theorem exists_winds_turned : ∃ π : C(↥({p : V | A.symm (p - b) ∈ knot}ᶜ), Circle),
    ∀ (z : Circle) (h : (affineTube δ b A ∘ shear) (z, 1) ∈ {p : V | A.symm (p - b) ∈ knot}ᶜ),
      π ⟨(affineTube δ b A ∘ shear) (z, 1), h⟩ = z := by
  have hcont : ContinuousOn (fun p : V => UnknotTube.dir (A.symm (p - b)))
      {p | A.symm (p - b) ∈ knot}ᶜ := fun p hp =>
    (((UnknotTube.contDiffAt_dir hp).continuousAt.comp
      (x := p) (f := fun p : V => A.symm (p - b))
      (by fun_prop)).continuousWithinAt)
  refine ⟨⟨fun p => ⟨UnknotTube.dir (A.symm (p.1 - b)),
        mem_sphere_zero_iff_norm.2 (UnknotTube.norm_dir _)⟩,
      (continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _⟩,
    fun z _ => Circle.ext ?_⟩
  show UnknotTube.dir (A.symm ((affineTube δ b A ∘ shear) (z, 1) - b)) = z
  rw [comp_apply, shear_apply, one_mul, affineTube, add_sub_cancel_left,
    ContinuousLinearEquiv.symm_apply_apply, squeeze, OpenPartialHomeomorph.univUnitBall_apply,
    smul_smul, UnknotTube.dir_tube z (smul_ne_zero (by positivity) (Circle.coe_ne_zero z)),
    Complex.real_smul, Complex.arg_real_mul _ (by positivity), Circle.exp_arg]

include hδ in
/-- The turned tube is not Seifert framed. -/
theorem not_isSeifertFramedTube_turned : ¬ IsSeifertFramedTube (standardOrientation 3)
    {p | A.symm (p - b) ∈ knot} (affineTube δ b A ∘ shear) := by
  rintro ⟨hτ, hl⟩
  obtain ⟨π, hπ⟩ := exists_winds_turned hδ b A
  exact not_isNullHomologousCurve_of_winds_once _ π (fun z => hπ z _) hl

end Turned

end Canon.BorromeanTubes

end
