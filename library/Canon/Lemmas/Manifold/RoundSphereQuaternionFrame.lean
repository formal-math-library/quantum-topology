/-
The round three-sphere with the quaternion frame: metric, coframe, structure functions, volume.
-/
import Canon.Manifold.FrameCalculus
import Canon.Manifold.DifferentialForm
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Gauge.QuaternionStereographic
import Canon.Lemmas.Analysis.RadialIntegral
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The round three-sphere in the quaternion frame

The unit sphere of `ℝ⁴`, read as the group of unit quaternions, with the metric induced from
`ℝ⁴` and the frame `p ↦ p i, p j, p k`, which is orthonormal for it.  The brackets of the frame
fields are `[eᵢ, eⱼ] = 2 εᵢⱼₖ eₖ`, its dual coframe `θ` satisfies `dθᵏ = -2 θⁱ ∧ θʲ` for cyclic
`i, j, k`, and a three-form with value `c` on the frame has integral `2 π² c`.
-/

open Set Metric Module MeasureTheory
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace Manifold

/-- The unit sphere of `ℝ⁴`. -/
abbrev RoundThree : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The inner product that `ℝ⁴` induces on the tangent space of the sphere at `p`. -/
def roundInner (p : RoundThree) : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mvfderiv (𝓡 3) (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) p
  ContinuousLinearMap.bilinearComp (innerSL ℝ) L L

/-- The induced inner product is the inner product of the images in `ℝ⁴`. -/
theorem roundInner_apply (p : RoundThree) (v w : TangentSpace (𝓡 3) p) :
    roundInner p v w =
      inner ℝ (mvfderiv (𝓡 3) (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) p v)
        (mvfderiv (𝓡 3) (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) p w) :=
  rfl

/-- The quaternion frame is orthonormal for the induced inner product. -/
theorem roundInner_quatFrame (p : RoundThree) (a b : EuclideanSpace ℝ (Fin 3)) :
    roundInner p (quatFrame p a) (quatFrame p b) = inner ℝ a b := by
  rw [roundInner_apply, mvfderiv_coe_quatFrame, mvfderiv_coe_quatFrame, inner_quatMul_quatMul,
    norm_eq_of_mem_sphere p, one_pow, one_mul]

/-- The induced inner product is positive definite. -/
theorem roundInner_pos (p : RoundThree) (v : TangentSpace (𝓡 3) p) (hv : v ≠ 0) :
    0 < roundInner p v v := by
  rw [roundInner_apply]
  exact real_inner_self_pos.2 fun h =>
    hv (injective_mvfderiv_coe_sphere_three p (h.trans (map_zero _).symm))

/-- The bilinear form pulled back by a linear map depends smoothly on the map. -/
theorem contDiff_innerSL_bilinearComp :
    ContDiff ℝ ∞ fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
      (innerSL ℝ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).bilinearComp
        L L := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
  exact (contDiff_id.clm_apply contDiff_const).inner ℝ (contDiff_id.clm_apply contDiff_const)

set_option backward.isDefEq.respectTransparency false in
/-- The round metric of the three-sphere. -/
def roundMetric : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun p : RoundThree => TangentSpace (𝓡 3) p) where
  inner := roundInner
  symm p v w := (roundInner_apply p v w).trans
    ((real_inner_comm _ _).trans (roundInner_apply p w v).symm)
  pos := roundInner_pos
  isVonNBounded p := isVonNBounded_setOf_posDef_lt_one (F := EuclideanSpace ℝ (Fin 3))
    (roundInner p) (roundInner_pos p)
  contMDiff := by
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
    intro x
    rw [Bundle.contMDiffAt_section]
    have hL := (contMDiff_coe_sphere (m := ∞) (n := 3) (E := EuclideanSpace ℝ (Fin 4))
      x).mfderiv_const (m := ∞) le_rfl
    refine (contDiff_innerSL_bilinearComp.contMDiff.contMDiffAt.comp x hL).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, inTangentCoordinates,
      hy, roundInner]
    rfl

/-- The round metric in the quaternion frame is the inner product of `ℝ³`. -/
theorem roundMetric_inner_quatFrame (p : RoundThree) (a b : EuclideanSpace ℝ (Fin 3)) :
    roundMetric.inner p (quatFrame p a) (quatFrame p b) = inner ℝ a b :=
  roundInner_quatFrame p a b

/-- The totally antisymmetric symbol `εᵢⱼₖ` as a vector in its first index. -/
def epsVec (j k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  !₂[![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] j k, ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]] j k,
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] j k]

/-- Twice commuting two basis quaternions: `(x eᵢ) eⱼ` read in `ℝ⁴`. -/
theorem quatMul_quatMul_single_sub (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 3) :
    quatMul (quatMul x (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) -
        quatMul (quatMul x (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1) =
      quatMul x ((2 : ℝ) • !₂[epsVec j 0 i, epsVec j 1 i, epsVec j 2 i]) := by
  ext l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three, epsVec] <;>
    ring

/-- The product with a fixed imaginary quaternion as a continuous linear map of the first
factor. -/
def quatMulRight (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => quatMul x a
      map_add' := fun x y => by
        ext i
        fin_cases i <;>
          simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three] <;>
          ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;>
          simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three] <;>
          ring }

/-- The value of `quatMulRight`. -/
theorem quatMulRight_apply (a : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    quatMulRight a x = quatMul x a :=
  rfl

/-- The fields `p ↦ p eᵢ`. -/
abbrev roundQuatField (i : Fin 3) (p : RoundThree) : TangentSpace (𝓡 3) p :=
  quatFrame p (EuclideanSpace.single i 1)

/-- The brackets of the quaternion frame: `[eᵢ, eⱼ] = 2 εᵢⱼₖ eₖ`. -/
theorem mlieBracket_quatFrame (i j : Fin 3) (p : RoundThree) :
    VectorField.mlieBracket (𝓡 3) (roundQuatField i) (roundQuatField j) p =
      quatFrame p ((2 : ℝ) • !₂[epsVec j 0 i, epsVec j 1 i, epsVec j 2 i]) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  apply injective_mvfderiv_coe_sphere_three p
  refine Eq.trans ?_ (mvfderiv_coe_quatFrame p _).symm
  have hder : ∀ (k : Fin 3),
      frameDeriv roundQuatField k (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) =
        fun q : RoundThree => quatMulRight (EuclideanSpace.single k 1)
          (q : EuclideanSpace ℝ (Fin 4)) :=
    fun k => funext fun q => mvfderiv_coe_quatFrame q _
  have hsec : ∀ k l : Fin 3, frameDeriv roundQuatField k (frameDeriv roundQuatField l
      (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4))) p =
      quatMul (quatMul p (EuclideanSpace.single k 1)) (EuclideanSpace.single l 1) := by
    intro k l
    rw [hder]
    unfold frameDeriv
    rw [show (fun q : RoundThree => quatMulRight (EuclideanSpace.single l 1)
        (q : EuclideanSpace ℝ (Fin 4))) = quatMulRight (EuclideanSpace.single l 1) ∘
          (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) from rfl]
    rw [mfderiv_comp p
      (g := quatMulRight (EuclideanSpace.single l 1))
      (f := (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)))
      (quatMulRight _).differentiableAt.mdifferentiableAt
      ((contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero),
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact congrArg (quatMulRight (EuclideanSpace.single l 1)) (mvfderiv_coe_quatFrame p _)
  have h := mfderiv_mlieBracket_apply
    (fun k => contMDiff_quatFrame (EuclideanSpace.single k 1)) i j
    (contMDiff_coe_sphere (m := ∞) (n := 3) (E := EuclideanSpace ℝ (Fin 4))) p
  rw [hsec, hsec, quatMul_quatMul_single_sub] at h
  exact h

/-- The structure functions of the quaternion frame are `2 εᵢⱼₖ`. -/
theorem structureFunction_quatFrame (i j k : Fin 3) (p : RoundThree) :
    structureFunction isLocalFrameOn_quatFrame i j k p = 2 * epsVec j k i := by
  unfold structureFunction
  rw [mlieBracket_quatFrame]
  have hsum : ∀ a : EuclideanSpace ℝ (Fin 3),
      quatFrame p a = ∑ l, a l • quatFrame p (EuclideanSpace.single l 1) := fun a => by
    have ha := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at ha
    conv_lhs => rw [← ha]
    simp only [map_sum, map_smul]
  rw [hsum, isLocalFrameOn_quatFrame.coeff_sum_smul (mem_univ p)]
  fin_cases k <;> simp

/-- The Levi-Civita coefficients of the quaternion frame are `εᵢⱼₖ`. -/
theorem frameLeviCivitaCoeff_quatFrame (i j k : Fin 3) (p : RoundThree) :
    frameLeviCivitaCoeff isLocalFrameOn_quatFrame i j k p = epsVec j k i := by
  unfold frameLeviCivitaCoeff
  rw [structureFunction_quatFrame, structureFunction_quatFrame, structureFunction_quatFrame]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [epsVec]

/-- The linear one-form `x ↦ (v ↦ ⟪v, x a⟫)` of `ℝ⁴`. -/
def quatOneForm (a : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ 0
    (innerSL ℝ (quatMul x a))

/-- The one-form of the sphere dual to the field `p ↦ p a`. -/
def quatCoform (a : EuclideanSpace ℝ (Fin 3)) :
    (p : RoundThree) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4))
    (quatOneForm a)

/-- The value of the coframe on a tangent vector, read in `ℝ⁴`. -/
theorem quatCoform_apply (a : EuclideanSpace ℝ (Fin 3)) (p : RoundThree)
    (v : TangentSpace (𝓡 3) p) :
    quatCoform a p ![v] = inner ℝ (quatMul (p : EuclideanSpace ℝ (Fin 4)) a)
      (mvfderiv (𝓡 3) (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) p v) :=
  rfl

/-- The coframe on the frame. -/
theorem quatCoform_quatFrame (a b : EuclideanSpace ℝ (Fin 3)) (p : RoundThree) :
    quatCoform a p ![quatFrame p b] = inner ℝ a b := by
  rw [quatCoform_apply, mvfderiv_coe_quatFrame, inner_quatMul_quatMul, norm_eq_of_mem_sphere p,
    one_pow, one_mul]

/-- The linear one-form of `ℝ⁴` is smooth. -/
theorem isSmoothForm_quatOneForm (a : EuclideanSpace ℝ (Fin 3)) :
    IsSmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (quatOneForm a) := by
  refine (isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 4)) (V := ℝ) (k := 1) _).2 ?_
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp
    ((innerSL ℝ).contDiff.comp (contDiff_quatMul_left a))

/-- The coframe is smooth. -/
theorem isSmoothForm_quatCoform (a : EuclideanSpace ℝ (Fin 3)) :
    IsSmoothForm (𝓡 3) (quatCoform a) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact (isSmoothForm_quatOneForm a).pullback contMDiff_coe_sphere

/-- The exterior derivative of the coframe on two frame vectors: `-2` times a determinant. -/
theorem extDeriv_quatCoform (a b c : EuclideanSpace ℝ (Fin 3)) (p : RoundThree) :
    extDeriv (𝓡 3) (quatCoform a) p ![quatFrame p b, quatFrame p c] =
      -2 * (a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  unfold quatCoform
  rw [extDeriv_pullback (isSmoothForm_quatOneForm a) contMDiff_coe_sphere, pullback_apply]
  have hv : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) p (![quatFrame p b, quatFrame p c] i)) =
      ![quatMul (p : EuclideanSpace ℝ (Fin 4)) b, quatMul (p : EuclideanSpace ℝ (Fin 4)) c] := by
    funext i
    fin_cases i <;> exact mvfderiv_coe_quatFrame p _
  refine (congrArg _ hv).trans ?_
  refine (extDeriv_apply_of_forall_apply_eq_add (V := ℝ) (L := 0)
    (T := (innerSL ℝ).comp (quatMulRight a)) (η := quatOneForm a)
    (fun x v => (zero_add _).symm) _ _ _).trans ?_
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, quatMulRight_apply]
  have hp := sum_sq_of_mem_sphere_fin_four p
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
  linear_combination (-2 * (a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0))) * hp

/-- The three frame vectors at `p`. -/
def quatTriple (p : RoundThree) : Fin 3 → TangentSpace (𝓡 3) p :=
  ![quatFrame p (EuclideanSpace.single 0 1), quatFrame p (EuclideanSpace.single 1 1),
    quatFrame p (EuclideanSpace.single 2 1)]

/-- The product `θᵃ ∧ dθᵇ` on the frame is `-2 ⟪a, b⟫`. -/
theorem wedgeOne_quatCoform_extDeriv (a b : EuclideanSpace ℝ (Fin 3)) (p : RoundThree) :
    wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (quatCoform a)
        (extDeriv (𝓡 3) (quatCoform b)) p (quatTriple p) =
      -2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) := by
  rw [quatTriple, wedgeOne_apply_two]
  simp [quatCoform_quatFrame, extDeriv_quatCoform, EuclideanSpace.inner_single_right]
  ring

/-- The product `θᵃ ∧ θᵇ ∧ θᶜ` on the frame is the determinant of `a, b, c`. -/
theorem wedgeOne_quatCoform_quatCoform (a b c : EuclideanSpace ℝ (Fin 3)) (p : RoundThree) :
    wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (quatCoform a)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (quatCoform b) (quatCoform c)) p
        (quatTriple p) =
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0) := by
  rw [quatTriple, wedgeOne_apply_two]
  simp only [wedgeOne_apply_one, quatCoform_quatFrame]
  simp [EuclideanSpace.inner_single_right]

/-- The volume form `θ⁰ ∧ θ¹ ∧ θ²`. -/
def quatVolume : (p : RoundThree) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ :=
  wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (quatCoform (EuclideanSpace.single 0 1))
    (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (quatCoform (EuclideanSpace.single 1 1))
      (quatCoform (EuclideanSpace.single 2 1)))

/-- The volume form is `1` on the frame. -/
theorem quatVolume_quatTriple (p : RoundThree) : quatVolume p (quatTriple p) = 1 := by
  rw [quatVolume, wedgeOne_quatCoform_quatCoform]
  simp

/-- The volume form is smooth. -/
theorem isSmoothForm_quatVolume : IsSmoothForm (𝓡 3) quatVolume :=
  (isSmoothForm_quatCoform _).wedgeOne _
    ((isSmoothForm_quatCoform _).wedgeOne _ (isSmoothForm_quatCoform _))

/-- The frame as a basis. -/
def quatBasis (p : RoundThree) : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (quatFrame p)

/-- The vectors of the basis are the frame vectors. -/
theorem coe_quatBasis (p : RoundThree) : ⇑(quatBasis p) = quatTriple p := by
  funext i
  fin_cases i <;> simp [quatBasis, quatTriple]

/-- A three-form with value `c` on the frame is `c` times the volume form. -/
theorem eq_smul_quatVolume {α : (p : RoundThree) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ} {c : ℝ}
    (h : ∀ p, α p (quatTriple p) = c) : α = fun p => c • quatVolume p := by
  funext p
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((quatBasis p).ext_alternating fun v hv => ?_)
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
  have hperm : ∀ β : AlternatingMap ℝ (TangentSpace (𝓡 3) p) ℝ (Fin 3),
      β (fun i => quatBasis p (v i)) = Equiv.Perm.sign σ • β (quatTriple p) := fun β => by
    rw [← coe_quatBasis]
    exact β.map_perm (quatBasis p) σ
  rw [hperm, hperm]
  have e : α p (quatTriple p) = (c • quatVolume p) (quatTriple p) := by
    rw [h, ContinuousAlternatingMap.smul_apply, quatVolume_quatTriple, smul_eq_mul, mul_one]
  exact congrArg (fun t : ℝ => Equiv.Perm.sign σ • t) e

/-- The stereographic parametrization of the sphere. -/
def sphereStereo (y : EuclideanSpace ℝ (Fin 3)) : RoundThree :=
  ⟨Quaternion.linearIsometryEquivTuple (Quaternion.stereographic y),
    mem_sphere_zero_iff_norm.2
      ((Quaternion.linearIsometryEquivTuple.norm_map _).trans (Quaternion.norm_stereographic y))⟩

/-- The parametrization is differentiable. -/
theorem mdifferentiableAt_sphereStereo (z : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) sphereStereo z := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ sphereStereo :=
    ((Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.comp
      Quaternion.contDiff_stereographic).contMDiff).codRestrict_sphere _
  exact (h z).mdifferentiableAt (by simp)

/-- The coordinates in the coframe of the derivative of the parametrization. -/
theorem quatCoform_mfderiv_sphereStereo (a z v : EuclideanSpace ℝ (Fin 3)) :
    quatCoform a (sphereStereo z)
        ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) sphereStereo z v] =
      a 0 * (star (Quaternion.stereographic z) * fderiv ℝ Quaternion.stereographic z v).imI +
        a 1 * (star (Quaternion.stereographic z) * fderiv ℝ Quaternion.stereographic z v).imJ +
        a 2 * (star (Quaternion.stereographic z) *
          fderiv ℝ Quaternion.stereographic z v).imK := by
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) (sphereStereo z) := by
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
    exact (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp z hι (mdifferentiableAt_sphereStereo z)
  have h2 : (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) ∘ sphereStereo =
      fun y => Quaternion.linearIsometryEquivTuple (Quaternion.stereographic y) := rfl
  rw [h2, mfderiv_eq_fderiv] at h1
  have h3 : fderiv ℝ (fun y => Quaternion.linearIsometryEquivTuple (Quaternion.stereographic y)) z
      v = Quaternion.linearIsometryEquivTuple (fderiv ℝ Quaternion.stereographic z v) := by
    have hd := Quaternion.contDiff_stereographic.differentiable (by simp) z
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) => T v)
      ((Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ]
        EuclideanSpace ℝ (Fin 4)).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hw : mvfderiv (𝓡 3) (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) (sphereStereo z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) sphereStereo z v) =
      Quaternion.linearIsometryEquivTuple (fderiv ℝ Quaternion.stereographic z v) :=
    ((congrArg (fun T => T v) h1).symm).trans h3
  have hp : ((sphereStereo z : RoundThree) : EuclideanSpace ℝ (Fin 4)) =
      Quaternion.linearIsometryEquivTuple (Quaternion.stereographic z) := rfl
  rw [quatCoform_apply, hw, hp]
  simp [PiLp.inner_apply, Fin.sum_univ_four, quatMul_apply_zero, quatMul_apply_one,
    quatMul_apply_two, quatMul_apply_three, Quaternion.linearIsometryEquivTuple_apply]
  ring

/-- The volume form along the parametrization has absolute value `8 / (1 + |z|²)³`. -/
theorem abs_quatVolume_sphereStereo (z : EuclideanSpace ℝ (Fin 3)) :
    |quatVolume (sphereStereo z) (fun i : Fin 3 => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
      sphereStereo z (EuclideanSpace.single i (1 : ℝ)))| = 8 * ((1 + ‖z‖ ^ 2)⁻¹) ^ 3 := by
  set d : Fin 3 → TangentSpace (𝓡 3) (sphereStereo z) := fun i =>
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) sphereStereo z (EuclideanSpace.single i (1 : ℝ))
    with hd
  have hd3 : d = ![d 0, d 1, d 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hd3, quatVolume, wedgeOne_apply_two]
  simp only [wedgeOne_apply_one, hd, quatCoform_mfderiv_sphereStereo,
    Quaternion.star_mul_fderiv_stereographic_zero, Quaternion.star_mul_fderiv_stereographic_one,
    Quaternion.star_mul_fderiv_stereographic_two]
  have h0 : (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) : ℝ) ≠ 0 := by positivity
  have hs := Quaternion.norm_sq_eq_three z
  simp [hs]
  rw [abs_eq (by positivity)]
  right
  field_simp
  ring

/-- The integral of the volume form is `2 π²`. -/
theorem integral_quatVolume :
    integral (𝓡 3) (sphereOrientation 3) quatVolume = 2 * Real.pi ^ 2 := by
  have hm : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr hm) with hb
  have hvol : b.addHaar = volume := by
    rw [hb, Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume
  have hinj : Function.Injective sphereStereo := fun _ _ h =>
    Quaternion.stereographic_injective
      (Quaternion.linearIsometryEquivTuple.injective (congrArg Subtype.val h))
  have hnull : ∀ x : RoundThree, b.addHaar ((extChartAt (𝓡 3) x).target \
      (extChartAt (𝓡 3) x).symm ⁻¹' (sphereStereo '' univ)) = 0 := fun x => by
    rw [hvol]
    let q₀ : RoundThree := ⟨Quaternion.linearIsometryEquivTuple (1 : ℍ[ℝ]),
      mem_sphere_zero_iff_norm.2
      ((Quaternion.linearIsometryEquivTuple.norm_map _).trans norm_one)⟩
    refine measure_mono_null ?_ (measure_singleton (extChartAt (𝓡 3) x q₀))
    rintro y ⟨hy, hy'⟩
    have h2 : (extChartAt (𝓡 3) x).symm y = q₀ := by
      by_contra hne
      apply hy'
      set q : ℍ[ℝ] := Quaternion.linearIsometryEquivTuple.symm
        ((extChartAt (𝓡 3) x).symm y : EuclideanSpace ℝ (Fin 4)) with hq
      have hq1 : ‖q‖ = 1 := (Quaternion.linearIsometryEquivTuple.symm.norm_map _).trans
        (norm_eq_of_mem_sphere _)
      have hne' : q ≠ 1 := fun h => hne (Subtype.ext (by
        rw [← Quaternion.linearIsometryEquivTuple.apply_symm_apply
          ((extChartAt (𝓡 3) x).symm y : EuclideanSpace ℝ (Fin 4)), ← hq, h]))
      refine ⟨WithLp.toLp 2 ![q.imI / (1 - q.re), q.imJ / (1 - q.re), q.imK / (1 - q.re)],
        mem_univ _, Subtype.ext ?_⟩
      show Quaternion.linearIsometryEquivTuple (Quaternion.stereographic _) = _
      rw [Quaternion.stereographic_of_norm_eq_one hq1 hne']
      exact Quaternion.linearIsometryEquivTuple.apply_symm_apply _
    rw [mem_singleton_iff, ← h2, (extChartAt (𝓡 3) x).right_inv hy]
  have hpos : ∀ (x : RoundThree) (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) x)), v.orientation = (sphereOrientation 3).toFun x →
      0 ≤ quatVolume x (fun i => v (Fin.cast hm i)) := by
    intro x v hv
    set w : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := v.reindex (finCongr hm).symm with hw
    have hor : (quatBasis x).orientation = w.orientation := by
      have hq := quatFrame_orientation x
      rw [← hv] at hq
      rw [hw, Basis.orientation_reindex, ← hq, quatBasis]
      simp only [Orientation.euclidean, Orientation.ofModel]
      rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex]
      exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp)
    have hdet : 0 < (quatBasis x).det w := (Basis.orientation_eq_iff_det_pos _ _).1 hor
    have heq : quatVolume x (fun i => v (Fin.cast hm i)) = (quatBasis x).det w := by
      have e : (quatVolume x).toAlternatingMap =
          (quatVolume x).toAlternatingMap (quatBasis x) • (quatBasis x).det :=
        AlternatingMap.eq_smul_basis_det _ _
      have e1 : (quatVolume x).toAlternatingMap (quatBasis x) = 1 := by
        rw [coe_quatBasis]
        exact quatVolume_quatTriple x
      rw [e1, one_smul] at e
      have e2 := DFunLike.congr_fun e (fun i => w i)
      refine Eq.trans ?_ e2
      exact congrArg (quatVolume x) (funext fun i => by rw [hw, Basis.reindex_apply]; rfl)
    rw [heq]
    exact hdet.le
  have hint : integral (𝓡 3) (sphereOrientation 3) quatVolume =
      ∫ z in (univ : Set (EuclideanSpace ℝ (Fin 3))), |quatVolume (sphereStereo z) (fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) sphereStereo z (b (Fin.cast hm i)))|
        ∂b.addHaar := by
    unfold integral
    rw [dif_pos hm]
    refine ((chartSum_basis (𝓡 3) (sphereOrientation 3) quatVolume hm b (finBasis ℝ _)
      (fun c => ⇑((chartPartition (𝓡 3) _).1 c)) id).trans
      (chartSum_eq_setIntegral_of_parametrization (𝓡 3) (sphereOrientation 3)
        isSmoothForm_quatVolume.continuousInCharts isClosed_closure.isCompact hm b
        (chartPartition (𝓡 3) _).1.toPartitionOfUnity id (chartPartition_isSubordinate (𝓡 3))
        (g := sphereStereo) MeasurableSet.univ (fun z _ => mdifferentiableAt_sphereStereo z)
        hinj.injOn hnull)).trans ?_
    refine setIntegral_congr_fun MeasurableSet.univ fun z _ => ?_
    have hfin : FiniteDimensional ℝ (TangentSpace (𝓡 3) (sphereStereo z)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact @frameSign_mul_eq_abs (TangentSpace (𝓡 3) (sphereStereo z)) _ _ hfin
      (finrank ℝ (EuclideanSpace ℝ (Fin 3))) (by rw [← hm]; norm_num) rfl
      ((sphereOrientation 3).toFun (sphereStereo z))
      ((quatVolume (sphereStereo z)).toAlternatingMap.domDomCongr (finCongr hm))
      (fun v hv => hpos (sphereStereo z) v hv)
      (fun j => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) sphereStereo z (b j))
  have hfun : (fun z : EuclideanSpace ℝ (Fin 3) =>
      |quatVolume (sphereStereo z) (fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) sphereStereo z (b (Fin.cast hm i)))|) =
      fun z => 8 * ((1 + ‖z‖ ^ 2)⁻¹) ^ 3 := by
    funext z
    rw [← abs_quatVolume_sphereStereo z]
    congr 2
    funext i
    rw [hb, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  rw [hint, hfun, hvol, Measure.restrict_univ, integral_const_mul,
    EuclideanSpace.integral_inv_one_add_norm_sq_cube]
  ring

/-- A three-form with value `c` on the frame has integral `2 π² c`. -/
theorem integral_eq_of_quatTriple {α : (p : RoundThree) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ}
    {c : ℝ}
    (h : ∀ p, α p (quatTriple p) = c) :
    integral (𝓡 3) (sphereOrientation 3) α = c * (2 * Real.pi ^ 2) := by
  have hm : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  rw [eq_smul_quatVolume h, ← integral_quatVolume]
  unfold integral
  rw [dif_pos hm, dif_pos hm]
  exact chartSum_smul (𝓡 3) (sphereOrientation 3) c quatVolume hm (finBasis ℝ _)
    (finBasis ℝ _).addHaar (fun x => ⇑((chartPartition (𝓡 3) _).1 x)) id

/-- The shear of `ℝ³` that fixes the first and third basis vectors and sends the second to the
sum of the first two. -/
def shearEquiv : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun a := !₂[a 0 + a 1, a 1, a 2]
  invFun a := !₂[a 0 - a 1, a 1, a 2]
  map_add' a b := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' r a := by
    ext i
    fin_cases i <;> simp
    ring
  left_inv a := by
    ext i
    fin_cases i <;> simp
  right_inv a := by
    ext i
    fin_cases i <;> simp

/-- The framing `p i`, `p i + p j`, `p k`, which is not orthonormal. -/
def shearedFrame (p : RoundThree) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  shearEquiv.trans (quatFrame p)

/-- The value of the sheared framing. -/
theorem shearedFrame_single (p : RoundThree) (i : Fin 3) :
    shearedFrame p (EuclideanSpace.single i 1) =
      quatFrame p (if i = 1 then EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
        else EuclideanSpace.single i 1) := by
  refine congrArg (quatFrame p) ?_
  ext j
  fin_cases i <;> fin_cases j <;> simp [shearEquiv]

/-- Two families of three vectors that are orthonormal for the same positive form, span the same
flag as a given basis and pair positively with it are equal. -/
theorem eq_of_orthonormal_of_mem_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {f e e' : Fin 3 → V}
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (he' : ∀ i j, B (e' i) (e' j) = if i = j then 1 else 0)
    (hs : ∀ i, e i ∈ Submodule.span ℝ (f '' Iic i))
    (hs' : ∀ i, e' i ∈ Submodule.span ℝ (f '' Iic i))
    (hp : ∀ i, 0 < B (e i) (f i)) (hp' : ∀ i, 0 < B (e' i) (f i)) : e' = e := by
  classical
  have hli : ∀ e : Fin 3 → V, (∀ i j, B (e i) (e j) = if i = j then 1 else 0) →
      LinearIndependent ℝ e := fun e he => by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun v => B v (e j)) hc
    simpa [he, map_sum, Finset.sum_ite_eq'] using h
  have hspan : ∀ e : Fin 3 → V, (∀ i j, B (e i) (e j) = if i = j then 1 else 0) →
      (∀ i, e i ∈ Submodule.span ℝ (f '' Iic i)) → ∀ i,
      Submodule.span ℝ (e '' Iic i) = Submodule.span ℝ (f '' Iic i) := by
    intro e he hs i
    have : FiniteDimensional ℝ (Submodule.span ℝ (f '' Iic i)) :=
      FiniteDimensional.span_of_finite ℝ ((Set.toFinite (Iic i)).image f)
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact Submodule.span_mono (image_mono (Iic_subset_Iic.2 hj)) (hs j)
    · have h1 : finrank ℝ (Submodule.span ℝ (f '' Iic i)) ≤ Fintype.card (Iic i) := by
        rw [image_eq_range]
        exact finrank_range_le_card _
      have h2 : finrank ℝ (Submodule.span ℝ (e '' Iic i)) = Fintype.card (Iic i) := by
        rw [image_eq_range]
        exact finrank_span_eq_card ((hli e he).comp _ Subtype.val_injective)
      omega
  have horth : ∀ e : Fin 3 → V, (∀ i j, B (e i) (e j) = if i = j then 1 else 0) →
      ∀ {i j : Fin 3} {v : V}, v ∈ Submodule.span ℝ (e '' Iic i) → i < j → B v (e j) = 0 := by
    intro e he i j v hv hij
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, hk, rfl⟩ := hw
      rw [he, if_neg (ne_of_lt (lt_of_le_of_lt hk hij))]
    | zero => simp
    | add u w _ _ hu hw => simp [hu, hw]
    | smul r u _ hu => simp [hu]
  have horth' : ∀ e : Fin 3 → V, (∀ i j, B (e i) (e j) = if i = j then 1 else 0) →
      ∀ {i j : Fin 3} {v : V}, v ∈ Submodule.span ℝ (e '' Iic i) → i < j → B (e j) v = 0 := by
    intro e he i j v hv hij
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, hk, rfl⟩ := hw
      rw [he, if_neg (ne_of_gt (lt_of_le_of_lt hk hij))]
    | zero => simp
    | add u w _ _ hu hw => simp [hu, hw]
    | smul r u _ hu => simp [hu]
  funext i
  have hmem : e' i ∈ Submodule.span ℝ (e '' Iic i) := hspan e he hs i ▸ hs' i
  have hzero : ∀ j, j ≠ i → B (e' i) (e j) = 0 := fun j hj => by
    rcases lt_or_gt_of_ne hj with h | h
    · exact horth' e' he' ((hspan e' he' hs' j).symm ▸ hs j) h
    · exact horth e he hmem h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (Submodule.span_mono (image_subset_range e (Iic i)) hmem)
  have hcj : ∀ j, B (e' i) (e j) = c j := fun j => by
    rw [← hc]
    simp [he, map_sum, Finset.sum_ite_eq']
  have hci : e' i = c i • e i := by
    rw [← hc, Finset.sum_eq_single i (fun j _ hj => by rw [← hcj, hzero j hj, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h)]
  have hsq : c i * c i = 1 := by
    have h := he' i i
    rw [hci] at h
    simpa [he] using h
  have hcpos : 0 < c i := by
    have h := hp' i
    rw [hci, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_right (hp i)).1 h
  have : c i = 1 := by nlinarith
  rw [hci, this, one_smul]

end Manifold

end
