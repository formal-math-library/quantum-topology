import Canon.Manifold.FramingNumber
import Canon.Lemmas.Bordism.SignatureEmpty
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.ChartDerivativeConnection
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Manifold.Models.SphereFramingNumber
import Canon.Lemmas.Manifold.TranslationFilling
import Canon.Manifold.Signature.Sanity
import Canon.Lemmas.Manifold.FramingNumberDiffeomorph
import Canon.Lemmas.Manifold.Pontryagin.ConnectionIndependence
import Canon.Lemmas.Manifold.Pontryagin.EmptyFilling
import Canon.Lemmas.Manifold.Pontryagin.PlaneData
import Canon.Lemmas.Manifold.Pontryagin.FramingNumberIndependence
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Manifold.Models.TwistedTranslations
import Canon.FurtherNotions.FramingNumber.Sanity
import Canon.Lemmas.Manifold.SignatureFormula.FramingNumber

/-!
# Tests for the Pontryagin number of a framing

* The connection `d + i dx₀ + j dx₁ + x₂ k dx₃` of the half space, with `i`, `j`, `k` the left
  multiplications by the quaternion units, has curvature `2k dx₀ ∧ dx₁ + k dx₂ ∧ dx₃` where
  `x₂ = 0`, and the Pontryagin form `-tr (R ∧ R) / 8π²` is `2 / π²` times the volume form there
  (`chartCurvature_quatConnection`, `pontryaginForm_quatConnection`).
* Over any bounding manifold some connection makes the trivialisation parallel near the boundary
  (`exists_isParallelNearBoundary`) and, if there is a boundary point, some connection does not
  (`exists_not_isParallelNearBoundary`).
* The framing of the manifold without points has Pontryagin number zero
  (`isFramingNumber_zero_of_isEmpty`).
* The quaternion framing of the three-sphere with the reversed orientation has no Pontryagin
  number (`not_isFramingNumber_quatFrame_neg`), and no asymptotic one, whatever the point at
  infinity (`not_isAsymptoticFramingNumber_quatFrame_neg`).
* Every smooth positive framing of the three-sphere, the quaternion framing for instance, has a
  Pontryagin number (`exists_isFramingNumber_of_isFraming`, `exists_isFramingNumber_quatFrame`).
* The quaternion framing of the three-sphere has Pontryagin number two, and every smooth
  connection on the four-ball adapted to it gives this value (`isFramingNumber_quatFrame`,
  `integral_pontryaginForm_quatFrame`).
* Two connections on one bounding manifold give one number, and orientation-preserving
  diffeomorphisms keep the number (`pontryaginNumber_connection_independent`,
  `isFramingNumber_mapFraming`).
* The Pontryagin numbers of a framing are its Hirzebruch defects, which are defined by the first
  Pontryagin class of a bounding manifold relative to the framing, and so whole numbers
  (`isFramingNumber_iff_exists_isHirzebruchDefect`).
* The translations of `ℝ³ = S³ \ ∞` are standard at infinity, are filled by a smooth framing of
  the sphere and have Pontryagin number zero (`exists_isAsymptoticFramingNumber_zero`; for a given
  filling with a Pontryagin number, `isAsymptoticFramingNumber_translations`).
* One bounding manifold gives one number (`pontryaginNumber_bounding_unique`).  By Hirzebruch's
  formula `p₁ = 3 sign` for closed four-manifolds a framing has one number whatever it bounds, two
  for the quaternion framing, and a framing standard at infinity one asymptotic number, whatever the
  filling, four for the twisted translations (`isFramingNumber_unique`,
  `isFramingNumber_quatFrame_iff`, `isAsymptoticFramingNumber_unique`,
  `isAsymptoticFramingNumber_twisted_iff`).
* The complex projective plane bounds the manifold without points with signature one and
  integral three, so `∫ p₁ - 3 sign` is zero for it as for the filling without points
  (`isFramingNumber_projectivePlane`).
* The translations twisted in the unit ball by a degree-one map to the rotations have asymptotic
  Pontryagin number four (`exists_isAsymptoticFramingNumber_twisted`).
-/

noncomputable section

namespace Manifold

open Set Module
open scoped Manifold ContDiff

namespace FramingNumberTest

/-- The model with corners of a bounding manifold of a three-manifold. -/
abbrev I₄ := (𝓡∂ 1).prod (𝓡 3)

/-- The half space of dimension four. -/
abbrev Half : Type := ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))

theorem tangentCoordChange_half (x y z : Half) (v : BoundingModel) :
    tangentCoordChange I₄ x y z v = v := by
  show tangentCoordChange I₄ z z z v = v
  exact tangentCoordChange_self (mem_extChartAt_source z)

/-- Left multiplication by `i`. -/
def quatI : Module.End ℝ BoundingModel :=
  Matrix.toLin boundingBasis boundingBasis !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- Left multiplication by `j`. -/
def quatJ : Module.End ℝ BoundingModel :=
  Matrix.toLin boundingBasis boundingBasis !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- Left multiplication by `k`. -/
def quatK : Module.End ℝ BoundingModel :=
  Matrix.toLin boundingBasis boundingBasis !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

theorem quat_relations : quatI * quatJ - quatJ * quatI = (2 : ℝ) • quatK ∧
    quatI * quatK - quatK * quatI = (-2 : ℝ) • quatJ ∧
    LinearMap.trace ℝ BoundingModel (quatK * quatK) = -4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [quatI, quatJ, quatK, Module.End.mul_eq_comp, ← Matrix.toLin_mul, ← map_sub,
      ← map_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  · simp only [quatI, quatJ, quatK, Module.End.mul_eq_comp, ← Matrix.toLin_mul, ← map_sub,
      ← map_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  · rw [LinearMap.trace_eq_matrix_trace ℝ boundingBasis, quatK, LinearMap.toMatrix_mul,
      LinearMap.toMatrix_toLin]
    simp [Matrix.trace, Fin.sum_univ_four, Matrix.cons_val]; norm_num

/-- The one-form `i dx₀ + j dx₁ + x₂ k dx₃`, at the value `t` of `x₂`. -/
def quatForm (t : ℝ) : BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel :=
  LinearMap.toContinuousBilinearMap
    (LinearMap.mk₂ ℝ (fun v w => boundingBasis.coord 0 w • quatI v +
        boundingBasis.coord 1 w • quatJ v + (t * boundingBasis.coord 3 w) • quatK v)
      (fun a b w => by simp only [map_add]; module)
      (fun c a w => by simp only [map_smul]; module)
      (fun v a b => by simp only [map_add]; module)
      (fun c v a => by simp only [map_smul, smul_eq_mul]; module))

theorem quatForm_apply (t : ℝ) (v w : BoundingModel) :
    quatForm t v w = boundingBasis.coord 0 w • quatI v +
        boundingBasis.coord 1 w • quatJ v + (t * boundingBasis.coord 3 w) • quatK v :=
  rfl

theorem mdifferentiableAt_section_half {s : (x : Half) → TangentSpace I₄ x} {x : Half}
    (h : MDifferentiableAt I₄ (I₄.prod 𝓘(ℝ, BoundingModel))
      (fun y => Bundle.TotalSpace.mk' BoundingModel y (s y)) x) :
    MDifferentiableAt I₄ 𝓘(ℝ, BoundingModel) (fun y => (s y : BoundingModel)) x := by
  rw [mdifferentiableAt_section] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact (tangentCoordChange_half y x y (s y)).symm

/-- The connection `d + i dx₀ + j dx₁ + x₂ k dx₃` of the half space. -/
def quatConnection :
    CovariantDerivative I₄ BoundingModel (fun x : Half => TangentSpace I₄ x) where
  toFun s x :=
    show BoundingModel →L[ℝ] BoundingModel from
      (show BoundingModel →L[ℝ] BoundingModel from
        mvfderiv I₄ (fun y => (s y : BoundingModel)) x) + quatForm (x.2 1) (s x)
  isCovariantDerivativeOnUniv := by
    refine IsCovariantDerivativeOn.mk (fun {s s' x} hs hs' _ => ?_) (fun {s g x} hs hg _ => ?_)
    · ext v : 1
      have h := mvfderiv_add (mdifferentiableAt_section_half hs)
        (mdifferentiableAt_section_half hs')
      have hq := map_add (quatForm (x.2 1)) (s x) (s' x)
      exact (congrArg₂ (· + ·) (DFunLike.congr_fun h v) (DFunLike.congr_fun hq v)).trans
        (add_add_add_comm _ _ _ _)
    · ext v : 1
      have h := mvfderiv_smul hg (mdifferentiableAt_section_half hs)
      have hq := map_smul (quatForm (x.2 1)) (g x) (s x)
      have haux (r : ℝ) (a b c : BoundingModel) : r • a + c + r • b = r • (a + b) + c := by
        module
      exact (congrArg₂ (· + ·) (DFunLike.congr_fun h v) (DFunLike.congr_fun hq v)).trans
        (haux _ _ _ _)

theorem christoffelOneForm_quatConnection (x : Half) (z w v : BoundingModel) :
    christoffelOneForm quatConnection x z w v = quatForm ((I₄.symm z).2 1) v w := by
  refine congrFun (congrArg DFunLike.coe (boundingBasis.ext (f₂ :=
    { toFun := fun v => quatForm ((I₄.symm z).2 1) v w
      map_add' := by simp
      map_smul' := by simp }) fun j => ?_)) v
  rw [christoffelOneForm, Basis.constr_basis]
  show tangentCoordChange I₄ _ x _ (quatConnection (fun y => tangentCoordChange I₄ x y y _) _
    (tangentCoordChange I₄ x _ _ w)) = quatForm ((I₄.symm z).2 1) (boundingBasis j) w
  simp only [tangentCoordChange_half]
  refine (tangentCoordChange_half _ _ _ _).trans ?_
  show mvfderiv I₄ (fun _ : Half => boundingBasis j) (I₄.symm z) w +
    quatForm ((I₄.symm z).2 1) (boundingBasis j) w = _
  rw [mvfderiv_const]
  exact zero_add _

theorem coord_boundingBasis (i : Fin 4) (v : BoundingModel) :
    boundingBasis.coord i v = ![v.1 0, v.2 0, v.2 1, v.2 2] i := by
  fin_cases i <;> rfl

/-- The curvature of `d + A` at a point with `x₂ = 0`: `2k dx₀ ∧ dx₁ + k dx₂ ∧ dx₃`. -/
theorem chartCurvature_quatConnection (x : Half) (hx : x.2 1 = 0) (a b : BoundingModel) :
    chartCurvature quatConnection x a b =
      (2 * (boundingBasis.coord 0 a * boundingBasis.coord 1 b -
          boundingBasis.coord 0 b * boundingBasis.coord 1 a) +
        (boundingBasis.coord 2 a * boundingBasis.coord 3 b -
          boundingBasis.coord 2 b * boundingBasis.coord 3 a)) • quatK := by
  have hu : I₄.symm (extChartAt I₄ x x) = x :=
    (extChartAt I₄ x).left_inv (mem_extChartAt_source x)
  have hd (a w v : BoundingModel) :
      fderivWithin ℝ (fun z => christoffelOneForm quatConnection x z w v) (range I₄)
        (extChartAt I₄ x x) a =
      (boundingBasis.coord 2 a * boundingBasis.coord 3 w) • quatK v := by
    let F : BoundingModel →L[ℝ] BoundingModel :=
      ((boundingBasis.coord 3 w) • boundingBasis.coord 2).toContinuousLinearMap.smulRight (quatK v)
    have hF : ∀ z, christoffelOneForm quatConnection x z w v =
        boundingBasis.coord 0 w • quatI v + boundingBasis.coord 1 w • quatJ v + F z := by
      intro z
      rw [christoffelOneForm_quatConnection, quatForm_apply]
      simp only [F, ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.smul_apply, smul_eq_mul, coord_boundingBasis 2 z]
      congr 2
      exact mul_comm _ _
    rw [funext hF, ((F.hasFDerivAt).const_add _).hasFDerivWithinAt.fderivWithin
      (I₄.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))]
    simp [F, mul_comm]
  have hA (w : BoundingModel) : christoffelOneForm quatConnection x (extChartAt I₄ x x) w =
      boundingBasis.coord 0 w • quatI + boundingBasis.coord 1 w • quatJ := by
    refine LinearMap.ext fun v => ?_
    rw [christoffelOneForm_quatConnection, quatForm_apply, hu, hx]
    simp
  refine boundingBasis.ext fun j => ?_
  rw [chartCurvature, Basis.constr_basis, hd, hd, hA, hA]
  have hIJ : quatI * quatJ = quatJ * quatI + (2 : ℝ) • quatK := by
    rw [← quat_relations.1]; abel
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hIJ]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
  module

theorem boundingVolume_boundingBasis : boundingVolume ⇑boundingBasis = 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  show (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.volumeForm
    (fun i => boundingBasis.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Equiv.refl _)
      (boundingBasis i)) = 1
  simp only [Basis.equiv_apply, Equiv.refl_apply]
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 4) ℝ) rfl, Basis.det_self]

theorem pontryaginForm_quatConnection (x : Half) (hx : x.2 1 = 0) :
    (show BoundingModel [⋀^Fin 4]→L[ℝ] ℝ from pontryaginForm quatConnection x) ⇑boundingBasis =
      2 / Real.pi ^ 2 := by
  let f : Fin 4 → Fin 4 → ℤ := fun i j =>
    2 * ((if i = 0 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 0 then 1 else 0)) +
      ((if i = 2 ∧ j = 3 then 1 else 0) - (if i = 3 ∧ j = 2 then 1 else 0))
  have hR (i j : Fin 4) : chartCurvature quatConnection x (boundingBasis i) (boundingBasis j) =
      (f i j : ℝ) • quatK := by
    rw [chartCurvature_quatConnection x hx]
    congr 1
    fin_cases i <;> fin_cases j <;> simp [f]
  have hs : (∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) * (f (σ 0) (σ 1) * f (σ 2) (σ 3))) = 16 := by
    decide +kernel
  show ((-(1 / (32 * Real.pi ^ 2)) * _) • boundingVolume) ⇑boundingBasis = _
  rw [ContinuousAlternatingMap.smul_apply, boundingVolume_boundingBasis]
  simp only [hR, smul_mul_assoc, mul_smul_comm, map_smul, quat_relations.2.2, smul_eq_mul]
  have hsum : (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((f (σ 2) (σ 3) : ℝ) * ((f (σ 0) (σ 1) : ℝ) * -4))) = -64 := by
    have := congrArg (fun n : ℤ => (n : ℝ) * (-4)) hs
    push_cast [Finset.sum_mul] at this
    rw [show (16 : ℝ) * -4 = -64 by norm_num] at this
    rw [← this]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hsum]
  ring

section Parallel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- The trivialisation at a point of the collar, as a linear equivalence of the model space. -/
def collarFrameEquiv (p : EuclideanHalfSpace 1 × M) : BoundingModel ≃ₗ[ℝ] BoundingModel :=
  (LinearEquiv.neg ℝ).prodCongr (τ p.2)

theorem collarFrame_eq (p : EuclideanHalfSpace 1 × M) (i : Fin 4) :
    collarFrame τ p i = collarFrameEquiv τ p (boundingBasis i) := by
  induction i using Fin.cases with
  | zero =>
    have hb : boundingBasis (0 : Fin 4) = (EuclideanSpace.single 0 1, 0) := by
      have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm 0 = Sum.inl 0 :=
        (Equiv.symm_apply_eq _).2 rfl
      exact (Basis.reindex_apply _ _ _).trans (by rw [h]; simp)
    rw [hb]
    exact Prod.ext rfl (map_zero (τ p.2)).symm
  | succ k =>
    have hb : boundingBasis k.succ = (0, EuclideanSpace.single k 1) := by
      have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm k.succ = Sum.inr k :=
        (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.add_comm k.val 1))
      exact (Basis.reindex_apply _ _ _).trans (by rw [h]; simp)
    rw [hb]
    exact Prod.ext neg_zero.symm rfl

/-- The field of the trivialisation, carried by the collar and continued by zero. -/
def collarField (i : Fin 4) (x : W.carrier) : TangentSpace I₄ x :=
  Function.extend W.collar
    (fun p => (mfderiv I₄ I₄ W.collar p (collarFrame τ p i) : BoundingModel))
    (fun _ => (0 : BoundingModel)) x

theorem collarField_collar (i : Fin 4) (p : EuclideanHalfSpace 1 × M) :
    collarField W τ i (W.collar p) = mfderiv I₄ I₄ W.collar p (collarFrame τ p i) :=
  W.injective_collar.extend_apply
    (fun p => (mfderiv I₄ I₄ W.collar p (collarFrame τ p i) : BoundingModel))
    (fun _ => (0 : BoundingModel)) p

/-- Over every bounding manifold some connection makes the trivialisation parallel near the
boundary. -/
theorem exists_isParallelNearBoundary :
    ∃ cov : CovariantDerivative I₄ BoundingModel (fun x : W.carrier => TangentSpace I₄ x),
      IsParallelNearBoundary W τ cov := by
  let G (p : EuclideanHalfSpace 1 × M) : BoundingModel ≃ₗ[ℝ] BoundingModel :=
    (collarFrameEquiv τ p).trans
      ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let B (p : EuclideanHalfSpace 1 × M) :
      BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel :=
    -(((boundingBasis.constr ℝ fun i => fieldDeriv I₄ (collarField W τ i) (W.collar p)) ∘ₗ
      (G p).symm.toLinearMap).toContinuousLinearMap)
  refine ⟨fieldDerivConnection I₄ (Function.extend W.collar B 0), 1, one_pos,
    fun i s hs p hp => ?_⟩
  have hev : ∀ᶠ y in nhds (W.collar p), s y = collarField W τ i y := by
    have ho : IsOpen {a : EuclideanHalfSpace 1 × M | a.1.1 0 < 1} :=
      isOpen_Iio.preimage
        (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).comp
          continuous_fst)
    filter_upwards [W.isLocalDiffeomorph_collar.isOpenMap.image_mem_nhds (ho.mem_nhds hp)]
      with y hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact (hs a ha).trans (collarField_collar W τ i a).symm
  have hG : G p (boundingBasis i) = s (W.collar p) := by
    rw [hs p hp, collarFrame_eq]
    exact DFunLike.congr_fun
      ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv_coe (by simp)) _
  show fieldDeriv I₄ s (W.collar p) +
    Function.extend W.collar B 0 (W.collar p) (s (W.collar p)) = 0
  rw [fieldDeriv_congr hev, W.injective_collar.extend_apply]
  show _ + -((boundingBasis.constr ℝ fun i => fieldDeriv I₄ (collarField W τ i) (W.collar p))
    ((G p).symm (s (W.collar p)))) = 0
  rw [← hG, (G p).symm_apply_apply, Basis.constr_basis]
  exact add_neg_cancel _

/-- Where there is a boundary point, some connection does not make the trivialisation parallel
near the boundary. -/
theorem exists_not_isParallelNearBoundary [Nonempty M] :
    ∃ cov : CovariantDerivative I₄ BoundingModel (fun x : W.carrier => TangentSpace I₄ x),
      ¬ IsParallelNearBoundary W τ cov := by
  obtain ⟨m⟩ := ‹Nonempty M›
  by_contra hall
  simp only [not_exists, not_not] at hall
  let p : EuclideanHalfSpace 1 × M := (halfLineMk 0, m)
  let φ : BoundingModel →L[ℝ] ℝ := (boundingBasis.coord 0).toContinuousLinearMap
  let A : BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel :=
    ContinuousLinearMap.smulRightL ℝ BoundingModel BoundingModel φ
  have hzero : ∀ B : BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel,
      fieldDeriv I₄ (collarField W τ 0) (W.collar p) +
        B (collarField W τ 0 (W.collar p)) = 0 := by
    intro B
    obtain ⟨ε, hε, h⟩ := hall (fieldDerivConnection I₄ fun _ => B)
    exact h 0 _ (fun a _ => collarField_collar W τ 0 a) p (by simpa [p, halfLineMk] using hε)
  have h₀ : fieldDeriv I₄ (collarField W τ 0) (W.collar p) = 0 := by
    exact (add_zero _).symm.trans (hzero 0)
  have h₁ : A (collarField W τ 0 (W.collar p)) = 0 := by
    have h := hzero A
    rwa [h₀, zero_add] at h
  have h₂ : collarFrame τ p 0 = 0 := by
    have h := DFunLike.congr_fun h₁ (boundingBasis 0)
    have hφ : φ (boundingBasis 0) = 1 := by simp [φ]
    change φ (boundingBasis 0) • collarField W τ 0 (W.collar p) = 0 at h
    rw [hφ, one_smul, collarField_collar] at h
    refine ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv (by simp)).injective
      (h.trans (map_zero _).symm)
  have h₃ := (collarFrameEquiv τ p).map_eq_zero_iff.1 ((collarFrame_eq τ p 0).symm.trans h₂)
  exact boundingBasis.ne_zero 0 h₃

end Parallel

/-- The framing of the manifold without points has Pontryagin number zero. -/
theorem isFramingNumber_zero_of_isEmpty {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [IsEmpty M]
    (o : Orientation (𝓡 3) M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    IsFramingNumber o τ 0 := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  let W := BordismB.Bounding.empty o
  have : IsEmpty W.carrier := BordismB.Bounding.isEmpty_empty o
  let cov : CovariantDerivative I₄ BoundingModel (fun x : W.carrier => TangentSpace I₄ x) :=
    { toFun := fun _ x => isEmptyElim x
      isCovariantDerivativeOnUniv :=
        ⟨fun {_ _ x} _ _ _ => isEmptyElim x, fun {_ _ x} _ _ _ => isEmptyElim x⟩ }
  refine ⟨⟨continuous_of_const fun q => isEmptyElim q.1, fun p => isEmptyElim p⟩,
    ⟨fun {p} => isEmptyElim p, fun {p} => isEmptyElim p, fun _ p => isEmptyElim p⟩,
    W, 0, cov, ?_, ⟨⟨fun {_} _ x => isEmptyElim x⟩⟩, ⟨1, one_pos, fun i s _ p => isEmptyElim p.2⟩,
    ?_⟩
  · exact (SignatureTest.isSignature_of_isEmpty_iff (k := 1) (by simp)).2 rfl
  · unfold Manifold.integral
    split <;> simp [finsum_of_isEmpty]

/-- The quaternion framing is negative for the reversed orientation of the sphere. -/
theorem quatFrame_orientation_ne_neg (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (quatFrame p)
      ((Orientation.euclidean 3).toFun 0) ≠ (-sphereOrientation 3).toFun p := by
  rw [quatFrame_orientation p]
  exact (Module.Ray.ne_neg_self _)

/-- The quaternion framing of the sphere has no Pontryagin number for the reversed
orientation. -/
theorem not_isFramingNumber_quatFrame_neg (q : ℝ) :
    ¬ IsFramingNumber (-sphereOrientation 3) quatFrame q := fun h =>
  quatFrame_orientation_ne_neg ⟨EuclideanSpace.single 0 1, by simp⟩ (h.1.2 _)

/-- The quaternion framing of the sphere is not standard at infinity for the reversed orientation,
so it has no asymptotic Pontryagin number. -/
theorem not_isAsymptoticFramingNumber_quatFrame_neg
    (e : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r q : ℝ) :
    ¬ IsAsymptoticFramingNumber (-sphereOrientation 3) e r quatFrame q := by
  intro h
  obtain ⟨p, hp⟩ : ∃ p, p ≠ e 0 :=
    ⟨-e 0, fun heq => ne_neg_of_mem_unit_sphere ℝ (e 0) heq.symm⟩
  exact quatFrame_orientation_ne_neg p (h.1.2.2.2.2.1 p hp)

/-- The translations of `ℝ³ = S³ \ ∞` have Pontryagin number zero as soon as one filling of
them has a Pontryagin number. -/
theorem isAsymptoticFramingNumber_translations {ρ r q : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {e φ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {τ τ' : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hρ : 0 < ρ) (hρr : ρ < r) (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Function.Injective φ) (hrange : range φ = {e 0}ᶜ)
    (he : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ (EuclideanGeometry.inversion 0 1 w) = e w)
    (hτ : ∀ x v, τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x v)
    (hs : IsStandardAtInfinity (sphereOrientation 3) e r τ)
    (hfill : IsFilledFraming e ρ h τ τ') (hq : IsFramingNumber (sphereOrientation 3) τ' q) :
    IsAsymptoticFramingNumber (sphereOrientation 3) e r τ 0 :=
  ⟨hs, ρ, h, e, φ, τ, τ', τ', q, q, hρ, hρr, hs.1, hφ, hinj, hrange, he, hτ, hfill, hfill, hq, hq,
    (sub_self q).symm⟩

/-- Every smooth positive framing of the three-sphere has a Pontryagin number: the four-ball
bounds the sphere. -/
theorem exists_isFramingNumber_of_isFraming
    {τ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF : IsFraming (sphereOrientation 3) τ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ∃ q, IsFramingNumber (sphereOrientation 3) τ q :=
  exists_isFramingNumber_sphere hF hτ

/-- The quaternion framing of the three-sphere has a Pontryagin number. -/
theorem exists_isFramingNumber_quatFrame :
    ∃ q, IsFramingNumber (sphereOrientation 3) quatFrame q :=
  exists_isFramingNumber_sphere isFraming_quatFrame isLocalFrameOn_quatFrame

/-- The quaternion framing of the three-sphere has Pontryagin number two. -/
theorem isFramingNumber_quatFrame : IsFramingNumber (sphereOrientation 3) quatFrame 2 :=
  isFramingNumber_quatFrame_two

/-- Over one bounding manifold the integral does not depend on the adapted connection. -/
theorem pontryaginNumber_connection_independent [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (W : BordismB.Bounding (𝓡 3) M o)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    {cov cov' : CovariantDerivative I₄ BoundingModel (fun x : W.carrier => TangentSpace I₄ x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞)
    (h : IsParallelNearBoundary W τ cov) (h' : IsParallelNearBoundary W τ cov') :
    Manifold.integral I₄ W.orientation (pontryaginForm cov') =
      Manifold.integral I₄ W.orientation (pontryaginForm cov) :=
  integral_pontryaginForm_eq_of_isParallelNearBoundary W hτ hcov hcov' h h'

/-- Every smooth connection on the four-ball for which the outward normal and the quaternion
framing are parallel near the boundary has Pontryagin integral two. -/
theorem integral_pontryaginForm_quatFrame
    {cov : CovariantDerivative I₄ BoundingModel
      (fun x : BordismB.Bounding.fourBall.carrier => TangentSpace I₄ x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (h : IsParallelNearBoundary BordismB.Bounding.fourBall quatFrame cov) :
    letI : MeasurableSpace BoundingModel := borel BoundingModel
    haveI : BorelSpace BoundingModel := ⟨rfl⟩
    Manifold.integral I₄ BordismB.Bounding.fourBall.orientation (pontryaginForm cov) = 2 := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  exact integral_pontryaginForm_fourBall_quatFrame hcov h

/-- Orientation-preserving diffeomorphisms keep the Pontryagin number. -/
theorem isFramingNumber_mapFraming {N M : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] {o₀ : Orientation (𝓡 3) N} {o : Orientation (𝓡 3) M}
    {Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    {τ : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {q : ℝ}
    (hΦ : o₀.Preserves o Φ) (hq : IsFramingNumber o₀ τ q) :
    IsFramingNumber o (Manifold.mapFraming Φ (by simp) τ) q :=
  hq.mapFraming hΦ

open ComparisonTheorems.FramingNumber.HirzebruchDefectSanity in
/-- **The Pontryagin numbers of a framing are its Hirzebruch defects**, the integers `p₁ - 3 sign`
for the first Pontryagin class of the tangent bundle of a bounding manifold relative to the framing:
the integral of the curvature form is the value of this class. -/
theorem isFramingNumber_iff_exists_isHirzebruchDefect {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {o : Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hF : IsFraming o τ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) {p : ℝ} :
    IsFramingNumber o τ p ↔ ∃ (W : BordismB.Bounding (𝓡 3) M o) (h : ℤ),
      ComparisonTheorems.FramingNumber.IsHirzebruchDefect W τ h ∧ p = h := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  refine ⟨?_, fun ⟨W, h, hh, hp⟩ => hp ▸ isFramingNumber_of_isHirzebruchDefect hF hτ hh⟩
  rintro ⟨-, -, W, s, cov, hs, hcov, hpar, rfl⟩
  obtain ⟨n, hn, -⟩ := existsUnique_isRelativePontryaginNumber hF hτ W
  refine ⟨W, n - 3 * s, ⟨n, s, hn, hs, rfl⟩, ?_⟩
  rw [integral_pontryaginForm hF hτ ⟨cov, hcov, hpar⟩ hn]
  push_cast
  rfl

/-- The translations of `ℝ³ = S³ \ ∞` have Pontryagin number zero: there are a point at infinity
with a parametrisation `e` of its neighbourhood and a diffeomorphism `φ` of three-space onto the
rest of the sphere, glued to `e` by the inversion, such that the frame that `φ` carries from the
translations has asymptotic Pontryagin number zero. -/
theorem exists_isAsymptoticFramingNumber_zero :
    ∃ (e φ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (r : ℝ) (τ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      (∀ x v, τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x v) ∧
      IsAsymptoticFramingNumber (sphereOrientation 3) e r τ 0 := by
  obtain ⟨φ, e, hφ, he, hφi, hei, hr, hglue, ho⟩ := exists_sphereEnd
  obtain ⟨τ, τ', h, hτ, hs, hfill, hF, hfr⟩ :=
    exists_filledTranslations hφ he hφi hei hr hglue ho
  obtain ⟨q, hq⟩ := exists_isFramingNumber_sphere hF hfr
  exact ⟨e, φ, 1 / 2, τ, hτ, isAsymptoticFramingNumber_translations (by norm_num) (by norm_num)
    hφ hφi hr (fun w hw _ => hglue w hw) hτ hs hfill hq⟩

/-- The translations of `ℝ³ = S³ \ ∞` composed with the conjugations by the unit quaternions
`cos θ + sin θ x / |x|`, where `θ` steps from `0` to `π` between the radii `1 / 2` and `1`, have
asymptotic Pontryagin number four. -/
theorem exists_isAsymptoticFramingNumber_twisted :
    ∃ (e φ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (τ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      (∀ x v, τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x (twistRotation x v)) ∧
      IsAsymptoticFramingNumber (sphereOrientation 3) e (1 / 2) τ 4 :=
  exists_isAsymptoticFramingNumber_four

/-- One bounding manifold gives one number, whatever adapted connection and whatever signature
are taken. -/
theorem pontryaginNumber_bounding_unique [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (W : BordismB.Bounding (𝓡 3) M o)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    {cov cov' : CovariantDerivative I₄ BoundingModel (fun x : W.carrier => TangentSpace I₄ x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞)
    (h : IsParallelNearBoundary W τ cov) (h' : IsParallelNearBoundary W τ cov') {s s' : ℤ}
    (hs : IsSignature 1 W.orientation s) (hs' : IsSignature 1 W.orientation s') :
    Manifold.integral I₄ W.orientation (pontryaginForm cov') - 3 * (s' : ℝ) =
      Manifold.integral I₄ W.orientation (pontryaginForm cov) - 3 * (s : ℝ) := by
  rw [W.isSignature_unique hs' hs, pontryaginNumber_connection_independent W hτ hcov hcov' h h']

/-- **A framing of a closed manifold has one Pontryagin number**, whatever bounding manifold and
connection: two bounding manifolds glue to a closed four-manifold, for which Hirzebruch's formula
`p₁ = 3 sign` says that they give the same number. -/
theorem isFramingNumber_unique {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [Nonempty M] {o : Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p p' : ℝ}
    (hp : IsFramingNumber o τ p) (hp' : IsFramingNumber o τ p') : p = p' :=
  Supplements.isFramingNumber_unique hp hp'

/-- Two is the only Pontryagin number of the quaternion framing. -/
theorem isFramingNumber_quatFrame_iff (q : ℝ) :
    IsFramingNumber (sphereOrientation 3) quatFrame q ↔ q = 2 := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact ⟨fun h => isFramingNumber_unique h isFramingNumber_quatFrame,
    fun h => h ▸ isFramingNumber_quatFrame⟩

/-- **A framing standard at infinity has one asymptotic number**: it depends neither on the filling
`ρ`, `h`, `τ'` of the point at infinity nor on the parametrisations of the sphere. -/
theorem isAsymptoticFramingNumber_unique {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [Nonempty M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p p' : ℝ}
    (hp : IsAsymptoticFramingNumber o e r τ p) (hp' : IsAsymptoticFramingNumber o e r τ p') :
    p = p' :=
  Supplements.isAsymptoticFramingNumber_unique hp hp'

/-- Four is the only asymptotic number of the twisted translations: for some parametrisations they
have this number and no other. -/
theorem isAsymptoticFramingNumber_twisted_iff :
    ∃ (e φ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (τ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      (∀ x v, τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x (twistRotation x v)) ∧
      ∀ q, IsAsymptoticFramingNumber (sphereOrientation 3) e (1 / 2) τ q ↔ q = 4 := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨e, φ, τ, hτ, h⟩ := exists_isAsymptoticFramingNumber_four
  exact ⟨e, φ, τ, hτ, fun q => ⟨fun hq => isAsymptoticFramingNumber_unique hq h, fun hq => hq ▸ h⟩⟩

/-- The complex projective plane bounds the manifold without points: its signature is one and an
adapted connection has integral three, so the number which it gives is zero, the number of the
filling without points. -/
theorem isFramingNumber_projectivePlane [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [IsEmpty M]
    (o : Orientation (𝓡 3) M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    ∃ (W : BordismB.Bounding (𝓡 3) M o)
      (cov : CovariantDerivative I₄ BoundingModel (fun x : W.carrier => TangentSpace I₄ x)),
      IsSignature 1 W.orientation 1 ∧ CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      IsParallelNearBoundary W τ cov ∧
      Manifold.integral I₄ W.orientation (pontryaginForm cov) = 3 ∧
      IsFramingNumber o τ ((3 : ℝ) - 3 * 1) := by
  obtain ⟨W, cov, hs, hc, hp, hi⟩ := exists_bounding_of_isEmpty o τ
    { carrier := Kirby.ProjectivePlane, orientation := Kirby.ProjectivePlane.orientation }
    PlaneProjection.tangentData Kirby.ProjectivePlane.isSignature_orientation
  refine ⟨W, cov, hs, hc, hp, hi.trans PlaneProjection.integral_tangentData_form, ?_⟩
  rw [show (3 : ℝ) - 3 * 1 = 0 by norm_num]
  exact isFramingNumber_zero_of_isEmpty o τ

end FramingNumberTest

end Manifold

end
