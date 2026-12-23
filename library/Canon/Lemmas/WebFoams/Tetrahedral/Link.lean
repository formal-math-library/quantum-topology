/-
The link of a tetrahedral point: the quotient of the 3-sphere by the even sign changes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Space
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trivial
import Canon.Lemmas.FurtherProofs.SingularForms.SphereFrame

/-!
# The link of a tetrahedral point

The group of the even sign changes of the four axes acts on Euclidean space and on its unit sphere.
With `ℝ⁴` as the quaternions each of them is, up to the sign, the conjugation with `1`, `i`, `j` or
`k`, and so they also act on the quaternions by automorphisms.  The quotients are orbifolds: the
cone, which is flat, and its link.  Both have a bundle of quaternion algebras with a flat
connection.

## Main definitions

* `WebFoams.Tetrahedral.Signs`: the even sign changes.
* `WebFoams.Tetrahedral.Cone`, `WebFoams.Tetrahedral.coneBundle`: the cone and its bundle.
* `WebFoams.Tetrahedral.Link`, `WebFoams.Tetrahedral.linkBundle`: the link and its bundle.

## Main results

* `WebFoams.Tetrahedral.isFiniteQuotient_cone`, `WebFoams.Tetrahedral.isFiniteQuotient_link`: the
  quotients are orbifolds.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric Module Manifold InstantonWeb FurtherProofs.Orbifold

noncomputable section

namespace WebFoams.Tetrahedral

/-- The even sign changes of the four axes. -/
def Signs : Type := Official.signs (Finset.univ : Finset (Fin 4))

instance : Group Signs := inferInstanceAs (Group (Official.signs (Finset.univ : Finset (Fin 4))))

instance : Finite Signs := inferInstanceAs (Finite (Official.signs (Finset.univ : Finset (Fin 4))))

/-- The sign of the axis `k`. -/
def Signs.sign (s : Signs) (k : Fin 4) : ℝ := ((Subtype.val s k : ℤˣ) : ℤ)

/-- A sign is `1` or `-1`. -/
theorem Signs.sign_eq (s : Signs) (k : Fin 4) : s.sign k = 1 ∨ s.sign k = -1 :=
  (Int.units_eq_one_or (Subtype.val s k)).imp (fun h => by simp [sign, h])
    fun h => by simp [sign, h]

/-- The number of changed signs is even. -/
theorem Signs.prod_sign (s : Signs) : s.sign 0 * s.sign 1 * s.sign 2 * s.sign 3 = 1 := by
  have h1 := (Fin.prod_univ_four (Subtype.val s)).symm.trans (Subtype.property s).2
  simpa [sign] using congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) h1

/-- The square of a sign is one. -/
theorem Signs.sign_mul_self (s : Signs) (k : Fin 4) : s.sign k * s.sign k = 1 := by
  obtain h | h := s.sign_eq k <;> simp [h]

/-- Signs are multiplied. -/
theorem Signs.sign_mul (s t : Signs) (k : Fin 4) : (s * t).sign k = s.sign k * t.sign k := by
  show (((Subtype.val s k * Subtype.val t k : ℤˣ) : ℤ) : ℝ) = _
  push_cast
  rfl

/-- The identity changes no sign. -/
theorem Signs.sign_one (k : Fin 4) : (1 : Signs).sign k = 1 := by
  show (((1 : ℤˣ) : ℤ) : ℝ) = _
  simp

/-- A sign change is determined by its signs. -/
theorem Signs.ext {s t : Signs} (h : ∀ k, s.sign k = t.sign k) : s = t :=
  Subtype.ext (funext fun k => Units.ext (Int.cast_injective (h k)))

/-- Changes of the signs of the axes are isometries. -/
def isometry : Signs →* (Coord 4 ≃ₗᵢ[ℝ] Coord 4) where
  toFun s :=
    { toFun := fun x => WithLp.toLp 2 fun k => s.sign k * x k
      invFun := fun x => WithLp.toLp 2 fun k => s.sign k * x k
      map_add' := fun x y => PiLp.ext fun k => mul_add _ _ _
      map_smul' := fun c x => PiLp.ext fun k => mul_left_comm _ _ _
      left_inv := fun x => PiLp.ext fun k =>
        (mul_assoc _ _ _).symm.trans (by rw [s.sign_mul_self, one_mul])
      right_inv := fun x => PiLp.ext fun k =>
        (mul_assoc _ _ _).symm.trans (by rw [s.sign_mul_self, one_mul])
      norm_map' := fun x => by
        refine (EuclideanSpace.norm_eq _).trans (Eq.trans ?_ (EuclideanSpace.norm_eq x).symm)
        refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
        show ‖s.sign k * x k‖ ^ 2 = _
        obtain h | h := s.sign_eq k <;> simp [h] }
  map_one' := LinearIsometryEquiv.ext fun x => PiLp.ext fun k => by
    show (1 : Signs).sign k * x k = x k
    rw [Signs.sign_one, one_mul]
  map_mul' s t := LinearIsometryEquiv.ext fun x => PiLp.ext fun k => by
    show (s * t).sign k * x k = s.sign k * (t.sign k * x k)
    rw [Signs.sign_mul, mul_assoc]

instance : MulAction Signs (Coord 4) where
  smul s := isometry s
  one_smul x := DFunLike.congr_fun isometry.map_one x
  mul_smul s t x := DFunLike.congr_fun (isometry.map_mul s t) x

instance : MulAction Signs (sphere (0 : Coord 4) 1) where
  smul s := sphereEquiv (isometry s)
  one_smul x := Subtype.ext (one_smul Signs (x : Coord 4))
  mul_smul s t x := Subtype.ext (mul_smul s t (x : Coord 4))

/-- The coordinates of a point after a sign change. -/
theorem smul_apply (s : Signs) (x : Coord 4) (k : Fin 4) : (s • x) k = s.sign k * x k := rfl

/-- The sign changes of the sphere are those of Euclidean space. -/
theorem coe_smul_sphere (s : Signs) (x : sphere (0 : Coord 4) 1) :
    ((s • x : sphere (0 : Coord 4) 1) : Coord 4) = s • (x : Coord 4) := rfl

/-- Only the identity changes no sign. -/
theorem injective_isometry : Function.Injective isometry := fun s t h => Signs.ext fun k => by
  have h1 : s.sign k * EuclideanSpace.single k (1 : ℝ) k = t.sign k * _ :=
    congrArg (fun g : Coord 4 ≃ₗᵢ[ℝ] Coord 4 => g (EuclideanSpace.single k 1) k) h
  simpa using h1

/-- The cone over the link: the quotient of Euclidean space by the even sign changes. -/
abbrev Cone : Type := MulAction.orbitRel.Quotient Signs (Coord 4)

/-- The link: the quotient of the 3-sphere by the even sign changes. -/
abbrev Link : Type := MulAction.orbitRel.Quotient Signs (sphere (0 : Coord 4) 1)

/-- **The link** is the quotient of the 3-sphere by a finite group. -/
theorem isFiniteQuotient_link : IsFiniteQuotient (𝓡 3) Signs
    (Quotient.mk (MulAction.orbitRel Signs (sphere (0 : Coord 4) 1))) := by
  have : Fact (finrank ℝ (Coord 4) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := sphereAction isometry.range
  have h := isFiniteQuotient_sphere (n := 3) isometry.range
  have hs (s : Signs) : ContMDiff (𝓡 3) (𝓡 3) ∞ (s • · : sphere (0 : Coord 4) 1 → _) :=
    h.contMDiff_smul ⟨isometry s, s, rfl⟩
  have : ContinuousConstSMul Signs (sphere (0 : Coord 4) 1) := ⟨fun s => (hs s).continuous⟩
  exact ⟨hs, continuous_quot_mk, isOpenMap_quotient_mk'_mul, Quotient.mk_surjective,
    Quotient.eq.trans MulAction.mem_orbit_symm,
    fun {_ _ s} c hs => h.null_fixed (g := ⟨isometry s, s, rfl⟩) c
      fun h1 => hs (injective_isometry ((congrArg Subtype.val h1).trans isometry.map_one.symm))⟩

/-- **The cone** is the quotient of Euclidean space by a finite group. -/
theorem isFiniteQuotient_cone : IsFiniteQuotient 𝓘(ℝ, Coord 4) Signs
    (Quotient.mk (MulAction.orbitRel Signs (Coord 4))) := by
  have hs (s : Signs) : ContMDiff 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ (s • · : Coord 4 → Coord 4) :=
    (isometry s).contDiff.contMDiff
  have : ContinuousConstSMul Signs (Coord 4) := ⟨fun s => (hs s).continuous⟩
  refine ⟨hs, continuous_quot_mk, isOpenMap_quotient_mk'_mul, Quotient.mk_surjective,
    Quotient.eq.trans MulAction.mem_orbit_symm, fun {_ _ s} c h1 => ?_⟩
  refine MeasureTheory.measure_mono_null (t := (LinearMap.eqLocus
    ((isometry s).toLinearEquiv : Coord 4 →ₗ[ℝ] Coord 4) LinearMap.id : Submodule ℝ (Coord 4)))
    (fun z hz => ?_) (MeasureTheory.Measure.addHaar_submodule _ _ fun h2 => h1 ?_)
  · exact hz.2
  · refine injective_isometry (LinearIsometryEquiv.ext fun x => ?_)
    have h3 : x ∈ LinearMap.eqLocus ((isometry s).toLinearEquiv : Coord 4 →ₗ[ℝ] Coord 4)
      LinearMap.id := h2 ▸ Submodule.mem_top
    exact Eq.trans h3 (DFunLike.congr_fun isometry.map_one x).symm

instance : OrbifoldSpace (𝓡 3) Link := isFiniteQuotient_link.orbifoldSpace

instance : OrbifoldSpace 𝓘(ℝ, Coord 4) Cone := isFiniteQuotient_cone.orbifoldSpace

instance : T2Space Link :=
  have := isFiniteQuotient_link.continuousConstSMul
  inferInstance

instance : T2Space Cone :=
  have := isFiniteQuotient_cone.continuousConstSMul
  inferInstance

instance : ConnectedSpace Link :=
  have : Fact (finrank ℝ (Coord 4) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (sphere (0 : Coord 4) 1) := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by simp [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis])
      0 zero_le_one)
  inferInstance

/-- A sign change is an automorphism of the quaternions up to the sign. -/
theorem smul_quatMul (s : Signs) (x : Coord 4) (a : Coord 3) :
    s • quatMul x a = quatMul (s • x) (WithLp.toLp 2 fun i => s.sign 0 * s.sign i.succ * a i) := by
  have h3 := s.prod_sign
  refine PiLp.ext fun k => ?_
  obtain h4 | h4 := s.sign_eq 0 <;> obtain h5 | h5 := s.sign_eq 1 <;>
    obtain h6 | h6 := s.sign_eq 2 <;> obtain h7 | h7 := s.sign_eq 3 <;>
      simp only [h4, h5, h6, h7] at h3 <;> norm_num at h3 <;> fin_cases k <;>
        simp [smul_apply, quatMul, h4, h5, h6, h7] <;> ring

/-- The signs with which a sign change acts on `i`, `j` and `k`, as a rotation. -/
private theorem diagonal_mem (s : Signs) :
    Matrix.diagonal (fun i : Fin 3 => s.sign 0 * s.sign i.succ) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h0 := s.sign_mul_self 0
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩
  · refine (Matrix.mem_orthogonalGroup_iff _ _).2 ?_
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    show s.sign 0 * s.sign i.succ * (s.sign 0 * s.sign i.succ) = 1
    rw [mul_mul_mul_comm, h0, s.sign_mul_self, one_mul]
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]
    have h1 := s.prod_sign
    show s.sign 0 * s.sign 1 * (s.sign 0 * s.sign 2) * (s.sign 0 * s.sign 3) = 1
    linear_combination s.sign 0 * s.sign 0 * h1 + h0

/-- The derivative of a sign change of the sphere. -/
private theorem mvfderiv_smul (s : Signs) (x : sphere (0 : Coord 4) 1) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : Coord 4) 1 → Coord 4) (s • x)
        (mfderiv (𝓡 3) (𝓡 3) (s • · : sphere (0 : Coord 4) 1 → _) x v) =
      s • (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : Coord 4) 1 → Coord 4) x v : Coord 4) := by
  have : Fact (finrank ℝ (Coord 4) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 := (mdifferentiableAt_coe_sphere (n := 3) (s • x)).hasMFDerivAt.comp x
    (((isFiniteQuotient_link.contMDiff_smul s).mdifferentiable (by simp) x).hasMFDerivAt)
  have h2 := ((isometry s).toContinuousLinearEquiv : Coord 4 →L[ℝ] Coord 4).hasMFDerivAt.comp x
    (mdifferentiableAt_coe_sphere (n := 3) x).hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v

/-- A sign change of the sphere carries the left-invariant vector fields to each other. -/
private theorem mfderiv_smul_quatFrame (s : Signs) (x : sphere (0 : Coord 4) 1) (i : Fin 3) :
    mfderiv (𝓡 3) (𝓡 3) (s • · : sphere (0 : Coord 4) 1 → _) x
        (quatFrame x (EuclideanSpace.single i 1)) =
      (s.sign 0 * s.sign i.succ) • quatFrame (s • x) (EuclideanSpace.single i 1) := by
  refine injective_mvfderiv_coe_sphere_three (s • x) ((mvfderiv_smul s x _).trans ?_)
  rw [mvfderiv_coe_quatFrame, smul_quatMul, ← map_smul]
  refine (congrArg (quatMul (s • x : sphere (0 : Coord 4) 1)) (PiLp.ext fun l => ?_)).trans
    (mvfderiv_coe_quatFrame (s • x) _).symm
  obtain rfl | h := eq_or_ne l i
  · rfl
  · simp [h]

/-- The sign changes keep the round metric of the sphere. -/
theorem isIsometry_link (s : Signs) :
    sphereFrame.IsIsometry sphereFrame (isFiniteQuotient_link.move s) where
  contMDiffOn := (isFiniteQuotient_link.contMDiff_smul s).contMDiffOn
  contMDiffOn_symm := (isFiniteQuotient_link.contMDiff_smul s⁻¹).contMDiffOn
  exists_turn x _ := by
    refine ⟨_, diagonal_mem s, fun i => (mfderiv_smul_quatFrame s x i).trans ?_⟩
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [Matrix.diagonal_apply_ne' _ hl, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]
    rfl

/-- The coordinate vector fields of Euclidean space. -/
def coordField (i : Fin 4) (x : Coord 4) : TangentSpace 𝓘(ℝ, Coord 4) x :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i

/-- The coordinate vector fields are a frame. -/
theorem isLocalFrameOn_coordField :
    IsLocalFrameOn 𝓘(ℝ, Coord 4) (Coord 4) ∞ coordField univ where
  linearIndependent _ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent
  generating _ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq.ge
  contMDiffOn _ := contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const

/-- The flat metric of Euclidean space. -/
def coordFrame : FurtherProofs.InstantonKnot.MetricFrame 𝓘(ℝ, Coord 4) (Coord 4) 4 :=
  .ofFrame isLocalFrameOn_coordField

/-- The sign changes keep the flat metric. -/
theorem isIsometry_cone (s : Signs) :
    coordFrame.IsIsometry coordFrame (isFiniteQuotient_cone.move s) where
  contMDiffOn := (isFiniteQuotient_cone.contMDiff_smul s).contMDiffOn
  contMDiffOn_symm := (isFiniteQuotient_cone.contMDiff_smul s⁻¹).contMDiffOn
  exists_turn x _ := by
    refine ⟨Matrix.diagonal s.sign, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩, fun i => ?_⟩
    · refine (Matrix.mem_orthogonalGroup_iff _ _).2 ?_
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext s.sign_mul_self)
    · rw [Matrix.det_diagonal, Fin.prod_univ_four, s.prod_sign]
    · have h1 : mfderiv 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) (s • · : Coord 4 → Coord 4) x =
          ((isometry s).toContinuousLinearEquiv : Coord 4 →L[ℝ] Coord 4) :=
        ((isometry s).toContinuousLinearEquiv : Coord 4 →L[ℝ] Coord 4).hasMFDerivAt.mfderiv
      refine (DFunLike.congr_fun h1 _).trans ?_
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [Matrix.diagonal_apply_ne' _ hl, zero_smul])
        (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]
      refine PiLp.ext fun k => ?_
      show s.sign k * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i k =
        s.sign i * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i k
      obtain rfl | h := eq_or_ne k i
      · rfl
      · simp [h]

/-- The sign changes as automorphisms of the quaternions: they change the signs of `i`, `j` and
`k`. -/
def quaternionAct (s : Signs) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.trans ((isometry s).trans
    (Quaternion.linearIsometryEquivTuple.symm.trans
      (if s.sign 0 = 1 then .refl ℝ ℍ[ℝ] else .neg ℝ)))

/-- With `ℝ⁴` as the quaternions a sign change acts on them as on `ℝ⁴`, up to the sign of the first
axis. -/
theorem quaternionAct_apply (s : Signs) (q : ℍ[ℝ]) :
    quaternionAct s q = s.sign 0 •
      Quaternion.linearIsometryEquivTuple.symm (s • Quaternion.linearIsometryEquivTuple q) := by
  obtain h | h := s.sign_eq 0
  · rw [quaternionAct, if_pos h, h, one_smul]
    rfl
  · rw [quaternionAct, if_neg (by rw [h]; norm_num), h, neg_one_smul]
    rfl

/-- The real part does not change. -/
theorem re_quaternionAct (s : Signs) (q : ℍ[ℝ]) : (quaternionAct s q).re = q.re := by
  rw [quaternionAct_apply]
  show s.sign 0 * (s.sign 0 * q.re) = q.re
  rw [← mul_assoc, s.sign_mul_self, one_mul]

/-- The sign of `i`. -/
theorem imI_quaternionAct (s : Signs) (q : ℍ[ℝ]) :
    (quaternionAct s q).imI = s.sign 0 * s.sign 1 * q.imI := by
  rw [quaternionAct_apply, mul_assoc]
  rfl

/-- The sign of `j`. -/
theorem imJ_quaternionAct (s : Signs) (q : ℍ[ℝ]) :
    (quaternionAct s q).imJ = s.sign 0 * s.sign 2 * q.imJ := by
  rw [quaternionAct_apply, mul_assoc]
  rfl

/-- The sign of `k`. -/
theorem imK_quaternionAct (s : Signs) (q : ℍ[ℝ]) :
    (quaternionAct s q).imK = s.sign 0 * s.sign 3 * q.imK := by
  rw [quaternionAct_apply, mul_assoc]
  rfl

/-- The sign changes are automorphisms of the quaternions. -/
theorem quaternionAct_mul (s : Signs) (p q : ℍ[ℝ]) :
    quaternionAct s (p * q) = quaternionAct s p * quaternionAct s q := by
  have h0 := s.prod_sign
  obtain h1 | h1 := s.sign_eq 0 <;> obtain h2 | h2 := s.sign_eq 1 <;>
    obtain h3 | h3 := s.sign_eq 2 <;> obtain h4 | h4 := s.sign_eq 3 <;>
      simp only [h1, h2, h3, h4] at h0 <;> norm_num at h0 <;>
        ext <;> simp [re_quaternionAct, imI_quaternionAct, imJ_quaternionAct, imK_quaternionAct,
          h1, h2, h3, h4] <;> ring

/-- The group acts on the quaternions. -/
theorem mul_quaternionAct (s t : Signs) (q : ℍ[ℝ]) :
    quaternionAct (s * t) q = quaternionAct s (quaternionAct t q) := by
  ext <;> simp only [re_quaternionAct, imI_quaternionAct, imJ_quaternionAct, imK_quaternionAct,
    Signs.sign_mul] <;> ring

/-- The flat metric of the cone. -/
def coneFrame : MetricFrame 𝓘(ℝ, Coord 4) Cone 4 := IsFiniteQuotient.metricFrame isIsometry_cone

/-- The bundle of quaternion algebras over the cone, with its flat connection. -/
def coneBundle : QuaternionBundle coneFrame :=
  IsFiniteQuotient.quaternionBundle (F := .trivial coordFrame)
    (IsFiniteQuotient.isAction_trivial isIsometry_cone mul_quaternionAct)
    fun s _ => quaternionAct_mul s

/-- The round metric of the link. -/
def linkFrame : MetricFrame (𝓡 3) Link 3 := IsFiniteQuotient.metricFrame isIsometry_link

/-- The bundle of quaternion algebras over the link, with its flat connection. -/
def linkBundle : QuaternionBundle linkFrame :=
  IsFiniteQuotient.quaternionBundle (F := .trivial sphereFrame)
    (IsFiniteQuotient.isAction_trivial isIsometry_link mul_quaternionAct)
    fun s _ => quaternionAct_mul s

end WebFoams.Tetrahedral
