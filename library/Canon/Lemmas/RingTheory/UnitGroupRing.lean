/-
The coordinate ring of the group of units of a finite-dimensional algebra, with its points in
the ground field and in the dual numbers.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# The coordinate ring of the group of units of a finite-dimensional algebra

Let `M` be an algebra over a field `k` with a finite basis `bM`.  An element of `M` is a unit
exactly when the determinant of the left multiplication by it does not vanish.  This
determinant is a polynomial in the coordinates, the norm form, and the group of units of `M`
is the affine variety whose coordinate ring is the polynomial ring in the coordinates with
the norm form inverted.

## Main definitions and statements

* `OpenOrbit.normForm`, `OpenOrbit.isUnit_iff_eval_normForm_ne_zero`: the norm form.
* `OpenOrbit.UnitRing`: the coordinate ring, a formally smooth domain of finite type.
* `OpenOrbit.genericCoord`, `OpenOrbit.genericInvCoord`: the coordinates of the generic unit
  and of its inverse.
* `OpenOrbit.unitPoint`, `OpenOrbit.exists_unitPoint_eq`: the points of the coordinate ring
  in `k` are the units of `M`.
* `OpenOrbit.tangentPoint`: the point `1 + ε η` in the dual numbers, with inverse `1 - ε η`.
* `OpenOrbit.aeval_dualNumber`: the value of a polynomial at a point of the dual numbers.
-/

open MvPolynomial Matrix

namespace OpenOrbit

variable {k : Type*} [Field k] {M : Type*} [Ring M] [Algebra k M] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (bM : Module.Basis ι k M)

/-- The matrix, in the basis `bM`, of the left multiplication by the generic element
`∑ Xᵢ bᵢ` of the algebra `M`. -/
noncomputable def genericMulLeft : Matrix ι ι (MvPolynomial ι k) :=
  Matrix.of fun l j => ∑ i, C (bM.repr (bM i * bM j) l) * X i

omit [DecidableEq ι] in
/-- The coordinates of a product `u * bⱼ` in terms of the structure constants of `M`. -/
theorem repr_mul_basis (u : M) (j l : ι) :
    bM.repr (u * bM j) l = ∑ i, bM.repr (bM i * bM j) l * bM.repr u i := by
  conv_lhs => rw [← bM.sum_repr u, Finset.sum_mul]
  simp only [smul_mul_assoc, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq ι] in
/-- The generic matrix evaluated at a family `c` in a commutative algebra. -/
theorem genericMulLeft_map_aeval {S : Type*} [CommRing S] [Algebra k S] (c : ι → S) :
    (genericMulLeft bM).map (aeval c) =
      Matrix.of fun l j => ∑ i, algebraMap k S (bM.repr (bM i * bM j) l) * c i := by
  ext l j
  simp [genericMulLeft]

/-- Evaluated at the coordinates of `u`, the generic matrix is the matrix of the left
multiplication by `u`. -/
theorem genericMulLeft_map_eval (u : M) :
    (genericMulLeft bM).map (eval (bM.repr u)) =
      LinearMap.toMatrix bM bM (LinearMap.mulLeft k u) := by
  ext l j
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, repr_mul_basis]
  simp [genericMulLeft]

/-- The norm form of the algebra `M` in the basis `bM`: the determinant of the left
multiplication by the generic element. -/
noncomputable def normForm : MvPolynomial ι k := (genericMulLeft bM).det

/-- The norm form at the coordinates of `u` is the determinant of the left multiplication by
`u`. -/
theorem eval_normForm (u : M) :
    eval (bM.repr u) (normForm bM) = LinearMap.det (LinearMap.mulLeft k u) := by
  rw [normForm, RingHom.map_det, RingHom.mapMatrix_apply, genericMulLeft_map_eval,
    LinearMap.det_toMatrix]

/-- The norm form takes the value `1` at the unit of `M`. -/
theorem eval_normForm_one : eval (bM.repr 1) (normForm bM) = 1 := by
  rw [eval_normForm]
  have : LinearMap.mulLeft k (1 : M) = LinearMap.id := by ext; simp
  rw [this, LinearMap.det_id]

/-- An element of `M` is a unit exactly when the norm form does not vanish at it. -/
theorem isUnit_iff_eval_normForm_ne_zero (u : M) :
    IsUnit u ↔ eval (bM.repr u) (normForm bM) ≠ 0 := by
  rw [eval_normForm]
  constructor
  · rintro ⟨u, rfl⟩
    have h : LinearMap.mulLeft k (u : M) ∘ₗ LinearMap.mulLeft k ((u⁻¹ : Mˣ) : M) =
        LinearMap.id := by ext; simp
    have h2 := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h2
    exact left_ne_zero_of_mul_eq_one h2
  · intro h
    have : Module.Finite k M := Module.Finite.of_basis bM
    let f := LinearMap.equivOfDetNeZero (LinearMap.mulLeft k u) h
    obtain ⟨v, hv⟩ := f.surjective 1
    have huv : u * v = 1 := hv
    have hvu : v * u = 1 := by
      apply f.injective
      change u * (v * u) = u * 1
      rw [← mul_assoc, huv, one_mul, mul_one]
    exact ⟨⟨u, v, huv, hvu⟩, rfl⟩

/-- The norm form is not the zero polynomial. -/
theorem normForm_ne_zero : normForm bM ≠ 0 := by
  intro h
  have := eval_normForm_one bM
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The coordinate ring of the group of units of the algebra `M` with basis `bM`: the
polynomial ring in the coordinates with the norm form inverted. -/
abbrev UnitRing : Type _ := Localization.Away (normForm bM)

/-- The coordinate ring of the group of units is a domain. -/
instance : IsDomain (UnitRing bM) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (normForm_ne_zero bM))

/-- The coordinate ring of the group of units is formally smooth over the ground field. -/
instance : Algebra.FormallySmooth k (UnitRing bM) :=
  Algebra.FormallySmooth.comp k (MvPolynomial ι k) (UnitRing bM)

/-- The coordinates of the generic unit, as elements of the coordinate ring. -/
noncomputable def genericCoord (l : ι) : UnitRing bM :=
  algebraMap (MvPolynomial ι k) (UnitRing bM) (X l)

/-- The coordinates of the inverse of the generic unit, as elements of the coordinate ring. -/
noncomputable def genericInvCoord : ι → UnitRing bM :=
  ((genericMulLeft bM).map (algebraMap (MvPolynomial ι k) (UnitRing bM)))⁻¹ *ᵥ
    fun j => algebraMap k (UnitRing bM) (bM.repr 1 j)

/-- The coordinates of the generic inverse solve the linear system of a right inverse of the
generic unit. -/
theorem genericMulLeft_mulVec_genericInvCoord :
    (genericMulLeft bM).map (algebraMap (MvPolynomial ι k) (UnitRing bM)) *ᵥ
      genericInvCoord bM = fun j => algebraMap k (UnitRing bM) (bM.repr 1 j) := by
  rw [genericInvCoord, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv, Matrix.one_mulVec]
  have h : ((genericMulLeft bM).map (algebraMap (MvPolynomial ι k) (UnitRing bM))).det =
      algebraMap (MvPolynomial ι k) (UnitRing bM) (normForm bM) :=
    (RingHom.map_det (algebraMap (MvPolynomial ι k) (UnitRing bM))
      (genericMulLeft bM)).symm
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit (normForm bM)

/-- A point of the coordinate ring in a commutative algebra is determined by the images of
the coordinates. -/
theorem unitRing_algHom_ext {S : Type*} [CommRing S] [Algebra k S]
    {f g : UnitRing bM →ₐ[k] S}
    (h : ∀ l, f (genericCoord bM l) = g (genericCoord bM l)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (normForm bM))
  have : (f.comp (IsScalarTower.toAlgHom k (MvPolynomial ι k) (UnitRing bM))) =
      g.comp (IsScalarTower.toAlgHom k (MvPolynomial ι k) (UnitRing bM)) :=
    MvPolynomial.algHom_ext fun l => h l
  exact congrArg (fun φ : MvPolynomial ι k →ₐ[k] S => (φ : MvPolynomial ι k →+* S))
    this

/-- The restriction of a point of the coordinate ring to the polynomial ring is the evaluation
at the images of the coordinates. -/
theorem unitRing_algebraMap_apply {S : Type*} [CommRing S] [Algebra k S]
    (f : UnitRing bM →ₐ[k] S) (q : MvPolynomial ι k) :
    f (algebraMap (MvPolynomial ι k) (UnitRing bM) q) =
      aeval (fun l => f (genericCoord bM l)) q := by
  have : (f.comp (IsScalarTower.toAlgHom k (MvPolynomial ι k) (UnitRing bM))) =
      aeval (fun l => f (genericCoord bM l)) :=
    MvPolynomial.algHom_ext fun l => by simp [genericCoord]
  exact AlgHom.congr_fun this q

/-- The point of the coordinate ring with prescribed coordinates, at which the norm form is
invertible. -/
noncomputable def unitRingLift {S : Type*} [CommRing S] [Algebra k S] (c : ι → S)
    (hc : IsUnit (aeval c (normForm bM))) : UnitRing bM →ₐ[k] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (normForm bM)) (f := aeval c) (by
    rintro ⟨y, r, rfl⟩
    simpa using hc.pow r)

/-- The point with prescribed coordinates takes the generic coordinates to them. -/
@[simp]
theorem unitRingLift_genericCoord {S : Type*} [CommRing S] [Algebra k S] (c : ι → S)
    (hc : IsUnit (aeval c (normForm bM))) (l : ι) :
    unitRingLift bM c hc (genericCoord bM l) = c l := by
  simp [unitRingLift, genericCoord]

/-- The images of the coordinates of the generic inverse under a point of the coordinate ring
solve the linear system of a right inverse. -/
theorem sum_mul_genericInvCoord {S : Type*} [CommRing S] [Algebra k S]
    (f : UnitRing bM →ₐ[k] S) (l : ι) :
    ∑ j, (∑ i, algebraMap k S (bM.repr (bM i * bM j) l) * f (genericCoord bM i)) *
      f (genericInvCoord bM j) = algebraMap k S (bM.repr 1 l) := by
  have h := congrArg f (congrFun (genericMulLeft_mulVec_genericInvCoord bM) l)
  rw [AlgHom.commutes] at h
  rw [← h, ← AlgHom.coe_toRingHom, RingHom.map_mulVec]
  have hmap : ((genericMulLeft bM).map
      (algebraMap (MvPolynomial ι k) (UnitRing bM))).map (f : UnitRing bM →+* S) =
      (genericMulLeft bM).map (aeval fun l => f (genericCoord bM l)) := by
    ext a b
    simp only [Matrix.map_apply]
    exact unitRing_algebraMap_apply bM f _
  rw [hmap, genericMulLeft_map_aeval]
  simp [Matrix.mulVec, dotProduct]

/-- The element of `M` whose coordinates are the values of a point at the generic
coordinates. -/
noncomputable def pointUnit (h : UnitRing bM →ₐ[k] k) : M :=
  bM.equivFun.symm fun l => h (genericCoord bM l)

/-- The coordinates of the element of `M` given by a point. -/
@[simp]
theorem repr_pointUnit (h : UnitRing bM →ₐ[k] k) (l : ι) :
    bM.repr (pointUnit bM h) l = h (genericCoord bM l) := by
  have := congrFun (bM.equivFun.apply_symm_apply fun l => h (genericCoord bM l)) l
  rwa [Module.Basis.equivFun_apply] at this

/-- The element of `M` whose coordinates are the values of a point at the coordinates of the
generic inverse. -/
noncomputable def pointInv (h : UnitRing bM →ₐ[k] k) : M :=
  bM.equivFun.symm fun l => h (genericInvCoord bM l)

/-- The coordinates of the element of `M` given by a point and the generic inverse. -/
@[simp]
theorem repr_pointInv (h : UnitRing bM →ₐ[k] k) (l : ι) :
    bM.repr (pointInv bM h) l = h (genericInvCoord bM l) := by
  have := congrFun (bM.equivFun.apply_symm_apply fun l => h (genericInvCoord bM l)) l
  rwa [Module.Basis.equivFun_apply] at this

/-- The two elements of `M` given by a point are inverse to each other. -/
theorem pointUnit_mul_pointInv (h : UnitRing bM →ₐ[k] k) :
    pointUnit bM h * pointInv bM h = 1 := by
  apply bM.repr.injective
  ext l
  have h1 := sum_mul_genericInvCoord bM h l
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [← LinearMap.mulLeft_apply (R := k), ← LinearMap.toMatrix_mulVec_repr bM bM,
    ← genericMulLeft_map_eval, ← h1]
  simp [Matrix.mulVec, dotProduct, genericMulLeft]

/-- The element of `M` given by a point of the coordinate ring is a unit. -/
theorem isUnit_pointUnit (h : UnitRing bM →ₐ[k] k) : IsUnit (pointUnit bM h) := by
  rw [isUnit_iff_eval_normForm_ne_zero bM]
  have h1 : eval (bM.repr (pointUnit bM h)) (normForm bM) =
      h (algebraMap (MvPolynomial ι k) (UnitRing bM) (normForm bM)) := by
    rw [unitRing_algebraMap_apply, aeval_eq_eval]
    exact congrArg (fun c => eval c (normForm bM)) (funext (repr_pointUnit bM h))
  rw [h1]
  exact ((IsLocalization.Away.algebraMap_isUnit (normForm bM)).map h).ne_zero

/-- The point of the coordinate ring given by a unit of `M`. -/
noncomputable def unitPoint (u : Mˣ) : UnitRing bM →ₐ[k] k :=
  unitRingLift bM (fun l => bM.repr (u : M) l) (by
    rw [isUnit_iff_ne_zero]
    have := (isUnit_iff_eval_normForm_ne_zero bM (u : M)).mp u.isUnit
    simpa [aeval_eq_eval] using this)

/-- The point of a unit `u` takes the generic coordinates to the coordinates of `u`. -/
@[simp]
theorem unitPoint_genericCoord (u : Mˣ) (l : ι) :
    unitPoint bM u (genericCoord bM l) = bM.repr (u : M) l := by
  simp [unitPoint]

/-- The element of `M` given by the point of a unit `u` is `u`. -/
theorem pointUnit_unitPoint (u : Mˣ) : pointUnit bM (unitPoint bM u) = u := by
  apply bM.repr.injective
  ext l
  simp

/-- The point of a unit `u` takes the coordinates of the generic inverse to the coordinates
of `u⁻¹`. -/
@[simp]
theorem unitPoint_genericInvCoord (u : Mˣ) (l : ι) :
    unitPoint bM u (genericInvCoord bM l) = bM.repr ((u⁻¹ : Mˣ) : M) l := by
  have h := pointUnit_mul_pointInv bM (unitPoint bM u)
  rw [pointUnit_unitPoint] at h
  have h2 : pointInv bM (unitPoint bM u) = ((u⁻¹ : Mˣ) : M) :=
    Units.eq_inv_of_mul_eq_one_left h
  rw [← repr_pointInv, h2]

/-- Every point of the coordinate ring is the point of a unit. -/
theorem exists_unitPoint_eq (h : UnitRing bM →ₐ[k] k) : ∃ u : Mˣ, unitPoint bM u = h := by
  refine ⟨(isUnit_pointUnit bM h).unit, unitRing_algHom_ext bM fun l => ?_⟩
  simp

/-! ### Evaluation of polynomials at dual numbers -/

/-- The value of a polynomial at a point of the dual numbers:
`q (x + ε v) = q x + ε ∑ᵢ vᵢ ∂ᵢq x`. -/
theorem aeval_dualNumber {σ : Type*} [Fintype σ] (x v : σ → k) (q : MvPolynomial σ k) :
    aeval (fun i => (TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (v i) : DualNumber k)) q =
      TrivSqZeroExt.inl (eval x q) + TrivSqZeroExt.inr (∑ i, v i * eval x (pderiv i q)) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a =>
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    apply TrivSqZeroExt.ext <;> simp [mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, hp, aeval_X]
    apply TrivSqZeroExt.ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Derivation.leibniz, pderiv_X, map_add, map_mul, eval_X]
      simp only [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ i, v i * (eval x p * eval x (Pi.single (M := fun _ => MvPolynomial σ k) i 1 j))
          = eval x p * v j := by
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hij
          simp [hij.symm]
        · simp
      have h2 : ∑ i, v i * (x j * eval x (pderiv i p)) =
          (∑ i, v i * eval x (pderiv i p)) * x j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2]

/-! ### Points of the unit group in the dual numbers -/

omit [DecidableEq ι] in
/-- The coordinates of a product `u * w` in terms of those of `w` and of the `u * bⱼ`. -/
theorem sum_repr_mul_repr_mul_basis (u w : M) (l : ι) :
    ∑ j, bM.repr w j * bM.repr (u * bM j) l = bM.repr (u * w) l := by
  conv_rhs => rw [← bM.sum_repr w, Finset.mul_sum]
  simp only [mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The coordinates of `1 + ε η` in the dual numbers. -/
noncomputable def tangentCoord (η : M) (l : ι) : DualNumber k :=
  TrivSqZeroExt.inl (bM.repr 1 l) + TrivSqZeroExt.inr (bM.repr η l)

/-- The norm form is invertible at `1 + ε η`. -/
theorem isUnit_aeval_tangentCoord (η : M) :
    IsUnit (aeval (tangentCoord bM η) (normForm bM)) := by
  have h : aeval (tangentCoord bM η) (normForm bM) = _ :=
    aeval_dualNumber (fun l => bM.repr 1 l) (fun l => bM.repr η l) (normForm bM)
  rw [h, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp [eval_normForm_one]

/-- The point `1 + ε η` of the unit group in the dual numbers, for `η` in `M`. -/
noncomputable def tangentPoint (η : M) : UnitRing bM →ₐ[k] DualNumber k :=
  unitRingLift bM (tangentCoord bM η) (isUnit_aeval_tangentCoord bM η)

/-- The point `1 + ε η` takes the generic coordinates to the coordinates of `1 + ε η`. -/
@[simp]
theorem tangentPoint_genericCoord (η : M) (l : ι) :
    tangentPoint bM η (genericCoord bM l) =
      TrivSqZeroExt.inl (bM.repr 1 l) + TrivSqZeroExt.inr (bM.repr η l) := by
  simp [tangentPoint, tangentCoord]

/-- The point `1 + ε η` lies over the point of the unit `1`. -/
theorem fstHom_comp_tangentPoint (η : M) :
    (TrivSqZeroExt.fstHom k k k).comp (tangentPoint bM η) = unitPoint bM 1 :=
  unitRing_algHom_ext bM fun l => by simp

/-- The inverse of `1 + ε η` is `1 - ε η`. -/
theorem tangentPoint_genericInvCoord (η : M) (l : ι) :
    tangentPoint bM η (genericInvCoord bM l) =
      TrivSqZeroExt.inl (bM.repr 1 l) - TrivSqZeroExt.inr (bM.repr η l) := by
  classical
  set W : ι → DualNumber k := fun j => tangentPoint bM η (genericInvCoord bM j) with hW
  have key : ∀ l, ∑ j, (TrivSqZeroExt.inl (bM.repr (bM j) l) +
      TrivSqZeroExt.inr (bM.repr (η * bM j) l) : DualNumber k) * W j =
      TrivSqZeroExt.inl (bM.repr 1 l) := by
    intro l
    have h := sum_mul_genericInvCoord bM (tangentPoint bM η) l
    rw [TrivSqZeroExt.algebraMap_eq_inl] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have e1 := repr_mul_basis bM 1 j l
    have e2 := repr_mul_basis bM η j l
    rw [one_mul] at e1
    rw [e1, e2]
    apply TrivSqZeroExt.ext <;>
      simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
  have hsingle : ∀ (l : ι) (c : ι → k), ∑ j, bM.repr (bM j) l * c j = c l := by
    intro l c
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hjl
      simp [hjl]
    · simp
  have hfst : ∀ l, (W l).fst = bM.repr 1 l := by
    intro l
    have h := congrArg TrivSqZeroExt.fst (key l)
    simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at h
    rw [hsingle] at h
    exact h
  have hsnd : ∀ l, (W l).snd = -bM.repr η l := by
    intro l
    have h := congrArg TrivSqZeroExt.snd (key l)
    simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Finset.sum_add_distrib, hfst] at h
    have h3 : ∑ x, bM.repr (η * bM x) l * bM.repr 1 x = bM.repr η l := by
      have h4 := sum_repr_mul_repr_mul_basis bM η 1 l
      rw [mul_one] at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h3, hsingle] at h
    exact eq_neg_of_add_eq_zero_left h
  apply TrivSqZeroExt.ext
  · simpa using hfst l
  · simpa using hsnd l

end OpenOrbit
