import Canon.Lemmas.NoncommutativeTorus.RotationNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.Real.Irrational

/-!
# The universal property of the rotation algebra

Let `θ` be real and `z = exp (π i θ)`.  The rotation algebra `regularRotationAlgebra θ` is the norm
closure of the algebra of Rieffel's operators on `ℓ²(ℤ × ℤ)`; its generators
`l = regularUnitary θ 1 0` and `m = regularUnitary θ 0 1` are unitary with `l * m = z ^ 2 • (m * l)`.
This file proves that it is the universal C*-algebra on two such unitaries: for unitary
operators `U`, `V` of a Hilbert space with `U * V = z ^ 2 • (V * U)`,

* the representation of the Laurent algebra that sends `l` to `U` and `m` to `V` is dominated in
  norm by the regular representation (`norm_unitaryRep_le`), so the norm of the rotation algebra
  restricts on the Laurent algebra to the largest C*-seminorm;
* there is exactly one star algebra map from the rotation algebra to the operators of the Hilbert
  space that sends `l` to `U` and `m` to `V` (`regularRotationAlgebra.existsUnique_starAlgHom`).

For irrational `θ` the Laurent algebra has no representation on a finite dimensional space other
than zero (`NoncommutativeTorus.LaurentAlgebra.subsingleton_of_irrational`).

## Main definitions

* `NoncommutativeTorus.LaurentAlgebra.unitaryRep`: the representation of the Laurent algebra
  attached to `U`, `V`.
* `NoncommutativeTorus.LaurentAlgebra.toRotation`: the Laurent algebra inside the rotation
  algebra.
* `regularRotationAlgebra.lift`: the star algebra map out of the rotation algebra attached to `U`, `V`.
-/

namespace NoncommutativeTorus

namespace LaurentAlgebra

open scoped lp
open RotationAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The representation of the Laurent algebra at a real `θ` on a Hilbert space attached to two
unitary operators `U`, `V` with `U * V = z ^ 2 • (V * U)`, `z = exp (π i θ)`: the algebra map that
sends `l` to `U` and `m` to `V`. -/
noncomputable def unitaryRep (θ : ℝ) (U V : unitary (H →L[ℂ] H))
    (h : (U : H →L[ℂ] H) * V =
      ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U)) :
    LaurentAlgebra (θ : ℂ) →ₐ[ℂ] (H →L[ℂ] H) :=
  lift (θ : ℂ) (Unitary.toUnits U) (Unitary.toUnits V) (by
    rw [commFactor, ← coe_circle_exp]
    exact h)

variable {θ : ℝ} {U V : unitary (H →L[ℂ] H)}
  (h : (U : H →L[ℂ] H) * V =
    ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U))

/-- The representation attached to `U`, `V` sends `l` to `U`. -/
theorem unitaryRep_l : unitaryRep θ U V h (l θ) = U :=
  lift_l _ _ _

/-- The representation attached to `U`, `V` sends `m` to `V`. -/
theorem unitaryRep_m : unitaryRep θ U V h (m θ) = V :=
  lift_m _ _ _

/-- The representation attached to `U`, `V` sends the class of an element of the free group to a
unitary operator: the image of the element under the group map that sends the two letters to
`U` and `V`. -/
theorem unitaryRep_unitOf (g : FreeGroup (Fin 2)) :
    unitaryRep θ U V h (unitOf θ g) = (FreeGroup.lift ![U, V] g : unitary (H →L[ℂ] H)) := by
  have hg : FreeGroup.lift ![Unitary.toUnits U, Unitary.toUnits V] =
      (Unitary.toUnits (R := H →L[ℂ] H)).comp (FreeGroup.lift ![U, V]) := by
    ext i
    fin_cases i <;> simp
  rw [unitaryRep, lift_unitOf, hg]
  rfl

/-- The representation attached to `U`, `V` sends `e p q` to `t ^ (-(p * q)) • (U ^ p * V ^ q)`. -/
theorem unitaryRep_e (p q : ℤ) :
    unitaryRep θ U V h (e θ p q) =
      parameter θ ^ (-(p * q)) • ((U ^ p * V ^ q : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  have hu : lUnit (θ : ℂ) ^ p * mUnit (θ : ℂ) ^ q =
      unitOf θ (FreeGroup.of 0 ^ p * FreeGroup.of 1 ^ q) := by
    rw [map_mul, map_zpow, map_zpow]
    rfl
  rw [e, map_smul, hu, unitaryRep_unitOf, map_mul, map_zpow, map_zpow]
  simp

/-- The operators of the vectors `e p q` in the representation attached to `U`, `V` preserve the
norm. -/
theorem norm_unitaryRep_e_apply (p q : ℤ) (v : H) : ‖unitaryRep θ U V h (e θ p q) v‖ = ‖v‖ := by
  rw [unitaryRep_e, _root_.smul_apply, norm_smul, norm_zpow, norm_parameter_ofReal, one_zpow,
    one_mul, Unitary.norm_map]

/-- The operators of the vectors `e p q` in the representation attached to `U`, `V` multiply by
Rieffel's rule. -/
theorem unitaryRep_e_mul_unitaryRep_e (a b : ℤ × ℤ) :
    unitaryRep θ U V h (e θ a.1 a.2) * unitaryRep θ U V h (e θ b.1 b.2) =
      ((Circle.exp (Real.pi * θ) ^ (a.1 * b.2 - a.2 * b.1) : Circle) : ℂ) •
        unitaryRep θ U V h (e θ (a + b).1 (a + b).2) := by
  rw [← map_mul, e_mul_e, map_smul, Circle.coe_zpow, coe_circle_exp]
  rfl

/-- The regular representation dominates the representation attached to any two unitary operators
`U`, `V` of a Hilbert space with `U * V = z ^ 2 • (V * U)`: the norm of the rotation algebra is
the largest C*-seminorm of the Laurent algebra. -/
theorem norm_unitaryRep_le (x : LaurentAlgebra (θ : ℂ)) :
    ‖unitaryRep θ U V h x‖ ≤ ‖regularRep θ x‖ := by
  have hx : x = ∑ a ∈ ((basis (θ : ℂ)).repr x).support,
      (basis (θ : ℂ)).repr x a • e (θ : ℂ) a.1 a.2 := by
    conv_lhs => rw [← (basis (θ : ℂ)).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun a _ => by rw [basis_apply]
  rw [hx, map_sum, map_sum]
  simp_rw [map_smul, regularRep_e]
  exact norm_sum_smul_le_norm_sum_smul_regularUnitary θ
    (W := fun a => unitaryRep θ U V h (e θ a.1 a.2))
    (fun a v => norm_unitaryRep_e_apply h a.1 a.2 v)
    (fun a b => unitaryRep_e_mul_unitaryRep_e h a b) _

/-- The adjoint of the operator of `e p q` in the representation attached to `U`, `V` is the
operator of `e (-p) (-q)`. -/
theorem star_unitaryRep_e (p q : ℤ) :
    star (unitaryRep θ U V h (e θ p q)) = unitaryRep θ U V h (e θ (-p) (-q)) := by
  have h1 : star (unitaryRep θ U V h (e θ p q)) * unitaryRep θ U V h (e θ p q) = 1 := by
    rw [unitaryRep_e, star_smul, smul_mul_smul_comm, ← Unitary.coe_star, ← Submonoid.coe_mul,
      Unitary.star_mul_self, OneMemClass.coe_one, RCLike.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_zpow,
      norm_parameter_ofReal]
    simp
  have h2 : unitaryRep θ U V h (e θ p q) * unitaryRep θ U V h (e θ (-p) (-q)) = 1 := by
    rw [← map_mul, e_mul_e_neg, map_one]
  calc star (unitaryRep θ U V h (e θ p q))
      = star (unitaryRep θ U V h (e θ p q)) *
          (unitaryRep θ U V h (e θ p q) * unitaryRep θ U V h (e θ (-p) (-q))) := by
        rw [h2, mul_one]
    _ = unitaryRep θ U V h (e θ (-p) (-q)) := by rw [← mul_assoc, h1, one_mul]

/-- The adjoints of the operators of an element of the Laurent algebra in the regular
representation and in the representation attached to `U`, `V` are the operators of one and the
same element. -/
theorem exists_regularRep_eq_star_and_unitaryRep_eq_star (x : LaurentAlgebra (θ : ℂ)) :
    ∃ y, regularRep θ y = star (regularRep θ x) ∧
      unitaryRep θ U V h y = star (unitaryRep θ U V h x) := by
  have hx : x ∈ Submodule.span ℂ (Set.range fun a : ℤ × ℤ => e (θ : ℂ) a.1 a.2) := by
    rw [span_e]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact ⟨e θ (-a.1) (-a.2), by rw [regularRep_e, regularRep_e, regularUnitary_star],
      (star_unitaryRep_e h a.1 a.2).symm⟩
  | zero => exact ⟨0, by rw [map_zero, star_zero], by rw [map_zero, star_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨y', hy1, hy2⟩ := hy
    obtain ⟨z', hz1, hz2⟩ := hz
    exact ⟨y' + z', by rw [map_add, map_add, star_add, hy1, hz1],
      by rw [map_add, map_add, star_add, hy2, hz2]⟩
  | smul c y _ hy =>
    obtain ⟨y', hy1, hy2⟩ := hy
    exact ⟨star c • y', by rw [map_smul, map_smul, star_smul, hy1],
      by rw [map_smul, map_smul, star_smul, hy2]⟩

/-- For irrational `θ` the Laurent algebra has no finite dimensional representation other than
zero: an algebra map from it to the endomorphisms of a finite dimensional complex vector space
exists only if the space is zero. -/
theorem subsingleton_of_irrational {θ : ℝ} (hθ : Irrational θ) {E : Type*} [AddCommGroup E]
    [Module ℂ E] [FiniteDimensional ℂ E] (f : LaurentAlgebra (θ : ℂ) →ₐ[ℂ] Module.End ℂ E) :
    Subsingleton E := by
  have hl : LinearMap.det (f (l θ)) ≠ 0 := by
    have h := congrArg LinearMap.det (congrArg f (l_mul_lInv (θ : ℂ)))
    rw [map_mul, map_mul, map_one, map_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hm : LinearMap.det (f (m θ)) ≠ 0 := by
    have h := congrArg LinearMap.det (congrArg f (m_mul_mInv (θ : ℂ)))
    rw [map_mul, map_mul, map_one, map_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hdet := congrArg LinearMap.det (congrArg f (l_mul_m (θ : ℂ)))
  rw [map_mul, map_smul, map_mul, LinearMap.det_smul, map_mul, map_mul,
    mul_comm (LinearMap.det (f (m θ)))] at hdet
  have hc : commFactor (θ : ℂ) ^ Module.finrank ℂ E = 1 :=
    (mul_right_cancel₀ (mul_ne_zero hl hm) (by rw [one_mul]; exact hdet)).symm
  rw [commFactor_eq_exp, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hc
  obtain ⟨k, hk⟩ := hc
  have hk' : (Module.finrank ℂ E : ℝ) * θ = k := by
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : ((Module.finrank ℂ E : ℝ) * θ : ℂ) = (k : ℝ) := by
      apply mul_right_cancel₀ h2
      push_cast
      linear_combination hk
    exact_mod_cast h3
  by_contra hE
  have hn : Module.finrank ℂ E ≠ 0 := fun h0 => hE (Module.finrank_zero_iff.1 h0)
  refine (irrational_iff_ne_rational θ).1 hθ k (Module.finrank ℂ E) (by exact_mod_cast hn) ?_
  rw [eq_div_iff (by exact_mod_cast hn), mul_comm]
  exact_mod_cast hk'

/-- The Laurent algebra at a real `θ` inside the rotation algebra `A_θ`: the regular
representation with the rotation algebra as its codomain. -/
noncomputable def toRotation (θ : ℝ) : LaurentAlgebra (θ : ℂ) →ₐ[ℂ] regularRotationAlgebra θ where
  toFun x := ⟨regularRep θ x, regularRep_mem_regularRotationAlgebra θ x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  commutes' c := Subtype.ext (AlgHom.commutes _ c)

/-- The operator of the image in the rotation algebra of an element of the Laurent algebra is
its operator in the regular representation. -/
@[simp]
theorem coe_toRotation (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) :
    (toRotation θ x : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = regularRep θ x :=
  rfl

/-- The Laurent algebra is dense in the rotation algebra. -/
theorem denseRange_toRotation (θ : ℝ) : DenseRange (toRotation θ) := by
  have hind : Topology.IsInducing
      (Subtype.val : regularRotationAlgebra θ → ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) := ⟨rfl⟩
  refine hind.dense_iff.2 fun y => ?_
  have hy : (y : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) ∈ closure (Set.range (regularRep θ)) := by
    rw [closure_range_regularRep]
    exact y.2
  refine closure_mono ?_ hy
  rintro _ ⟨x, rfl⟩
  exact ⟨toRotation θ x, Set.mem_range_self x, rfl⟩

end LaurentAlgebra

end NoncommutativeTorus

namespace regularRotationAlgebra

open scoped lp
open RotationAlgebra NoncommutativeTorus NoncommutativeTorus.LaurentAlgebra

/-- The rotation algebra is norm closed in the operators of `ℓ²(ℤ × ℤ)`. -/
theorem isClosed (θ : ℝ) :
    IsClosed ((regularRotationAlgebra θ : StarSubalgebra ℂ (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) :
      Set (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- The generator `l` of the rotation algebra `A_θ`: Rieffel's operator of `(1, 0)`. -/
noncomputable def l (θ : ℝ) : regularRotationAlgebra θ :=
  toRotation θ (LaurentAlgebra.l θ)

/-- The generator `m` of the rotation algebra `A_θ`: Rieffel's operator of `(0, 1)`. -/
noncomputable def m (θ : ℝ) : regularRotationAlgebra θ :=
  toRotation θ (LaurentAlgebra.m θ)

/-- The generator `l` of the rotation algebra is Rieffel's operator of `(1, 0)`. -/
theorem coe_l (θ : ℝ) : (l θ : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = regularUnitary θ 1 0 := by
  rw [l, coe_toRotation, ← e_one_zero, regularRep_e]

/-- The generator `m` of the rotation algebra is Rieffel's operator of `(0, 1)`. -/
theorem coe_m (θ : ℝ) : (m θ : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = regularUnitary θ 0 1 := by
  rw [m, coe_toRotation, ← e_zero_one, regularRep_e]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {θ : ℝ} {U V : unitary (H →L[ℂ] H)}
  (h : (U : H →L[ℂ] H) * V =
    ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U))

/-- The continuous linear map out of the rotation algebra that extends the representation of the
Laurent algebra attached to `U`, `V`. -/
noncomputable def liftCLM (θ : ℝ) (U V : unitary (H →L[ℂ] H))
    (h : (U : H →L[ℂ] H) * V =
      ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U)) :
    regularRotationAlgebra θ →L[ℂ] (H →L[ℂ] H) :=
  (unitaryRep θ U V h).toLinearMap.extendOfNorm (toRotation θ).toLinearMap

/-- The bound that makes the extension possible. -/
theorem norm_unitaryRep_le_norm_toRotation (x : LaurentAlgebra (θ : ℂ)) :
    ‖(unitaryRep θ U V h).toLinearMap x‖ ≤ 1 * ‖(toRotation θ).toLinearMap x‖ := by
  rw [one_mul]
  exact norm_unitaryRep_le h x

/-- The extension restricts on the Laurent algebra to the representation attached to `U`, `V`. -/
theorem liftCLM_toRotation (x : LaurentAlgebra (θ : ℂ)) :
    liftCLM θ U V h (toRotation θ x) = unitaryRep θ U V h x :=
  LinearMap.extendOfNorm_eq (denseRange_toRotation θ)
    ⟨1, norm_unitaryRep_le_norm_toRotation h⟩ x

/-- The extension is multiplicative. -/
theorem liftCLM_mul (x y : regularRotationAlgebra θ) :
    liftCLM θ U V h (x * y) = liftCLM θ U V h x * liftCLM θ U V h y := by
  refine (denseRange_toRotation θ).induction_on₂ ?_ (fun x y => ?_) x y
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← map_mul, liftCLM_toRotation, liftCLM_toRotation, liftCLM_toRotation, map_mul]

/-- The adjoint in the rotation algebra of the image of an element of the Laurent algebra. -/
theorem star_toRotation {x y : LaurentAlgebra (θ : ℂ)}
    (hxy : regularRep θ y = star (regularRep θ x)) :
    star (toRotation θ x) = toRotation θ y :=
  Subtype.ext hxy.symm

/-- The extension commutes with adjoints. -/
theorem liftCLM_star (x : regularRotationAlgebra θ) :
    liftCLM θ U V h (star x) = star (liftCLM θ U V h x) := by
  refine (denseRange_toRotation θ).induction_on x ?_ fun x => ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · obtain ⟨y, hy1, hy2⟩ := exists_regularRep_eq_star_and_unitaryRep_eq_star h x
    rw [star_toRotation hy1, liftCLM_toRotation, liftCLM_toRotation, hy2]

/-- The star algebra map out of the rotation algebra `A_θ` attached to two unitary operators
`U`, `V` of a Hilbert space with `U * V = z ^ 2 • (V * U)`, `z = exp (π i θ)`: it sends the
generators `l`, `m` to `U`, `V`. -/
noncomputable def lift (θ : ℝ) (U V : unitary (H →L[ℂ] H))
    (h : (U : H →L[ℂ] H) * V =
      ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U)) :
    regularRotationAlgebra θ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := liftCLM θ U V h
  map_one' := by
    rw [← map_one (toRotation θ), liftCLM_toRotation, map_one]
  map_mul' := liftCLM_mul h
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [← AlgHom.commutes (toRotation θ) c, liftCLM_toRotation, AlgHom.commutes]
  map_star' := liftCLM_star h

/-- The star algebra map attached to `U`, `V` restricts on the Laurent algebra to the
representation attached to `U`, `V`. -/
theorem lift_toRotation (x : LaurentAlgebra (θ : ℂ)) :
    lift θ U V h (toRotation θ x) = unitaryRep θ U V h x :=
  liftCLM_toRotation h x

/-- The star algebra map attached to `U`, `V` sends `l` to `U`. -/
theorem lift_l : lift θ U V h (l θ) = U := by
  rw [l, lift_toRotation, unitaryRep_l]

/-- The star algebra map attached to `U`, `V` sends `m` to `V`. -/
theorem lift_m : lift θ U V h (m θ) = V := by
  rw [m, lift_toRotation, unitaryRep_m]

/-- The star algebra map attached to `U`, `V` does not increase the norm. -/
theorem norm_lift_apply_le (x : regularRotationAlgebra θ) : ‖lift θ U V h x‖ ≤ ‖x‖ := by
  have hx := LinearMap.norm_extendOfNorm_apply_le (denseRange_toRotation θ) 1
    (norm_unitaryRep_le_norm_toRotation h) x
  rwa [one_mul] at hx

/-- Star algebra maps from the rotation algebra to the operators of a Hilbert space are
determined by their values on the generators `l` and `m`. -/
theorem starAlgHom_ext {φ ψ : regularRotationAlgebra θ →⋆ₐ[ℂ] (H →L[ℂ] H)} (hl : φ (l θ) = ψ (l θ))
    (hm : φ (m θ) = ψ (m θ)) : φ = ψ := by
  have := isClosed θ
  have hcont : ∀ χ : regularRotationAlgebra θ →⋆ₐ[ℂ] (H →L[ℂ] H), Continuous χ := fun χ =>
    AddMonoidHomClass.continuous_of_bound χ 1 fun x => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le χ x
  have hcomp : (φ : regularRotationAlgebra θ →ₐ[ℂ] (H →L[ℂ] H)).comp (toRotation θ) =
      (ψ : regularRotationAlgebra θ →ₐ[ℂ] (H →L[ℂ] H)).comp (toRotation θ) :=
    algHom_ext hl hm
  have hfun : (φ : regularRotationAlgebra θ → (H →L[ℂ] H)) = ψ :=
    (denseRange_toRotation θ).equalizer (hcont φ) (hcont ψ)
      (funext fun x => DFunLike.congr_fun hcomp x)
  exact DFunLike.coe_injective hfun

include h in
/-- The universal property of the rotation algebra `A_θ`: for unitary operators `U`, `V` of a
Hilbert space with `U * V = z ^ 2 • (V * U)`, `z = exp (π i θ)`, there is exactly one star
algebra map from `A_θ` to the operators of the Hilbert space that sends the generators `l`, `m`
to `U`, `V`. -/
theorem existsUnique_starAlgHom :
    ∃! φ : regularRotationAlgebra θ →⋆ₐ[ℂ] (H →L[ℂ] H), φ (l θ) = U ∧ φ (m θ) = V :=
  ⟨lift θ U V h, ⟨lift_l h, lift_m h⟩, fun _ hφ =>
    starAlgHom_ext (hφ.1.trans (lift_l h).symm) (hφ.2.trans (lift_m h).symm)⟩

end regularRotationAlgebra
