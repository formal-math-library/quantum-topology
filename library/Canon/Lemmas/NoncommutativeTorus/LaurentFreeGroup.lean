import Canon.Lemmas.NoncommutativeTorus.Laurent
import Canon.RingTheory.NoncommutativeTorus.Basic
import Mathlib.Tactic.FinCases

/-!
# The Laurent algebra and the quotient of the group algebra of a free group

The algebra `QuantumTorus k t` is the quotient of the group algebra of the free group on two
letters by the relation `l * m = t ^ 2 • (m * l)` between the letters. Over the complex numbers,
at `t = exp (π i θ)`, it is identified here with the Laurent algebra
`NoncommutativeTorus.LaurentAlgebra θ`, which has letters for the inverses and relations making
them inverses. The identification matches the generators, the vectors `e p q` and the invariant
subalgebras of the two algebras.

## Main results

* `NoncommutativeTorus.LaurentAlgebra.equivFreeGroupQuotient`: the isomorphism.
* `NoncommutativeTorus.LaurentAlgebra.equivFreeGroupQuotient_e`: it sends `e p q` to
  `QuantumTorus.rieffelGen t p q`.
* `NoncommutativeTorus.LaurentAlgebra.map_invariantSubalgebra_equivFreeGroupQuotient`: it
  carries the `Θ`-invariant subalgebra onto `QuantumTorus.invariantSubalgebra t`.
-/

namespace NoncommutativeTorus

namespace LaurentAlgebra

/-- In the quotient `QuantumTorus ℂ t` of the group algebra of the free group on two letters,
the classes of the two letters satisfy the relation of `l` and `m`. -/
theorem quantumTorus_l_mul_m (θ : ℂ) :
    (QuantumTorus.l (parameterUnit θ) : QuantumTorus ℂ (parameterUnit θ)) *
        QuantumTorus.m (parameterUnit θ) =
      commFactor θ • ((QuantumTorus.m (parameterUnit θ) : QuantumTorus ℂ (parameterUnit θ)) *
        QuantumTorus.l (parameterUnit θ)) := by
  rw [commFactor_eq_sq]
  simp only [QuantumTorus.l, QuantumTorus.m, QuantumTorus.unitOf, MonoidHom.coe_toHomUnits,
    MonoidHom.comp_apply, MonoidAlgebra.of_apply, ← map_mul, MonoidAlgebra.single_mul_single,
    mul_one]
  have hs := map_smul (RingQuot.mkAlgHom ℂ (QuantumTorus.rel ℂ (parameterUnit θ)))
    (parameter θ ^ 2) (MonoidAlgebra.single (FreeGroup.of 1 * FreeGroup.of 0) (1 : ℂ))
  rw [MonoidAlgebra.smul_single', mul_one] at hs
  exact (RingQuot.mkAlgHom_rel ℂ (s := QuantumTorus.rel ℂ (parameterUnit θ)) ⟨rfl, rfl⟩).trans hs

/-- The algebra map from the Laurent algebra to `QuantumTorus ℂ t` matching the generators. -/
noncomputable def toFreeGroupQuotient (θ : ℂ) :
    LaurentAlgebra θ →ₐ[ℂ] QuantumTorus ℂ (parameterUnit θ) :=
  lift θ (QuantumTorus.l (parameterUnit θ)) (QuantumTorus.m (parameterUnit θ))
    (quantumTorus_l_mul_m θ)

/-- The relation of `l` and `m` in the form used by `QuantumTorus.lift`. -/
theorem lUnit_mul_mUnit_commScalar (θ : ℂ) :
    ((lUnit θ * mUnit θ : (LaurentAlgebra θ)ˣ) : LaurentAlgebra θ) =
      ((QuantumTorus.commScalar (parameterUnit θ) : ℂˣ) : ℂ) •
        ((mUnit θ * lUnit θ : (LaurentAlgebra θ)ˣ) : LaurentAlgebra θ) := by
  rw [Units.val_mul, Units.val_mul, QuantumTorus.commScalar, Units.val_pow_eq_pow_val,
    coe_parameterUnit]
  exact l_mul_m θ

/-- The algebra map from `QuantumTorus ℂ t` to the Laurent algebra matching the generators. -/
noncomputable def ofFreeGroupQuotient (θ : ℂ) :
    QuantumTorus ℂ (parameterUnit θ) →ₐ[ℂ] LaurentAlgebra θ :=
  QuantumTorus.lift (parameterUnit θ) (lUnit θ) (mUnit θ) (lUnit_mul_mUnit_commScalar θ)

section

variable {k : Type*} [CommRing k] (t : kˣ) {A : Type*} [Ring A] [Algebra k A]

/-- `QuantumTorus.lift t u v` sends the class of a group element `g` to the image of `g` under
the group map that sends the two letters to `u` and `v`. -/
theorem quantumTorus_lift_unitOf (u v : Aˣ)
    (h : (u * v : A) = (QuantumTorus.commScalar t : k) • (v * u : A)) (g : FreeGroup (Fin 2)) :
    QuantumTorus.lift t u v h (QuantumTorus.unitOf t g) = FreeGroup.lift ![u, v] g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- `QuantumTorus.lift t u v` sends `l` to `u`. -/
theorem quantumTorus_lift_l (u v : Aˣ)
    (h : (u * v : A) = (QuantumTorus.commScalar t : k) • (v * u : A)) :
    QuantumTorus.lift t u v h (QuantumTorus.l t) = u := by
  rw [QuantumTorus.l, quantumTorus_lift_unitOf]
  simp

/-- `QuantumTorus.lift t u v` sends `m` to `v`. -/
theorem quantumTorus_lift_m (u v : Aˣ)
    (h : (u * v : A) = (QuantumTorus.commScalar t : k) • (v * u : A)) :
    QuantumTorus.lift t u v h (QuantumTorus.m t) = v := by
  rw [QuantumTorus.m, quantumTorus_lift_unitOf]
  simp

/-- Algebra maps out of `QuantumTorus k t` are determined by their values on `l` and `m`. -/
theorem quantumTorus_algHom_ext {f g : QuantumTorus k t →ₐ[k] A}
    (hl : f (QuantumTorus.l t) = g (QuantumTorus.l t))
    (hm : f (QuantumTorus.m t) = g (QuantumTorus.m t)) : f = g := by
  refine RingQuot.ringQuot_ext' k f g
    (MonoidAlgebra.algHom_ext' (FreeGroup.ext_hom _ _ fun i => ?_) (Subsingleton.elim _ _))
  fin_cases i
  · exact hl
  · exact hm

end

/-- The Laurent algebra is the quotient `QuantumTorus ℂ t` of the group algebra of the free group
on two letters: the isomorphism matches the generators `l` and `m` of the two algebras. -/
noncomputable def equivFreeGroupQuotient (θ : ℂ) :
    LaurentAlgebra θ ≃ₐ[ℂ] QuantumTorus ℂ (parameterUnit θ) :=
  AlgEquiv.ofAlgHom (toFreeGroupQuotient θ) (ofFreeGroupQuotient θ)
    (quantumTorus_algHom_ext _
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, ofFreeGroupQuotient, quantumTorus_lift_l,
          coe_lUnit, toFreeGroupQuotient, lift_l])
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, ofFreeGroupQuotient, quantumTorus_lift_m,
          coe_mUnit, toFreeGroupQuotient, lift_m]))
    (algHom_ext
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, toFreeGroupQuotient, lift_l, ofFreeGroupQuotient,
          quantumTorus_lift_l, coe_lUnit])
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, toFreeGroupQuotient, lift_m, ofFreeGroupQuotient,
          quantumTorus_lift_m, coe_mUnit]))

/-- The isomorphism with `QuantumTorus ℂ t` sends `l` to `l`. -/
@[simp]
theorem equivFreeGroupQuotient_l (θ : ℂ) :
    equivFreeGroupQuotient θ (l θ) = QuantumTorus.l (parameterUnit θ) :=
  lift_l _ _ _

/-- The isomorphism with `QuantumTorus ℂ t` sends `m` to `m`. -/
@[simp]
theorem equivFreeGroupQuotient_m (θ : ℂ) :
    equivFreeGroupQuotient θ (m θ) = QuantumTorus.m (parameterUnit θ) :=
  lift_m _ _ _

/-- The isomorphism with `QuantumTorus ℂ t` sends `e p q` to `QuantumTorus.rieffelGen t p q`. -/
theorem equivFreeGroupQuotient_e (θ : ℂ) (p q : ℤ) :
    equivFreeGroupQuotient θ (e θ p q) = QuantumTorus.rieffelGen (parameterUnit θ) p q := by
  have hl : Units.map
      (equivFreeGroupQuotient θ : LaurentAlgebra θ →* QuantumTorus ℂ (parameterUnit θ))
      (lUnit θ) = QuantumTorus.l (parameterUnit θ) := Units.ext (equivFreeGroupQuotient_l θ)
  have hm : Units.map
      (equivFreeGroupQuotient θ : LaurentAlgebra θ →* QuantumTorus ℂ (parameterUnit θ))
      (mUnit θ) = QuantumTorus.m (parameterUnit θ) := Units.ext (equivFreeGroupQuotient_m θ)
  rw [e, map_smul, QuantumTorus.rieffelGen, coe_parameterUnit_zpow, ← hl, ← hm, ← map_zpow,
    ← map_zpow, ← map_mul]
  rfl

/-- The isomorphism with `QuantumTorus ℂ t` intertwines the endomorphisms `Θ` of the two
algebras. -/
theorem equivFreeGroupQuotient_theta (θ : ℂ) (x : LaurentAlgebra θ) :
    equivFreeGroupQuotient θ (theta θ x) =
      QuantumTorus.theta (parameterUnit θ) (equivFreeGroupQuotient θ x) := by
  have hl : Units.map
      (equivFreeGroupQuotient θ : LaurentAlgebra θ →* QuantumTorus ℂ (parameterUnit θ))
      (lUnit θ) = QuantumTorus.l (parameterUnit θ) := Units.ext (equivFreeGroupQuotient_l θ)
  have hm : Units.map
      (equivFreeGroupQuotient θ : LaurentAlgebra θ →* QuantumTorus ℂ (parameterUnit θ))
      (mUnit θ) = QuantumTorus.m (parameterUnit θ) := Units.ext (equivFreeGroupQuotient_m θ)
  have h : (equivFreeGroupQuotient θ).toAlgHom.comp (theta θ) =
      (QuantumTorus.theta (parameterUnit θ)).comp (equivFreeGroupQuotient θ).toAlgHom := by
    apply algHom_ext
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        theta_l, equivFreeGroupQuotient_l, QuantumTorus.theta, quantumTorus_lift_l, ← hl]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        theta_m, equivFreeGroupQuotient_m, QuantumTorus.theta, quantumTorus_lift_m, ← hm]
      rfl
  exact congrArg (fun f => f x) h

/-- The isomorphism with `QuantumTorus ℂ t` carries the `Θ`-invariant subalgebra of the Laurent
algebra onto `QuantumTorus.invariantSubalgebra t`. -/
theorem map_invariantSubalgebra_equivFreeGroupQuotient (θ : ℂ) :
    (invariantSubalgebra θ).map (equivFreeGroupQuotient θ).toAlgHom =
      QuantumTorus.invariantSubalgebra (parameterUnit θ) := by
  ext y
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change QuantumTorus.theta (parameterUnit θ) (equivFreeGroupQuotient θ x) =
      equivFreeGroupQuotient θ x
    rw [← equivFreeGroupQuotient_theta, mem_invariantSubalgebra.mp hx]
  · intro hy
    have hy' : QuantumTorus.theta (parameterUnit θ) y = y := hy
    refine ⟨(equivFreeGroupQuotient θ).symm y, ?_, by simp⟩
    rw [mem_invariantSubalgebra]
    apply (equivFreeGroupQuotient θ).injective
    rw [equivFreeGroupQuotient_theta, AlgEquiv.apply_symm_apply, hy']

end LaurentAlgebra

end NoncommutativeTorus
