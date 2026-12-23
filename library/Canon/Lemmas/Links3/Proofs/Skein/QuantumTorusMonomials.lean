import Canon.Lemmas.NoncommutativeTorus.LaurentFreeGroup
import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus

/-!
# Normalised monomials of the quantum torus

The first construction presents the quantum torus by two invertible generators and the relation
`l * m = t ^ 2 • (m * l)`, the second builds it as a skew monoid algebra with the basis
`M ^ a * L ^ b`.  The homomorphism that matches the generators is an isomorphism, and it matches
the normalised monomials `t ^ (-(p * q)) • (l ^ p * m ^ q)`.

## Main results

* `Published3.Links.QuantumTorusMonomials.quantumTorusEquiv`: the isomorphism.
* `Published3.Links.QuantumTorusMonomials.quantumTorusEquiv_rieffelGen`: the monomials agree.
-/

open NoncommutativeTorus.LaurentAlgebra

noncomputable section

namespace Published3.Links.QuantumTorusMonomials

variable {k : Type*} [CommRing k] (t : kˣ)

/-- In a group, powers of elements which commute up to a central factor commute up to a power of
that factor. -/
theorem zpow_mul_zpow_of_central {G : Type*} [Group G] {l m z : G} (hz : ∀ g, Commute z g)
    (h : l * m = z * m * l) (b c : ℤ) : l ^ b * m ^ c = z ^ (b * c) * (m ^ c * l ^ b) := by
  have h1 : l * m ^ c = z ^ c * m ^ c * l := by
    rw [← (hz m).mul_zpow]
    exact SemiconjBy.zpow_right h c
  have h2 : SemiconjBy (m ^ c)⁻¹ l (z ^ c * l) := by
    rw [SemiconjBy, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq, h1,
      ((hz (m ^ c)).zpow_left c).eq]
  have h3 := (h2.zpow_right b).eq
  rw [((hz l).zpow_left c).mul_zpow, ← zpow_mul, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h3
  rw [h3, mul_comm b c, ← mul_assoc, ← mul_assoc, ((hz (m ^ c)).zpow_left _).eq]

/-- The relation of the generators, with the scalar read as a central unit. -/
theorem l_mul_m_units : QuantumTorus.l t * QuantumTorus.m t =
    Units.map (algebraMap k (QuantumTorus k t)).toMonoidHom (t ^ 2) * QuantumTorus.m t *
      QuantumTorus.l t := by
  have h : (QuantumTorus.l t : QuantumTorus k t) * QuantumTorus.m t =
      ((t ^ 2 : kˣ) : k) • ((QuantumTorus.m t : QuantumTorus k t) * QuantumTorus.l t) := by
    simp only [QuantumTorus.l, QuantumTorus.m, QuantumTorus.unitOf, MonoidHom.coe_toHomUnits,
      MonoidHom.comp_apply, MonoidAlgebra.of_apply, ← map_mul, MonoidAlgebra.single_mul_single,
      mul_one]
    have hs := map_smul (RingQuot.mkAlgHom k (QuantumTorus.rel k t)) ((t ^ 2 : kˣ) : k)
      (MonoidAlgebra.single (FreeGroup.of 1 * FreeGroup.of 0) (1 : k))
    rw [MonoidAlgebra.smul_single', mul_one] at hs
    exact (RingQuot.mkAlgHom_rel k (s := QuantumTorus.rel k t) ⟨rfl, rfl⟩).trans hs
  refine Units.ext (h.trans ?_)
  rw [Algebra.smul_def, ← mul_assoc]
  rfl

/-- The homomorphism from the presented quantum torus to the skew monoid algebra that matches the
generators. -/
def toOther : QuantumTorus k t →ₐ[k] Canon.QuantumTorus k (t ^ 2) :=
  QuantumTorus.lift t (Canon.QuantumTorus.L (t ^ 2)) (Canon.QuantumTorus.M (t ^ 2))
    (Canon.QuantumTorus.L_mul_M (t ^ 2))

/-- The product of two monomials of the presented quantum torus. -/
theorem monomial_mul_monomial (a b c d : ℤ) :
    QuantumTorus.m t ^ a * QuantumTorus.l t ^ b * (QuantumTorus.m t ^ c * QuantumTorus.l t ^ d) =
      Units.map (algebraMap k (QuantumTorus k t)).toMonoidHom ((t ^ 2) ^ (b * c)) *
        (QuantumTorus.m t ^ (a + c) * QuantumTorus.l t ^ (b + d)) := by
  have hz : ∀ g, Commute (Units.map (algebraMap k (QuantumTorus k t)).toMonoidHom (t ^ 2)) g :=
    fun g => Units.ext (Algebra.commutes _ _)
  rw [map_zpow, mul_assoc, ← mul_assoc (QuantumTorus.l t ^ b),
    zpow_mul_zpow_of_central hz (l_mul_m_units t) b c, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← ((hz (QuantumTorus.m t ^ a)).zpow_left _).eq, zpow_add, zpow_add]
  simp only [mul_assoc]

/-- The homomorphism back, given on the basis of monomials. -/
def ofOther : Canon.QuantumTorus k (t ^ 2) →ₐ[k] QuantumTorus k t :=
  AlgHom.ofLinearMap ((Canon.QuantumTorus.monomialBasis (t ^ 2)).constr k fun x =>
      ((QuantumTorus.m t ^ x.1 * QuantumTorus.l t ^ x.2 : (QuantumTorus k t)ˣ) : QuantumTorus k t))
    (by
      rw [← Canon.QuantumTorus.monomial_zero_zero, ← Canon.QuantumTorus.monomialBasis_apply,
        Module.Basis.constr_basis]
      simp)
    (by
      set g := (Canon.QuantumTorus.monomialBasis (t ^ 2)).constr k fun x =>
        ((QuantumTorus.m t ^ x.1 * QuantumTorus.l t ^ x.2 : (QuantumTorus k t)ˣ) :
          QuantumTorus k t)
      have hg : ∀ a b, g (Canon.QuantumTorus.monomial (t ^ 2) a b) =
          ((QuantumTorus.m t ^ a * QuantumTorus.l t ^ b : (QuantumTorus k t)ˣ) :
            QuantumTorus k t) := fun a b => by
        rw [← Canon.QuantumTorus.monomialBasis_apply, Module.Basis.constr_basis]
      have h : (LinearMap.mul k (Canon.QuantumTorus k (t ^ 2))).compr₂ g =
          (LinearMap.mul k (QuantumTorus k t)).compl₁₂ g g := by
        refine (Canon.QuantumTorus.monomialBasis _).ext fun ⟨a, b⟩ =>
          (Canon.QuantumTorus.monomialBasis _).ext fun ⟨c, d⟩ => ?_
        simp only [Canon.QuantumTorus.monomialBasis_apply, LinearMap.compr₂_apply,
          LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_smul,
          Canon.QuantumTorus.monomial_mul_monomial, hg]
        rw [← Units.val_mul, monomial_mul_monomial, Units.val_mul, Algebra.smul_def]
        rfl
      exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun h x) y)

/-- The homomorphism back on a monomial. -/
theorem ofOther_monomial (a b : ℤ) : ofOther t (Canon.QuantumTorus.monomial (t ^ 2) a b) =
    ((QuantumTorus.m t ^ a * QuantumTorus.l t ^ b : (QuantumTorus k t)ˣ) : QuantumTorus k t) := by
  rw [← Canon.QuantumTorus.monomialBasis_apply]
  exact (Canon.QuantumTorus.monomialBasis (t ^ 2)).constr_basis k _ _

/-- The homomorphism sends the generator `l` to `L`, as a unit. -/
theorem map_toOther_l :
    Units.map (toOther t).toMonoidHom (QuantumTorus.l t) = Canon.QuantumTorus.L (t ^ 2) :=
  Units.ext (quantumTorus_lift_l t _ _ _)

/-- The homomorphism sends the generator `m` to `M`, as a unit. -/
theorem map_toOther_m :
    Units.map (toOther t).toMonoidHom (QuantumTorus.m t) = Canon.QuantumTorus.M (t ^ 2) :=
  Units.ext (quantumTorus_lift_m t _ _ _)

/-- **The quantum tori of the two parts of the library are isomorphic**, generator by generator. -/
def quantumTorusEquiv : QuantumTorus k t ≃ₐ[k] Canon.QuantumTorus k (t ^ 2) :=
  AlgEquiv.ofAlgHom (toOther t) (ofOther t)
    (AlgHom.toLinearMap_injective ((Canon.QuantumTorus.monomialBasis (t ^ 2)).ext fun ⟨a, b⟩ => by
      have h : toOther t ((QuantumTorus.m t ^ a * QuantumTorus.l t ^ b : (QuantumTorus k t)ˣ) :
          QuantumTorus k t) = Canon.QuantumTorus.monomial (t ^ 2) a b := by
        refine (congrArg Units.val (map_mul (Units.map (toOther t).toMonoidHom) _ _)).trans ?_
        rw [map_zpow, map_zpow, map_toOther_l, map_toOther_m, Units.val_mul,
          Canon.QuantumTorus.M_zpow, Canon.QuantumTorus.L_zpow,
          Canon.QuantumTorus.monomial_mul_monomial]
        simp
      rw [Canon.QuantumTorus.monomialBasis_apply]
      exact (congrArg (toOther t) (ofOther_monomial t a b)).trans h))
    (quantumTorus_algHom_ext t
      ((congrArg (ofOther t) (quantumTorus_lift_l t _ _ _)).trans
        ((ofOther_monomial t 0 1).trans (by simp)))
      ((congrArg (ofOther t) (quantumTorus_lift_m t _ _ _)).trans
        ((ofOther_monomial t 1 0).trans (by simp))))

/-- The isomorphism matches the generators `l` and `L`. -/
theorem quantumTorusEquiv_l :
    quantumTorusEquiv t (QuantumTorus.l t) = Canon.QuantumTorus.L (t ^ 2) :=
  quantumTorus_lift_l t _ _ _

/-- The isomorphism matches the generators `m` and `M`. -/
theorem quantumTorusEquiv_m :
    quantumTorusEquiv t (QuantumTorus.m t) = Canon.QuantumTorus.M (t ^ 2) :=
  quantumTorus_lift_m t _ _ _

/-- **The normalised monomials agree**: the isomorphism of the quantum tori sends Rieffel's
generator `e_{p,q}` to the Weyl monomial of the same exponents. -/
theorem quantumTorusEquiv_rieffelGen (p q : ℤ) :
    quantumTorusEquiv t (QuantumTorus.rieffelGen t p q) = Canon.QuantumTorus.weylMonomial t p q := by
  rw [QuantumTorus.rieffelGen, map_smul, Canon.QuantumTorus.weylMonomial]
  refine congrArg _ ?_
  refine (congrArg Units.val (map_mul (Units.map (toOther t).toMonoidHom) _ _)).trans ?_
  rw [map_zpow, map_zpow, map_toOther_l, map_toOther_m, Units.val_mul]

end Published3.Links.QuantumTorusMonomials
