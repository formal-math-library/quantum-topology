import Canon.Lemmas.Skein.QuantumTorus
import Canon.Skein.QuantumTrace.ChekhovFock

/-!
# The two presentations of a quantum torus

`Skein.QuantumTorus R q ω` takes a biadditive form and `LinearMap.BilinForm.QuantumTorus R q B` a
bilinear form over the integers. For forms with the same values the two algebras are isomorphic,
and the isomorphism carries generators to monomials.
-/

namespace SharedLemmasB

open LinearMap.BilinForm

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ] (q : Rˣ) {ω : Λ →+ Λ →+ ℤ}
  {B : LinearMap.BilinForm ℤ Λ}

/-- The product of two monomials. -/
theorem monomial_mul_monomial (a b : Λ) :
    QuantumTorus.monomial R q B a * QuantumTorus.monomial R q B b =
      ((q ^ B a b : Rˣ) : R) • QuantumTorus.monomial R q B (a + b) := by
  rw [Algebra.smul_def, QuantumTorus.monomial, QuantumTorus.monomial, QuantumTorus.monomial,
    ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- The monomial of zero is the unit. -/
theorem monomial_zero : QuantumTorus.monomial R q B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The quantum tori of a biadditive form and of a bilinear form with the same values are
isomorphic. -/
noncomputable def quantumTorusEquiv (h : ∀ a b, B a b = ω a b) :
    Skein.QuantumTorus R q ω ≃ₐ[R] LinearMap.BilinForm.QuantumTorus R q B :=
  AlgEquiv.ofAlgHom
    (Skein.QuantumTorus.lift (QuantumTorus.monomial R q B)
      (fun a b => h a b ▸ monomial_mul_monomial q a b) (monomial_zero q))
    (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Skein.QuantumTorus.e q ω), by
      rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [Skein.QuantumTorus.e_mul_e, h, Algebra.smul_def]
      · simp [Skein.QuantumTorus.e_zero]⟩)
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => by
      simp [Skein.QuantumTorus.lift_e, QuantumTorus.monomial])))
    (Skein.QuantumTorus.algHom_ext fun a => by
      simp [Skein.QuantumTorus.lift_e, QuantumTorus.monomial])

/-- The isomorphism carries generators to monomials. -/
theorem quantumTorusEquiv_e (h : ∀ a b, B a b = ω a b) (a : Λ) :
    quantumTorusEquiv q h (Skein.QuantumTorus.e q ω a) = QuantumTorus.monomial R q B a :=
  Skein.QuantumTorus.lift_e _ _ _ a

end SharedLemmasB
