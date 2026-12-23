import Canon.Lemmas.Skein.QuantumTorus
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.ClassicalLimit

/-!
# Weyl elements of the quantum torus

The quantum torus on two generators is the quantum torus of the determinant form on pairs of
integers, and its Weyl elements are the generators attached to the pairs.

## Main results

* `Published3.Links.WeylTerm.exists_algEquiv_e`
-/

open LaurentPolynomial Skein

noncomputable section

namespace Published3.Links.WeylTerm

variable {R : Type*} [CommRing R] (t : Rˣ)

/-- The coefficient of a Weyl element. -/
def coefficient (v : ℤ × ℤ) : Rˣ := (-1) ^ (v.1 + v.2) * t ^ (-(v.1 * v.2))

/-- The Weyl elements form a basis. -/
def weylBasis (q : Rˣ) : Module.Basis (ℤ × ℤ) R (Canon.QuantumTorus R q) :=
  ((Canon.QuantumTorus.monomialBasis q).reindex
    ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ))).unitsSMul (coefficient t)

theorem weylBasis_apply (q : Rˣ) (v : ℤ × ℤ) : weylBasis t q v =
    (coefficient t v : R) • Canon.QuantumTorus.monomial q (-v.1) v.2 := by
  rw [weylBasis, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Units.smul_def]
  exact congrArg _ (Canon.QuantumTorus.monomialBasis_apply q _ _)

theorem weylBasis_mul (v w : ℤ × ℤ) : weylBasis t (t ^ 2) v * weylBasis t (t ^ 2) w =
    ((t ^ detForm v w : Rˣ) : R) • weylBasis t (t ^ 2) (v + w) := by
  simp only [weylBasis_apply, smul_mul_smul_comm, Canon.QuantumTorus.monomial_mul_monomial,
    smul_smul, ← Units.val_mul]
  have h : coefficient t v * coefficient t w * (t ^ 2) ^ (v.2 * -w.1) =
      t ^ detForm v w * coefficient t (v + w) := by
    simp only [coefficient, detForm, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add]
    rw [← zpow_natCast, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add, mul_assoc,
      ← zpow_add, mul_left_comm (t ^ _), ← zpow_add]
    congr 2 <;> push_cast <;> ring
  rw [h, Prod.fst_add, Prod.snd_add, neg_add]

/-- The quantum torus of the determinant form is the quantum torus on two generators, by an
isomorphism that carries the generators to the basis of the Weyl elements. -/
theorem exists_algEquiv_weylBasis {q : Rˣ} (hq : t ^ 2 = q) :
    ∃ φ : Skein.QuantumTorus R t detForm ≃ₐ[R] Canon.QuantumTorus R q,
      ∀ v, φ (Skein.QuantumTorus.e t detForm v) = weylBasis t q v := by
  subst hq
  have h0 : weylBasis t (t ^ 2) 0 = 1 := by
    simp [weylBasis_apply, coefficient, Canon.QuantumTorus.monomial_zero_zero]
  let f := Skein.QuantumTorus.lift (weylBasis t (t ^ 2)) (weylBasis_mul t) h0
  have hf : ∀ v, f (Skein.QuantumTorus.e t detForm v) = weylBasis t (t ^ 2) v :=
    Skein.QuantumTorus.lift_e _ _ _
  let g := (Skein.QuantumTorus.basis t detForm).equiv (weylBasis t (t ^ 2)) (Equiv.refl _)
  have hg : ∀ x, f x = g x := LinearMap.congr_fun (f := f.toLinearMap) (g := g.toLinearMap)
    ((Skein.QuantumTorus.basis t detForm).ext fun v => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Skein.QuantumTorus.basis_apply]
      exact hf v)
  exact ⟨AlgEquiv.ofBijective f ((funext hg : ⇑f = g) ▸ g.bijective), hf⟩

/-- The quantum torus of the determinant form is the quantum torus on two generators, by an
isomorphism that carries the generators to the Weyl elements. -/
theorem exists_algEquiv_e :
    ∃ φ : Skein.QuantumTorus ℂ[T;T⁻¹] Canon.KnotPolynomial.tUnit detForm ≃ₐ[ℂ[T;T⁻¹]]
        Canon.QuantumTorus ℂ[T;T⁻¹] Canon.variableSquare,
      ∀ v, φ (Skein.QuantumTorus.e _ detForm v) = Canon.KnotPolynomial.weylTerm v := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_weylBasis _ Canon.KnotPolynomial.tUnit_sq
  refine ⟨φ, fun v => (hφ v).trans ((weylBasis_apply _ _ v).trans ?_)⟩
  rw [Canon.QuantumTorus.monomial, Canon.QuantumTorus.term, SkewMonoidAlgebra.smul_single,
    LaurentPolynomial.smul_eq_C_mul]
  rfl

end Published3.Links.WeylTerm

end
