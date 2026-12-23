import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OperatorVectors

/-!
# Functions with given Taylor polynomials

The functions on an affine neighbourhood of a rational point approximate the germs at the point. So,
on a curve, they have arbitrary Taylor polynomials in a uniformiser.

## Main results

* `SatakeTheory.CoarseFunctor.exists_function_X_pow_dvd`: approximation of germs.
* `SatakeTheory.CoarseFunctor.exists_coeff_eq_ite`: functions with a given Taylor polynomial.
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

open PowerSeries

/-- The power series of quotients are approximated by those of elements. -/
theorem exists_X_pow_dvd_sub {k A : Type*} [Field k] [CommRing A] [Algebra k A] (σ : A →ₐ[k] k⟦X⟧)
    {a b : A} (hb : constantCoeff (σ b) ≠ 0) {u : k⟦X⟧} (h : u * σ b = σ a) (n : ℕ) :
    ∃ f : A, X ^ n ∣ σ f - u := by
  let c := constantCoeff (σ b)
  let v := 1 - c⁻¹ • b
  have hv : X ∣ σ v := by
    rw [X_dvd_iff, map_sub, map_one, map_smul, map_sub, map_one, smul_eq_C_mul, map_mul,
      constantCoeff_C, inv_mul_cancel₀ hb, sub_self]
  refine ⟨c⁻¹ • a * ∑ i ∈ Finset.range n, v ^ i, ?_⟩
  have h1 : σ (c⁻¹ • a * ∑ i ∈ Finset.range n, v ^ i) - u = -u * σ v ^ n := by
    have h2 : c⁻¹ • σ b = 1 - σ v := by
      rw [map_sub, map_one, map_smul, sub_sub_cancel]
    rw [map_mul, map_smul, ← h, ← mul_smul_comm, h2, map_sum]
    simp only [map_pow]
    rw [mul_assoc, mul_neg_geom_sum]
    ring
  rw [h1]
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hv n) _

end

open Point (point)

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ X}
  {W : X.left.Opens} (hW : IsAffineOpen W) (hx : ratPointImage x ∈ W)
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

include hW

/-- **Functions on an affine neighbourhood** approximate the germs at the point. -/
theorem exists_function_X_pow_dvd (g : X.left.presheaf.stalk (ratPointImage x)) (n : ℕ) :
    ∃ f : Γ(X.left, W), PowerSeries.X ^ n ∣
      ht.expansion (X.left.presheaf.germ W _ hx f) - ht.expansion g := by
  let σ : Γ(X.left, W) →ₐ[k] PowerSeries k :=
    { ht.expansion.comp (X.left.presheaf.germ W _ hx).hom with
      commutes' := fun a => (congrArg ht.expansion (germ_sectionsHom hx a)).trans
        congr($(ht.constantsToStalk_comp_expansion) a) }
  let := TopCat.Presheaf.algebra_section_stalk X.left.presheaf (U := W) ⟨_, hx⟩
  have := hW.isLocalization_stalk ⟨_, hx⟩
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (hW.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl g
  have hb : IsUnit (X.left.presheaf.germ W _ hx b) := IsLocalization.map_units _ b
  refine exists_X_pow_dvd_sub σ (a := a) (b := b) ?_ ?_ n
  · exact ((hb.map ht.expansion).map PowerSeries.constantCoeff).ne_zero
  · exact (map_mul ht.expansion _ _).symm.trans (congrArg ht.expansion h)

/-- **Functions with a power of the uniformiser** as Taylor polynomial. -/
theorem exists_coeff_eq_ite (n i : ℕ) : ∃ f : Γ(X.left, W), ∀ j < n,
    (ht.expansion (X.left.presheaf.germ W _ hx f)).coeff j = if j = i then 1 else 0 := by
  obtain ⟨f, hf⟩ := exists_function_X_pow_dvd hW hx ht (t ^ i) n
  refine ⟨f, fun j hj => ?_⟩
  have h := PowerSeries.X_pow_dvd_iff.1 hf j hj
  rwa [map_sub, sub_eq_zero, map_pow, ht.expansion_self, PowerSeries.coeff_X_pow] at h

end SatakeTheory.CoarseFunctor

end
