import Canon.Lemmas.MainEquivalence.Contraction.RootProduct
import Canon.Lemmas.MainEquivalence.Scaling.InverseImageElements
import Canon.Lemmas.MainEquivalence.Scaling.SmoothScaling

/-!
# Modules with a scaling have integral spectrum

Let `θ` be an operator on a smooth algebra `R` and `φ : R → R[T, T⁻¹]` an algebra map under which
`θ` is the derivation along the parameter `T`. If the inverse images of a module over the
differential operators along `φ` and along the constants are isomorphic, every element of the
module is killed by a product of operators `θ - d`, for `d` integral.

## Main results

* `DerivedGeometry.SmoothCrystals.exists_rootProduct_smul_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory DerivedCategory LaurentPolynomial

namespace DerivedGeometry.SmoothCrystals

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra.Smooth k R]

/-- **Modules with a scaling have integral spectrum.** -/
theorem exists_rootProduct_smul_eq_zero {θ : differentialOperators k R} (e : R[T;T⁻¹] ≃ₐ[k] S)
    {φ₀ φ₁ : R →ₐ[k] S} (h₀ : ∀ r, φ₀ r = e (C r))
    (h₁ : ∀ r, (extendDerivation (0 : Derivation k R R) 1).conj e (φ₁ r) =
      φ₁ ((θ : Module.End k R) r))
    {ρ : S →+* R} (hρ : ∀ r, ρ (φ₁ r) = r) {M : ModuleCat.{u} (differentialOperators k R)}
    {N : ModuleCat.{u} (differentialOperators k S)} (hM₀ : IsInverseImage φ₀ M N)
    (hM₁ : IsInverseImage φ₁ M N) (x : M) : ∃ s, rootProduct θ s • x = 0 := by
  obtain ⟨u, hu, hspan, -⟩ := hM₀.exists_elements
  obtain ⟨w, hw, -, hinj⟩ := hM₁.exists_elements
  let δ : Derivation k S S := (extendDerivation (0 : Derivation k R R) 1).conj e
  let P : differentialOperators k S :=
    ⟨(δ : S →ₗ[k] S), 1, Derivation.isDifferentialOperatorLE_one δ⟩
  have hδ (i : ℤ) (r : R) : δ (e (.single i r)) = i • e (.single i r) := by
    rw [Derivation.conj_apply, extendDerivation_single, ← map_zsmul, one_mul,
      AddMonoidAlgebra.smul_single]
    simp
  have hPu (y : M) : P • u y = 0 := by
    refine (hu P 0 (fun r => ?_) y).trans ((congrArg u (zero_smul _ y)).trans (map_zero u))
    change δ (φ₀ r) = φ₀ 0
    rw [h₀, map_zero]
    exact (hδ 0 r).trans (zero_smul ℤ _)
  have hP (i : ℤ) (r : R) (y : M) :
      P • (mulOperator (e (.single i r)) : differentialOperators k S) • u y =
        i • (mulOperator (e (.single i r)) : differentialOperators k S) • u y := by
    have h : P * mulOperator (e (.single i r)) =
        mulOperator (e (.single i r)) * P + mulOperator (δ (e (.single i r))) :=
      Subtype.ext (LinearMap.ext fun t => by
        change δ (e (.single i r) * t) = e (.single i r) * δ t + δ (e (.single i r)) * t
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm t])
    rw [← mul_smul, h, add_smul, mul_smul, hPu, smul_zero, zero_add, hδ, map_zsmul, smul_assoc]
  have htop : ∀ y : N, y ∈ rootTorsion P Set.univ N := fun y =>
    (AddSubgroup.closure_le _).2 (by
      rintro _ ⟨s, y, rfl⟩
      obtain ⟨f, rfl⟩ := e.surjective s
      induction f using AddMonoidAlgebra.induction_linear with
      | zero =>
        rw [map_zero, map_zero, zero_smul]
        exact zero_mem _
      | add s t hs ht =>
        rw [map_add, map_add, add_smul]
        exact add_mem hs ht
      | single i r =>
        refine mem_rootTorsion_of_sub_smul (Set.mem_univ i) ?_
        rw [sub_smul, hP, Int.cast_smul_eq_zsmul, sub_self]
        exact zero_mem _) (hspan y)
  obtain ⟨s, -, hs⟩ := htop (w x)
  have key (s : List ℤ) (x : M) : rootProduct P s • w x = w (rootProduct θ s • x) := by
    induction s generalizing x with
    | nil => rw [rootProduct_nil, rootProduct_nil, one_smul, one_smul]
    | cons d s ih =>
      rw [rootProduct_cons, rootProduct_cons, mul_smul, ih, mul_smul, sub_smul, sub_smul, map_sub,
        hw P θ h₁, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  exact ⟨s, hinj ρ hρ (((key s x).symm.trans hs).trans (map_zero w).symm)⟩

end DerivedGeometry.SmoothCrystals

end
