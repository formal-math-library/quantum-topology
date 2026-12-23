import Canon.Other.Proofs.Lemmas.Algebra.Lie.Commutators
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.CartanConjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Completeness

/-!
# Trivialising the quantum group over a field

Over a field of characteristic zero, if Serre's Lie algebra has non-degenerate Killing form and
`U_ℏ` has no `ℏ`-torsion, then the classical limit deforms trivially: the relations of `U_ℏ` have a
solution by series over the classical limit, congruent to the generators, in which every `H i` is
constant.

## Main statements

* `Canon.FormalQuantumGroup.exists_trivialisation`
* `Canon.FormalQuantumGroup.coeff_mem_weightSpace_E`,
  `Canon.FormalQuantumGroup.coeff_mem_weightSpace_F`: such a solution preserves weights.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries CartanMatrix Canon.FormalQuantumGroup.Classical

attribute [local instance 100] LieRing.ofAssociativeRing

section Weights

variable {I : Type*} {D : CartanDatum I} {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ}
  (ψ : Free I k →ₐ[k] PowerSeries (Classical D.a k))
  (hrel : ∀ r, Rel d D.a r → HAdic.extend ψ r = 0)
  (hH : ∀ i, ψ (freeH i) = PowerSeries.C (Classical.H D.a k i))

include hrel hH in
/-- If the `H i` are constant, the coefficients of the image of `E j` have weight `α j`. -/
theorem coeff_mem_weightSpace_E (j : I) (n : ℕ) :
    coeff n (ψ (freeE j)) ∈ weightSpace D k (fun l ↦ D.a l j) := mem_weightSpace.2 fun i ↦ by
  have e := congrArg (coeff n) (hrel _ (Rel.H_E (a := D.a) (d := d) i j))
  rw [HAdic.extend_apply_C, map_sub ψ, map_sub ψ, map_mul, map_mul, map_smul, hH, map_sub, map_sub,
    coeff_C_mul, coeff_mul_C, LinearMap.map_smul_of_tower, map_zero, sub_eq_zero] at e
  exact e

include hrel hH in
/-- If the `H i` are constant, the coefficients of the image of `F j` have weight `-α j`. -/
theorem coeff_mem_weightSpace_F (j : I) (n : ℕ) :
    coeff n (ψ (freeF j)) ∈ weightSpace D k (fun l ↦ -D.a l j) := mem_weightSpace.2 fun i ↦ by
  have e := congrArg (coeff n) (hrel _ (Rel.H_F (a := D.a) (d := d) i j))
  rw [HAdic.extend_apply_C, map_add ψ, map_sub ψ, map_mul, map_mul, map_smul, hH, map_add, map_sub,
    coeff_C_mul, coeff_mul_C, LinearMap.map_smul_of_tower, map_zero,
    add_eq_zero_iff_eq_neg] at e
  simpa using e

end Weights

variable {I : Type*} [DecidableEq I] [Finite I] {D : CartanDatum I} {k : Type*} [Field k]
  [CharZero k] [Algebra ℚ k] {d : I → kˣ} [FiniteDimensional k (D.lieAlgebra k)]
  [LieAlgebra.IsKilling k (D.lieAlgebra k)]

/-- Over a field, without `ℏ`-torsion, the relations have a solution by series over the classical
limit that is congruent to the generators and fixes every `H i`. -/
theorem exists_trivialisation
    (hreg : ∀ x : FormalQuantumGroup D.a d, parameter D.a d * x = 0 → x = 0) :
    ∃ ψ : Free I k →ₐ[k] PowerSeries (Classical D.a k),
      (∀ x, constantCoeff (ψ x) = Classical.mk D.a k x) ∧
      (∀ r, Rel d D.a r → HAdic.extend ψ r = 0) ∧
      ∀ i, ψ (freeH i) = PowerSeries.C (Classical.H D.a k i) := by
  have hdef : IsFormalDeformation (parameter D.a d) (classicalHom D.a d) :=
    { central := commute_parameter
      surjective := classicalHom_surjective
      map_eq_zero := fun x ↦ ⟨exists_eq_parameter_mul, by
        rintro ⟨b, rfl⟩; rw [map_mul, classicalHom_parameter, zero_mul]⟩
      regular := hreg
      separated := eq_zero_of_forall_parameter_pow
      complete := exists_parameter_sum }
  set i := serreToClassical D k
  have hgen : Algebra.adjoin k (Set.range i) = ⊤ :=
    eq_top_of_generators _
      (fun j ↦ Algebra.subset_adjoin ⟨serreGen D k (.H j), serreToClassical_gen D k _⟩)
      (fun j ↦ Algebra.subset_adjoin ⟨serreGen D k (.E j), serreToClassical_gen D k _⟩)
      (fun j ↦ Algebra.subset_adjoin ⟨serreGen D k (.F j), serreToClassical_gen D k _⟩)
  obtain ⟨φ, hφ⟩ := hdef.exists_lieHom_lift i (Whitehead.exists_fin_stable i hgen)
  let χ : Classical D.a k →ₐ[k] FormalQuantumGroup D.a d :=
    (UniversalEnvelopingAlgebra.lift k φ).comp (envelopingEquiv D k).toAlgHom
  have hχ : (classicalHom D.a d).comp χ = AlgHom.id k (Classical D.a k) := by
    ext j <;> simp [χ, hφ, i, classicalGen]
  obtain ⟨e, he0, -, heX⟩ := hdef.exists_algEquiv χ (AlgHom.congr_fun hχ)
  let cst : Free I k →ₐ[k] PowerSeries (Free I k) :=
    { (PowerSeries.C : Free I k →+* PowerSeries (Free I k)) with
      commutes' := fun r ↦ by simp [PowerSeries.algebraMap_apply] }
  let ψ₀ : Free I k →ₐ[k] PowerSeries (Classical D.a k) :=
    (e : _ →ₐ[k] PowerSeries (Classical D.a k)).comp ((mk D.a d).comp cst)
  have hψ₀ : ∀ x, constantCoeff (ψ₀ x) = Classical.mk D.a k x := fun x ↦ by
    change constantCoeff (e (mk D.a d (PowerSeries.C x))) = _
    rw [he0, classicalHom_mk, constantCoeff_C]
  have hext : HAdic.extend ψ₀ = (e : _ →ₐ[k] PowerSeries (Classical D.a k)).comp (mk D.a d) :=
    seriesHom_ext _ _ (fun x ↦ by rw [HAdic.extend_apply_C]; rfl) (HAdic.extend_X ψ₀) heX
  have hrel₀ : ∀ r, Rel d D.a r → HAdic.extend ψ₀ r = 0 := fun r hr ↦ by
    have h0 : mk D.a d r = 0 := by
      rw [← map_zero (mk D.a d), mk_eq_mk_iff, sub_zero]
      exact HAdic.subset_closedSpan _ hr
    rw [hext, AlgHom.comp_apply, h0, map_zero]
  obtain ⟨u, hu0, huH⟩ := exists_conjugate_H_eq ψ₀ hψ₀ hrel₀ fun z hc hz ↦
    Whitehead.eq_zero_of_invariant_of_mem_span_commutators i hgen
      (fun x ↦ by rw [Ring.lie_def, (hc (i x)).eq, sub_self]) hz
  refine ⟨conjHom ψ₀ u, fun x ↦ ?_, fun r hr ↦ ?_, huH⟩
  · have hinv : constantCoeff (↑u⁻¹ : PowerSeries (Classical D.a k)) = 1 := by
      have := congrArg constantCoeff u.mul_inv
      rwa [map_mul, map_one, hu0, one_mul] at this
    change constantCoeff (u.val * ψ₀ x * u⁻¹.val) = _
    rw [map_mul, map_mul, hu0, hinv, hψ₀, one_mul, mul_one]
  · rw [HAdic.extend_conj ψ₀ (conjHom ψ₀ u) u.val (↑u⁻¹) (fun a ↦ rfl) r, hrel₀ r hr, mul_zero,
      zero_mul]

end Canon.FormalQuantumGroup

end
