import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Components
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Torsion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Trivialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TopologicalPBW
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord

/-!
# The quantum group is the algebra of series over the enveloping algebra

For a Cartan datum of finite type, every `ℚ`-algebra `k` and every family of symmetrisers `U_ℏ` is
`U(g)[[ℏ]]` as an algebra, by an isomorphism congruent to the identity modulo `ℏ` that fixes the
`H i` and so preserves weights.

## Main statements

* `Canon.FormalQuantumGroup.eq_zero_of_parameter_mul_eq_zero_rat`
* `Canon.FormalQuantumGroup.exists_solution`
* `Canon.FormalQuantumGroup.exists_envelopingEquiv`
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries CartanMatrix Canon.FormalQuantumGroup.Classical

variable {I : Type*} [DecidableEq I] {D : CartanDatum I} (hD : D.IsFiniteType)

include hD in
/-- Over `ℚ`, at the scalings `2 d i`, there is no `ℏ`-torsion. -/
theorem eq_zero_of_parameter_mul_eq_zero_rat {x : FormalQuantumGroup D.a (D.doubledScaling ℚ)}
    (hx : parameter D.a (D.doubledScaling ℚ) * x = 0) : x = 0 := by
  have : Finite I := hD.1
  have := Fintype.ofFinite I
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  exact eq_zero_of_parameter_mul_eq_zero
    (isTopologicalBasis_pbwMonomial hD hw (two_ne_zero' ℚ)
      fun i ↦ by simp [CartanDatum.doubledScaling]) hx

variable {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ}
  (hd : ∀ i j, (d i : k) * (D.a i j : k) = d j * (D.a j i : k))

include hD hd in
/-- The relations of `U_ℏ` have a solution by series over the classical limit which is congruent
to the generators and fixes every `H i`. -/
theorem exists_solution :
    ∃ ψ : Free I k →ₐ[k] PowerSeries (Classical D.a k),
      (∀ x, constantCoeff (ψ x) = Classical.mk D.a k x) ∧
      (∀ r, Rel d D.a r → HAdic.extend ψ r = 0) ∧
      ∀ i, ψ (freeH i) = PowerSeries.C (Classical.H D.a k i) := by
  have : Finite I := hD.1
  have : FiniteDimensional ℚ (D.lieAlgebra ℚ) := Canon.SerreAlgebra.finiteDimensional hD
  have : LieAlgebra.IsKilling ℚ (D.lieAlgebra ℚ) := Canon.SerreAlgebra.isKilling hD
  obtain ⟨ψ, hψ, hrel, hH⟩ := exists_trivialisation fun _ ↦ eq_zero_of_parameter_mul_eq_zero_rat hD
  refine exists_solution_of_rat (fun i j ↦ ?_) hd ψ hψ hrel hH
  have h := congrArg (Int.cast (R := ℚ)) (D.symmetrizable i j)
  push_cast at h
  simp only [CartanDatum.doubledScaling, Algebra.algebraMap_self, RingHom.toMonoidHom_eq_coe,
    Units.coe_map, Units.val_mk0]
  change 2 * (D.d i : ℚ) * _ = 2 * (D.d j : ℚ) * _
  rw [mul_assoc, mul_assoc, h]

include hD hd in
/-- `U_ℏ` is `U(g)[[ℏ]]` as an algebra, compatibly with the reduction modulo `ℏ`, with every `H i`
constant and the images of `E j` and `F j` of weights `α j` and `-α j`. -/
theorem exists_envelopingEquiv :
    ∃ (s : Free I k →ₐ[k] PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k)))
      (e : FormalQuantumGroup D.a d ≃ₐ[k]
        PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))),
      (∀ u, e (mk D.a d u) = HAdic.extend s u) ∧
      (∀ x, constantCoeff (s x) = envelopingEquiv D k (Classical.mk D.a k x)) ∧
      (∀ i, s (freeH i) =
        PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) ∧
      (∀ i j n, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) * coeff n (s (freeE j)) -
        coeff n (s (freeE j)) * UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
          (D.a i j : k) • coeff n (s (freeE j))) ∧
      ∀ i j n, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) * coeff n (s (freeF j)) -
        coeff n (s (freeF j)) * UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
          -(D.a i j : k) • coeff n (s (freeF j)) := by
  obtain ⟨ψ, hψ, hrel, hH⟩ := exists_solution hD hd
  let g : Classical D.a k →ₐ[k] UniversalEnvelopingAlgebra k (D.lieAlgebra k) :=
    (envelopingEquiv D k).toAlgHom
  let g' : UniversalEnvelopingAlgebra k (D.lieAlgebra k) →ₐ[k] Classical D.a k :=
    (envelopingEquiv D k).symm.toAlgHom
  let E : PowerSeries (Classical D.a k) ≃ₐ[k]
      PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k)) :=
    AlgEquiv.ofAlgHom (mapAlgHom g) (mapAlgHom g')
      (AlgHom.ext fun u ↦ PowerSeries.ext fun n ↦ by simp [mapAlgHom_apply, g, g'])
      (AlgHom.ext fun u ↦ PowerSeries.ext fun n ↦ by simp [mapAlgHom_apply, g, g'])
  refine ⟨(mapAlgHom g).comp ψ, (seriesEquiv ψ hrel hψ).trans E, fun u ↦ ?_, fun x ↦ ?_,
    fun i ↦ ?_, fun i j n ↦ ?_, fun i j n ↦ ?_⟩
  · rw [AlgEquiv.trans_apply, HAdic.extend_map_left]
    rfl
  · rw [AlgHom.comp_apply, mapAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hψ]
    rfl
  · rw [AlgHom.comp_apply, hH, mapAlgHom_apply, PowerSeries.map_C]
    exact congrArg _ (envelopingEquiv_H D k i)
  · have e := congrArg g (mem_weightSpace.1 (coeff_mem_weightSpace_E ψ hrel hH j n) i)
    rw [map_sub, map_mul, map_mul, map_smul] at e
    rw [← envelopingEquiv_H, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
    exact e
  · have e := congrArg g (mem_weightSpace.1 (coeff_mem_weightSpace_F ψ hrel hH j n) i)
    rw [map_sub, map_mul, map_mul, map_smul, Int.cast_neg] at e
    rw [← envelopingEquiv_H, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
    exact e

end Canon.FormalQuantumGroup

end
