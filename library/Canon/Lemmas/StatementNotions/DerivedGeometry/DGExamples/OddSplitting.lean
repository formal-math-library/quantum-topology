import Canon.Lemmas.DerivedGeometry.DGExamples.OddUnit
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareSemifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardModel
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Mathlib.RingTheory.Etale.Pi

/-!
# A flat map out of a non-discrete algebra that splits the components

The dual numbers with a closed `ε` of degree one have `ℚ` for components and a nonzero homotopy
group of degree one.  The étale algebra `ℚ × ℚ` over the components lifts to a flat map out of
them: two points over one, with a homotopy group of degree one at each.

* `StatementNotions.DGExamples.exists_flat_splittingEdge`: the map.
* `StatementNotions.DGExamples.not_surjective_of_isSemilinearBaseChange`: over a field, a base
  change along a map that is not surjective is not surjective on a nonzero module.
-/

noncomputable section

namespace StatementNotions.DGExamples

open CategoryTheory Simplicial Opposite CommDGAlgCat DerivedGeometry DerivedGeometry.animatedAlgebras
  DerivedGeometry.DGExamples TensorProduct

/-- Over a field a semilinear map of a nonzero module that exhibits a base change along a map that
is not surjective is not surjective. -/
theorem not_surjective_of_isSemilinearBaseChange {R S M N : Type*} [CommRing R] [CommRing S]
    (hR : IsField R) {φ : R →+* S} (hφ : ¬Function.Surjective φ) [AddCommGroup M] [Module R M]
    [Nontrivial M] [AddCommGroup N] [Module S N] {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) :
    ¬Function.Surjective g := fun hs => hφ fun s => by
  let := hR.toField
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hb : IsBaseChange S
      ({ toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x } :
        M →ₗ[R] N) := hg
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual R M, f m ≠ 0 := by
    by_contra! h
    exact hm ((Module.forall_dual_apply_eq_zero_iff R m).1 h)
  obtain ⟨x, hx⟩ := hs (hb.equiv (s ⊗ₜ[R] m))
  have h1 : (1 : S) ⊗ₜ[R] x = s ⊗ₜ[R] m :=
    hb.equiv.injective (((hb.equiv_tmul 1 x).trans (one_smul _ _)).trans hx)
  have h2 : f x • (1 : S) = f m • s := by
    simpa using congrArg (fun t => TensorProduct.rid R S (LinearMap.lTensor S f t)) h1
  refine ⟨(f m)⁻¹ * f x, ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one] at h2
  change algebraMap R S ((f m)⁻¹ * f x) = s
  rw [map_mul, h2, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hf, map_one, one_mul]

/-- The components of the dual numbers with a closed `ε` of degree one are a field. -/
theorem isField_homologyZero_closedOdd : IsField closedOddDual.homologyZero := by
  have : Nontrivial closedOddDual.homologyZero := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    have := Module.subsingleton closedOddDual.homologyZero
      (closedOddDual.homologyModule ((1 : ℕ) : ℤ))
    exact @not_subsingleton _ nontrivial_homologyModule_odd this
  have hs : Function.Surjective
      ((zeroCycleClass closedOddDual).comp (algebraMap ℚ (zeroCycles closedOddDual))) := fun c => by
    obtain ⟨a, rfl⟩ := zeroCycleClass_surjective c
    obtain ⟨q, hq⟩ := a.2.1
    refine ⟨q, ?_⟩
    exact congrArg (zeroCycleClass closedOddDual)
      (Subtype.ext hq : algebraMap ℚ (zeroCycles closedOddDual) q = a)
  exact MulEquiv.isField (Field.toIsField ℚ)
    (RingEquiv.ofBijective _ ⟨RingHom.injective _, hs⟩).symm.toMulEquiv

/-- A flat map out of an algebra whose components are a field and whose first homotopy group is
not zero, not surjective on components. -/
theorem exists_flat_splittingEdge : ∃ e : (animatedAlgebras ℚ) _⦋1⦌,
    IsFlat e ∧ IsField ((piZeroChain e).obj (0 : Fin 2)) ∧ ¬Function.Surjective (piZeroMap e) ∧
      Nontrivial (homotopyGroup 1 e (0 : Fin 2)) := by
  let H := closedOddDual.homologyZero
  have hφ : (algebraMap H (Fin 2 → H)).Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨n, f, E, F, e₀, he₀, hflat, P, -⟩ := exists_standard_model (algebraMap H (Fin 2 → H)) hφ
  let R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} := ⟨closedOddDual, isSemifree_closedOddDual⟩
  let E' : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} := ⟨E, P.isSemifree R.2⟩
  let σ : (DGAlgebra ℚ) _⦋1⦌ := (algebraEdge (R := R) (S := E') F).edge
  have hσ : simplexMap σ (Fin.zero_le (1 : Fin 2)) = F := simplexMap_algebraEdge _
  refine ⟨(toAnimated ℚ).app (op ⦋1⦌) σ, (isFlat_toAnimated_iff σ).2 (by rw [hσ]; exact hflat),
    MulEquiv.isField isField_homologyZero_closedOdd (piZeroEquiv σ (0 : Fin 2)).symm.toMulEquiv,
    fun hs => ?_, (homotopyGroupEquiv σ (0 : Fin 2) 1).symm.toEquiv.nontrivial_congr.2 ?_⟩
  · have hn : Nontrivial H := ⟨isField_homologyZero_closedOdd.exists_pair_ne⟩
    obtain ⟨y, hy⟩ := hs (piZeroEquiv σ (1 : Fin 2) (e₀ fun i => if i = 0 then 1 else 0))
    obtain ⟨c, rfl⟩ := (piZeroEquiv σ (0 : Fin 2)).surjective y
    have h := (piZeroEquiv σ (1 : Fin 2)).injective
      ((piZeroEquiv_map σ (Fin.zero_le (1 : Fin 2)) c).trans hy)
    rw [hσ] at h
    have h' := e₀.injective ((he₀ c).trans h)
    exact one_ne_zero ((congrFun h' 0).symm.trans (congrFun h' 1))
  · exact nontrivial_homologyModule_odd

end StatementNotions.DGExamples
