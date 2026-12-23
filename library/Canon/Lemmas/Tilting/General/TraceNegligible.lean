/-
Indecomposable tilting modules of quantum dimension zero.
-/
import Canon.Lemmas.Tilting.General.RadicalNegligible
import Canon.Lemmas.Tilting.SphericalClass
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Indecomposable tilting modules of quantum dimension zero

## Main results

* `Tilting.id_mem_negligible_of_trace_K_twoRho_eq_zero`: over an algebraically closed field, the
  identity of an indecomposable tilting module of quantum dimension zero is negligible.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (ζ : kˣ)

omit [DecidableEq I] in
/-- Over an algebraically closed field, the identity of an indecomposable tilting module of
quantum dimension zero, that is, on which the trace of `K_{2ρ}` is zero, is negligible. -/
theorem id_mem_negligible_of_trace_K_twoRho_eq_zero [Algebra ℚ k] [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]
    [IsSpherical (isTilting C ζ).FullSubcategory] [IsAlgClosed k]
    {T : (isTilting C ζ).FullSubcategory} {x : I → ℤ}
    (hT : IsIndecomposableTilting C ζ x T.obj)
    (h : LinearMap.trace k T.obj.V
      (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) = 0) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T := by
  rw [id_mem_negligible_iff_dim_eq_zero C ζ hT, PivotalCategoryB.dim,
    IsSpherical.leftTrace_eq_rightTrace, RestrictedUq.rightTrace_eq_smul]
  have h1 : Hopf.quantumTraceB T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)
      (𝟙 T.obj : T.obj ⟶ T.obj).1 = 0 := (congrArg _ (LinearMap.comp_id _)).trans h
  exact (congrArg (fun c : k => c • 𝟙 (𝟙_ (isTilting C ζ).FullSubcategory)) h1).trans
    (zero_smul _ _)

end Tilting
