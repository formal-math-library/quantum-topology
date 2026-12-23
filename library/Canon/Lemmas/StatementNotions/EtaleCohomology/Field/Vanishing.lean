/-
Étale cohomology of units: fields of dimension at most one.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Field.Norm
import Canon.Lemmas.StatementNotions.EtaleCohomology.Field.Tower
import Mathlib.FieldTheory.IsSepClosed

/-!
# The cohomology of the units of a field of dimension at most one

Let `L` be a field such that norms are surjective for all finite extensions of finite extensions of
`L`, for example an algebraic extension of the function field of a curve over an algebraically
closed field. Then the étale cohomology of the units of `L` vanishes in positive degrees.

## Main results

* `EtaleCohomology.UnitsResolution.exists_d_eq_of_hasSurjectiveNorms`.
* `EtaleCohomology.UnitsResolution.exists_d_eq_of_isAlgebraic`.
-/

universe u

open Function Module

namespace StatementNotions

/-- A nonzero étale algebra over a field maps to a finite Galois extension. -/
theorem Algebra.Etale.exists_isGalois (L S : Type u) [Field L] [CommRing S] [Algebra L S]
    [Algebra.Etale L S] [Nontrivial S] : ∃ (M : Type u) (_ : Field M) (_ : Algebra L M),
      FiniteDimensional L M ∧ IsGalois L M ∧ Nonempty (S →ₐ[L] M) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite L S := Algebra.FormallyUnramified.finite_of_free L S
  have : Algebra.FormallyUnramified L (S ⧸ m) :=
    .of_surjective (Ideal.Quotient.mkₐ L m) Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable L (S ⧸ m) := Algebra.FormallyUnramified.isSeparable L (S ⧸ m)
  let φ : S ⧸ m →ₐ[L] SeparableClosure L := IsSepClosed.lift
  let : Algebra (S ⧸ m) (SeparableClosure L) := φ.toAlgebra
  have : IsScalarTower L (S ⧸ m) (SeparableClosure L) := .of_algebraMap_eq' φ.comp_algebraMap.symm
  let M := IntermediateField.normalClosure L (S ⧸ m) (SeparableClosure L)
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(IsScalarTower.toAlgHom L (S ⧸ m) M).comp (Ideal.Quotient.mkₐ L m)⟩⟩

namespace EtaleCohomology

/-- **The cohomology of the units of a field with surjective norms vanishes.** -/
theorem UnitsResolution.exists_d_eq_of_hasSurjectiveNorms {k : Type u} [CommRing k]
    (J : UnitsResolution k) {n : ℕ} : ∀ {L : Type u} [Field L] [Algebra k L],
      HasSurjectiveNorms L → ∀ {x : J.obj (n + 1) L}, J.d (n + 1) L x = 0 → ∃ y, J.d n L y = x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L _ _ hL x hx
  obtain ⟨S, _, _, _, _, _, _, y, hy⟩ := J.exists_cover x hx
  have : Nontrivial S := (TensorProduct.lid L S).symm.toEquiv.nontrivial
  obtain ⟨M, _, _, _, _, ⟨φ⟩⟩ := Algebra.Etale.exists_isGalois L S
  let : Algebra k M := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L M := .of_algebraMap_eq fun _ => rfl
  refine J.exists_d_eq_of_isGalois (fun i hi M _ _ hM x hx => ih i hi hM hx) hL M
    (y := J.map n (φ.restrictScalars k) y) ?_
  rw [J.d_map, hy, ← J.map_comp]
  congr 2
  exact AlgHom.ext fun a => φ.commutes a

/-- Norms are surjective over algebraic extensions of the function field of a curve. -/
theorem hasSurjectiveNorms_of_isAlgebraic (K K' : Type*) {L : Type u} [Field K] [IsAlgClosed K]
    [Field K'] [Algebra K K'] [CurveField.IsCurveField K K'] [Field L] [Algebra K' L]
    [Algebra.IsAlgebraic K' L] : HasSurjectiveNorms L := by
  intro F M _ _ _ _ _ _
  let : Algebra K' F := ((algebraMap L F).comp (algebraMap K' L)).toAlgebra
  have : IsScalarTower K' L F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic K' F := .trans K' L F
  exact CurveTorsor.norm_surjective_of_isAlgebraic K K'

/-- The cohomology of the units of an algebraic extension of the function field of a curve over an
algebraically closed field vanishes. -/
theorem UnitsResolution.exists_d_eq_of_isAlgebraic {k : Type u} [CommRing k] (J : UnitsResolution k)
    (K K' : Type*) {L : Type u} [Field K] [IsAlgClosed K] [Field K'] [Algebra K K']
    [CurveField.IsCurveField K K'] [Field L] [Algebra K' L] [Algebra.IsAlgebraic K' L] [Algebra k L]
    {n : ℕ} {x : J.obj (n + 1) L} (hx : J.d (n + 1) L x = 0) : ∃ y, J.d n L y = x :=
  J.exists_d_eq_of_hasSurjectiveNorms (hasSurjectiveNorms_of_isAlgebraic K K') hx

end EtaleCohomology

end StatementNotions
