/-
Quantum Frobenius on functions and the coefficients of the pull-backs.
-/
import Canon.Lemmas.QuantumGroup.ReflectionCoend.ClassicalFunctions
import Canon.Lemmas.QuantumGroup.ReflectionCoend.PowerMatrix
import Canon.Lemmas.QuantumGroup.ReflectionCoend.PulledFunctions

/-!
# Quantum Frobenius on functions and the coefficients of the pull-backs

* `QuantumGroup.ReflectionCoend.map_comp_reflectionFrobenius`: the map of the reflection algebra
  given by a loop family takes `reflectionFrobenius` to the coefficients of the pull-backs.
-/

open CategoryTheory MonoidalCategory TensorProduct ChainFactorization FurtherNotions.ModuliAlgebra
open ChainFactorization.IsFrobeniusMap (pullFree)
open QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius ShortProofs.CharacterVariety.Model
open FurtherTheorems.PuncturedSurface Module.GeneralLinearBasis

noncomputable section

namespace QuantumGroup.ReflectionCoend

variable {N ℓ : ℕ} {q : ℂˣ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- Quantum Frobenius on functions takes the coordinates to the coefficients of the powers. -/
theorem reflectionFrobenius_glGen (i j : Fin N) :
    reflectionFrobenius hℓ hℓ1 hq N (glGen N i j) = reflectionCoeff q N ℓ i j :=
  congrFun (congrFun (IsPowerMatrix.eq_reflectionCoeff (C := (glGen N).map
    (reflectionFrobenius hℓ hℓ1 hq N)) hℓ1
      (existsUnique_reflectionFrobenius hℓ hℓ1 hq N).choose_spec.1) i) j

variable {R : RFamily (gl N) ℂ q} {B : Type*} [Ring B] [Algebra ℂ B]
  {X : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- **Quantum Frobenius on functions gives the coefficients of the pull-backs.** -/
theorem map_comp_reflectionFrobenius (hR : IsRMatrixFamily R) (hV : IsGlFamily R)
    (hX : IsLoopFamily R X) {p : ReflectionAlgebra q N →ₐ[ℂ] B}
    (hp : (reflGen q N).map p = FurtherNotions.ModuliAlgebra.entryMatrix (revBasis N q)
      (X (glVector N q))) (hG : (gl N).IsFrobeniusOrder q)
    {L : ClassicalFunctions (gl N) →ₐ[ℂ] B}
    (hL : ∀ (V : ClassicalRep (gl N) ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
      L (ClassicalFunctions.coeff V v φ) = coef (X (pullFree hG V)) v φ)
    {e : CoordRing ℂ N →ₐ[ℂ] ClassicalFunctions (gl N)}
    (he : ∀ i j, e (glGen N i j) = OpenCell.entry i.rev j.rev) :
    p.comp (reflectionFrobenius hℓ hℓ1 hq N) = L.comp e := by
  obtain rfl : ℓ = orderOf q := by rw [hq.eq_orderOf, orderOf_units]
  refine algHom_ext_glGen (Matrix.ext fun i j => ?_)
  refine (congrArg p (reflectionFrobenius_glGen hℓ hℓ1 hq i j)).trans ?_
  refine (coef_pullVector hR hV hX hp hG i j).symm.trans ?_
  exact (hL (OpenCell.vector N) _ _).symm.trans (congrArg L (he i j).symm)

end QuantumGroup.ReflectionCoend
