/-
Quantum Frobenius on functions as a map of coend algebras.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.CoendExists
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.GeneralLinear
import Canon.Lemmas.QuantumGroup.ReflectionCoend.Bijective
import Canon.Lemmas.QuantumGroup.ReflectionCoend.CoendMatrices
import Canon.Lemmas.QuantumGroup.ReflectionCoend.VectorLoop

/-!
# Quantum Frobenius on functions as a map of coend algebras

Let `q` be a root of unity of odd order `ℓ > 1`.  The functions `O_q(GL_N)` on the quantum group are
the coend algebra `∫^V V* ⊗ V` of `Rep_q(GL_N)`, with maps `c_V : V* ⊗ V → O_q(GL_N)`, and quantum
Frobenius `Fr` gives the map `i : O(GL_N) → O_q(GL_N)` with `i (c_V (φ ⊗ v)) = c_{Fr* V} (φ ⊗ v)`
for the representations `V` of `GL_N`.

* `QuantumGroup.ReflectionCoend.reflectionFrobenius_coendMap`: the coend algebra is the reflection
  equation algebra, and `i` is `QuantumGroup.reflectionFrobenius`.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct ChainFactorization BraidedCategory
open FurtherNotions.ModuliAlgebra StatementNotions StatementNotions.SmallHopf
open ChainFactorization.IsFrobeniusMap (pullFree smallInvariants_pullFree)
open QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius ShortProofs.CharacterVariety.Model
open FurtherTheorems.PuncturedSurface Module.GeneralLinearBasis ShortProofs

noncomputable section

namespace QuantumGroup.ReflectionCoend

variable {N : ℕ} {q : ℂˣ}

/-- The entries of a matrix on the vector representation are its coefficients. -/
theorem entryMatrix_revBasis {B : Type*} [Ring B] [Algebra ℂ B]
    (X : Module.End ℂ (glVector N q).obj.V ⊗[ℂ] B) (i j : Fin N) :
    FurtherNotions.ModuliAlgebra.entryMatrix (revBasis N q) X i j =
      coef X (Pi.single j.rev 1 : Fin N → ℂ) (LinearMap.proj i.rev : (Fin N → ℂ) →ₗ[ℂ] ℂ) := by
  induction X with
  | zero => simp [coef]
  | add s t hs ht =>
    simp only [coef] at hs ht ⊢
    simp only [map_add, Matrix.add_apply, LinearMap.add_apply, hs, ht]
  | tmul f b =>
    rw [entryMatrix_tmul, Matrix.map_apply, toMatrix_revBasis, coef_tmul, Algebra.smul_def]
    rfl

local instance : BraidedCategory (LocallyFiniteLusztigRep (gl N) ℂ q) := reversed (glData N q)

variable (N) in
/-- **`reflectionFrobenius` is the map `i` of coend algebras.**  The functions `O_q(GL_N)` on the
quantum group are the coend algebra `A` of `Rep_q(GL_N)`, with the maps `c_V : V* ⊗ V → A`, for the
braiding whose R-matrix on `ℂ^N ⊗ ℂ^N` is that of the reflection equation
(`QuantumGroup.ReflectionCoend.isGlFamily_crossing`).  An isomorphism `e` of algebras from the
reflection equation algebra to `A` takes the generators to the elements `c_V (φ ⊗ v)` of the vector
representation `V`.  Under `e` and the identification `c` of the coordinates of `GL_N` with matrix
coefficients, `reflectionFrobenius` takes the coefficient `c_V (φ ⊗ v)` of every finite-dimensional
representation `V` of `GL_N` to `c_{Fr* V} (φ ⊗ v)`: it is the map to which the tensor structure of
`Fr*` corresponds by adjunction.  Both `c` and `e` number the standard basis in reversed order. -/
theorem reflectionFrobenius_coendMap {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) : Nonempty (CoendAlgebra (LocallyFiniteLusztigRep (gl N) ℂ q)) ∧
    ∃ c : CoordRing ℂ N ≃ₐ[ℂ] ClassicalFunctions (gl N),
      (∀ i j : Fin N, c (glGen N i j) = ClassicalFunctions.coeff (OpenCell.vector N)
        (Pi.single j.rev 1 : Fin N → ℂ) (LinearMap.proj i.rev : (Fin N → ℂ) →ₗ[ℂ] ℂ)) ∧
      ∀ A : CoendAlgebra (LocallyFiniteLusztigRep (gl N) ℂ q),
        ∃ e : ReflectionAlgebra q N ≃ₗ[ℂ] A.X.obj.V,
          e 1 = lin A.one (1 : ℂ) ∧ (∀ a b, e (a * b) = lin A.mul (e a ⊗ₜ[ℂ] e b)) ∧
          (∀ i j : Fin N, e (reflGen q N i j) = lin (A.ι (ofFree (glVector N q)))
            ((LinearMap.proj i.rev : (Fin N → ℂ) →ₗ[ℂ] ℂ) ⊗ₜ[ℂ] (Pi.single j.rev 1 : Fin N → ℂ))) ∧
          ∀ (V : ClassicalRep (gl N) ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
            e (reflectionFrobenius hℓ hℓ1 hq N (c.symm (ClassicalFunctions.coeff V v φ))) =
              lin (A.ι (ofFree (pullFree (isFrobeniusOrder_gl hℓ hℓ1 hq N) V))) (φ ⊗ₜ[ℂ] v) := by
  have hG := isFrobeniusOrder_gl hℓ hℓ1 hq N
  obtain ⟨c, hc⟩ := exists_algEquiv_classicalFunctions (N := N)
  refine ⟨nonempty_coendAlgebra (gl N) q, c, hc, fun A => ?_⟩
  let _ := monCoend A
  have hR := (isRMatrixFamily_rFamily (glData N q)).isRMatrixFamily_crossing false
  have hX := isLoopFamily_coend A (braidLin_reversed (glData N q))
  obtain ⟨p, hp⟩ := exists_vectorLoop hR isGlFamily_crossing hX
  obtain ⟨L, hL⟩ := exists_pulledFunctions hG (fun V W h => crossing_eq_one hG false h) hX
  have h := map_comp_reflectionFrobenius hℓ hℓ1 hq hR isGlFamily_crossing hX hp hG hL
    (e := c.toAlgHom) hc
  let e := AlgEquiv.ofBijective p (bijective_of_isLoopFamily hG hX (iSup_entrySpan_coend A) hp
    (exists_functional_coend A (glData N q)))
  refine ⟨e.toLinearEquiv, map_one p, map_mul p, fun i j => ?_, fun V _ v φ => ?_⟩
  · refine (congrFun (congrFun hp i) j).trans ((entryMatrix_revBasis _ i j).trans ?_)
    exact coef_loopMat_id A (glVector N q) _ _
  · refine (AlgHom.congr_fun h _).trans ?_
    refine (congrArg L (c.apply_symm_apply _)).trans ((hL V v φ).trans ?_)
    exact coef_loopMat_id A (pullFree hG V) v φ

end QuantumGroup.ReflectionCoend
