import Canon.Other.Proofs.Algebra.MoritaBicategory.Pairing
import Canon.Other.Proofs.Algebra.MoritaBicategory.Stellar
import Canon.Other.Proofs.Algebra.MoritaBicategory.TensorTransfer
import Canon.Other.Proofs.Algebra.MoritaBicategory.TraceTransfer

/-!
# Compatibility with symmetric Frobenius structures

A symmetric Frobenius structure passes along a Morita context through its trace and its copairing.
A Morita context is compatible with symmetric Frobenius structures if it carries trace to trace and
copairing to copairing, and a stellar structure is compatible with the trace if the two ways of
using its isomorphism before applying the trace agree.
-/

open CategoryTheory Bicategory
open scoped TensorProduct

universe u

namespace Canon

variable {k : Type u} [CommRing k]

namespace Alg2

variable {A B C : Alg2 k} (f : A ≌ B)

section Triple

variable (F : FrobeniusTriple k A) (hF : F.IsSymmetric)

/-- Applying the transferred trace to the first factor multiplies the two represented elements. -/
lemma transferTrace_rTensor_transferTensorMap (z z' : space (f.inv ≫ f.hom)) :
    TensorProduct.lid k B ((transferTrace f F.counit hF.trace).rTensor B
      (transferTensorMap f (F.isBicentralTensor hF) z z')) =
      counitMap f z' * counitMap f z := by
  induction z using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  | tmul m n =>
    induction z' using cmk_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_mul]
    | tmul m' n' =>
      obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
      have h := congrArg (fun a => counitPairing f (ract f.hom m' a) n)
        (F.sum_counit_mul_smul' hS (unitPairing f n' m))
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply] at h
      rw [transferTensorMap_cmk, hS]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        twistedPairing_apply, transferTrace_counitPairing, unitPairing_ract]
      rw [h, ← pairing_assoc, counitPairing_lact, counitMap_cmk, counitMap_cmk]

/-- Applying the transferred trace to the second factor multiplies the two represented elements. -/
lemma transferTrace_lTensor_transferTensorMap (z z' : space (f.inv ≫ f.hom)) :
    TensorProduct.rid k B ((transferTrace f F.counit hF.trace).lTensor B
      (transferTensorMap f (F.isBicentralTensor hF) z z')) =
      counitMap f z * counitMap f z' := by
  induction z using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | tmul m n =>
    induction z' using cmk_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul m' n' =>
      obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
      have h := congrArg (fun a => counitPairing f (ract f.hom m a) n')
        (F.sum_counit_mul_smul hS (unitPairing f n m'))
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply] at h
      rw [transferTensorMap_cmk, hS]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        twistedPairing_apply, transferTrace_counitPairing, unitPairing_ract]
      simp only [show ∀ i : A × A, F.counit (unitPairing f n m' * i.2) =
        F.counit (i.2 * unitPairing f n m') from fun i => hF _ _]
      rw [h, ← pairing_assoc, counitPairing_lact, counitMap_cmk, counitMap_cmk]

/-- A symmetric Frobenius structure transferred along a Morita context.

-/
noncomputable def transferTriple : FrobeniusTriple k B where
  counit := transferTrace f F.counit hF.trace
  copairing := transferTensor f (F.isBicentralTensor hF)
  central w := by
    rw [transferTensor, ← transferTensorMap_lact, ← transferTensorMap_ract, lact_counitRepr]
  counit_left := by
    rw [transferTensor, transferTrace_rTensor_transferTensorMap f F hF, counitMap_counitRepr,
        mul_one]
  counit_right := by
    rw [transferTensor, transferTrace_lTensor_transferTensorMap f F hF, counitMap_counitRepr,
        mul_one]

end Triple

/-- A Morita context between algebras with symmetric Frobenius structures is compatible with them
if the transferred trace is the trace of the target and the transferred copairing is its copairing.

-/
def IsFrobeniusCompatible (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
    (G : FrobeniusTriple k B) : Prop :=
  transferTrace f F.counit hF.trace = G.counit ∧
    transferTensor f (F.isBicentralTensor hF) = G.copairing

/-- Compatibility with the traces is enough, as the copairing is determined by the trace. -/
lemma isFrobeniusCompatible_iff (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
    (G : FrobeniusTriple k B) :
    IsFrobeniusCompatible f F hF G ↔
      ∀ m n, G.counit (counitPairing f m n) = F.counit (unitPairing f n m) := by
  refine ⟨fun h m n => by rw [← h.1, transferTrace_counitPairing], fun h => ?_⟩
  have ht : transferTrace f F.counit hF.trace = G.counit := LinearMap.ext fun b => by
    induction b using counitPairing_induction f with
    | zero => simp
    | pairing m n => rw [h, transferTrace_counitPairing]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine ⟨ht, ?_⟩
  exact congrArg FrobeniusTriple.copairing
    (FrobeniusTriple.counit_injective (a₁ := transferTriple f F hF) (a₂ := G) ht)

/-- A composite of compatible Morita contexts is compatible. -/
lemma IsFrobeniusCompatible.trans {f : A ≌ B} {g : B ≌ C}
    {F : FrobeniusTriple k A} {hF : F.IsSymmetric} {G : FrobeniusTriple k B}
    {hG : G.IsSymmetric} {H : FrobeniusTriple k C} (hf : IsFrobeniusCompatible f F hF G)
    (hg : IsFrobeniusCompatible g G hG H) :
    IsFrobeniusCompatible (AdjointEquivalence.trans f g) F hF H := by
  rw [isFrobeniusCompatible_iff] at hf hg ⊢
  have h : (counitPairing (AdjointEquivalence.trans f g)).compr₂ H.counit =
      ((unitPairing (AdjointEquivalence.trans f g)).flip).compr₂ F.counit := by
    refine transPairing_ext f g fun m' m n n' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, counitPairing_transMk,
      unitPairing_transMk, hg]
    rw [unitPairing_ract, hG.trace, ← counitPairing_ract, hf]
  exact fun m n => LinearMap.congr_fun₂ h m n

end Alg2

/-- A stellar structure is compatible with the trace of a Frobenius structure if the two linear
maps on `n ⊗ m` obtained by applying the isomorphism to the first or to the second factor, pairing
and taking the trace agree.

-/
def StellarStructure.IsCompatible {A : Alg2 k} (S : StellarStructure A)
    (F : FrobeniusTriple k A) : Prop :=
  ∀ n m, F.counit (Alg2.unitPairing S.context
      ((Alg2.toConjInv S.context).symm (Alg2.app S.swap.invIso.hom n)) m) =
    F.counit (Alg2.unitPairing S.context n
      ((Alg2.toConj S.context).symm (Alg2.app S.swap.homIso.hom m)))

end Canon
