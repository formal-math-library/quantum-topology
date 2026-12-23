import Canon.Other.Proofs.Algebra.CommutatorSubmodule
import Canon.Other.Proofs.Algebra.MoritaBicategory.Context
import Canon.Other.Proofs.Lemmas.Category.FrobeniusTriple

/-!
# Transfer of symmetric traces along Morita contexts

A Morita context from `A` to `B` identifies `A ⧸ [A, A]` with `B ⧸ [B, B]`, so symmetric traces pass
from `A` to `B`.
-/

open CategoryTheory Bicategory
open scoped TensorProduct

universe u

namespace Canon

variable {k : Type u} [CommRing k]

section Commutators

variable {A : Type u} [Ring A] [Algebra k A]

/-- A symmetric trace vanishes on commutators. -/
lemma IsSymmetricTrace.commutatorSubmodule_le {l : A →ₗ[k] k} (hl : IsSymmetricTrace l) :
    commutatorSubmodule k A ≤ LinearMap.ker l := by
  rw [commutatorSubmodule, Submodule.span_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simp [hl a b]

/-- The trace of a symmetric Frobenius algebra is symmetric. -/
lemma FrobeniusTriple.IsSymmetric.trace {F : FrobeniusTriple k A} (hF : F.IsSymmetric) :
    IsSymmetricTrace F.counit := hF

end Commutators

namespace Alg2

variable {A B : Alg2 k} (f : A ≌ B)

/-- The class in `B ⧸ [B, B]` of the pairing, as a function of the element of `A` that it
represents. -/
noncomputable def traceTransferMap : A →ₗ[k] B ⧸ commutatorSubmodule k B :=
  (cdesc (f := f.hom) (g := f.inv) ((counitPairing f).flip.compr₂ (commutatorSubmodule k B).mkQ)
    fun n b m => by
      simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, counitPairing_ract,
        counitPairing_lact]
      exact mkQ_commutatorSubmodule_comm _ _).comp
    (app f.unit.hom)

/-- `traceTransferMap` on the pairing of two elements. -/
lemma traceTransferMap_unitPairing (n : space f.inv) (m : space f.hom) :
    traceTransferMap f (unitPairing f n m) = (commutatorSubmodule k B).mkQ (counitPairing f m n) :=
  (congrArg _ (app_hom_app_inv f.unit (cmk f.hom f.inv n m))).trans
    ((cdesc_cmk f.hom f.inv _ _ n m).trans rfl)

/-- `traceTransferMap` vanishes on commutators. -/
lemma traceTransferMap_comm (a b : A) :
    traceTransferMap f (a * b) = traceTransferMap f (b * a) := by
  induction b using unitPairing_induction f with
  | zero => simp
  | pairing n m =>
    rw [← unitPairing_lact, ← unitPairing_ract, traceTransferMap_unitPairing,
      traceTransferMap_unitPairing, counitPairing_balance]
  | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]

/-- The map from `A ⧸ [A, A]` to `B ⧸ [B, B]` of a Morita context. -/
noncomputable def traceTransferHom :
    A ⧸ commutatorSubmodule k A →ₗ[k] B ⧸ commutatorSubmodule k B :=
  Submodule.liftQ _ (traceTransferMap f) <| by
    rw [commutatorSubmodule, Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    simp [traceTransferMap_comm f a b]

/-- `traceTransferHom` on the class of a pairing. -/
@[simp] lemma traceTransferHom_unitPairing (n : space f.inv) (m : space f.hom) :
    traceTransferHom f ((commutatorSubmodule k A).mkQ (unitPairing f n m)) =
      (commutatorSubmodule k B).mkQ (counitPairing f m n) :=
  traceTransferMap_unitPairing f n m

/-- The transfers along a context and along its reverse are inverse. -/
lemma traceTransferHom_symm (x : A ⧸ commutatorSubmodule k A) :
    traceTransferHom (AdjointEquivalence.symm f) (traceTransferHom f x) = x := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  induction a using unitPairing_induction f with
  | zero => simp
  | pairing n m =>
    rw [traceTransferHom_unitPairing]
    exact traceTransferHom_unitPairing (AdjointEquivalence.symm f) m n
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The isomorphism `A ⧸ [A, A] ≅ B ⧸ [B, B]` of a Morita context: it sends the class of the pairing
of `n` and `m` in `A` to the class of the pairing of `m` and `n` in `B`.

-/
noncomputable def traceTransfer : (A ⧸ commutatorSubmodule k A) ≃ₗ[k] B ⧸ commutatorSubmodule k B :=
  LinearEquiv.ofLinearMap (traceTransferHom f) (traceTransferHom (AdjointEquivalence.symm f))
    (LinearMap.ext fun x => traceTransferHom_symm (AdjointEquivalence.symm f) x)
    (LinearMap.ext (traceTransferHom_symm f))

/-- A symmetric trace transferred along a Morita context.

-/
noncomputable def transferTrace (l : A →ₗ[k] k) (hl : IsSymmetricTrace l) : B →ₗ[k] k :=
  (Submodule.liftQ (commutatorSubmodule k A) l hl.commutatorSubmodule_le).comp
    ((traceTransfer f).symm.toLinearMap.comp (commutatorSubmodule k B).mkQ)

/-- The transferred trace on a pairing is the trace of the opposite pairing. -/
@[simp] lemma transferTrace_counitPairing (l : A →ₗ[k] k) (hl : IsSymmetricTrace l)
    (m : space f.hom) (n : space f.inv) :
    transferTrace f l hl (counitPairing f m n) = l (unitPairing f n m) :=
  congrArg (Submodule.liftQ (commutatorSubmodule k A) l hl.commutatorSubmodule_le)
    (traceTransferHom_unitPairing (AdjointEquivalence.symm f) m n)

/-- The transferred trace is symmetric. -/
lemma isSymmetricTrace_transferTrace (l : A →ₗ[k] k) (hl : IsSymmetricTrace l) :
    IsSymmetricTrace (transferTrace f l hl) := fun x y => by
  simp only [transferTrace, LinearMap.comp_apply, mkQ_commutatorSubmodule_comm]

end Alg2

end Canon
