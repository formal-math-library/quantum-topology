import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.Automorphisms
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.BaseChange
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Changes of level frames

Matrices over the polynomials in the coordinate modulo its `N`-th power change families of sections
on the `N`-fold zeros of the coordinate.  For a level frame this is a basis over the parameters of
all families of sections.  Maps of families, and derivations along them, commute with changes.

## Main definitions

* `SatakeTheory.MainEquivalence.LevelAlgebra`: the matrices.
* `SatakeTheory.MainEquivalence.changeFrame`: the changes of a family of sections.

## Main results

* `SatakeTheory.MainEquivalence.IsLevelFrame.isBaseChange_changeFrame`: the changes of a level frame.
-/

noncomputable section

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open Polynomial
open scoped TensorProduct

namespace SatakeTheory

variable {k H R S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {f : R →ₐ[k] S}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C S}

namespace MainEquivalence

open CoarseFunctor

/-- The changes of level frames. -/
abbrev LevelAlgebra (k : Type*) [Field k] (N ℓ : ℕ) : Type _ :=
  Matrix (Fin ℓ) (Fin ℓ) (k[X] ⧸ Ideal.span {(X : k[X]) ^ N})

variable {ℓ N : ℕ}

/-- The polynomials in the coordinate modulo its `N`-th power act on the sections on its `N`-fold
zeros. -/
def levelAction (T : TwoChartTorsor H C R) (c : Fin n → Fin n → H) (N : ℕ) :
    k[X] ⧸ Ideal.span {(X : k[X]) ^ N} →+*
      Module.End R (EvalModule T.P₀ c (Ideal.span {C.t ^ N})) :=
  Ideal.Quotient.lift _ (RingHom.comp (Module.toModuleEnd R (S := R ⊗[k] C.A₀) _)
    ((Algebra.TensorProduct.includeRight.comp (aeval C.t) : k[X] →ₐ[k] R ⊗[k] C.A₀) :
      k[X] →+* R ⊗[k] C.A₀)) fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    refine LinearMap.ext fun e => ?_
    obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
    refine (EvalModule.mk_eq_zero _ _ _).2 (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ?_)
      trivial)
    have h : aeval C.t (q * X ^ N) = aeval C.t q * C.t ^ N := by simp
    exact h ▸ Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- The action of a polynomial. -/
theorem levelAction_mk (p : k[X]) (e : EvalModule T.P₀ c (Ideal.span {C.t ^ N})) :
    levelAction T c N (Ideal.Quotient.mk _ p) e = ((1 : R) ⊗ₜ[k] aeval C.t p) • e :=
  rfl

/-- The action is linear over the constants. -/
theorem levelAction_smul (a : k) (p : k[X] ⧸ Ideal.span {(X : k[X]) ^ N})
    (e : EvalModule T.P₀ c (Ideal.span {C.t ^ N})) :
    levelAction T c N (a • p) e = a • levelAction T c N p e := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  have : IsScalarTower k (R ⊗[k] C.A₀) (EvalModule T.P₀ c (Ideal.span {C.t ^ N})) :=
    .of_algebraMap_smul fun _ _ => rfl
  have h : a • Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ N}) p = Ideal.Quotient.mk _ (a • p) :=
    rfl
  rw [h, levelAction_mk, levelAction_mk, map_smul, TensorProduct.tmul_smul, smul_assoc]

/-- The combinations of a family of sections. -/
def changeSection (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})) :
    (Fin ℓ → k[X] ⧸ Ideal.span {(X : k[X]) ^ N}) →ₗ[k]
      EvalModule T.P₀ c (Ideal.span {C.t ^ N}) where
  toFun m := ∑ i, levelAction T c N (m i) (φ i)
  map_add' m m' := by simp [Finset.sum_add_distrib]
  map_smul' a m := by simp [levelAction_smul, Finset.smul_sum]

/-- **The changes of a family of sections** by matrices. -/
def changeFrame (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})) :
    LevelAlgebra k N ℓ →ₗ[k] Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N}) :=
  (changeSection φ).compLeft (Fin ℓ) ∘ₗ
    (Matrix.transposeLinearEquiv (Fin ℓ) (Fin ℓ) k _).toLinearMap

/-- The sections of a changed family. -/
theorem changeFrame_apply (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N}))
    (M : LevelAlgebra k N ℓ) (j : Fin ℓ) :
    changeFrame φ M j = ∑ i, levelAction T c N (M i j) (φ i) :=
  rfl

/-- A linear map that takes a basis to a basis is a change of scalars. -/
private theorem isBaseChange_of_basis {V W ι : Type*} [Fintype ι] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W] (q : Module.Basis ι k V)
    (b : Module.Basis ι R W) {ε : V →ₗ[k] W} (h : ∀ i, ε (q i) = b i) : IsBaseChange R ε := by
  refine (congrArg (IsBaseChange R) (q.ext fun i => ?_)).mp
    ((IsBaseChange.of_fintype_basis k b).comp_equiv q.equivFun _)
  classical
  have hq : q.equivFun (q i) = Pi.single i 1 := funext fun j => by
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hq, Fintype.linearCombination_apply_single,
    one_smul, h]

/-- **The changes of a level frame** are a basis of the families of sections. -/
theorem IsLevelFrame.isBaseChange_changeFrame
    {φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})} (hφ : IsLevelFrame T φ) :
    IsBaseChange R (changeFrame φ) := by
  classical
  obtain ⟨b, hb⟩ := hφ
  let p : Module.Basis (Fin N) k (k[X] ⧸ Ideal.span {(X : k[X]) ^ N}) :=
    (AdjoinRoot.powerBasis' (monic_X_pow N)).basis.reindex (finCongr (natDegree_X_pow N))
  have hp (a : Fin N) : p a = Ideal.Quotient.mk _ (X ^ (a : ℕ)) :=
    ((AdjoinRoot.powerBasis' (monic_X_pow N)).basis.reindex_apply _ a).trans
      ((AdjoinRoot.powerBasis' (monic_X_pow N)).basis_eq_pow _)
  refine ((isBaseChange_of_basis (Pi.basis fun _ : Fin ℓ => p)
    (b.reindex ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)) fun i => ?_).finitePow
      (Fin ℓ)).comp_equiv (Matrix.transposeLinearEquiv (Fin ℓ) (Fin ℓ) k _) _
  rw [Module.Basis.reindex_apply, hb, Pi.basis_apply]
  refine (Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _) fun l _ hl => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hl, map_zero, LinearMap.zero_apply]
  · rw [Pi.single_eq_same, hp, levelAction_mk, map_pow, aeval_X, Algebra.TensorProduct.tmul_pow,
      one_pow]
    rfl

/-- Changes compose. -/
theorem changeFrame_changeFrame (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N}))
    (M M' : LevelAlgebra k N ℓ) :
    changeFrame (changeFrame φ M) M' = changeFrame φ (M * M') := by
  funext j
  simp only [changeFrame_apply, Matrix.mul_apply, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, map_mul]
  rfl

/-- Maps of families commute with changes. -/
theorem map_changeFrame (h : TwoChartTorsor.Hom f T T')
    (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})) (M : LevelAlgebra k N ℓ) (j : Fin ℓ) :
    EvalModule.map h.hom₀ (changeFrame φ M j) =
      changeFrame (fun i ↦ EvalModule.map h.hom₀ (φ i)) M j := by
  rw [changeFrame_apply, changeFrame_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (M i j)
  rw [← hp, levelAction_mk, levelAction_mk, EvalModule.map_smul]
  simp

/-- Derivations along maps of families commute with changes. -/
theorem eval₀_changeFrame {h : TwoChartTorsor.Hom f T T'} (D : FamilyDerivation h)
    (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})) (M : LevelAlgebra k N ℓ) (j : Fin ℓ) :
    D.eval₀ (changeFrame φ M j) = changeFrame (fun i ↦ D.eval₀ (φ i)) M j := by
  rw [changeFrame_apply, changeFrame_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (M i j)
  rw [← hp, levelAction_mk, levelAction_mk, FamilyDerivation.eval₀_tmul_smul]

end MainEquivalence

end SatakeTheory
