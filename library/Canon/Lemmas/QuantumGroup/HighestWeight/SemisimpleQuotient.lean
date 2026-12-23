/-
Closing lemmas for the classification of the simple modules of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Simple
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.Lemmas.QuantumGroup.TypeOne
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Semisimple quotients of Verma modules and sums of simple highest weight modules

Two consequences of complete reducibility for the modules of `U_q(𝔤)`.

* `sSup_eq_of_isSemisimpleModule_quotient`: a proper submodule of a Verma module with a
  semisimple quotient is the greatest proper submodule.
* `exists_linearEquiv_pi_simpleModule`: a finite-dimensional semisimple module all of whose
  simple submodules are simple highest weight modules is a finite direct sum of such modules.
-/

namespace QuantumGroup

open Triangular

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
variable {q : kˣ} {R : LatticeDatum C Λ}

section Verma

variable {wt : Λ →+ ℤ} (hsep : ∀ w : List I, w ≠ [] → ∃ μ, (Uq.serreDatum k q R).wt w μ ≠ 1)

include hsep in
/-- A proper submodule of the Verma module whose quotient is a semisimple module is the sum of
all proper submodules. -/
theorem sSup_eq_of_isSemisimpleModule_quotient (J : Submodule (Uq k q R) (VermaModuleB q R wt))
    (hJ : J ≠ ⊤) [IsSemisimpleModule (Uq k q R) (VermaModuleB q R wt ⧸ J)] :
    sSup {N : Submodule (Uq k q R) (VermaModuleB q R wt) | N ≠ ⊤} = J := by
  set Nmax := sSup {N : Submodule (Uq k q R) (VermaModuleB q R wt) | N ≠ ⊤} with hNmax
  have hle : J ≤ Nmax := le_sSup hJ
  have hne : Nmax ≠ ⊤ := sSup_ne_top hsep
  refine le_antisymm ?_ hle
  obtain ⟨T, hT⟩ := exists_isCompl (Nmax.map J.mkQ)
  have hsurj : Function.Surjective J.mkQ := J.mkQ_surjective
  have hTtop : T.comap J.mkQ = ⊤ := by
    by_contra hcon
    have h1 : T.comap J.mkQ ≤ Nmax := le_sSup hcon
    have h2 : T ≤ Nmax.map J.mkQ := by
      rw [← Submodule.map_comap_eq_of_surjective hsurj T]
      exact Submodule.map_mono h1
    have h3 : T = ⊥ := by
      rw [eq_bot_iff, ← hT.inf_eq_bot]
      exact le_inf h2 le_rfl
    have h4 : Nmax.map J.mkQ = ⊤ := by
      rw [← hT.sup_eq_top, h3, sup_bot_eq]
    apply hne
    have h5 : (Nmax.map J.mkQ).comap J.mkQ = ⊤ := by rw [h4, Submodule.comap_top]
    rwa [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hle] at h5
  have hT' : T = ⊤ := by
    rw [← Submodule.map_comap_eq_of_surjective hsurj T, hTtop, Submodule.map_top,
      LinearMap.range_eq_top.mpr hsurj]
  have hbot : Nmax.map J.mkQ = ⊥ := by
    rw [eq_bot_iff, ← hT.inf_eq_bot, hT', inf_top_eq]
  intro m hm
  have : J.mkQ m ∈ Nmax.map J.mkQ := Submodule.mem_map_of_mem hm
  rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

end Verma

section DirectSum

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- A finite-dimensional semisimple module, each simple submodule of which is isomorphic to a
member of a family of simple highest weight modules, is isomorphic to a finite direct sum of
members of that family. -/
theorem exists_linearEquiv_pi_simpleModule [FiniteDimensional k V]
    [IsSemisimpleModule (Uq k q R) V] {J : Type*} (w : J → (Λ →+ ℤ))
    (hcls : ∀ N : Submodule (Uq k q R) V, IsSimpleModule (Uq k q R) N →
      ∃ j, Nonempty (N ≃ₗ[Uq k q R] SimpleModule q R (w j))) :
    ∃ (n : ℕ) (x : Fin n → J),
      Nonempty (V ≃ₗ[Uq k q R] ((j : Fin n) → SimpleModule q R (w (x j)))) := by
  have : Module.Finite (Uq k q R) V := Module.Finite.of_restrictScalars_finite k (Uq k q R) V
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (Uq k q R) V
  choose x hx using fun i => hcls (S i) (hS i)
  refine ⟨n, x, ⟨e ≪≫ₗ DFinsupp.linearEquivFunOnFintype ≪≫ₗ
    LinearEquiv.piCongrRight fun i => (hx i).some⟩⟩

/-- A submodule of a module of type 1 is of type 1, when `q` is not a root of unity. -/
theorem IsTypeOne.submodule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hV : IsTypeOne q R V)
    (N : Submodule (Uq k q R) V) : IsTypeOne q R N :=
  (isTypeOne_iff_iSup q R N).2 (iSup_weightSpace_submodule hq
    (S := {wt : Λ →+ ℤ | ∀ i, (C.d i : ℤ) ∣ wt (R.root i)}) ((isTypeOne_iff_iSup q R V).1 hV) N)

end DirectSum

end QuantumGroup
