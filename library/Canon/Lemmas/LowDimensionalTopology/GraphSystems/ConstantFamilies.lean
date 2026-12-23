/-
Families without parameters.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Systems

/-!
# Constant families

A vertex whose isomorphisms act on the ends in finitely many ways is described by families without
parameters, one for each way.

## Main definitions

* `LowDimensionalTopology.GraphSystems.constFamily`.

## Main results

* `LowDimensionalTopology.GraphSystems.describes_constFamilies`.
* `LowDimensionalTopology.GraphSystems.primrec_constFamily`.

This file contains lemmas and auxiliary definitions only.
-/

open Computability Computability.IntegerSystem LowDimensionalTopology.AffineGluing

namespace LowDimensionalTopology.GraphSystems

/-- One way to act on the ends: each end with its image and matrix. -/
abbrev EndData : Type := List ((ℕ × ℕ) × Constants)

/-- The affine matrix without parameters. -/
def constEntries (A : Constants) : Entries :=
  ((([], A.1.1), ([], A.1.2)), (([], A.2.1), ([], A.2.2)))

/-- The family without parameters of one way to act. -/
def constFamily (l : EndData) : Family :=
  ((0, []), l.map fun a => (a.1, constEntries a.2))

/-- The values of a constant family are its data. -/
theorem agrees_constFamily_iff {l : EndData} {x : List ℤ} {σ : ℕ → ℕ}
    {M : ℕ → Matrix (Fin 2) (Fin 2) ℤ} : Agrees (constFamily l) x σ M ↔
      ∀ a ∈ l, σ a.1.1 = a.1.2 ∧ M a.1.1 = const a.2 := by
  have h : ∀ A, value (constEntries A) x = const A := fun A => by
    simp [value, const, constEntries, formValue, eval]
  simp only [Agrees, constFamily, List.forall_mem_map, List.not_mem_nil, false_imp_iff,
    imp_true_iff, true_and, h]

/-- **Finitely many ways to act are described by constant families.** -/
theorem describes_constFamilies {R : (ℕ → ℕ) → (ℕ → Matrix (Fin 2) (Fin 2) ℤ) → Prop}
    {ends : List ℕ} {L : List EndData} (hnodup : ∀ l ∈ L, (l.map fun a => a.1.1).Nodup)
    (hends : ∀ l ∈ L, ∀ e, (∃ a ∈ l, a.1.1 = e) ↔ e ∈ ends)
    (hreal : ∀ l ∈ L, ∀ σ M, (∀ a ∈ l, σ a.1.1 = a.1.2 ∧ M a.1.1 = const a.2) → R σ M)
    (hex : ∀ σ M, R σ M → ∃ l ∈ L, ∀ a ∈ l, σ a.1.1 = a.1.2 ∧ M a.1.1 = const a.2) :
    Describes R ends (L.map constFamily) where
  bounded := List.forall_mem_map.2 fun l _ =>
    ⟨fun e he => (List.not_mem_nil he).elim,
      List.forall_mem_map.2 fun a _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩⟩
  nodup := List.forall_mem_map.2 fun l hl => by
    rw [constFamily, List.map_map]
    exact hnodup l hl
  mem_ends := List.forall_mem_map.2 fun l hl e => by
    rw [← hends l hl e, constFamily]
    exact ⟨fun ⟨_, hb, he⟩ => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact ⟨a, ha, he⟩, fun ⟨a, ha, he⟩ => ⟨_, List.mem_map_of_mem ha, he⟩⟩
  realised := by
    intro F hF x σ M h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hF
    exact hreal l hl σ M (agrees_constFamily_iff.1 h)
  exists_family σ M h := by
    obtain ⟨l, hl, ha⟩ := hex σ M h
    exact ⟨constFamily l, List.mem_map_of_mem hl, [], agrees_constFamily_iff.2 ha⟩

section Computability

open Primrec

/-- The constant family is primitive recursive. -/
theorem primrec_constFamily : Primrec constFamily := by
  have he : Primrec constEntries :=
    Primrec.pair
      (Primrec.pair (Primrec.pair (Primrec.const []) (fst.comp fst))
        (Primrec.pair (Primrec.const []) (snd.comp fst)))
      (Primrec.pair (Primrec.pair (Primrec.const []) (fst.comp snd))
        (Primrec.pair (Primrec.const []) (snd.comp snd)))
  exact Primrec.pair (Primrec.const _)
    (list_map Primrec.id (Primrec.pair (fst.comp snd) (he.comp (snd.comp snd))).to₂)

end Computability

end LowDimensionalTopology.GraphSystems
