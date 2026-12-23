/-
Finitely many curves meet every piece of the complement of a multicurve.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Defs

/-!
# The pieces of a multicurve

When a multicurve has at most `N` curves, every multicurve lies in a maximal one, and the further
curves of that one meet every piece: a curve off the multicurve is one of them or crosses one.

## Main results

* `NormalSurfaces.Conjugacy.CurveData.exists_pieces_of_card_le`.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces.Conjugacy.CurveData

variable {A Γ : Type*} [Group A] [MulAction A Γ] (D : CurveData A Γ)

/-- At most `N` curves off a multicurve meet every piece of its complement. -/
theorem exists_pieces_of_card_le [DecidableEq Γ] {N : ℕ} {C : Finset Γ}
    (hcomm : ∀ c d, D.inter c d = D.inter d c) (hself : ∀ c, D.inter c c = 0)
    (hmulti : ∀ C, D.IsMulti C ↔ ∀ x ∈ C, ∀ y ∈ C, D.inter x y = 0)
    (hcard : ∀ C, D.IsMulti C → C.card ≤ N) (hC : D.IsMulti C) :
    ∃ Q : Finset Γ, Q.card ≤ N ∧ (∀ q ∈ Q, D.Off C q) ∧
      ∀ c, D.Off C c → ∃ q ∈ Q, D.Linked C q c := by
  classical
  obtain ⟨M, hCM, hM, hmax⟩ : ∃ M, C ⊆ M ∧ D.IsMulti M ∧
      ∀ L, D.IsMulti L → M ⊆ L → L.card ≤ M.card := by
    let p := fun n => ∃ M, C ⊆ M ∧ D.IsMulti M ∧ M.card = n
    obtain ⟨M, hCM, hM, hMn⟩ : p (Nat.findGreatest p N) :=
      Nat.findGreatest_spec (P := p) (hcard C hC) ⟨C, subset_rfl, hC, rfl⟩
    exact ⟨M, hCM, hM, fun L hL hML =>
      hMn ▸ Nat.le_findGreatest (hcard L hL) ⟨L, hCM.trans hML, hL, rfl⟩⟩
  refine ⟨M \ C, (Finset.card_le_card Finset.sdiff_subset).trans (hcard M hM),
    fun q hq => ⟨(Finset.mem_sdiff.1 hq).2, fun x hx =>
      (hmulti M).1 hM x (hCM hx) q (Finset.mem_sdiff.1 hq).1⟩, fun c hc => ?_⟩
  by_cases hcM : c ∈ M
  · exact ⟨c, Finset.mem_sdiff.2 ⟨hcM, hc.1⟩, ReflTransGen.refl⟩
  obtain ⟨q, hq, hqc⟩ : ∃ q ∈ M, D.inter q c ≠ 0 := by
    by_contra! hno
    have := hmax (insert c M) ((hmulti _).2 fun x hx y hy => ?_) (Finset.subset_insert c M)
    · rw [Finset.card_insert_of_notMem hcM] at this
      omega
    · rcases Finset.mem_insert.1 hx with rfl | hxM <;> rcases Finset.mem_insert.1 hy with rfl | hyM
      · exact hself _
      · rw [hcomm]; exact hno y hyM
      · exact hno x hxM
      · exact (hmulti M).1 hM x hxM y hyM
  have hqC : q ∉ C := fun h => hqc (hc.2 q h)
  exact ⟨q, Finset.mem_sdiff.2 ⟨hq, hqC⟩, ReflTransGen.single
    ⟨⟨hqC, fun x hx => (hmulti M).1 hM x (hCM hx) q hq⟩, hc, hqc⟩⟩

end NormalSurfaces.Conjugacy.CurveData
