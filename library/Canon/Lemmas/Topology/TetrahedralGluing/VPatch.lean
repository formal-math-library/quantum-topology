/-
Three tetrahedra in place of one.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.ReplacementLinks
import Canon.Lemmas.Topology.TetrahedralGluing.Surgery

/-!
# Thickening a tetrahedron

A tetrahedron is replaced by three with the same four corners, glued in a row by the identity of
the labels along two faces each.  The first keeps the faces `2` and `3` on the boundary, the last
the faces `0` and `1`: the edges `01` and `23` keep degree one, the other four get degree three,
and two new edges of degree two appear.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

/-- Three tetrahedra in a row with the four ports of one. -/
def thickTetrahedron : Patch (Fin 3) (Fin 4) where
  partner
    | .inl (k, a) =>
      if a.val < 2 then (if k = 2 then .inr a else .inl (1 - k, a))
      else (if k = 0 then .inr a else .inl (if k = 1 then 2 else 1, a))
    | .inr a => .inl (if a.val < 2 then 2 else 0, a)
  map
    | .inl (k, a) => if a.val < 2 ∧ k = 2 ∨ ¬a.val < 2 ∧ k = 0 then swap a 3 else 1
    | .inr a => swap a 3
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port _ := rfl

/-- The end pairs of thickening. -/
def thickReplacement : Replacement tetrahedron thickTetrahedron (Fin 4) where
  depth := 2
  fwd x := (if x.2.1.val ≥ 2 ∧ x.2.2.val ≥ 2 then 2 else 0, x.2)
  extra := ![(2, 0, 1), (2, 1, 0), (0, 2, 3), (0, 3, 2)]
  back y :=
    if y.1 ≠ 0 ∧ y.2.1.val < 2 ∧ y.2.2.val < 2 ∧ y.2.1 ≠ y.2.2 then
      .inr (if y.2.1 = 0 then 0 else 1)
    else if y.1 ≠ 2 ∧ y.2.1.val ≥ 2 ∧ y.2.2.val ≥ 2 ∧ y.2.1 ≠ y.2.2 then
      .inr (if y.2.1 = 2 then 2 else 3)
    else .inl (0, y.2)
  merged := []
  fwd_inner := by decide +kernel
  fwd_port := by decide +kernel
  fwd_merged := by decide +kernel
  fwd_kind := by decide +kernel
  fwd_tail := by decide +kernel
  fwd_reverse := by decide +kernel
  extra_reverse := by decide +kernel
  back_inner := by decide +kernel
  back_port := by decide +kernel
  back_fwd := by decide +kernel
  back_extra := by decide +kernel
  fwd_back := by decide +kernel

/-- The labels for counting in thickening. -/
def thickTally : Replacement.Tally thickReplacement where
  label d := some (0, d.2)
  rep c := c
  tailLabel k := some (0, k)
  label_near := by decide +kernel
  label_none := by decide +kernel
  rep_near := by decide +kernel
  tail_near := by decide +kernel
  tail_none := by decide +kernel

/-- Thickening changes no deficit. -/
theorem thickTally_surplus : ∀ r, thickTally.surplus r = 0 := by
  decide +kernel

end Patch

/-- Every tetrahedron can be singled out with any order of its corners. -/
theorem exists_relabel_eq_tetrahedron {σ : Type} (K : TetrahedralGluing σ) (t : σ)
    (ρ : Perm (Fin 4)) :
    ∃ (τ : Type) (e : σ ≃ τ ⊕ Fin 1) (π : σ → Perm (Fin 4)) (C : Context τ (Fin 4)),
      K.relabel e π = Patch.tetrahedron.assemble C ∧ e t = .inr 0 ∧ π t = ρ ∧
        ∀ s, s ≠ t → π s = 1 := by
  classical
  let e : σ ≃ {s : σ // s ≠ t} ⊕ Fin 1 :=
    { toFun := fun s => if h : s = t then .inr 0 else .inl ⟨s, h⟩
      invFun := Sum.elim Subtype.val fun _ => t
      left_inv := fun s => by
        dsimp only
        split_ifs with h <;> simp [*]
      right_inv := fun x => by
        rcases x with ⟨s, h⟩ | i
        · simp [h]
        · simp [Subsingleton.elim i 0] }
  let π : σ → Perm (Fin 4) := fun s => if s = t then ρ else 1
  obtain ⟨C, hC⟩ := Patch.tetrahedron.exists_eq_assemble (K.relabel e π) fun i g h => by
    simp [Patch.tetrahedron] at h
  exact ⟨_, e, π, C, hC, by simp [e], by simp [π], fun s h => by simp [π, h]⟩

end TetrahedralGluing
