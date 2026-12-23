/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Surface.IdealRealization.BoundaryFan

/-!
# The fans of the boundary sides

Every cusp on the boundary of a glued space of ideal triangles has one boundary side which leaves
it, so these cusps are indexed by the boundary sides; the fan of a cusp is determined by its
first side, and different fans have no common corner.

## Main definitions

* `Surface.IdealRealization.cuspCorners`: the corners of the fan which starts with a side.

## Main statements

* `Surface.IdealRealization.exists_isBoundaryFan_first`: every boundary side starts a fan.
* `Surface.IdealRealization.IsBoundaryFan.eq_of_base_eq`: one cusp has one fan.
* `Surface.IdealRealization.eq_of_mem_cuspCorners`: the fans are disjoint.
-/

open Set Function

noncomputable section

namespace Surface.IdealRealization

open ClosurePattern

variable {F E : Type*} [Finite F] {side : F → Fin 3 → E} {hs : SideLeTwo side}
  {c₀ c₀' : (F ⊕ F) × Fin 3} {n n' : ℕ} {a a' : ℕ → F} {k k' : ℕ → Fin 3}

/-- A corner of a fan is reached from the origin of its cusp in as many steps as its number. -/
theorem IsBoundaryFan.iterate_origin (h : IsBoundaryFan hs c₀ n a k) {j : ℕ} (hj : j < n) :
    (doublePerm hs)^[j] (CuspCycle.origin (doublePerm hs) mirrorCorner (leftCorners F) c₀) =
      (Sum.inl (a j), k j) := by
  have hm := (CuspCycle.isMixed_congr (h.base_eq j hj)).2 h.isMixed
  have := hm.iterate_pos
  rwa [h.pos_eq j hj, CuspCycle.origin_congr (h.base_eq j hj)] at this

/-- **One cusp has one fan.** -/
theorem IsBoundaryFan.eq_of_base_eq (h : IsBoundaryFan hs c₀ n a k)
    (h' : IsBoundaryFan hs c₀' n' a' k') {j j' : ℕ} (hj : j < n) (hj' : j' < n')
    (he : CuspCycle.base (doublePerm hs) (Sum.inl (a j), k j) =
      CuspCycle.base (doublePerm hs) (Sum.inl (a' j'), k' j')) :
    n = n' ∧ ∀ i < n, a i = a' i ∧ k i = k' i := by
  rw [h.base_eq j hj, h'.base_eq j' hj'] at he
  have hn : n = n' := by
    have := CuspCycle.per_eq_of_base_eq (doublePerm hs) he
    rw [h.per_eq, h'.per_eq] at this
    omega
  refine ⟨hn, fun i hi => ?_⟩
  have h1 := h.iterate_origin hi
  rw [CuspCycle.origin_congr he, h'.iterate_origin (hn ▸ hi)] at h1
  exact ⟨Sum.inl_injective (Prod.mk.inj h1).1.symm, (Prod.mk.inj h1).2.symm⟩

/-- A boundary side is the first side of the fan of the cusp which it leaves. -/
theorem exists_isBoundaryFan_first (hs : SideLeTwo side) (b : BoundarySide side) :
    ∃ (c₀ : (F ⊕ F) × Fin 3) (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3),
      IsBoundaryFan hs c₀ n a k ∧ (a 0, k 0) = b.1 := by
  have hm := isMixed_of_isBoundarySide hs b.2
  obtain ⟨n, a, k, h⟩ := exists_isBoundaryFan hs hm
  refine ⟨_, n, a, k, h, ?_⟩
  have hpos := (isReflection_doublePerm hs).pos_eq_zero (inl_mem_leftCorners b.1.1 b.1.2)
    (doublePerm_mirrorCorner_of_isBoundarySide hs b.2)
  have h1 := hm.iterate_pos
  rw [hpos, h.iterate_origin h.pos] at h1
  exact Prod.ext (Sum.inl_injective (Prod.mk.inj h1).1) (Prod.mk.inj h1).2

/-- The corners of the fan whose first side is `b`. -/
def cuspCorners (hs : SideLeTwo side) (b : BoundarySide side) : Set (F × Fin 3) :=
  {c | ∃ (c₀ : (F ⊕ F) × Fin 3) (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3),
    IsBoundaryFan hs c₀ n a k ∧ (a 0, k 0) = b.1 ∧ ∃ i < n, (a i, k i) = c}

/-- The corners of a fan are those of the fan of its first side. -/
theorem IsBoundaryFan.mem_cuspCorners_iff (h : IsBoundaryFan hs c₀ n a k) {b : BoundarySide side}
    (hb : (a 0, k 0) = b.1) {c : F × Fin 3} :
    c ∈ cuspCorners hs b ↔ ∃ i < n, (a i, k i) = c := by
  refine ⟨?_, fun hc => ⟨c₀, n, a, k, h, hb, hc⟩⟩
  rintro ⟨c₁, n₁, a₁, k₁, h₁, hb₁, i, hi, rfl⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj (hb.trans hb₁.symm)
  obtain ⟨rfl, heq⟩ := h.eq_of_base_eq h₁ h.pos h₁.pos (by rw [e1, e2])
  exact ⟨i, hi, Prod.ext (heq i hi).1 (heq i hi).2⟩

/-- A condition on the corners of a fan is one on its set of corners. -/
theorem IsBoundaryFan.forall_cuspCorners_iff (h : IsBoundaryFan hs c₀ n a k)
    {b : BoundarySide side} (hb : (a 0, k 0) = b.1) {p : F × Fin 3 → Prop} :
    (∀ c ∈ cuspCorners hs b, p c) ↔ ∀ i < n, p (a i, k i) := by
  simp only [h.mem_cuspCorners_iff hb]
  exact ⟨fun hp i hi => hp _ ⟨i, hi, rfl⟩, fun hp c ⟨i, hi, e⟩ => e ▸ hp i hi⟩

/-- Every fan has a corner. -/
theorem cuspCorners_nonempty (hs : SideLeTwo side) (b : BoundarySide side) :
    (cuspCorners hs b).Nonempty := by
  obtain ⟨c₀, n, a, k, h, hb⟩ := exists_isBoundaryFan_first hs b
  exact ⟨_, (h.mem_cuspCorners_iff hb).2 ⟨0, h.pos, rfl⟩⟩

/-- **The fans are disjoint.** -/
theorem eq_of_mem_cuspCorners {b b' : BoundarySide side} {c : F × Fin 3}
    (hc : c ∈ cuspCorners hs b) (hc' : c ∈ cuspCorners hs b') : b = b' := by
  obtain ⟨c₀, n, a, k, h, hb, i, hi, rfl⟩ := hc
  obtain ⟨c₁, n₁, a₁, k₁, h₁, hb₁, i₁, hi₁, e⟩ := hc'
  obtain ⟨-, heq⟩ := h.eq_of_base_eq h₁ hi hi₁ (by rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2])
  exact Subtype.ext (by rw [← hb, ← hb₁, (heq 0 h.pos).1, (heq 0 h.pos).2])

end Surface.IdealRealization
