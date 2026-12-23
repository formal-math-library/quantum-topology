/-
A free group acts freely on a tree.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The tree of a free group

The Cayley graph of a free group on its generators is a tree: whether the reduced word of `g⁻¹ w`
starts with the letter `a` changes only across the edge from `g` to `g a`, so every edge is a
bridge.  The group acts on it freely.

## Main results

* `NormalSurfaces.SeifertBase.isTree_mulCayley_freeGroup`.

This file contains auxiliary lemmas only.
-/

open SimpleGraph FreeGroup

namespace NormalSurfaces.SeifertBase

variable {α : Type*} [DecidableEq α]

/-- Multiplying by a generator on the right keeps the first letter, the edge at the start
excepted. -/
theorem head?_toWord_mul_of {a b : α} {c : FreeGroup α} (h : c ≠ 1 ∨ a ≠ b) :
    (c * of b).toWord.head? = some (a, true) ↔ c.toWord.head? = some (a, true) := by
  by_cases hl : c.toWord.getLast? = some (b, false)
  · obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.1 hl
    have hred : FreeGroup.IsReduced L := FreeGroup.IsReduced.infix (isReduced_toWord (x := c))
      (hL ▸ (List.prefix_append L _).isInfix)
    have hc : c * of b = mk L := by
      rw [← mk_toWord (x := c), hL, FreeGroup.of, mul_mk, List.append_assoc]
      exact Quot.sound (by simpa using FreeGroup.Red.Step.not (L₁ := L) (L₂ := []) (x := b) (b := false))
    rw [hc, toWord_mk, hred.reduce_eq, hL]
    cases L with
    | nil => simp
    | cons x L => simp
  · have hred : FreeGroup.IsReduced (c.toWord ++ [(b, true)]) := by
      rw [FreeGroup.IsReduced, List.isChain_append]
      refine ⟨isReduced_toWord, List.isChain_singleton _, ?_⟩
      rintro ⟨x, s⟩ hx y hy
      cases List.mem_singleton.1 (List.mem_of_mem_head? hy)
      rintro rfl
      cases s
      · exact absurd hx hl
      · rfl
    rw [toWord_mul, toWord_of, hred.reduce_eq]
    cases hw : c.toWord with
    | nil =>
      have h1 : c = 1 := toWord_injective (by rw [hw, toWord_one])
      simp [(h.resolve_left (fun h' => h' h1)).symm]
    | cons x L => simp

/-- **The Cayley graph of a free group on its generators is a tree.** -/
theorem isTree_mulCayley_freeGroup :
    (mulCayley (Set.range (of : α → FreeGroup α))).IsTree := by
  set T := mulCayley (Set.range (of : α → FreeGroup α))
  have hstep : ∀ (g : FreeGroup α) (a : α), T.Adj g (g * of a) := fun g a => by
    rw [mulCayley_adj]
    exact ⟨fun h => of_ne_one a (mul_eq_left.1 h.symm), .inl ⟨a, by simp⟩⟩
  have hconn : T.Connected := by
    refine ⟨fun u v => ?_⟩
    suffices h : ∀ x g, T.Reachable g (g * x) by simpa using h (u⁻¹ * v) u
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => intro g; simp
    | of a => intro g; exact (hstep g a).reachable
    | inv_of a _ => intro g; simpa using (hstep (g * (of a)⁻¹) a).symm.reachable
    | mul x y hx hy => intro g; simpa [mul_assoc] using (hx g).trans (hy (g * x))
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.2 fun u v huv => ?_⟩
  wlog hv : ∃ a, v = u * of a generalizing u v
  · rw [Sym2.eq_swap]
    rcases ((mulCayley_adj _ u v).1 huv).2 with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact absurd ⟨a, by simp [ha]⟩ hv
    · exact this v u huv.symm ⟨a, by simp [ha]⟩
  obtain ⟨a, rfl⟩ := hv
  rw [isBridge_iff]
  rintro ⟨p⟩
  let f : FreeGroup α → Prop := fun w => (u⁻¹ * w).toWord.head? = some (a, true)
  have hkey : ∀ {x y}, (T.deleteEdges {s(u, u * of a)}).Adj x y → (f x ↔ f y) := by
    intro x y hxy
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
    rcases ((mulCayley_adj _ x y).1 hxy.1).2 with ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain rfl : y = x * of b := by simp [hb]
      simp only [f, ← mul_assoc]
      refine (head?_toWord_mul_of ?_).symm
      by_contra h
      push Not at h
      obtain rfl := inv_mul_eq_one.1 h.1
      exact hxy.2 (by rw [h.2])
    · obtain rfl : x = y * of b := by simp [hb]
      simp only [f, ← mul_assoc]
      refine head?_toWord_mul_of ?_
      by_contra h
      push Not at h
      obtain rfl := inv_mul_eq_one.1 h.1
      exact hxy.2 (by rw [h.2, Sym2.eq_swap])
  have hend : ∀ {x y} (q : (T.deleteEdges {s(u, u * of a)}).Walk x y), f x ↔ f y := by
    intro x y q
    induction q with
    | nil => rfl
    | cons h _ ih => exact (hkey h).trans ih
  simpa [f] using (hend p).2 (by simp [f])

end NormalSurfaces.SeifertBase
