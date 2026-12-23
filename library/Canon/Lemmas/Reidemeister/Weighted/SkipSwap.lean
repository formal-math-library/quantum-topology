/-
Exchanging a point with its neighbour before it is taken out of the cycles.
-/
import Canon.Lemmas.Reidemeister.GaussThread
import Canon.Lemmas.Reidemeister.Weighted.Skip

/-!
# An exchange next to a removed point

If `q` and `a` are neighbours on a cycle and `q` is among the points taken out, then exchanging
the two first changes nothing, provided the weight at `q` is zero.
-/

namespace Reidemeister

variable {α A : Type*} [DecidableEq α] [AddCommGroup A]

/-- **An exchange next to a removed point.**  Exchanging the point `q` of the list with its
neighbour `a` does not change the permutation left, and if `q` has weight zero it changes neither
the weights nor the weights left behind. -/
theorem skipList_swap (σ : Equiv.Perm α) {q a : α} (h : σ q = a ∨ σ a = q) (haq : a ≠ q)
    {l : List α} (hq : q ∈ l) (hnd : l.Nodup) :
    skipList (Equiv.swap q a * σ * Equiv.swap q a) l = skipList σ l ∧
      ∀ ω : α → A, ω q = 0 →
        skipListWeight (Equiv.swap q a * σ * Equiv.swap q a) ω l = skipListWeight σ ω l ∧
        skipListLoopWeight (Equiv.swap q a * σ * Equiv.swap q a) ω l =
          skipListLoopWeight σ ω l := by
  set τ := Equiv.swap q a * σ * Equiv.swap q a with hτ
  have hp : l.Perm (l.erase q ++ [q]) :=
    (List.perm_cons_erase hq).trans (List.perm_append_singleton q (l.erase q)).symm
  have h1 : skipPoint τ q = skipPoint σ q := skipPoint_swap_mul_mul_swap σ h
  refine ⟨?_, fun ω hω => ?_⟩
  · rw [(skipList_perm τ hp hnd).1, (skipList_perm σ hp hnd).1, skipList_append, skipList_append]
    change skipList (skipPoint τ q) (l.erase q) = skipList (skipPoint σ q) (l.erase q)
    rw [h1]
  · have hσq : σ q ≠ q := by
      rcases h with h | h
      · rw [h]
        exact haq
      · exact fun e => haq (σ.injective (h.trans e.symm))
    have hτq : τ q ≠ q := by
      have e : τ q = Equiv.swap q a (σ a) := by simp [hτ]
      rw [e]
      intro e'
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e'
      rcases h with h | h
      · exact haq (σ.injective (e'.trans h.symm))
      · exact haq (e'.symm.trans h)
    have hw : ∀ π : Equiv.Perm α, skipWeight π ω q = fun p => ω p := by
      intro π
      funext p
      unfold skipWeight
      split_ifs with h1' h2'
      · rw [h1', hω]
      · rw [hω, add_zero]
      · rfl
    rw [skipListWeight_perm τ ω hp hnd, skipListWeight_perm σ ω hp hnd,
      skipListLoopWeight_perm τ ω hp hnd, skipListLoopWeight_perm σ ω hp hnd,
      skipListWeight_append, skipListWeight_append, skipListLoopWeight_append,
      skipListLoopWeight_append]
    simp [skipList, skipListWeight, skipListLoopWeight, skipLoopWeight, hσq, hτq, hw, h1]

/-- The weights after two neighbour weights have been moved to the kept points next to them. -/
theorem skipListWeight_two_sides (σ : Equiv.Perm α) (ω : α → A) {a₁ r₁ a₂ r₂ : α} (e : A)
    {l : List α} {d₁ d₂ : Bool} (h₁ : if d₁ then σ r₁ = a₁ else σ a₁ = r₁)
    (h₂ : if d₂ then σ r₂ = a₂ else σ a₂ = r₂) (ha₁ : a₁ ∉ l) (ha₂ : a₂ ∉ l)
    (hr₁ : r₁ ∈ l) (hr₂ : r₂ ∈ l) (hnd : l.Nodup) :
    (∀ p, p ∉ l →
      skipListWeight σ (fun p => (ω p + if p = r₁ then e else 0) + if p = r₂ then -e else 0) l p =
        skipListWeight σ ω l p + (if (if d₁ then skipList σ l p = a₁ else p = a₁) then e else 0) +
          (if (if d₂ then skipList σ l p = a₂ else p = a₂) then -e else 0)) ∧
    skipListLoopWeight σ (fun p => (ω p + if p = r₁ then e else 0) + if p = r₂ then -e else 0) l =
      skipListLoopWeight σ ω l := by
  have perm : ∀ {r : α}, r ∈ l → l.Perm (l.erase r ++ [r]) := fun {r} hr =>
    (List.perm_cons_erase hr).trans (List.perm_append_singleton r (l.erase r)).symm
  have out : ∀ {a r : α}, a ∉ l → a ∉ l.erase r := fun ha hm => ha (List.mem_of_mem_erase hm)
  obtain ⟨s2, t2⟩ := skipListWeight_side σ (fun p => ω p + if p = r₁ then e else 0) (-e)
    (l := l.erase r₂) h₂ (fun e' => ha₂ (e' ▸ hr₂)) (out ha₂)
  obtain ⟨s1, t1⟩ := skipListWeight_side σ ω e
    (l := l.erase r₁) h₁ (fun e' => ha₁ (e' ▸ hr₁)) (out ha₁)
  simp only [← skipListWeight_perm σ _ (perm hr₂) hnd, ← skipListLoopWeight_perm σ _ (perm hr₂) hnd,
    ← (skipList_perm σ (perm hr₂) hnd).1] at s2 t2
  simp only [← skipListWeight_perm σ _ (perm hr₁) hnd, ← skipListLoopWeight_perm σ _ (perm hr₁) hnd,
    ← (skipList_perm σ (perm hr₁) hnd).1] at s1 t1
  refine ⟨fun p hp => ?_, t2.trans t1⟩
  rw [s2 p (fun hm => hp (List.mem_of_mem_erase hm)) (fun e' => hp (e' ▸ hr₂)),
    s1 p (fun hm => hp (List.mem_of_mem_erase hm)) (fun e' => hp (e' ▸ hr₁))]

end Reidemeister
