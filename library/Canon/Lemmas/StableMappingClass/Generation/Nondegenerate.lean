/-
Non-degenerate chord diagrams.
-/
import Canon.Lemmas.StableMappingClass.Generation.Diagram
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Non-degenerate chord diagrams

A diagram is non-degenerate when for every non-zero functional on its chords some values in the
Heisenberg group modulo two, with that functional as first coordinate, give it a non-trivial
value.  Then every chord interleaves with another one, what is left after taking out a handle is
non-degenerate, and the diagram reduces to handles.

## Main results

* `StableMappingClass.Generation.Nondegenerate.exists_partner`
* `StableMappingClass.Generation.Nondegenerate.rest`
* `StableMappingClass.Generation.Nondegenerate.exists_reduces`
-/

open FreeGroup

namespace StableMappingClass.Generation

/-- The Heisenberg group modulo two. -/
@[ext]
structure Heisenberg where
  /-- The first coordinate. -/
  a : ZMod 2
  /-- The second coordinate. -/
  b : ZMod 2
  /-- The central coordinate. -/
  c : ZMod 2

namespace Heisenberg

instance : Mul Heisenberg := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩⟩

instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩

instance : Inv Heisenberg := ⟨fun u => ⟨-u.a, -u.b, -u.c + u.a * u.b⟩⟩

/-- The product in coordinates. -/
theorem mul_def (u v : Heisenberg) :
    u * v = ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩ := rfl

/-- The unit in coordinates. -/
theorem one_def : (1 : Heisenberg) = ⟨0, 0, 0⟩ := rfl

/-- The inverse in coordinates. -/
theorem inv_def (u : Heisenberg) : u⁻¹ = ⟨-u.a, -u.b, -u.c + u.a * u.b⟩ := rfl

instance : Group Heisenberg where
  mul_assoc u v w := by simp only [mul_def]; ext <;> ring
  one_mul u := by simp only [mul_def, one_def]; ext <;> ring
  mul_one u := by simp only [mul_def, one_def]; ext <;> ring
  inv_mul_cancel u := by simp only [mul_def, inv_def, one_def]; ext <;> ring

/-- The first coordinate is a homomorphism. -/
theorem a_mul (u v : Heisenberg) : (u * v).a = u.a + v.a := rfl

/-- The first coordinate of an inverse. -/
theorem a_inv (u : Heisenberg) : u⁻¹.a = -u.a := rfl

/-- Elements with vanishing first coordinate commute. -/
theorem commute_of_a_eq_zero {u v : Heisenberg} (hu : u.a = 0) (hv : v.a = 0) : u * v = v * u := by
  simp only [mul_def, hu, hv]
  ext <;> ring

end Heisenberg

variable {ι : Type*}

/-- For every non-zero functional on the chords some values over it do not kill the word. -/
def Nondegenerate (W : List (ι × Bool)) : Prop :=
  Quadratic W ∧ ∀ φ : ι → ZMod 2, (∃ x ∈ W, φ x.1 ≠ 0) →
    ∃ f : ι → Heisenberg, (∀ i, (f i).a = φ i) ∧ wordValue f W ≠ 1

/-- The sum of a functional along a word. -/
def wordSum (φ : ι → ZMod 2) (W : List (ι × Bool)) : ZMod 2 := (W.map fun x => φ x.1).sum

/-- The first coordinate of the value of a word. -/
theorem a_wordValue {φ : ι → ZMod 2} {f : ι → Heisenberg} (hf : ∀ i, (f i).a = φ i)
    (W : List (ι × Bool)) : (wordValue f W).a = wordSum φ W := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    rw [wordValue_cons, Heisenberg.a_mul, ih]
    simp only [wordSum, List.map_cons, List.sum_cons]
    congr 1
    rcases x with ⟨i, b⟩
    cases b <;> simp [letterValue, hf, Heisenberg.a_inv, ZMod.neg_eq_self_mod_two]

/-- A quadratic word with commuting values has trivial value. -/
theorem wordValue_eq_one_of_commute {G : Type*} [Group G] (f : ι → G) :
    ∀ {W : List (ι × Bool)}, Quadratic W →
      (∀ x ∈ W, ∀ y ∈ W, Commute (letterValue f x) (letterValue f y)) → wordValue f W = 1
  | [], _, _ => rfl
  | x :: W, hW, hc => by
    have hmem : flipLetter x ∈ W := by
      rcases List.mem_cons.1 (hW.2 x (by simp)) with h | h
      · exact absurd h (flipLetter_ne x)
      · exact h
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
    have hperm : (x :: (A ++ flipLetter x :: B)).Perm (x :: flipLetter x :: (A ++ B)) :=
      List.Perm.cons _ List.perm_middle
    have hnd := hperm.nodup_iff.1 hW.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hAB : Quadratic (A ++ B) := by
      refine ⟨hnd.2.2, fun z hz => ?_⟩
      have h : flipLetter z ∈ x :: flipLetter x :: (A ++ B) :=
        hperm.mem_iff.1 (hW.2 z (hperm.mem_iff.2 (by simp [hz])))
      simp only [List.mem_cons, flipLetter_eq_iff, flipLetter_flipLetter] at h
      rcases h with rfl | rfl | h
      · exact absurd hz hnd.2.1
      · exact absurd hz hnd.1.2
      · exact h
    have hsub : ∀ z ∈ A ++ B, z ∈ x :: (A ++ flipLetter x :: B) := fun z hz =>
      hperm.mem_iff.2 (by simp [hz])
    have hA : Commute (letterValue f x) (wordValue f A) := by
      rw [wordValue_eq_prod]
      refine Commute.list_prod_right _ _ fun v hv => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
      exact hc x (by simp) z (hsub z (by simp [hz]))
    have ih := wordValue_eq_one_of_commute f hAB fun a ha b hb => hc a (hsub a ha) b (hsub b hb)
    rw [wordValue_append] at ih
    rw [wordValue_cons, wordValue_append, wordValue_cons, letterValue_flip, ← mul_assoc, hA.eq,
      mul_assoc, mul_inv_cancel_left, ih]
  termination_by W => W.length
  decreasing_by subst_vars; simp +arith

namespace Nondegenerate

variable {W : List (ι × Bool)}

/-- Every chord of a non-degenerate diagram interleaves with another one. -/
theorem exists_partner (h : Nondegenerate W) {x : ι × Bool} (hx : x ∈ W) :
    ∃ e : Cut ι, e.word = W ∧ (e.x.1 = x.1 ∨ e.y.1 = x.1) := by
  classical
  have hx' : flipLetter x ∈ W := h.1.2 x hx
  obtain ⟨a, P, M, Q, ha, hW⟩ :
      ∃ a P M Q, a.1 = x.1 ∧ W = P ++ a :: (M ++ flipLetter a :: Q) := by
    obtain ⟨P, R, hR⟩ := List.append_of_mem hx
    have h' : flipLetter x ∈ P ++ R := by
      rw [hR] at hx'
      simp only [List.mem_append, List.mem_cons, flipLetter_ne, false_or] at hx' ⊢
      exact hx'
    rcases List.mem_append.1 h' with h' | h'
    · obtain ⟨P₁, M, rfl⟩ := List.append_of_mem h'
      exact ⟨flipLetter x, P₁, M, R, rfl, by simp [hR]⟩
    · obtain ⟨M, Q, rfl⟩ := List.append_of_mem h'
      exact ⟨x, P, M, Q, rfl, hR⟩
  have hperm : W.Perm (a :: flipLetter a :: (M ++ (P ++ Q))) := by
    rw [List.perm_iff_count, hW]
    intro z
    simp only [List.count_append, List.count_cons]
    omega
  have hnd := hperm.nodup_iff.1 h.1.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  by_cases hclosed : ∀ z ∈ M, flipLetter z ∈ M
  · exfalso
    have hM : Quadratic M := ⟨(List.nodup_append.1 hnd.2.2).1, hclosed⟩
    have hPQ : Quadratic (P ++ Q) := by
      refine ⟨(List.nodup_append.1 hnd.2.2).2.1, fun z hz => ?_⟩
      have h' : flipLetter z ∈ a :: flipLetter a :: (M ++ (P ++ Q)) :=
        hperm.mem_iff.1 (h.1.2 z (hperm.mem_iff.2 (by simp [List.mem_append.1 hz])))
      simp only [List.mem_cons, List.mem_append, flipLetter_eq_iff, flipLetter_flipLetter] at h'
      rcases h' with rfl | rfl | h' | h'
      · exact absurd (List.mem_append_right M hz) hnd.2.1
      · exact absurd (List.mem_append_right M hz) hnd.1.2
      · have := hclosed _ h'
        rw [flipLetter_flipLetter] at this
        exact absurd hz fun hz => (List.nodup_append.1 hnd.2.2).2.2 z this z hz rfl
      · exact List.mem_append.2 h'
    obtain ⟨f, hf, hne⟩ := h.2 (fun i => if i = a.1 then 1 else 0) ⟨x, hx, by simp [ha]⟩
    have hzero : ∀ z ∈ M ++ (P ++ Q), (letterValue f z).a = 0 := fun z hz => by
      have hz1 : z.1 ≠ a.1 := by
        intro he
        rcases fst_eq_fst_iff.1 he with rfl | rfl
        exacts [hnd.1.2 hz, hnd.2.1 hz]
      rcases z with ⟨i, b⟩
      cases b <;> simp [letterValue, Heisenberg.a_inv, hf, hz1]
    refine hne ?_
    have hMv : wordValue f M = 1 := wordValue_eq_one_of_commute f hM fun u hu v hv =>
      Heisenberg.commute_of_a_eq_zero (hzero u (by simp [hu])) (hzero v (by simp [hv]))
    have hPQv : wordValue f (P ++ Q) = 1 := wordValue_eq_one_of_commute f hPQ fun u hu v hv =>
      Heisenberg.commute_of_a_eq_zero (hzero u (List.mem_append_right _ hu))
        (hzero v (List.mem_append_right _ hv))
    rw [wordValue_append] at hPQv
    simp [hW, hMv, hPQv]
  · simp only [not_forall, exists_prop] at hclosed
    obtain ⟨z, hz, hzM⟩ := hclosed
    have h' : flipLetter z ∈ W := h.1.2 z (hperm.mem_iff.2 (by simp [hz]))
    rw [hW] at h'
    have hza : flipLetter z ≠ a ∧ flipLetter z ≠ flipLetter a := by
      constructor <;> intro he
      · rw [flipLetter_eq_iff] at he
        exact hnd.2.1 (by simp [← he, hz])
      · exact hnd.1.2 (by simp [← flipLetter_injective he, hz])
    simp only [List.mem_append, List.mem_cons, hza.1, hza.2, hzM, false_or] at h'
    obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hz
    rcases h' with h' | h'
    · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem h'
      exact ⟨⟨flipLetter z, a, P₁, P₂, M₁, M₂, Q⟩, by simp [Cut.word, hW], .inr ha⟩
    · obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem h'
      exact ⟨⟨a, z, P, M₁, M₂, Q₁, Q₂⟩, by simp [Cut.word, hW], .inl ha⟩

/-- What is left after taking out a handle is non-degenerate. -/
theorem rest {e : Cut ι} (h : Nondegenerate e.word) : Nondegenerate e.rest := by
  classical
  refine ⟨h.1.rest, fun φ hφ => ?_⟩
  have hxy : e.y.1 ≠ e.x.1 := fun he => by
    have hnd := (e.word_perm.nodup_iff).1 h.1.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases fst_eq_fst_iff.1 he with h' | h'
    exacts [hnd.1.1 h'.symm, hnd.2.1.1 h']
  let ψ : ι → ZMod 2 := fun i =>
    if i = e.x.1 then wordSum φ e.B + wordSum φ e.C
    else if i = e.y.1 then wordSum φ e.B + wordSum φ e.A else φ i
  have hψ : ∀ z ∈ e.rest, ψ z.1 = φ z.1 := fun z hz => by
    simp [ψ, h.1.fst_ne_of_mem_rest hz]
  obtain ⟨z, hz, hzφ⟩ := hφ
  obtain ⟨f, hf, hne⟩ := h.2 ψ ⟨z, e.word_perm.mem_iff.2 (by simp [hz]), by rwa [hψ z hz]⟩
  have hsum : ∀ V, (∀ z ∈ V, z ∈ e.rest) → (wordValue f V).a = wordSum φ V := fun V hV => by
    rw [a_wordValue hf, wordSum, wordSum, List.map_congr_left fun z hz => hψ z (hV z hz)]
  have hlet : ∀ z : ι × Bool, (letterValue f z).a = ψ z.1 := fun z => by
    rcases z with ⟨i, b⟩
    cases b <;> simp [letterValue, hf, Heisenberg.a_inv, ZMod.neg_eq_self_mod_two]
  have h₁ : (e.handle f).1.a = 0 := by
    simp only [Cut.handle, Heisenberg.a_mul, Heisenberg.a_inv, hlet]
    rw [hsum e.P (by simp +contextual [Cut.rest]), hsum e.B (by simp +contextual [Cut.rest]),
      hsum e.C (by simp +contextual [Cut.rest])]
    simp only [ψ, if_true]
    ring
  have h₂ : (e.handle f).2.a = 0 := by
    simp only [Cut.handle, Heisenberg.a_mul, Heisenberg.a_inv, hlet]
    rw [hsum e.P (by simp +contextual [Cut.rest]), hsum e.B (by simp +contextual [Cut.rest]),
      hsum e.C (by simp +contextual [Cut.rest]), hsum e.A (by simp +contextual [Cut.rest])]
    simp only [ψ, if_neg hxy, if_true]
    ring_nf
    rw [show (2 : ZMod 2) = 0 from rfl]
    ring
  refine ⟨fun i => ⟨φ i, (f i).b, (f i).c⟩, fun i => rfl, fun hv => hne ?_⟩
  rw [Cut.value, ← hv, wordValue_congr f fun z hz => ?_]
  · rw [Heisenberg.commute_of_a_eq_zero h₁ h₂, mul_inv_cancel_right, mul_inv_cancel, one_mul]
  · exact Heisenberg.ext (by rw [hf, hψ z hz]) rfl rfl

/-- A non-degenerate diagram reduces to handles. -/
theorem exists_reduces {G : Type*} [Group G] (f : ι → G) :
    ∀ {W : List (ι × Bool)}, Nondegenerate W → ∃ H, Reduces f W H
  | [], _ => ⟨[], .nil⟩
  | x :: W, h => by
    obtain ⟨e, he, -⟩ := h.exists_partner (List.mem_cons_self (a := x) (l := W))
    obtain ⟨H, hH⟩ := exists_reduces f (rest (e := e) (he ▸ h))
    exact ⟨_, he ▸ Reduces.cons e hH⟩
  termination_by W => W.length
  decreasing_by
    have hl := e.length_rest
    rw [he] at hl
    simp only [List.length_cons] at hl ⊢
    omega

end Nondegenerate

end StableMappingClass.Generation
