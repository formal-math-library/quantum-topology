/-
Elementary consequences of the toolkit of the sweep.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Order.Iterate
import Mathlib.Tactic.Ring

/-!
# States, pieces and iterated bounds

Elementary facts on the notions of `Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Defs`: the bound
is iterated, states and chains are monotone, the tuple of an invariant multicurve permutes pieces,
and weights are comparable with lengths.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces.Conjugacy

namespace Toolkit

variable {A Γ : Type*} [Group A] [MulAction A Γ] [DecidableEq Γ] {H : ℕ} {f : ℕ → ℕ}
  (T : Toolkit A Γ H f) {r : ℕ} {φ : Fin r → A} {C C' : Finset Γ} {N M : ℕ} {a b : A}

include T

/-- The iterated bound exceeds its argument. -/
theorem le_iterate (k N : ℕ) : N ≤ f^[k] N :=
  Function.id_le_iterate_of_id_le T.le_f k N

/-- The iterated bound is monotone in both arguments. -/
theorem iterate_le_iterate {k l M N : ℕ} (hkl : k ≤ l) (hMN : M ≤ N) : f^[k] M ≤ f^[l] N :=
  (Function.monotone_iterate_of_id_le T.le_f hkl M).trans (T.mono_f.iterate l hMN)

/-- A product of bounded numbers is bounded by one more iterate. -/
theorem mul_le {x y k l : ℕ} (hx : x ≤ f^[k] N) (hy : y ≤ f^[l] N) :
    x * y ≤ f^[max k l + 1] N := by
  rw [Function.iterate_succ_apply']
  exact (T.op_le_f (hx.trans (T.iterate_le_iterate (le_max_left k l) le_rfl))
    (hy.trans (T.iterate_le_iterate (le_max_right k l) le_rfl))).2.1

/-- A power of bounded numbers is bounded by one more iterate. -/
theorem pow_le {x y k l : ℕ} (hx : x ≤ f^[k] N) (hy : y ≤ f^[l] N) :
    x ^ y ≤ f^[max k l + 1] N := by
  rw [Function.iterate_succ_apply']
  exact (T.op_le_f (hx.trans (T.iterate_le_iterate (le_max_left k l) le_rfl))
    (hy.trans (T.iterate_le_iterate (le_max_right k l) le_rfl))).1

/-- A sum of bounded numbers is bounded by one more iterate. -/
theorem add_le {x y k l : ℕ} (hx : x ≤ f^[k] N) (hy : y ≤ f^[l] N) :
    x + y + 2 ≤ f^[max k l + 1] N := by
  rw [Function.iterate_succ_apply']
  exact (T.op_le_f (hx.trans (T.iterate_le_iterate (le_max_left k l) le_rfl))
    (hy.trans (T.iterate_le_iterate (le_max_right k l) le_rfl))).2.2

/-- The constant of the toolkit is bounded by the first iterate. -/
theorem f_le_iterate (hH : H ≤ N) : f H ≤ f^[1] N := T.mono_f hH

/-- Nearness is monotone in the bound. -/
theorem near_mono (h : T.Near M a b) (hMN : M ≤ N) : T.Near N a b := T.small_mono h hMN

/-- Nearness is symmetric. -/
theorem near_symm (h : T.Near N a b) : T.Near N b a := by
  have := T.small_inv h
  rwa [mul_inv_rev, inv_inv] at this

/-- Lengths in near markings are comparable. -/
theorem len_le_of_near (h : T.Near N a b) (c : Γ) : T.len b c ≤ N * T.len a c := by
  have := T.len_mul_le a c h
  rwa [mul_inv_cancel_left] at this

/-- States are monotone in the bound. -/
theorem isState_mono (h : T.IsState φ M C a) (hMN : M ≤ N) : T.IsState φ N C a :=
  ⟨fun i => T.near_mono (h.1 i) hMN, fun c hc => (h.2 c hc).trans hMN⟩

/-- A state of a multicurve is one of its parts. -/
theorem isState_subset (h : T.IsState φ N C' a) (hC : C ⊆ C') : T.IsState φ N C a :=
  ⟨h.1, fun c hc => h.2 c (hC hc)⟩

/-- Chains are monotone in the bound. -/
theorem joined_mono (h : T.Joined φ M C a b) (hMN : M ≤ N) : T.Joined φ N C a b :=
  ReflTransGen.mono (fun _ _ h => ⟨T.isState_mono h.1 hMN, T.isState_mono h.2.1 hMN,
    T.near_mono h.2.2 hMN⟩) _ _ h

/-- A chain of a multicurve is one of its parts. -/
theorem joined_subset (h : T.Joined φ N C' a b) (hC : C ⊆ C') : T.Joined φ N C a b :=
  ReflTransGen.mono (fun _ _ h => ⟨T.isState_subset h.1 hC, T.isState_subset h.2.1 hC, h.2.2⟩) _ _ h

/-- Chains may be reversed. -/
theorem joined_symm (h : T.Joined φ N C a b) : T.Joined φ N C b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ReflTransGen.head ⟨h.2.1, h.1, T.near_symm h.2.2⟩ ih

/-- A tuple moves the lengths of a state by its bound. -/
theorem len_smul_le (h : T.IsState φ N C a) (i : Fin r) (c : Γ) :
    T.len a (φ i • c) ≤ N * T.len a c :=
  (T.len_le_of_near (T.near_symm (h.1 i)) (φ i • c)).trans_eq (by rw [T.len_smul])

/-- The inverses of a tuple move the lengths of a state by its bound. -/
theorem len_inv_smul_le (h : T.IsState φ N C a) (i : Fin r) (c : Γ) :
    T.len a ((φ i)⁻¹ • c) ≤ N * T.len a c := by
  have := T.len_le_of_near (h.1 i) c
  rwa [← T.len_smul (φ i)⁻¹, inv_mul_cancel_left] at this

/-- Every curve crosses the family of a marking. -/
theorem one_le_weight_family (a : A) (c : Γ) : 1 ≤ T.weight (T.family a) c := by
  by_contra h0
  have h := (T.one_le_len a c).trans (T.len_le_weight a c)
  rw [Nat.lt_one_iff.1 (not_le.1 h0), mul_zero] at h
  exact absurd h (by decide)

/-- The weight of a state is moved by the square of the comparison times the bound. -/
theorem weight_smul_le (h : T.IsState φ N C a) (i : Fin r) (c : Γ) :
    T.weight (T.family a) (φ i • c) ≤ f H * (N * f H) * T.weight (T.family a) c ∧
      T.weight (T.family a) ((φ i)⁻¹ • c) ≤ f H * (N * f H) * T.weight (T.family a) c := by
  have key : ∀ d, T.len a d ≤ N * T.len a c →
      T.weight (T.family a) d ≤ f H * (N * f H) * T.weight (T.family a) c := fun d hd =>
    calc T.weight (T.family a) d ≤ f H * T.len a d := T.weight_le a d
      _ ≤ f H * (N * (f H * T.weight (T.family a) c)) :=
          Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_left _ (T.len_le_weight a c)))
      _ = f H * (N * f H) * T.weight (T.family a) c := by rw [mul_assoc, mul_assoc]
  exact ⟨key _ (T.len_smul_le h i c), key _ (T.len_inv_smul_le h i c)⟩

/-- The curves of a multicurve do not cross. -/
theorem inter_eq_zero_of_isMulti (h : T.IsMulti C) {x y : Γ} (hx : x ∈ C) (hy : y ∈ C) :
    T.inter x y = 0 :=
  (T.isMulti_iff C).1 h x hx y hy

/-- The members of a larger multicurve are off a smaller one. -/
theorem off_of_subset (h : T.IsMulti C') (hC : C ⊆ C') {x : Γ} (hx : x ∈ C') (hx' : x ∉ C) :
    T.Off C x :=
  ⟨hx', fun _ hy => T.inter_eq_zero_of_isMulti h (hC hy) hx⟩

/-- The inverses of the tuple keep an invariant multicurve. -/
theorem inv_smul_mem (h : T.IsSystem φ C) (i : Fin r) {c : Γ} (hc : c ∈ C) :
    (φ i)⁻¹ • c ∈ C :=
  CurveData.inv_smul_mem_of_isSystem h i hc

/-- The union of invariant multicurves which do not cross is one. -/
theorem isSystem_union {D : Finset Γ} (h : T.IsSystem φ C) (h' : T.IsSystem φ D)
    (hdis : ∀ x ∈ C, ∀ y ∈ D, T.inter x y = 0) : T.IsSystem φ (C ∪ D) := by
  refine ⟨(T.isMulti_iff _).2 fun x hx y hy => ?_, fun i c hc => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact T.inter_eq_zero_of_isMulti h.1 hx hy
    · exact hdis x hx y hy
    · rw [T.inter_comm]; exact hdis y hy x hx
    · exact T.inter_eq_zero_of_isMulti h'.1 hx hy
  · rcases Finset.mem_union.1 hc with hc | hc
    · exact Finset.mem_union_left _ (h.2 i c hc)
    · exact Finset.mem_union_right _ (h'.2 i c hc)

/-- The tuple and its inverses keep the curves off an invariant multicurve. -/
theorem off_smul (h : T.IsSystem φ C) (i : Fin r) {c : Γ} (hc : T.Off C c) :
    T.Off C (φ i • c) ∧ T.Off C ((φ i)⁻¹ • c) :=
  CurveData.off_smul T.inter_smul h i hc

/-- Linking is symmetric. -/
theorem linked_symm {c d : Γ} (h : T.Linked C c d) : T.Linked C d c := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ReflTransGen.head ⟨h.2.1, h.1, by rw [T.inter_comm]; exact h.2.2⟩ ih

/-- A piece of a curve off the multicurve consists of such curves. -/
theorem off_of_linked {c d : Γ} (hc : T.Off C c) (h : T.Linked C c d) : T.Off C d := by
  induction h with
  | refl => exact hc
  | tail _ h _ => exact h.2.1

/-- The tuple and its inverses carry pieces to pieces. -/
theorem linked_smul (h : T.IsSystem φ C) (i : Fin r) {c d : Γ} (hcd : T.Linked C c d) :
    T.Linked C (φ i • c) (φ i • d) ∧ T.Linked C ((φ i)⁻¹ • c) ((φ i)⁻¹ • d) := by
  induction hcd with
  | refl => exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ h' ih =>
    exact ⟨ih.1.tail ⟨(T.off_smul h i h'.1).1, (T.off_smul h i h'.2.1).1,
        by rw [T.inter_smul]; exact h'.2.2⟩,
      ih.2.tail ⟨(T.off_smul h i h'.1).2, (T.off_smul h i h'.2.1).2,
        by rw [T.inter_smul]; exact h'.2.2⟩⟩

/-- Curves of different pieces do not cross. -/
theorem linked_of_inter_ne_zero {c d : Γ} (hc : T.Off C c) (hd : T.Off C d)
    (h : T.inter c d ≠ 0) : T.Linked C c d :=
  ReflTransGen.single ⟨hc, hd, h⟩

omit T in
/-- A property of the family which the tuple and its inverses push one step on holds in a ball. -/
theorem orbitBall_induction {P : Finset Γ} {R : ℕ → Γ → Prop} (h0 : ∀ p ∈ P, R 0 p)
    (hmono : ∀ j p, R j p → R (j + 1) p)
    (hstep : ∀ j i p, R j p → R (j + 1) (φ i • p) ∧ R (j + 1) ((φ i)⁻¹ • p)) (j : ℕ) {p : Γ}
    (hp : p ∈ orbitBall φ P j) : R j p := by
  induction j generalizing p with
  | zero => exact h0 p hp
  | succ j ih =>
    rcases Finset.mem_union.1 hp with hp | hp
    · exact hmono j p (ih hp)
    · obtain ⟨i, -, hp⟩ := Finset.mem_biUnion.1 hp
      rcases Finset.mem_union.1 hp with hp | hp <;>
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      · exact (hstep j i q (ih hq)).1
      · exact (hstep j i q (ih hq)).2

/-- When a ball is off an invariant multicurve, so is the next one. -/
theorem off_orbitBall (hC : T.IsSystem φ C) {P : Finset Γ} {j : ℕ}
    (h : ∀ p ∈ orbitBall φ P j, T.Off C p) {p : Γ} (hp : p ∈ orbitBall φ P (j + 1)) :
    T.Off C p := by
  rcases Finset.mem_union.1 hp with hp | hp
  · exact h p hp
  · obtain ⟨i, -, hp⟩ := Finset.mem_biUnion.1 hp
    rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    · exact (T.off_smul hC i (h q hq)).1
    · exact (T.off_smul hC i (h q hq)).2

omit T in
/-- The ball grows at most exponentially. -/
theorem card_orbitBall_le (P : Finset Γ) (j : ℕ) :
    (orbitBall φ P j).card ≤ P.card * (2 * r + 1) ^ j := by
  induction j with
  | zero => simp [orbitBall]
  | succ j ih =>
    refine (Finset.card_union_le _ _).trans ?_
    have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin r))
      (fun i => (orbitBall φ P j).image (φ i • ·) ∪ (orbitBall φ P j).image ((φ i)⁻¹ • ·))
      (2 * (orbitBall φ P j).card) fun i _ => (Finset.card_union_le _ _).trans <| by
        rw [two_mul]; exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h
    calc _ ≤ (orbitBall φ P j).card + r * (2 * (orbitBall φ P j).card) := Nat.add_le_add_left h _
      _ = (orbitBall φ P j).card * (2 * r + 1) := by ring
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih

end Toolkit

end NormalSurfaces.Conjugacy
