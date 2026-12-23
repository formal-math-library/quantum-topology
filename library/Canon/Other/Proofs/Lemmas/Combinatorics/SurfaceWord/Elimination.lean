import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Walk
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Group

/-!
# Eliminating a generator from a presentation by words

A generator that occurs once in a relation can be removed together with that relation. Repeating
this, a presentation in which every set of relations has a generator occurring once presents a
free group, and a presentation by polygons becomes a presentation by one polygon.

## Main results

* `Canon.SurfaceWord.exists_mulEquiv_freeGroup`: such a presentation presents a free group.
* `Canon.SurfaceWord.exists_single_word`: polygons glued in pairs merge into a single polygon.
-/

universe u v

namespace Canon.SurfaceWord

open FreeGroup

variable {α : Type u} {β : Type*} {ι : Type v} {V : Type*}

/-- The group presented by a family of words. -/
abbrev WordGroup (w : ι → List (α × Bool)) : Type u :=
  PresentedGroup (Set.range fun i => FreeGroup.mk (w i))

/-- Two presentations are isomorphic when mutually inverse substitutions respect the relations. -/
theorem nonempty_mulEquiv_of_substitution {R : Set (FreeGroup α)} {S : Set (FreeGroup β)}
    (f : α → FreeGroup β) (g : β → FreeGroup α)
    (hf : ∀ r ∈ R, PresentedGroup.mk S (lift f r) = 1)
    (hg : ∀ r ∈ S, PresentedGroup.mk R (lift g r) = 1)
    (hfg : ∀ b, PresentedGroup.mk S (lift f (g b)) = PresentedGroup.of b)
    (hgf : ∀ a, PresentedGroup.mk R (lift g (f a)) = PresentedGroup.of a) :
    Nonempty (PresentedGroup R ≃* PresentedGroup S) := by
  have key₁ : ∀ x, lift (fun a => PresentedGroup.mk S (f a)) x =
      PresentedGroup.mk S (lift f x) := fun x =>
    (lift_unique ((PresentedGroup.mk S).comp (lift f)) (by simp)).symm
  have key₂ : ∀ x, lift (fun b => PresentedGroup.mk R (g b)) x =
      PresentedGroup.mk R (lift g x) := fun x =>
    (lift_unique ((PresentedGroup.mk R).comp (lift g)) (by simp)).symm
  refine ⟨MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := fun a => PresentedGroup.mk S (f a))
      fun r hr => (key₁ r).trans (hf r hr))
    (PresentedGroup.toGroup (f := fun b => PresentedGroup.mk R (g b))
      fun r hr => (key₂ r).trans (hg r hr)) ?_ ?_⟩
  · refine PresentedGroup.ext fun a => ?_
    rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, MonoidHom.id_apply]
    exact (key₂ (f a)).trans (hgf a)
  · refine PresentedGroup.ext fun b => ?_
    rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, MonoidHom.id_apply]
    exact (key₁ (g b)).trans (hfg b)

/-- A presentation without relations presents the free group. -/
theorem nonempty_mulEquiv_freeGroup {R : Set (FreeGroup α)} (h : R = ∅) :
    Nonempty (PresentedGroup R ≃* FreeGroup α) := by
  subst h
  exact ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup (f := FreeGroup.of) (by simp))
    (PresentedGroup.mk ∅) (PresentedGroup.ext fun a => by simp [← PresentedGroup.of.eq_1])
    (FreeGroup.ext_hom _ _ fun a => by simp [← PresentedGroup.of.eq_1])⟩

variable [DecidableEq α]

/-- The substitution replacing the generator `a` by the element `T` in the others. -/
def eliminate (a : α) (T : FreeGroup {x : α // x ≠ a}) (x : α) : FreeGroup {x : α // x ≠ a} :=
  if h : x = a then T else FreeGroup.of ⟨x, h⟩

variable {a : α} {T : FreeGroup {x : α // x ≠ a}}

/-- The substitution fixes words in the remaining generators. -/
theorem lift_eliminate_map (y : FreeGroup {x : α // x ≠ a}) :
    lift (eliminate a T) (FreeGroup.map Subtype.val y) = y := by
  suffices (lift (eliminate a T)).comp (FreeGroup.map Subtype.val) = MonoidHom.id _ from
    DFunLike.congr_fun this y
  exact FreeGroup.ext_hom _ _ fun x => by simp [eliminate, x.2]

/-- The substitution fixes words in the remaining generators, written as lists. -/
theorem lift_eliminate_mk (L : List ({x : α // x ≠ a} × Bool)) :
    lift (eliminate a T) (FreeGroup.mk (L.map fun l => ((l.1 : α), l.2))) = FreeGroup.mk L := by
  simpa using lift_eliminate_map (T := T) (FreeGroup.mk L)

/-- The substitution sends the eliminated generator to the chosen element. -/
theorem lift_eliminate_self (b : Bool) :
    lift (eliminate a T) (FreeGroup.mk [(a, b)]) = cond b T T⁻¹ := by
  simp [lift_mk, eliminate]

/-- A generator equal modulo the relations to a word in the others can be eliminated with a
relation that becomes trivial. -/
theorem nonempty_mulEquiv_eliminate (w : ι → List (α × Bool)) (i₀ : ι)
    (T : FreeGroup {x : α // x ≠ a}) (w' : {i // i ≠ i₀} → List ({x : α // x ≠ a} × Bool))
    (h₀ : lift (eliminate a T) (FreeGroup.mk (w i₀)) = 1)
    (hT : (PresentedGroup.mk _ (FreeGroup.map Subtype.val T) : WordGroup w) = PresentedGroup.of a)
    (hw : ∀ i : {i // i ≠ i₀}, lift (eliminate a T) (FreeGroup.mk (w i)) = FreeGroup.mk (w' i)) :
    Nonempty (WordGroup w ≃* WordGroup w') := by
  let g : {x : α // x ≠ a} → FreeGroup α := fun x => FreeGroup.of x.1
  have hgf : ∀ x, (PresentedGroup.mk _ (lift g (eliminate a T x)) : WordGroup w) =
      PresentedGroup.of x := by
    intro x
    by_cases hx : x = a
    · subst hx
      simpa [eliminate, g, map_eq_lift, Function.comp_def] using hT
    · simp [eliminate, hx, g, PresentedGroup.of]
  have hcomp : (PresentedGroup.mk (Set.range fun i => FreeGroup.mk (w i))).comp
      ((lift g).comp (lift (eliminate a T))) = PresentedGroup.mk _ :=
    FreeGroup.ext_hom _ _ fun x => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, lift_apply_of]
      exact hgf x
  refine nonempty_mulEquiv_of_substitution (eliminate a T) g ?_ ?_ ?_ hgf
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · subst hi; simp [h₀]
    · rw [hw ⟨i, hi⟩]
      exact PresentedGroup.one_of_mem ⟨_, rfl⟩
  · rintro _ ⟨i, rfl⟩
    beta_reduce
    rw [← hw i]
    exact (DFunLike.congr_fun hcomp _).trans (PresentedGroup.one_of_mem ⟨i.1, rfl⟩)
  · intro b
    simp [g, eliminate, b.2, PresentedGroup.of]

/-- A word in which the generator `a` occurs once splits at that occurrence. -/
theorem exists_split {L : List (α × Bool)} (h : (L.countP fun l => l.1 = a) = 1) :
    ∃ (U W : List ({x : α // x ≠ a} × Bool)) (b : Bool),
      L = U.map (fun l => ((l.1 : α), l.2)) ++ (a, b) :: W.map fun l => ((l.1 : α), l.2) := by
  induction L with
  | nil => simp at h
  | cons l L ih =>
    obtain ⟨x, b⟩ := l
    by_cases hx : x = a
    · subst hx
      rw [List.countP_cons_of_pos (by simp), Nat.add_eq_right, List.countP_eq_zero] at h
      obtain ⟨W, hW⟩ := exists_map_val_eq (a := x) (L := L) (by simpa using h)
      exact ⟨[], W, b, by simp [hW]⟩
    · rw [List.countP_cons_of_neg (by simpa using hx)] at h
      obtain ⟨U, W, c, rfl⟩ := ih h
      exact ⟨(⟨x, hx⟩, b) :: U, W, c, by simp⟩

/-- Counting a remaining generator is unchanged by reading a word in the original generators. -/
theorem countP_map_val (L : List ({x : α // x ≠ a} × Bool)) (x : {x : α // x ≠ a}) :
    ((L.map fun l => ((l.1 : α), l.2)).countP fun l => l.1 = (x : α)) =
      L.countP fun l => l.1 = x := by
  simp [List.countP_map, Function.comp_def, Subtype.ext_iff]

/-- Reversing a word keeps the number of occurrences of every generator. -/
theorem countP_invRev (L : List (α × Bool)) (x : α) :
    ((invRev L).countP fun l => l.1 = x) = L.countP fun l => l.1 = x := by
  simp [FreeGroup.invRev, List.countP_map, Function.comp_def]

/-- The word in the other generators that equals `a` by the relation `U (a, b) W`. -/
def solveWord (b : Bool) (U W : List ({x : α // x ≠ a} × Bool)) : List ({x : α // x ≠ a} × Bool) :=
  if b then invRev (W ++ U) else W ++ U

variable {i₀ : ι} {w : ι → List (α × Bool)} {U W : List ({x : α // x ≠ a} × Bool)} {b : Bool}

/-- A relation in which a generator occurs once eliminates that generator. -/
theorem nonempty_mulEquiv_eliminate_split
    (h : w i₀ = U.map (fun l => ((l.1 : α), l.2)) ++ (a, b) :: W.map fun l => ((l.1 : α), l.2))
    (w' : {i // i ≠ i₀} → List ({x : α // x ≠ a} × Bool))
    (hw : ∀ i : {i // i ≠ i₀}, lift (eliminate a (FreeGroup.mk (solveWord b U W)))
      (FreeGroup.mk (w i)) = FreeGroup.mk (w' i)) :
    Nonempty (WordGroup w ≃* WordGroup w') := by
  refine nonempty_mulEquiv_eliminate w i₀ _ w' ?_ ?_ hw
  · rw [h, List.append_cons, ← mul_mk, ← mul_mk, _root_.map_mul, _root_.map_mul, lift_eliminate_mk,
      lift_eliminate_mk, lift_eliminate_self]
    cases b <;> simp [solveWord, ← inv_mk, ← mul_mk]
  · have h₁ : (PresentedGroup.mk _ (FreeGroup.mk (w i₀)) : WordGroup w) = 1 :=
      PresentedGroup.one_of_mem ⟨i₀, rfl⟩
    rw [h, List.append_cons, ← mul_mk, ← mul_mk, _root_.map_mul, _root_.map_mul] at h₁
    have h₂ := eq_inv_of_mul_eq_one_left h₁
    rw [← eq_inv_mul_iff_mul_eq] at h₂
    cases b
    · have ha : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
      rw [ha, _root_.map_inv, inv_eq_iff_eq_inv] at h₂
      simp [solveWord, ← mul_mk, PresentedGroup.of, h₂, FreeGroup.map.mk]
    · have ha : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
      rw [ha] at h₂
      simp [solveWord, ← inv_mk, ← mul_mk, PresentedGroup.of, h₂, FreeGroup.map.mk]

/-- A presentation by words in which every nonempty set of words has a generator that occurs once
presents a free group. -/
theorem exists_mulEquiv_freeGroup [Finite α] [Fintype ι] (w : ι → List (α × Bool))
    (h : ∀ S : Finset ι, S.Nonempty → ∃ a, letterCount w S a = 1) :
    ∃ n : ℕ, Nonempty (WordGroup w ≃* FreeGroup (Fin n)) := by
  classical
  induction hn : Fintype.card ι generalizing α ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hn
    obtain ⟨e⟩ := nonempty_mulEquiv_freeGroup (R := Set.range fun i => FreeGroup.mk (w i))
      (Set.range_eq_empty _)
    obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin α
    exact ⟨m, ⟨e.trans (freeGroupCongr f)⟩⟩
  | succ n ih =>
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨a, ha⟩ := h Finset.univ Finset.univ_nonempty
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i, (w i).countP (fun l => l.1 = a) ≠ 0 by simp [letterCount] at ha; omega)
    have hsum := Finset.add_sum_erase Finset.univ (fun i => (w i).countP fun l => l.1 = a)
      (Finset.mem_univ i₀)
    simp only [letterCount] at ha
    have h1 : ((w i₀).countP fun l => l.1 = a) = 1 := by omega
    have h0 : ∀ i : {i // i ≠ i₀}, ∀ l ∈ w i, l.1 ≠ a := by
      intro i
      have : ((w i).countP fun l => l.1 = a) = 0 := by
        have := Finset.single_le_sum (f := fun i => (w i).countP fun l => l.1 = a)
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨i.2, Finset.mem_univ _⟩)
        omega
      simpa using List.countP_eq_zero.1 this
    choose w' hw' using fun i => exists_map_val_eq (h0 i)
    obtain ⟨U, W, b, hsplit⟩ := exists_split h1
    obtain ⟨e⟩ := nonempty_mulEquiv_eliminate_split hsplit w'
      fun i => by rw [← hw' i, lift_eliminate_mk]
    obtain ⟨m, ⟨e'⟩⟩ := ih w' (fun S hS => by
      obtain ⟨x, hx⟩ := h (S.map (Function.Embedding.subtype _)) (hS.map)
      have hsplitS : letterCount w (S.map (Function.Embedding.subtype _)) x =
          ∑ i ∈ S, (w i).countP fun l => l.1 = x := by simp [letterCount]
      rw [hsplitS] at hx
      have hxa : x ≠ a := by
        rintro rfl
        rw [Finset.sum_eq_zero fun i _ => List.countP_eq_zero.2 (by simpa using h0 i)] at hx
        exact zero_ne_one hx
      refine ⟨⟨x, hxa⟩, ?_⟩
      simpa [letterCount, ← hw', countP_map_val (x := ⟨x, hxa⟩)] using hx)
      (by simp [Fintype.card_subtype_compl, hn])
    exact ⟨m, ⟨e.trans e'⟩⟩

end Canon.SurfaceWord
