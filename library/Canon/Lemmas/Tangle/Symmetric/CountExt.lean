import Canon.Lemmas.Tangle.Symmetric.Counts
import Mathlib.Data.ZMod.Basic

/-!
# A morphism is determined by its numbers of colourings

## Main results

* `TangleB.SymCat.hom_ext_of_count`: two morphisms of the symmetric category of strands with the
  same numbers of colourings are equal.
-/

open CategoryTheory MonoidalCategory SymmetricStrands

namespace SymmetricStrands

/-- A letter is put into a word in only one way at each place. -/
theorem Ins.eq_of_pos {t : Bool} {w w' u : List Bool} (i : Ins t w u) (i' : Ins t w' u)
    (h : i.pos = i'.pos) : (⟨w, i⟩ : Σ w, Ins t w u) = ⟨w', i'⟩ := by
  induction i generalizing w' with
  | here w =>
    cases i' with
    | here => rfl
    | there a i' => simp [pos] at h
  | there a i ih =>
    cases i' with
    | here => simp [pos] at h
    | there a i' =>
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj (ih i' (Nat.succ.inj h))
      rw [eq_of_heq h']

/-- The zigzag of a strand beside others. -/
theorem Strands.close_front {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    (P : Strands D) {s t : Bool} (h : s ≠ t) (U : D) :
    P.X t ◁ front (P.cup h) U ≫ close (P.cap h.symm) (P.X t ⊗ U) = 𝟙 _ := by
  simp only [front, close, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ ((ρ_ (P.X t)).inv ≫ P.X t ◁ P.cup h ≫ (α_ _ _ _).inv ≫
      P.cap h.symm ▷ P.X t ≫ (λ_ _).hom) ▷ U ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [P.zag h]; monoidal

end SymmetricStrands

namespace TangleB.SymCat

open Counts

/-- Colours that no sign moves fit every code. -/
theorem Counts.count_replicate_ne_zero {S : Type} [Finite S] [MulAction ℤˣ S] (C : Counts S) {o : S}
    (ho : ∀ r : ℤˣ, r • o = o) {u : List Bool} (c : Code u) :
    C.count (u := []) (strands.val c) [] (List.replicate u.length o) ≠ 0 := by
  classical
  induction c with
  | loops m n =>
    have h (e : Bool) : Nat.card {a : S // sign e • a = a} ≠ 0 :=
      have : Nonempty {a : S // sign e • a = a} := ⟨⟨o, ho _⟩⟩
      Nat.card_pos.ne'
    rw [Strands.val, List.length_nil, List.replicate_zero]
    exact (count_circles (C := C) m n).trans_ne (mul_ne_zero (pow_ne_zero _ (h _))
      (pow_ne_zero _ (h _)))
  | @arc s t h e w u i c ih =>
    have h1 : List.replicate u.length o = (List.replicate w.length o).insertIdx i.pos o := by
      refine (List.eq_replicate_iff.2 ⟨?_, fun b hb => ?_⟩).symm
      · rw [List.length_insertIdx_of_le_length (by simpa using i.pos_le), List.length_replicate,
          i.length_eq]
      · obtain h | h := List.eq_or_mem_of_mem_insertIdx hb
        · exact h
        · exact List.eq_of_mem_replicate h
    rw [List.length_cons, List.replicate_succ, h1]
    rw [count_arc (C := C) h e i c o o (by simp), if_pos (ho _)]
    exact ih

/-- Codes with the same numbers of colourings belong to the same morphism. -/
theorem val_eq_of_count (C : ∀ (S : Type) [Finite S] [MulAction ℤˣ S], Counts S) {u : List Bool}
    (c c' : Code u) (h : ∀ (S : Type) [Finite S] [MulAction ℤˣ S] [Nonempty S] (y : List S),
      (C S).count (u := []) (strands.val c) [] y = (C S).count (u := []) (strands.val c') [] y) :
    strands.val c = strands.val c' := by
  classical
  induction c with
  | loops m n =>
    cases c' with | loops m' n' =>
    have h3 := h (ZMod 3) []
    have h2 := h (ZMod 2) []
    simp only [Strands.val] at h2 h3
    rw [count_circles, count_circles] at h2 h3
    have e1 : Nat.card {a : ZMod 3 // sign false • a = a} = 1 := by
      rw [Nat.card_eq_fintype_card]; decide
    have e2 : Nat.card {a : ZMod 3 // sign true • a = a} = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have e3 (e : Bool) : Nat.card {a : ZMod 2 // sign e • a = a} = 2 := by
      rw [Nat.card_eq_fintype_card]; revert e; decide
    rw [e1, e2, one_pow, one_pow, one_mul, one_mul] at h3
    obtain rfl := Nat.pow_right_injective (Nat.le_succ 2) h3
    rw [e3, e3] at h2
    obtain rfl := Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right (pow_pos two_pos n) h2)
    rfl
  | @arc s t hst e w u i c ih =>
    cases c' with | @arc _ t' hst' e' w' _ i' c' =>
    obtain rfl : t = t' := by revert hst hst'; cases s <;> cases t <;> cases t' <;> simp
    have key : i.pos = i'.pos ∧ e = e' := by
      have h1 := h (ZMod 3)
        (1 :: (List.replicate w.length 0).insertIdx i.pos (sign (xor s e) • 1))
      rw [count_arc hst e i c _ _ (by simp), if_pos rfl] at h1
      set x := (List.replicate w.length (0 : ZMod 3)).insertIdx i.pos (sign (xor s e) • 1) with hx
      have hx' : x.length = u.length := by
        rw [hx, List.length_insertIdx_of_le_length (by simpa using i.pos_le), List.length_replicate,
          i.length_eq]
      have hi' : i'.pos < x.length := by
        rw [hx', i'.length_eq]
        exact Nat.lt_succ_of_le i'.pos_le
      rw [← List.insertIdx_eraseIdx_getElem hi', count_arc hst' e' i' c' _ _
        (by rw [List.length_eraseIdx_of_lt hi', hx', i'.length_eq]; rfl)] at h1
      have h2 := (ite_ne_right_iff.1 (h1.symm.trans_ne
        ((C (ZMod 3)).count_replicate_ne_zero (fun r => smul_zero r) c))).1
      simp only [hx, List.getElem_insertIdx, List.getElem_replicate] at h2
      split_ifs at h2 with h3 h4
      · exact absurd h2 (by clear * -; revert s e'; decide)
      · exact ⟨h4.symm, by clear * - h2; revert s e e'; decide⟩
      · exact absurd h2 (by clear * -; revert s e'; decide)
    obtain ⟨hi, rfl⟩ := key
    cases i.eq_of_pos i' hi
    rw [Strands.val, Strands.val, ih c' fun S _ _ _ y => ?_]
    by_cases hy : y.length = w.length
    · obtain ⟨a⟩ := ‹Nonempty S›
      have h1 := h S (a :: y.insertIdx i.pos (sign (xor s e) • a))
      rwa [count_arc hst e i c _ _ hy, count_arc hst' e i c' _ _ hy, if_pos rfl, if_pos rfl] at h1
    · rw [(C S).count_eq_zero (u := []) _ fun h' => hy h'.2,
        (C S).count_eq_zero (u := []) _ fun h' => hy h'.2]

/-- **A morphism is determined by its numbers of colourings.** -/
theorem hom_ext_of_count (C : ∀ (S : Type) [Finite S] [MulAction ℤˣ S], Counts S) {a b : List Bool}
    {f g : strands.obj a ⟶ strands.obj b}
    (h : ∀ (S : Type) [Finite S] [MulAction ℤˣ S] (x y : List S),
      (C S).count f x y = (C S).count g x y) : f = g := by
  induction a generalizing b with
  | nil =>
    have key (f : 𝟙_ SymCat ⟶ strands.obj b) : strands.IsCoded f := by
      have h1 := isCoded (u := []) (v := b) (f ≫ (objIso b).hom) (g := 𝟙 _) ⟨.loops 0 0, rfl⟩
      rwa [Category.id_comp, show (objIso []).hom ≫ (f ≫ (objIso b).hom) ≫ (objIso b).inv = f from
        (Category.id_comp _).trans ((Category.assoc _ _ _).trans
          ((congrArg (f ≫ ·) (objIso b).hom_inv_id).trans (Category.comp_id f)))] at h1
    obtain ⟨c, rfl⟩ := key f
    obtain ⟨c', rfl⟩ := key g
    exact val_eq_of_count C c c' fun S _ _ _ y => h S [] y
  | cons s a ih =>
    have hs : (!s) ≠ s := Bool.not_ne_self s
    have key (f : strands.X s ⊗ strands.obj a ⟶ strands.obj b) :
        strands.X s ◁ (front (strands.cup hs) (strands.obj a) ≫ strands.X (!s) ◁ f) ≫
          close (strands.cap hs.symm) (strands.obj b) = f := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← close_natural,
        ← Category.assoc, strands.close_front, Category.id_comp]
    rw [← key f, ← key g]
    congr 2
    refine ih (b := (!s) :: b) fun S _ _ x y => ?_
    refine ((C S).count_comp (u := a) (v := (!s) :: s :: a) (w := (!s) :: b) _ _ x y).trans
      (Eq.trans ?_ ((C S).count_comp (u := a) (v := (!s) :: s :: a) (w := (!s) :: b) _ _ x y).symm)
    exact finsum_congr fun z => congrArg _
      ((C S).count_whiskerLeft_congr (!s) (u := s :: a) (v := b) (h S) z y)

end TangleB.SymCat
