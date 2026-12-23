import Canon.Other.Proofs.Lemmas.Braid.Word.BandGenerator

/-!
# Words of levels

A list of levels with signs, as read from polar graphs, stands for a product of generators. A band
is the middle one of a run of levels down to it and back up, and also of a run up to its top and
back down.

## Main definitions

* `Canon.BraidGroup.levelProd`: the product of a list of levels with signs.

## Main results

* `Canon.BraidGroup.natBand_eq_levelProd`, `Canon.BraidGroup.natBand_eq_levelProd'`.
-/

namespace Canon.BraidGroup

variable (n : ℕ)

/-- The product of the generators of a list of levels with signs. -/
def levelProd (l : List (ℕ × Bool)) : BraidGroup n :=
  (l.map fun g => if g.2 then natGen n g.1 else (natGen n g.1)⁻¹).prod

@[simp] theorem levelProd_nil : levelProd n [] = 1 := rfl

@[simp] theorem levelProd_append (l l' : List (ℕ × Bool)) :
    levelProd n (l ++ l') = levelProd n l * levelProd n l' := by
  simp [levelProd]

@[simp] theorem levelProd_singleton (i : ℕ) (b : Bool) :
    levelProd n [(i, b)] = if b then natGen n i else (natGen n i)⁻¹ := by
  simp [levelProd]

theorem levelProd_flatMap {α : Type*} (l : List α) (f : α → List (ℕ × Bool)) :
    levelProd n (l.flatMap f) = (l.map fun a => levelProd n (f a)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- A list of small levels is the list of levels of a word, with the same product. -/
theorem exists_word_levelProd {l : List (ℕ × Bool)} (h : ∀ g ∈ l, g.1 + 1 < n) :
    ∃ w : BraidWord n, w.map (Prod.map Fin.val id) = l ∧ ofWord w = levelProd n l := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g l ih =>
    obtain ⟨w, hw, hp⟩ := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    have hg : g.1 < n - 1 := by have := h g (List.mem_cons_self ..); omega
    refine ⟨(⟨g.1, hg⟩, g.2) :: w, by simp [hw], ?_⟩
    rw [ofWord_cons, hp]
    cases hb : g.2 <;> simp [levelProd, hb, natGen_of_lt hg]

/-- The generators from `s` upwards, `k` of them. -/
def upRun (s k : ℕ) (b : Bool) : List (ℕ × Bool) :=
  (List.range k).map fun i => (s + i, b)

/-- The generators down to `s`, `k` of them. -/
def downRun (s k : ℕ) (b : Bool) : List (ℕ × Bool) :=
  (List.range k).map fun i => (s + k - 1 - i, b)

theorem downRun_eq_reverse (s k : ℕ) (b : Bool) : downRun s k b = (upRun s k b).reverse := by
  refine List.ext_getElem (by simp [downRun, upRun]) fun i h h' => ?_
  simp [downRun, upRun] at h ⊢
  omega

theorem levelProd_upRun (s k : ℕ) (b : Bool) :
    levelProd n (upRun s k b) = (levelProd n (downRun s k !b))⁻¹ := by
  induction k with
  | zero => simp [upRun, downRun]
  | succ k ih =>
    have h1 : upRun s (k + 1) b = upRun s k b ++ [(s + k, b)] := by
      simp [upRun, List.range_succ]
    have h2 : downRun s (k + 1) (!b) = [(s + k, !b)] ++ downRun s k (!b) := by
      simp [downRun_eq_reverse, upRun, List.range_succ]
    rw [h1, h2, levelProd_append, levelProd_append, mul_inv_rev, ih]
    cases b <;> simp

/-- A band is its lowest generator between a run down to it and the run back. -/
theorem natBand_eq_levelProd (s k : ℕ) :
    natBand n s (s + 1 + k) = levelProd n (downRun (s + 1) k true) * natGen n s *
      levelProd n (upRun (s + 1) k false) := by
  induction k with
  | zero => simp [upRun, downRun]
  | succ k ih =>
    have h1 : upRun (s + 1) (k + 1) false = upRun (s + 1) k false ++ [(s + 1 + k, false)] := by
      simp [upRun, List.range_succ]
    have h2 : downRun (s + 1) (k + 1) true = [(s + 1 + k, true)] ++ downRun (s + 1) k true := by
      simp [downRun_eq_reverse, upRun, List.range_succ]
    rw [← add_assoc, natBand_succ (by omega), ih, h1, h2, levelProd_append, levelProd_append]
    simp [mul_assoc]

/-- A band is its highest generator between a run of inverses up to it and the run back. -/
theorem natBand_eq_levelProd' {s k : ℕ} (h : s + 1 + k < n) :
    natBand n s (s + 1 + k) = levelProd n (upRun s k false) * natGen n (s + k) *
      levelProd n (downRun s k true) := by
  induction k generalizing s with
  | zero => simp [upRun, downRun]
  | succ k ih =>
    have h1 : upRun s (k + 1) false = [(s, false)] ++ upRun (s + 1) k false := by
      refine List.ext_getElem (by simp [upRun]) fun i hi hi' => ?_
      rcases i with _ | i <;> simp [upRun]; omega
    have h2 : downRun s (k + 1) true = downRun (s + 1) k true ++ [(s, true)] := by
      rw [downRun_eq_reverse, downRun_eq_reverse, ← List.reverse_singleton (a := (s, true)),
        ← List.reverse_append]
      refine congrArg List.reverse (List.ext_getElem (by simp [upRun]) fun i hi hi' => ?_)
      rcases i with _ | i <;> simp [upRun]; omega
    have e : s + 1 + (k + 1) = s + 1 + 1 + k := by omega
    have hkey := natBand_triangle_right (n := n) (r := s) (s := s + 1) (t := s + 1 + 1 + k)
      (by omega) (by omega) (by omega)
    rw [natBand_succ_self] at hkey
    rw [h1, h2, levelProd_append, levelProd_append, e,
      show natBand n s (s + 1 + 1 + k) = (natGen n s)⁻¹ * (natGen n s * natBand n s (s + 1 + 1 + k))
        from (inv_mul_cancel_left _ _).symm, ← hkey, ih (s := s + 1) (by omega)]
    simp [show s + (k + 1) = s + 1 + k by omega, mul_assoc]

end Canon.BraidGroup
