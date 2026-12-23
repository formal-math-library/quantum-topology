/-
Turning a whole tangle around.
-/
import Canon.Lemmas.PlanarAlgebra.ClosureCyclic
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.PlanarAlgebra.ThroughString

/-!
# Turning a list of slices around

`halfTurnWord a b t` is the list of slices `t`, from `a` to `b` end points, turned half-way
around: it has `b` end points on top and `a` below.  Turning half-way reverses stacking and
exchanges the two sides, so that a list turned half-way twice, that is with all its strings led
once around it, is isotopic to the list: for a box this is the full turn, for cups and caps it
follows from zigzags.

## Main results

* `PlanarAlgebraB.IsotopicB.turn_eq`: a list of slices makes a full turn.
-/

namespace PlanarAlgebraB

universe u

variable {L : ℕ → Type u}

/-- A list of slices from `a` to `b` end points turned half-way: its upper strings are led over
it to the right and its lower strings come from the left. -/
def halfTurnWord (a b : ℕ) (t : List (Slice L)) : List (Slice L) :=
  (nestCaps a).map (Slice.shift b) ++ t.map (Slice.shift b) ++ nestCups b

/-- The half-turned list fits the other way round. -/
theorem valid_halfTurnWord {s : Bool} {a b : ℕ} {t : List (Slice L)} (h : Valid s a t b) :
    Valid (shade s b) b (halfTurnWord a b t) a := by
  have h₁ := (valid_nestCaps (L := L) s 0 a).shift_left b
  have h₂ := (h.shift_left b).add_right a
  exact (((h₁.cast (Nat.zero_add b) (by omega)).append h₂).cast rfl rfl).append
    ((valid_nestCups (shade s b) a b).cast (by omega) rfl)

/-- Half-turning respects isotopy. -/
theorem IsotopicB.halfTurnWord_congr {s : Bool} {a b : ℕ} {t t' : List (Slice L)}
    (h : IsotopicB s a b t t') :
    IsotopicB (shade s b) b a (halfTurnWord a b t)
      (halfTurnWord a b t') := by
  induction h with
  | rel x y h =>
    exact IsotopicB.of_step (valid_halfTurnWord h.1) (valid_halfTurnWord h.2.1)
      (((h.2.2.map_shift b).append_left _).append_right _)
  | refl x => exact IsotopicB.refl _ _ _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Isotopic lists stay isotopic with one more string on the left. -/
theorem IsotopicB.shift_one {s : Bool} {a b : ℕ} {t t' : List (Slice L)}
    (h : IsotopicB s a b t t') :
    IsotopicB (!s) (a + 1) (b + 1) (t.map (Slice.shift 1)) (t'.map (Slice.shift 1)) := by
  induction h with
  | rel x y h =>
    exact IsotopicB.of_step (h.1.shift_left 1) (h.2.1.shift_left 1) (h.2.2.map_shift 1)
  | refl x => exact IsotopicB.refl _ _ _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Isotopic lists stay isotopic with one more string on the right. -/
theorem IsotopicB.add_one {s : Bool} {a b : ℕ} {t t' : List (Slice L)}
    (h : IsotopicB s a b t t') : IsotopicB s (a + 1) (b + 1) t t' := by
  induction h with
  | rel x y h => exact IsotopicB.of_step (h.1.add_right 1) (h.2.1.add_right 1) h.2.2
  | refl x => exact IsotopicB.refl _ _ _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Half-turning reverses stacking. -/
theorem IsotopicB.halfTurnWord_append {s : Bool} {a c b : ℕ} {t₁ t₂ : List (Slice L)}
    (h₁ : Valid s a t₁ c) (h₂ : Valid s c t₂ b) :
    IsotopicB (shade s b) b a (halfTurnWord a b (t₁ ++ t₂))
      (halfTurnWord c b t₂ ++ halfTurnWord a c t₁) := by
  have hw : Valid (shade s b) b (halfTurnWord c b t₂ ++
      halfTurnWord a c t₁) a := by
    refine (valid_halfTurnWord h₂).append ?_
    rw [← h₂.shade_eq s]
    exact valid_halfTurnWord h₁
  refine IsotopicB.symm ?_
  set r : List (Slice L) := nestCaps a ++ t₁ with hr
  have e₀ : halfTurnWord c b t₂ ++ halfTurnWord a c t₁ =
      ((nestCaps c).map (Slice.shift b) ++ t₂.map (Slice.shift b)) ++
        ((nestCups b).map (Slice.shift 0) ++ (r.map (Slice.shift c)).map (Slice.shift 0)) ++
          nestCups c := by
    simp only [halfTurnWord, hr, map_shift_zero, List.map_append,
      List.append_assoc]
  rw [e₀] at hw ⊢
  have i₁ := IsotopicB.interchange (nestCups b) (valid_nestCups (shade s b) 0 b)
    (r.map (Slice.shift c)) 0 0 (b + b) rfl (by omega) _ _ hw
  refine i₁.trans ?_
  have w₁ := (IsotopicB.valid_iff i₁).1 hw
  have e₁ : ((nestCaps c).map (Slice.shift b) ++ t₂.map (Slice.shift b)) ++
      ((r.map (Slice.shift c)).map (Slice.shift (b + b)) ++ (nestCups b).map (Slice.shift 0)) ++
        nestCups c =
      (nestCaps c).map (Slice.shift b) ++ (t₂.map (Slice.shift b) ++
        (r.map (Slice.shift c)).map (Slice.shift (b + b))) ++ (nestCups b ++ nestCups c) := by
    simp only [map_shift_zero, List.append_assoc]
  rw [e₁] at w₁ ⊢
  have i₂ := IsotopicB.interchange t₂ h₂ (r.map (Slice.shift c)) b (b + b) (b + c) rfl rfl _ _ w₁
  refine i₂.trans ?_
  have w₂ := (IsotopicB.valid_iff i₂).1 w₁
  have e₂ : (nestCaps c).map (Slice.shift b) ++
      ((r.map (Slice.shift c)).map (Slice.shift (b + c)) ++ t₂.map (Slice.shift b)) ++
        (nestCups b ++ nestCups c) =
      ([] : List (Slice L)) ++ ((nestCaps c).map (Slice.shift b) ++
        r.map (Slice.shift (b + (c + c)))) ++
        (t₂.map (Slice.shift b) ++ (nestCups b ++ nestCups c)) := by
    simp only [map_shift_map_shift, List.nil_append, List.append_assoc, Nat.add_assoc]
  rw [e₂] at w₂ ⊢
  have i₃ := IsotopicB.interchange (nestCaps c) (valid_nestCaps (shade s b) 0 c) r b
    (b + (c + c)) b (by omega) rfl _ _ w₂
  refine i₃.trans ?_
  have w₃ := (IsotopicB.valid_iff i₃).1 w₂
  have e₃ : ([] : List (Slice L)) ++ (r.map (Slice.shift b) ++ (nestCaps c).map (Slice.shift b)) ++
      (t₂.map (Slice.shift b) ++ (nestCups b ++ nestCups c)) =
      (r.map (Slice.shift b) ++ (nestCaps c).map (Slice.shift b) ++ t₂.map (Slice.shift b)) ++
        ((nestCups b).map (Slice.shift 0) ++ (nestCups c).map (Slice.shift 0)) ++ [] := by
    simp only [map_shift_zero, List.nil_append, List.append_nil, List.append_assoc]
  rw [e₃] at w₃ ⊢
  have i₄ := IsotopicB.interchange (nestCups b) (valid_nestCups (shade s b) 0 b) (nestCups c)
    0 0 (b + b) rfl (by omega) _ _ w₃
  refine i₄.trans ?_
  have w₄ := (IsotopicB.valid_iff i₄).1 w₃
  have e₄ : (r.map (Slice.shift b) ++ (nestCaps c).map (Slice.shift b) ++
      t₂.map (Slice.shift b)) ++
        ((nestCups c).map (Slice.shift (b + b)) ++ (nestCups b).map (Slice.shift 0)) ++ [] =
      (r.map (Slice.shift b) ++ (nestCaps c).map (Slice.shift b)) ++
        (t₂.map (Slice.shift b) ++ (nestCups c).map (Slice.shift (b + b))) ++ nestCups b := by
    simp only [map_shift_zero, List.append_nil, List.append_assoc]
  rw [e₄] at w₄ ⊢
  have i₅ := IsotopicB.interchange t₂ h₂ (nestCups c) b (b + b) (b + c) rfl rfl _ _ w₄
  refine i₅.trans ?_
  have w₅ := (IsotopicB.valid_iff i₅).1 w₄
  have e₅ : (r.map (Slice.shift b) ++ (nestCaps c).map (Slice.shift b)) ++
      ((nestCups c).map (Slice.shift (b + c)) ++ t₂.map (Slice.shift b)) ++ nestCups b =
      r.map (Slice.shift b) ++ ((nestCaps c).map (Slice.shift b) ++
        (nestCups c).map (Slice.shift (b + c))) ++ (t₂.map (Slice.shift b) ++ nestCups b) := by
    simp only [List.append_assoc]
  rw [e₅] at w₅ ⊢
  have i₆ := IsotopicB.zigzag c b (b + c) rfl _ _ w₅
  refine i₆.trans ?_
  have e₆ : r.map (Slice.shift b) ++ (t₂.map (Slice.shift b) ++ nestCups b) =
      halfTurnWord a b (t₁ ++ t₂) := by
    simp only [halfTurnWord, hr, List.map_append, List.append_assoc]
  rw [e₆]
  exact IsotopicB.refl _ _ _ _

/-- A string on the left of a list is a string on the right of the half-turned list. -/
theorem IsotopicB.halfTurnWord_shift_one {s : Bool} {a b : ℕ} {t : List (Slice L)}
    (h : Valid s a t b) :
    IsotopicB (shade s b) (b + 1) (a + 1)
      (halfTurnWord (a + 1) (b + 1) (t.map (Slice.shift 1)))
      (halfTurnWord a b t) := by
  have hY : Valid (shade s b) (b + 1) (([Slice.cap (b + 1), Slice.cup b] : List (Slice L)) ++
      halfTurnWord a b t) (a + 1) := by
    refine Valid.append ?_ ((valid_halfTurnWord h).add_right 1)
    exact ⟨(le_refl (b + 1) : b + 1 ≤ b + 1), (show b + 2 ≤ b + 1 - 0 + 2 by omega), rfl⟩
  have hr : Valid s (a + a) t (b + a) := h.add_right a
  have hs := IsotopicB.of_snake (u := []) (v := halfTurnWord a b t)
    ⟨b, Or.inr rfl⟩ hY
  have e₀ : ([Slice.cap (b + 1), Slice.cup b] : List (Slice L)) ++
      halfTurnWord a b t =
      [Slice.cap (b + 1)] ++ (([Slice.cup 0] : List (Slice L)).map (Slice.shift b) ++
        (nestCaps a ++ t).map (Slice.shift b)) ++ nestCups b := by
    simp [halfTurnWord, Slice.shift, Slice.cup]
  rw [e₀] at hY
  have i₁ := IsotopicB.interchange (s' := shade (shade s b) b) (a' := 2) (b' := 0)
    ([Slice.cup 0] : List (Slice L)) ⟨le_refl 2, rfl⟩ (nestCaps a ++ t) b b (b + 2) rfl rfl
    _ _ hY
  have e₁ : [Slice.cap (b + 1)] ++ ((nestCaps a ++ t).map (Slice.shift (b + 2)) ++
      ([Slice.cup 0] : List (Slice L)).map (Slice.shift b)) ++ nestCups b =
      halfTurnWord (a + 1) (b + 1) (t.map (Slice.shift 1)) := by
    simp only [halfTurnWord, map_shift_nestCaps_succ, nestCups_succ,
      List.map_append, map_shift_map_shift]
    simp [Slice.shift, Slice.cup]
  rw [e₁, ← e₀] at i₁
  exact i₁.symm.trans hs

/-- A string on the right of a list is a string on the left of the half-turned list. -/
theorem IsotopicB.halfTurnWord_add_one {s : Bool} {a b : ℕ} {t : List (Slice L)}
    (h : Valid s a t b) :
    IsotopicB (shade s (b + 1)) (b + 1) (a + 1) (halfTurnWord (a + 1) (b + 1) t)
      ((halfTurnWord a b t).map (Slice.shift 1)) := by
  set H := (halfTurnWord a b t).map (Slice.shift 1) with hH
  have hY : Valid (shade s (b + 1)) (b + 1)
      (H ++ ([Slice.cap 1, Slice.cup 0] : List (Slice L))) (a + 1) := by
    refine ((valid_halfTurnWord h).shift_left 1).append ?_
    exact ⟨(show 1 ≤ a + 1 by omega), (show 0 + 2 ≤ a + 1 - 0 + 2 by omega), rfl⟩
  have hs := IsotopicB.of_snake (u := H) (v := [])
    (l := [Slice.cap 1, Slice.cup 0]) ⟨0, Or.inr rfl⟩ (by rwa [List.append_nil])
  rw [List.append_nil, List.append_nil] at hs
  set B : List (Slice L) := t.map (Slice.shift b) ++ nestCups b with hB
  have hBv : Valid (shade s b) (a + b) B 0 :=
    (h.shift_left b).append ((valid_nestCups _ 0 b).cast (by omega) rfl)
  have e₀ : H ++ ([Slice.cap 1, Slice.cup 0] : List (Slice L)) =
      (nestCaps a).map (Slice.shift (b + 1)) ++ (B.map (Slice.shift 1) ++
        ([Slice.cap 0] : List (Slice L)).map (Slice.shift 1)) ++ [Slice.cup 0] := by
    simp only [hH, hB, halfTurnWord, List.map_append, map_shift_map_shift,
      List.append_assoc, Nat.add_comm 1 b]
    rfl
  rw [e₀] at hY
  have i₁ := IsotopicB.interchange B hBv ([Slice.cap 0] : List (Slice L)) 1 1 (a + b + 1) rfl
    (by omega) _ _ hY
  have e₁ : (nestCaps a).map (Slice.shift (b + 1)) ++
      (([Slice.cap 0] : List (Slice L)).map (Slice.shift (a + b + 1)) ++
        B.map (Slice.shift 1)) ++ [Slice.cup 0] =
      halfTurnWord (a + 1) (b + 1) t := by
    have ec : (nestCaps (a + 1) : List (Slice L)) = nestCaps a ++ [Slice.cap a] := nestCaps_succ a
    have eu : (nestCups (b + 1) : List (Slice L)) =
        (nestCups b).map (Slice.shift 1) ++ nestCups 1 := by
      rw [Nat.add_comm, nestCups_add]
    simp only [halfTurnWord, hB, ec, eu, List.map_append, map_shift_map_shift]
    simp [Slice.shift, Slice.cap, nestCups, Nat.add_comm]
    omega
  rw [e₁, ← e₀] at i₁
  exact i₁.symm.trans hs

/-- Half-turning twice restores the shading. -/
theorem Valid.shade_shade_eq {s : Bool} {a b : ℕ} {t : List (Slice L)} (h : Valid s a t b) :
    shade (shade s b) a = s := by
  rw [h.shade_eq, shade_shade]

/-- A list makes a full turn with one more string on its left if it does so alone. -/
theorem IsotopicB.turn_shift_one {s : Bool} {a b : ℕ} {t : List (Slice L)} (h : Valid s a t b)
    (ht : IsotopicB s a b (halfTurnWord b a
      (halfTurnWord a b t)) t) :
    IsotopicB (!s) (a + 1) (b + 1) (halfTurnWord (b + 1) (a + 1)
      (halfTurnWord (a + 1) (b + 1) (t.map (Slice.shift 1))))
      (t.map (Slice.shift 1)) := by
  have h₁ := (IsotopicB.halfTurnWord_shift_one h).halfTurnWord_congr
  have h₂ := IsotopicB.halfTurnWord_add_one (valid_halfTurnWord h)
  have e : shade (shade s b) (a + 1) = !s := congrArg (fun x => !x) h.shade_shade_eq
  rw [e] at h₁ h₂
  exact h₁.trans (h₂.trans ht.shift_one)

/-- A list makes a full turn with one more string on its right if it does so alone. -/
theorem IsotopicB.turn_add_one {s : Bool} {a b : ℕ} {t : List (Slice L)} (h : Valid s a t b)
    (ht : IsotopicB s a b (halfTurnWord b a
      (halfTurnWord a b t)) t) :
    IsotopicB s (a + 1) (b + 1) (halfTurnWord (b + 1) (a + 1)
      (halfTurnWord (a + 1) (b + 1) t)) t := by
  have h₁ := (IsotopicB.halfTurnWord_add_one h).halfTurnWord_congr
  have h₂ := IsotopicB.halfTurnWord_shift_one (valid_halfTurnWord h)
  rw [(h.add_right 1).shade_shade_eq] at h₁
  rw [h.shade_shade_eq] at h₂
  exact h₁.trans (h₂.trans ht.add_one)

/-- A cup turned half-way is a cap. -/
theorem IsotopicB.halfTurnWord_cup (s : Bool) :
    IsotopicB s 0 2 (halfTurnWord 2 0 [(Slice.cup 0 : Slice L)]) [Slice.cap 0] := by
  have e : halfTurnWord 2 0 [(Slice.cup 0 : Slice L)] =
      [Slice.cap 0] ++ [Slice.cap 1, Slice.cup 0] ++ [] := by
    simp [halfTurnWord, nestCaps, nestCups, List.range_succ, Slice.shift,
      Slice.cap, Slice.cup]
  rw [e]
  exact IsotopicB.of_snake (v := []) ⟨0, Or.inr rfl⟩
    (⟨le_refl 0, (show 1 ≤ 0 - 0 + 2 by omega), (show 0 + 2 ≤ 0 - 0 + 2 - 0 + 2 by omega), rfl⟩ :
      Valid s 0 [Slice.cap 0, Slice.cap 1, Slice.cup 0] 2)

/-- A cap turned half-way is a cup. -/
theorem IsotopicB.halfTurnWord_cap (s : Bool) :
    IsotopicB s 2 0 (halfTurnWord 0 2 [(Slice.cap 0 : Slice L)]) [Slice.cup 0] := by
  have e : halfTurnWord 0 2 [(Slice.cap 0 : Slice L)] =
      [] ++ [Slice.cap 2, Slice.cup 1] ++ [Slice.cup 0] := by
    simp [halfTurnWord, nestCaps, nestCups, List.range_succ, Slice.shift,
      Slice.cap, Slice.cup]
  rw [e]
  exact IsotopicB.of_snake (u := []) ⟨1, Or.inr rfl⟩
    (⟨le_refl 2, (show 1 + 2 ≤ 2 - 0 + 2 by omega), (show 0 + 2 ≤ 2 - 0 + 2 - 2 + 0 by omega),
      rfl⟩ : Valid s 2 [Slice.cap 2, Slice.cup 1, Slice.cup 0] 0)

/-- A box makes a full turn. -/
theorem IsotopicB.turn_box {k : ℕ} (x : L k) :
    IsotopicB false k k (halfTurnWord k k
      (halfTurnWord k k [Slice.box 0 x])) [Slice.box 0 x] := by
  have h := IsotopicB.fullTurn x 0 [] [] (s := false) (a := k) (b := k)
    ⟨⟨(show 0 + k ≤ k by omega), rfl⟩, show k - k + k = k by omega⟩
  have e : halfTurnWord k k (halfTurnWord k k [Slice.box 0 x]) =
      [] ++ ((nestCaps (k + k)).map (Slice.shift (0 + k)) ++
        Slice.box (0 + (k + k)) x :: (nestCups (k + k)).map (Slice.shift 0)) ++ [] := by
    simp only [halfTurnWord, nestCaps_add, nestCups_add, List.map_append,
      List.map_cons, List.map_nil, map_shift_map_shift, map_shift_zero, Nat.zero_add,
      List.nil_append, List.append_nil, List.append_assoc, List.cons_append, Slice.shift_box,
      Nat.add_zero]
  rw [e]
  exact h.symm

/-- One slice makes a full turn, wherever it is. -/
theorem IsotopicB.turn_slice {s : Bool} {a c : ℕ} {g : Slice L} (hg : Valid s a [g] c) :
    IsotopicB s a c (halfTurnWord c a (halfTurnWord a c [g])) [g] := by
  -- it is enough to turn the slice alone
  have key : ∀ (p q : ℕ) {s : Bool} {a b : ℕ} {t : List (Slice L)}, Valid s a t b →
      IsotopicB s a b (halfTurnWord b a (halfTurnWord a b t)) t →
      IsotopicB (shade s p) (a + q + p) (b + q + p) (halfTurnWord (b + q + p)
        (a + q + p) (halfTurnWord (a + q + p) (b + q + p)
          (t.map (Slice.shift p)))) (t.map (Slice.shift p)) := by
    intro p q s a b t ht h
    have hq : Valid s (a + q) t (b + q) ∧ IsotopicB s (a + q) (b + q)
        (halfTurnWord (b + q) (a + q)
          (halfTurnWord (a + q) (b + q) t)) t := by
      induction q with
      | zero => exact ⟨ht, h⟩
      | succ q ih => exact ⟨ih.1.add_right 1, IsotopicB.turn_add_one ih.1 ih.2⟩
    induction p with
    | zero => simpa only [map_shift_zero, Nat.add_zero, shade] using hq.2
    | succ p ih =>
      have e : (t.map (Slice.shift p)).map (Slice.shift 1) = t.map (Slice.shift (p + 1)) := by
        rw [map_shift_map_shift, Nat.add_comm]
      rw [← e]
      exact IsotopicB.turn_shift_one (hq.1.shift_left p) ih
  obtain ⟨p, κ⟩ := g
  rcases κ with (_ | _) | ⟨k, x⟩
  · have hh : p + 2 ≤ a ∧ a - 2 + 0 = c := hg
    obtain ⟨q, rfl⟩ : ∃ q, a = 2 + q + p := ⟨a - (2 + p), by omega⟩
    obtain rfl : c = 0 + q + p := by omega
    have h := key p q (s := shade s p) (a := 2) (b := 0) (t := [Slice.cup 0]) ⟨le_refl 2, rfl⟩
      (by
        have h := (IsotopicB.halfTurnWord_cup (L := L) (shade s p)).halfTurnWord_congr
        rw [shade_add_two] at h
        exact h.trans (IsotopicB.halfTurnWord_cap _))
    rw [shade_shade] at h
    exact h
  · have hh : p ≤ a ∧ a - 0 + 2 = c := hg
    obtain ⟨q, rfl⟩ : ∃ q, a = 0 + q + p := ⟨a - p, by omega⟩
    obtain rfl : c = 2 + q + p := by omega
    have h := key p q (s := shade s p) (a := 0) (b := 2) (t := [Slice.cap 0]) ⟨le_refl 0, rfl⟩
      ((IsotopicB.halfTurnWord_cap (L := L) (shade s p)).halfTurnWord_congr.trans
        (IsotopicB.halfTurnWord_cup _))
    rw [shade_shade] at h
    exact h
  · have hh : (p + k ≤ a ∧ shade s p = false) ∧ a - k + k = c := hg
    obtain ⟨q, rfl⟩ : ∃ q, a = k + q + p := ⟨a - (k + p), by omega⟩
    obtain rfl : c = k + q + p := by omega
    have h := key p q (s := false) (a := k) (b := k) (t := [Slice.box 0 x])
      ⟨⟨(show 0 + k ≤ k by omega), rfl⟩, show k - k + k = k by omega⟩ (IsotopicB.turn_box x)
    rw [show shade false p = s by rw [← hh.1.2, shade_shade]] at h
    exact h

/-- **A list of slices makes a full turn**: turned half-way twice it is isotopic to itself. -/
theorem IsotopicB.turn_eq {s : Bool} : ∀ {a b : ℕ} {t : List (Slice L)}, Valid s a t b →
    IsotopicB s a b (halfTurnWord b a (halfTurnWord a b t)) t
  | a, b, [], h => by
    obtain rfl : a = b := h
    have hnil : ∀ s' : Bool, IsotopicB s' a a
        (halfTurnWord a a ([] : List (Slice L))) [] := by
      intro s'
      have hv := valid_halfTurnWord (L := L) (s := shade s' a) (t := []) (rfl : a = a)
      rw [shade_shade] at hv
      have e : halfTurnWord a a ([] : List (Slice L)) =
          [] ++ ((nestCaps a).map (Slice.shift (0 + a)) ++
            (nestCups a).map (Slice.shift 0)) ++ [] := by
        simp [halfTurnWord, map_shift_zero]
      rw [e] at hv ⊢
      exact IsotopicB.zigzag_left a 0 (0 + a) rfl [] [] hv
    have h₂ := (hnil (shade s a)).halfTurnWord_congr
    rw [shade_shade] at h₂
    exact h₂.trans (hnil s)
  | a, b, g :: t, h => by
    have hg : Valid s a [g] (a - g.top + g.bot) := ⟨h.1, rfl⟩
    have ht : Valid s (a - g.top + g.bot) t b := h.2
    have h₁ := (IsotopicB.halfTurnWord_append hg ht).halfTurnWord_congr
    rw [h.shade_shade_eq] at h₁
    have hH₁ := valid_halfTurnWord hg
    rw [ht.shade_eq s] at hH₁
    have h₂ := IsotopicB.halfTurnWord_append (valid_halfTurnWord ht) hH₁
    rw [h.shade_shade_eq] at h₂
    have hX := valid_halfTurnWord (valid_halfTurnWord hg)
    rw [hg.shade_shade_eq] at hX
    have hT := valid_halfTurnWord (valid_halfTurnWord ht)
    rw [ht.shade_shade_eq] at hT
    exact h₁.trans (h₂.trans (((IsotopicB.turn_slice hg).append_right hT).trans
      ((IsotopicB.turn_eq ht).append_left hg)))

end PlanarAlgebraB
