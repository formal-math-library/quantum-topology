import Canon.Lyubashenko.Proofs.Contraction.CupFlip
import Canon.Lyubashenko.Proofs.Contraction.ClosingSwap

/-!
# Two remote minima commute

When the arcs through two neighbouring minima form one loop, either of the two may close it; the
remote case follows by carrying one minimum towards the other.

## Main results

* `Lyubashenko.Contraction.sim_cup_cup`: two remote minima commute.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A crossing and then a remote minimum. -/
theorem sim_cross_cup (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i k k' : ℕ}
    {o d : Bool} (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2)
    (hV : Valid (.cross k' o :: .cup i d :: a) D) :
    Sim j α D (.cross k' o :: .cup i d :: a) (.cup i d :: .cross k o :: a) := by
  obtain ⟨hk, hi, ha⟩ := hV
  rw [length_swapAt] at hi
  refine (sim_cup_cross hj h ⟨hi, ?_, ?_⟩).symm
  · rw [length_insert2 hi]; omega
  · rwa [swapAt_insert2 _ _ h hi hk]

/-- A maximum and then a remote minimum. -/
theorem sim_cap_cup (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i i' k k' : ℕ}
    {d : Bool} (h : k + 1 < i ∧ k' = k ∧ i = i' + 2 ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i)
    (hV : Valid (.cap k' :: .cup i' d :: a) D) :
    Sim j α D (.cap k' :: .cup i' d :: a) (.cup i d :: .cap k :: a) := by
  obtain ⟨hk, hd, hi, ha⟩ := hV
  rw [length_erase2 hk] at hi
  have hi' : i ≤ D.length := by omega
  have e : ins2 i k' = k ∧ ins2 i (k' + 1) = k + 1 := by unfold ins2; split_ifs <;> omega
  refine (sim_cup_cap hj h ⟨hi', ?_, ?_, ?_⟩).symm
  · rw [length_insert2 hi']; omega
  · have e₁ := getElem?_insert2 hi' d (!d) k'
    have e₂ := getElem?_insert2 hi' d (!d) (k' + 1)
    rw [e.1] at e₁
    rw [e.2] at e₂
    rwa [e₁, e₂]
  · rwa [erase2_insert2 _ _ h hi' hk]

/-- The order of two minima, read from the other side. -/
theorem valid_cup_cup {a : List Ev} {D : List Bool} {i q : ℕ} {d e : Bool} (h : i ≤ q) :
    Valid (.cup q e :: .cup i d :: a) D ↔ Valid (.cup i d :: .cup (q + 2) e :: a) D := by
  constructor <;> rintro ⟨h1, h2, ha⟩
  · refine ⟨by omega, by rw [length_insert2 (by omega)]; omega, ?_⟩
    rwa [insert2_insert2 _ _ _ _ h h1]
  · rw [length_insert2 h1] at h2
    refine ⟨by omega, by rw [length_insert2 (by omega)]; omega, ?_⟩
    rwa [← insert2_insert2 _ _ _ _ h (by omega)]

/-- A curl with its crossing moves below a minimum on its right. -/
theorem sim_flipEvs_cup_right (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i : ℕ}
    {e : Bool} (hV : Valid (flipEvs i ++ .cup (i + 2) e :: a) D) :
    Sim j α D (flipEvs i ++ .cup (i + 2) e :: a) (.cup (i + 2) e :: (flipEvs i ++ a)) := by
  have s1 := Sim.append (j := j) (α := α)
    [.cup (i + 1) true, .cross i true, .cap (i + 1)] hV fun E hE =>
      sim_cross_cup hj (k := i) (Or.inl ⟨by omega, rfl⟩) hE
  have s2 := Sim.append (j := j) (α := α) [.cup (i + 1) true, .cross i true] s1.right fun E hE =>
    sim_cap_cup hj (i := i + 4) (k := i + 1) (Or.inl ⟨by omega, rfl, rfl⟩) hE
  have s3 := Sim.append (j := j) (α := α) [.cup (i + 1) true] s2.right fun E hE =>
    sim_cross_cup hj (i := i + 4) (k := i) (Or.inl ⟨by omega, rfl⟩) hE
  refine s1.trans (s2.trans (s3.trans (sim_cup_cup_of_not_loop (q := i + 2) hj (by omega)
    s3.right ?_)))
  intro h1
  have hm := s3.right.2.2.mate
  have hl := s3.right.2.2.1
  have hl' := s3.right.2.1
  have hl'' := length_insert2 hl' e (!e)
  have e2 : mate (.cross i true :: .cap (i + 1) :: .cross i true :: a) (i + 2) = i := by
    simp [mate, Equiv.swap_apply_of_ne_of_ne]
  have := hm.inv (i + 1) (by omega)
  have := hm.inv (i + 2 + 2) (by omega)
  have := hm.inv (i + 2 + 2 + 1) (by omega)
  simp only [List.cons_append, List.nil_append] at *
  simp only [jump]
  grind

/-- A curl with its crossing moves below a minimum on its left. -/
theorem sim_flipEvs_cup_left (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i : ℕ}
    {d : Bool} (hV : Valid (flipEvs i ++ .cup i d :: a) D) :
    Sim j α D (flipEvs i ++ .cup i d :: a) (.cup i d :: (flipEvs (i + 2) ++ a)) := by
  have s1 := Sim.append (j := j) (α := α)
    [.cup (i + 1) true, .cross i true, .cap (i + 1)] hV fun E hE =>
      sim_cross_cup hj (k := i + 2) (Or.inr ⟨le_rfl, rfl⟩) hE
  have s2 := Sim.append (j := j) (α := α) [.cup (i + 1) true, .cross i true] s1.right fun E hE =>
    sim_cap_cup hj (i := i) (k := i + 3) (Or.inr ⟨by omega, rfl, rfl⟩) hE
  have s3 := Sim.append (j := j) (α := α) [.cup (i + 1) true] s2.right fun E hE =>
    sim_cross_cup hj (i := i) (k := i + 2) (Or.inr ⟨le_rfl, rfl⟩) hE
  have hA := (valid_cup_cup (by omega)).1 s3.right
  refine s1.trans (s2.trans (s3.trans (sim_cup_cup_of_not_loop (q := i + 1) hj (by omega)
    hA ?_).symm))
  intro h1
  have hm := hA.2.2.mate
  have hl := hA.2.2.1
  have hl' := hA.2.1
  have hl'' := length_insert2 hl' true (!true)
  have e2 : mate (.cross (i + 2) true :: .cap (i + 3) :: .cross (i + 2) true :: a) (i + 4) =
      i + 2 := by
    simp [mate, Equiv.swap_apply_of_ne_of_ne]
  have := hm.inv i (by omega)
  have := hm.inv (i + 1 + 2) (by omega)
  have := hm.inv (i + 1 + 2 + 1) (by omega)
  simp only [List.cons_append, List.nil_append] at *
  simp only [jump]
  grind

/-- Two neighbouring minima on one loop, both turned upwards. -/
theorem sim_loop (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i : ℕ}
    (hV : Valid (.cup i true :: .cup (i + 2) true :: a) D) (h₀ : mate a i = i + 2 + 1)
    (h₁ : mate a (i + 1) = i + 2) :
    Sim j α D (.cup i true :: .cup (i + 2) true :: a) (.cup i true :: .cup i true :: a) := by
  have hB := (valid_cup_cup (q := i) le_rfl).2 hV
  obtain ⟨hi, hp, ha⟩ := hV
  have hlen := length_insert2 hi true (!true)
  have hlen' := length_insert2 hp true (!true)
  refine ⟨⟨hi, hp, ha⟩, hB, fun n hn => mate_cup_cup ha.mate true true le_rfl (by omega)
    (by unfold ins2; split_ifs <;> omega), fun L hL _ => ?_⟩
  subst hL
  obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, L = l ++ r ∧ l.length = i :=
    ⟨L.take i, L.drop i, (List.take_append_drop _ _).symm, by simp at hi ⊢; omega⟩
  have hline : insert2 (insert2 ((l ++ r).map Prod.snd) l.length true !true) (l.length + 2) true
      (!true) = l.map Prod.snd ++ true :: false :: true :: false :: r.map Prod.snd := by
    rw [List.map_append, show l.length = (l.map Prod.snd).length by simp, insert2_append,
      show (l.map Prod.snd).length + 2 = (l.map Prod.snd ++ [true, false]).length by simp,
      show l.map Prod.snd ++ true :: (!true) :: r.map Prod.snd =
        (l.map Prod.snd ++ [true, false]) ++ r.map Prod.snd by simp, insert2_append]
    simp
  rw [hline] at ha
  have hm := ha.mate
  have i0 := hm.inv l.length (by simp)
  have i1 := hm.inv (l.length + 1) (by simp)
  rw [h₀] at i0
  rw [h₁] at i1
  have hA₁ : mate (.cup (l.length + 2) true :: a) l.length = l.length + 1 := by
    rw [mate_cup, show ins2 (l.length + 2) l.length = l.length by unfold ins2; split_ifs <;> omega]
    simp [jump, h₀, i1]
    unfold del2; split_ifs <;> omega
  have hB₁ : mate (.cup l.length true :: a) l.length = l.length + 1 := by
    rw [mate_cup, show ins2 l.length l.length = l.length + 2 by simp [ins2]]
    simp [jump, i1, h₀]
    unfold del2; split_ifs <;> omega
  have hjoinA : ∀ X : C, zv j α (.cup (l.length + 2) true :: a) (l ++ (pairLine true X X ++ r)) =
      pullW [⟨l ++ [(X, true), (X, false)], .cup (X, true), r⟩] (zv j α a)
        (l ++ (pairLine true X X ++ r)) := fun X => by
    refine zv_cup_read _ _ (by simp) (by simp) (by omega) ?_
    rw [joinColour, i1, show del2 (l.length + 2) (l.length + 1) = l.length + 1 by
      unfold del2; split_ifs <;> omega]
    simp [endAt, List.getD_eq_getElem?_getD]
  have hjoinB : ∀ X : C, zv j α (.cup l.length true :: a) (l ++ (pairLine true X X ++ r)) =
      pullW [⟨l, .cup (X, true), (X, true) :: (X, false) :: r⟩] (zv j α a)
        (l ++ (pairLine true X X ++ r)) := fun X => by
    refine zv_cup_read _ _ rfl (by simp) (by omega) ?_
    rw [joinColour, h₀, show del2 l.length (l.length + 2 + 1) = l.length + 1 by
      unfold del2; split_ifs <;> omega]
    simp [endAt, List.getD_eq_getElem?_getD]
  have hVA : Valid (.cup (l.length + 2) true :: a)
      (l.map Prod.snd ++ true :: false :: r.map Prod.snd) := by
    refine ⟨by simp, ?_⟩
    rw [show l.map Prod.snd ++ true :: false :: r.map Prod.snd =
        (l.map Prod.snd ++ [true, false]) ++ r.map Prod.snd by simp,
      show l.length + 2 = (l.map Prod.snd ++ [true, false]).length by simp, insert2_append]
    simpa using ha
  have hVB : Valid (.cup l.length true :: a)
      (l.map Prod.snd ++ true :: false :: r.map Prod.snd) := by
    refine ⟨by simp, ?_⟩
    rw [show l.length = (l.map Prod.snd).length by simp, insert2_append]
    exact ha
  obtain ⟨H₁, hH₁⟩ := exists_isLift_zv (α := α) hj (l := l) (r := r) (d := true) hVA hA₁
  obtain ⟨H₂, hH₂⟩ := exists_isLift_zv (α := α) hj (l := l) (r := r) (d := true) hVB hB₁
  rw [zv_cup_closeV _ _ hA₁, zv_cup_closeV _ _ hB₁]
  refine closeV_swap hj l r (zv j α a) _ _ ?_ ?_ hjoinA hjoinB hH₁ hH₂
  · intro A B f V
    have e := slide (j := j) (α := α) hj ha f (M := l ++ (fourLine A V V B ++ r))
      (p := l.length) (q := l.length + 2 + 1) (by simp) (by simp) (by
        rw [List.getElem?_append_right (by omega)]
        simp [show l.length + 2 + 1 - l.length = 3 by omega]) h₀
    refine (arrV_append (a := (A, true)) (b := (B, true)) f _ l _).symm.trans (e.trans ?_)
    rw [show l.length + 2 + 1 = (l ++ [(A, true), (V, false), (V, true)]).length by simp,
      show l ++ (fourLine A V V B ++ r) =
        (l ++ [(A, true), (V, false), (V, true)]) ++ (B, false) :: r by simp]
    exact arrV_append (a := (B, false)) (b := (A, false)) (rightAdjointMate f) _ _ r
  · intro U A B f
    have e := slide (j := j) (α := α) hj ha f (M := l ++ (fourLine U B A U ++ r))
      (p := l.length + 2) (q := l.length + 1) (by simp)
      (by rw [List.getElem?_append_right (by omega)]; simp)
      (by rw [List.getElem?_append_right (by omega)]; simp) i1
    have e' : downV (l.length + 1) f (zv j α a) (l ++ (fourLine U B A U ++ r)) =
        pullW [downS (l ++ [(U, true)]) ((A, true) :: (U, false) :: r) f] (zv j α a)
          (l ++ (fourLine U B A U ++ r)) := by
      rw [show l.length + 1 = (l ++ [(U, true)]).length by simp,
        show l ++ (fourLine U B A U ++ r) =
          (l ++ [(U, true)]) ++ (B, false) :: (A, true) :: (U, false) :: r by simp]
      exact arrV_append (a := (B, false)) (b := (A, false)) (rightAdjointMate f) _ _ _
    have e'' : upV (l.length + 2) f (zv j α a) (l ++ (fourLine U B A U ++ r)) =
        pullW [upS (l ++ [(U, true), (B, false)]) ((U, false) :: r) f] (zv j α a)
          (l ++ (fourLine U B A U ++ r)) := by
      rw [show l.length + 2 = (l ++ [(U, true), (B, false)]).length by simp,
        show l ++ (fourLine U B A U ++ r) =
          (l ++ [(U, true), (B, false)]) ++ (A, true) :: (U, false) :: r by simp]
      exact arrV_append (a := (A, true)) (b := (B, true)) f _ _ _
    exact e'.symm.trans (e.symm.trans e'')

/-- Two neighbouring minima commute. -/
theorem sim_cup_cup_adjacent (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i : ℕ}
    (d e : Bool) (hV : Valid (.cup i d :: .cup (i + 2) e :: a) D) :
    Sim j α D (.cup i d :: .cup (i + 2) e :: a) (.cup i e :: .cup i d :: a) := by
  have upTT : ∀ {b : List Ev}, Valid (.cup i true :: .cup (i + 2) true :: b) D →
      Sim j α D (.cup i true :: .cup (i + 2) true :: b) (.cup i true :: .cup i true :: b) := by
    intro b hb
    by_cases hl : mate b i ≠ i + 1 → jump (mate b) (i + 2) i ≠ i + 1
    · exact sim_cup_cup_of_not_loop hj le_rfl hb hl
    push Not at hl
    obtain ⟨hne, hj'⟩ := hl
    obtain ⟨hi, hp, ha⟩ := hb
    have hlen := length_insert2 hi true (!true)
    have hlen' := length_insert2 hp true (!true)
    have hm := ha.mate
    have g0 : (insert2 (insert2 D i true !true) (i + 2) true !true)[i]? = some true := by
      have := getElem?_insert2 hp true (!true) i
      rw [show ins2 (i + 2) i = i by simp [ins2]] at this
      rw [this, getElem?_insert2_left hi]
    have d0 := hm.dir i (by omega)
    rw [g0] at d0
    have hA : mate b i ≠ i + 2 := fun e0 => by
      rw [e0, getElem?_insert2_left hp] at d0; simp at d0
    have := hm.inv (i + 1) (by omega)
    have := hm.inv (i + 2) (by omega)
    have := hm.inv (i + 2 + 1) (by omega)
    have := hm.inv i (by omega)
    simp only [jump] at hj'
    exact sim_loop hj ⟨hi, hp, ha⟩ (by grind) (by grind)
  have upFT : ∀ {b : List Ev}, Valid (.cup i false :: .cup (i + 2) true :: b) D →
      Sim j α D (.cup i false :: .cup (i + 2) true :: b) (.cup i true :: .cup i false :: b) := by
    intro b hb
    have s1 := sim_cupFlip (α := α) hj hb
    have s2 := Sim.append (j := j) (α := α) [.cup i true] s1.right
      fun E hE => sim_flipEvs_cup_right hj hE
    have s3 := upTT s2.right
    have s4 := Sim.append (j := j) (α := α) [.cup i true] ((valid_cup_cup le_rfl).2 hb)
      fun E hE => sim_cupFlip hj hE
    exact s1.trans (s2.trans (s3.trans s4.symm))
  have upT : ∀ {b : List Ev} (c : Bool), Valid (.cup i c :: .cup (i + 2) true :: b) D →
      Sim j α D (.cup i c :: .cup (i + 2) true :: b) (.cup i true :: .cup i c :: b) := by
    intro b c
    cases c
    exacts [upFT, upTT]
  cases e
  · have s1 := Sim.append (j := j) (α := α) [.cup i d] hV fun E hE => sim_cupFlip hj hE
    have s2 := upT d s1.right
    have s3 := sim_cupFlip (α := α) hj ((valid_cup_cup le_rfl).2 hV)
    have s4 := Sim.append (j := j) (α := α) [.cup i true] s3.right
      fun E hE => sim_flipEvs_cup_left hj hE
    exact s1.trans (s2.trans (s4.symm.trans s3.symm))
  · exact upT d hV

/-- Two remote minima commute. -/
theorem sim_cup_cup (hj : IsRightDualCoend F j) {i d e} : ∀ (g : ℕ) {a : List Ev} {D : List Bool},
    Valid (.cup i d :: .cup (i + g + 2) e :: a) D →
    Sim j α D (.cup i d :: .cup (i + g + 2) e :: a) (.cup (i + g) e :: .cup i d :: a)
  | 0, a, D, hV => sim_cup_cup_adjacent hj d e hV
  | g + 1, a, D, hV => by
    rw [show i + (g + 1) + 2 = i + g + 2 + 1 by omega] at hV ⊢
    have hV' : Valid (.cup i d :: .cup (i + (g + 1) + 2) e :: a) D := by
      rwa [show i + (g + 1) + 2 = i + g + 2 + 1 by omega]
    have hB := (valid_cup_cup (q := i + (g + 1)) (by omega)).2 hV'
    have s1 : Sim j α D (.cup i d :: .cup (i + g + 2 + 1) e :: a)
        (.cup i d :: .cup (i + g + 2) e :: .cross (i + g + 2 + 1) false ::
          .cross (i + g + 2) false :: a) :=
      Sim.append [.cup i d] hV fun E hE => sim_cupShift hj hE
    have s2 := sim_cup_cup hj g s1.right
    have s3 := Sim.append (j := j) (α := α) [.cup (i + g) e] s2.right fun E hE =>
      sim_cup_cross hj (k' := i + g + 1) (Or.inr ⟨by omega, rfl⟩) hE
    have s4 := Sim.append (j := j) (α := α) [.cup (i + g) e, .cross (i + g + 1) false] s3.right
      fun E hE => sim_cup_cross hj (k' := i + g) (Or.inr ⟨by omega, rfl⟩) hE
    have s5 := sim_cupShift (α := α) hj (k := i + g) hB
    exact s1.trans (s2.trans (s3.trans (s4.trans s5.symm)))

end Lyubashenko.Contraction
