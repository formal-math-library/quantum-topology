import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.TwoLobeCurve

/-!
# Braids in layers with real coefficients

A layer is blank or exchanges two neighbouring strands, passing at a distance given by a real
coefficient: the sign is that of the crossing, zero makes a double point. The strands of a list of
layers are graphs over the depth, and for coefficients `±1` those of the braid word.
-/

noncomputable section

open scoped ContDiff
open Real (smoothTransition)

namespace Canon.BraidWord

variable {m : ℕ}

/-- A layer: blank, or two neighbouring strands exchanging positions with a coefficient. -/
abbrev Layer (m : ℕ) := Option (Fin (m - 1) × ℝ)

namespace Layer

/-- Where a layer carries a position. -/
def perm : Layer m → Equiv.Perm (Fin m)
  | none => 1
  | some (i, _) => Equiv.swap (BraidGroup.left i) (BraidGroup.right i)

/-- The side of the plane to which a layer pushes the strand in a position. -/
def push : Layer m → Fin m → ℝ
  | none, _ => 0
  | some (i, c), p => if p = BraidGroup.left i then c else if p = BraidGroup.right i then -c else 0

/-- The position at the bottom of the strand in a position at the top. -/
def bottom : List (Layer m) → Equiv.Perm (Fin m)
  | [] => 1
  | l :: w => bottom w * l.perm

/-- The horizontal coordinate of the strand from position `p` at depth `u`. -/
def x : List (Layer m) → Fin m → ℝ → ℝ
  | [], p, _ => (p : ℝ) + 1
  | l :: w, p, u => x w (l.perm p) (u - 1) + ((p : ℝ) - (l.perm p : ℝ)) * (1 - smoothTransition u)

/-- The coordinate towards the back of the strand from position `p` at depth `u`. -/
def y : List (Layer m) → Fin m → ℝ → ℝ
  | [], _, _ => 0
  | l :: w, p, u => y w (l.perm p) (u - 1) + l.push p * (layerBump u / 2)

lemma x_above (w : List (Layer m)) (p : Fin m) {u : ℝ} (h : u ≤ 0) : x w p u = (p : ℝ) + 1 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    rw [x, ih _ (by linarith), smoothTransition.zero_of_nonpos h]
    ring

lemma y_above (w : List (Layer m)) (p : Fin m) {u : ℝ} (h : u ≤ 0) : y w p u = 0 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih => simp [y, ih _ (by linarith : u - 1 ≤ 0), layerBump_outside (Or.inl h)]

lemma x_below (w : List (Layer m)) (p : Fin m) {u : ℝ} (h : (w.length : ℝ) ≤ u) :
    x w p u = (bottom w p : ℝ) + 1 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    rw [x, ih _ (by linarith), smoothTransition.one_of_one_le (by
      linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)])]
    simp [bottom]

lemma y_below (w : List (Layer m)) (p : Fin m) {u : ℝ} (h : (w.length : ℝ) ≤ u) :
    y w p u = 0 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    rw [y, ih _ (by linarith), layerBump_outside (Or.inr (by
      linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]))]
    simp

lemma bottom_append (v w : List (Layer m)) : bottom (v ++ w) = bottom w * bottom v := by
  induction v with
  | nil => simp [bottom]
  | cons l v ih => simp [bottom, ih, mul_assoc]

lemma x_append (v w : List (Layer m)) (p : Fin m) (u : ℝ) :
    x (v ++ w) p u = x v p u + (x w (bottom v p) (u - v.length) - ((bottom v p : ℝ) + 1)) := by
  induction v generalizing p u with
  | nil => simp [x, bottom]
  | cons l v ih =>
    simp only [List.cons_append, x, ih, bottom, Equiv.Perm.mul_apply, List.length_cons]
    push_cast
    rw [show u - 1 - (v.length : ℝ) = u - (v.length + 1) by ring]
    ring

lemma y_append (v w : List (Layer m)) (p : Fin m) (u : ℝ) :
    y (v ++ w) p u = y v p u + y w (bottom v p) (u - v.length) := by
  induction v generalizing p u with
  | nil => simp [y, bottom]
  | cons l v ih =>
    simp only [List.cons_append, y, ih, bottom, Equiv.Perm.mul_apply, List.length_cons]
    push_cast
    rw [show u - 1 - (v.length : ℝ) = u - (v.length + 1) by ring]
    ring

lemma bottom_replicate (k : ℕ) : bottom (List.replicate k (none : Layer m)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bottom, ih, perm]

lemma x_replicate (k : ℕ) (p : Fin m) (u : ℝ) :
    x (List.replicate k (none : Layer m)) p u = (p : ℝ) + 1 := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, x, perm, ih]

lemma y_replicate (k : ℕ) (p : Fin m) (u : ℝ) :
    y (List.replicate k (none : Layer m)) p u = 0 := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, y, perm, push, ih]

@[fun_prop]
lemma contDiff_layerBump : ContDiff ℝ ∞ layerBump :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

lemma contDiff_x (w : List (Layer m)) (p : Fin m) : ContDiff ℝ ∞ (x w p) := by
  induction w generalizing p with
  | nil => exact contDiff_const
  | cons l w ih =>
    exact ((ih _).comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => u - 1)).add
      (contDiff_const.mul (contDiff_const.sub smoothTransition.contDiff))

lemma contDiff_y (w : List (Layer m)) (p : Fin m) : ContDiff ℝ ∞ (y w p) := by
  induction w generalizing p with
  | nil => exact contDiff_const
  | cons l w ih =>
    exact ((ih _).comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => u - 1)).add
      (contDiff_const.mul (contDiff_layerBump.div_const 2))

/-- The coefficient of a layer, with `1` for a blank one. -/
def coeff : Layer m → ℝ
  | none => 1
  | some (_, c) => c

lemma bounds (w : List (Layer m)) (hw : ∀ l ∈ w, |coeff l| ≤ 1) (p : Fin m) (u : ℝ) :
    (1 ≤ x w p u ∧ x w p u ≤ m) ∧ |y w p u| ≤ 1 / 2 := by
  induction w generalizing p u with
  | nil =>
    have h : (p : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
    simp [x, y, h]
  | cons l w ih =>
    have ih' := fun q v => ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)) q v
    set q := l.perm p with hq
    simp only [x, y, ← hq]
    by_cases h₁ : 1 ≤ u
    · simpa [smoothTransition.one_of_one_le h₁, layerBump_outside (Or.inr h₁), -one_div]
        using ih' q (u - 1)
    · rw [x_above w q (by linarith), y_above w q (by linarith), zero_add]
      have hS₀ := smoothTransition.nonneg u
      have hS₁ := smoothTransition.le_one u
      have hp : (p : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
      have hq' : (q : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
      have hB := layerBump_mem u
      have hc : |l.push p| ≤ 1 := by
        rcases l with _ | ⟨i, c⟩
        · simp [push]
        · have := hw _ List.mem_cons_self
          simp only [coeff] at this
          simp only [push]
          split_ifs <;> simp [this]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith [(Nat.cast_nonneg (q : ℕ) : (0 : ℝ) ≤ _),
          (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)]
      · nlinarith
      · rw [abs_mul, abs_of_nonneg (by linarith [hB.1] : 0 ≤ layerBump u / 2)]
        nlinarith [hB.2, hB.1, abs_nonneg (l.push p)]

lemma smoothTransition_eq_half {u : ℝ} (h : smoothTransition u = 1 / 2) : u = 1 / 2 := by
  have h0 : 0 < u := lt_of_not_ge fun hu => by
    rw [smoothTransition.zero_of_nonpos hu] at h; norm_num at h
  have h1 : u < 1 := lt_of_not_ge fun hu => by
    rw [smoothTransition.one_of_one_le hu] at h; norm_num at h
  exact smoothTransition_strictMonoOn.injOn ⟨h0.le, h1.le⟩ (by norm_num)
    (h.trans smoothTransition_half.symm)

/-- Two strands meet only in the middle of a layer with coefficient zero, as the two strands that
it exchanges. -/
theorem collision (w : List (Layer m)) {p q : Fin m} {u : ℝ} (hne : p ≠ q)
    (hx : x w p u = x w q u) (hy : y w p u = y w q u) :
    ∃ pre i post, w = pre ++ some (i, 0) :: post ∧ u = pre.length + 1 / 2 ∧
      (bottom pre p = BraidGroup.left i ∧ bottom pre q = BraidGroup.right i ∨
        bottom pre p = BraidGroup.right i ∧ bottom pre q = BraidGroup.left i) := by
  induction w generalizing p q u with
  | nil => exact absurd (by simpa [x, Fin.val_inj] using hx) hne
  | cons l w ih =>
    by_cases h₁ : 1 ≤ u
    · simp only [x, y, smoothTransition.one_of_one_le h₁, layerBump_outside (Or.inr h₁), sub_self,
        zero_div, mul_zero, add_zero] at hx hy
      obtain ⟨pre, i, post, rfl, hu, hpos⟩ := ih (l.perm.injective.ne hne) hx hy
      refine ⟨l :: pre, i, post, rfl, ?_, by simpa [bottom] using hpos⟩
      simp only [List.length_cons]
      push_cast
      linarith
    by_cases h₀ : u ≤ 0
    · rw [x_above _ _ h₀, x_above _ _ h₀] at hx
      exact absurd (by simpa [Fin.val_inj] using hx) hne
    simp only [not_le] at h₀ h₁
    simp only [x, y, x_above w _ (by linarith : u - 1 ≤ 0), y_above w _ (by linarith : u - 1 ≤ 0),
      zero_add] at hx hy
    have hS₀ := smoothTransition.pos_of_pos h₀
    have hS₁ := smoothTransition.lt_one_of_lt_one h₁
    have hB := layerBump_pos h₀ h₁
    rcases l with _ | ⟨i, c⟩
    · exact absurd (by simpa [perm, Fin.val_inj] using hx) hne
    set a := BraidGroup.left i with ha
    set b := BraidGroup.right i with hb
    simp only [perm, push, ← ha, ← hb] at hx hy
    have hba : (b : ℝ) = (a : ℝ) + 1 := by simp [ha, hb, BraidGroup.left, BraidGroup.right]
    have hab : a ≠ b := fun h => by simp [h] at hba
    have away : ∀ r : Fin m, r ≠ a → r ≠ b → (r : ℝ) + 1 ≤ a ∨ (a : ℝ) + 2 ≤ r := by
      intro r ra rb
      have hba' : (b : ℕ) = (a : ℕ) + 1 := by exact_mod_cast hba
      have ra' : (r : ℕ) ≠ a := fun h => ra (Fin.ext h)
      have rb' : (r : ℕ) ≠ b := fun h => rb (Fin.ext h)
      rcases Nat.lt_or_ge (r : ℕ) a with h | h
      · left; exact_mod_cast h
      · right
        exact_mod_cast (by omega : (a : ℕ) + 2 ≤ r)
    have key : smoothTransition u = 1 / 2 ∧ c = 0 ∧ (p = a ∧ q = b ∨ p = b ∧ q = a) := by
      have side : ∀ r : Fin m, r = a ∨ r = b ∨ r ≠ a ∧ r ≠ b := fun r => by tauto
      rcases side p with rfl | rfl | ⟨hpa, hpb⟩ <;> rcases side q with hq | hq | ⟨hqa, hqb⟩
      · exact absurd hq.symm hne
      · subst hq
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, if_pos, if_neg hab.symm]
          at hx hy
        exact ⟨by rw [hba] at hx; linarith, by nlinarith, Or.inl ⟨rfl, rfl⟩⟩
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hqa hqb] at hx
        rw [hba] at hx
        rcases away q hqa hqb with h | h <;> nlinarith
      · subst hq
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, if_pos, if_neg hab.symm]
          at hx hy
        exact ⟨by rw [hba] at hx; linarith, by nlinarith, Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd hq.symm hne
      · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hqa hqb] at hx
        rw [hba] at hx
        rcases away q hqa hqb with h | h <;> nlinarith
      · subst hq
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpa hpb] at hx
        rw [hba] at hx
        rcases away p hpa hpb with h | h <;> nlinarith
      · subst hq
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpa hpb] at hx
        rw [hba] at hx
        rcases away p hpa hpb with h | h <;> nlinarith
      · simp only [Equiv.swap_apply_of_ne_of_ne hpa hpb,
          Equiv.swap_apply_of_ne_of_ne hqa hqb] at hx
        exact absurd (by simpa [Fin.val_inj] using hx) hne
    obtain ⟨hS, rfl, hpq⟩ := key
    exact ⟨[], i, w, rfl, by simpa using smoothTransition_eq_half hS, by simpa [bottom] using hpq⟩

/-- Without zero coefficients the strands do not meet. -/
theorem injective_of_coeff_ne_zero (w : List (Layer m)) (hw : ∀ l ∈ w, coeff l ≠ 0) {p q : Fin m}
    {u : ℝ} (hx : x w p u = x w q u) (hy : y w p u = y w q u) : p = q := by
  by_contra hne
  obtain ⟨pre, i, post, rfl, -⟩ := collision w hne hx hy
  exact hw _ (List.mem_append_right _ List.mem_cons_self) rfl

/-- The layers of a braid word. -/
def ofWord (w : BraidWord m) : List (Layer m) :=
  w.map fun l => some (l.1, if l.2 then 1 else -1)

theorem x_ofWord (w : BraidWord m) (p : Fin m) (u : ℝ) : x (ofWord w) p u = strandX w p u := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih => simp only [ofWord, List.map_cons, x, strandX, perm] at ih ⊢; rw [ih]

theorem y_ofWord (w : BraidWord m) (p : Fin m) (u : ℝ) : y (ofWord w) p u = strandY w p u := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    simp only [ofWord, List.map_cons, y, strandY, perm, push] at ih ⊢
    rw [ih]
    cases l.2 <;> simp

theorem bottom_ofWord (w : BraidWord m) :
    bottom (ofWord w) = (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ := by
  induction w with
  | nil => simp [ofWord, bottom, BraidGroup.ofWord]
  | cons l w ih =>
    simp only [ofWord, List.map_cons, bottom, perm] at ih ⊢
    rw [ih, toPerm_cons]

end Layer

end Canon.BraidWord
