import Canon.Lemmas.Subfactor.TowerEval

/-!
# Strings added on either side of a list of slices, and reflection

For lists of slices evaluated in a Jones tower (`Subfactor.Tower.eval`), a string added on the
right of a list changes the element of the list by the partial isometry between the completions
of the rows, strings added on the left apply the canonical shift, and reflection in a horizontal
line takes the adjoint, up to a power of `δ`.

## Main results

* `Subfactor.Tower.eval_succ_mul_padTo`: one more string on the right.
* `Subfactor.Tower.eval_map_shift`: an even number of strings on the left.
* `Subfactor.Tower.eval_map_shift_eq`: locality of the evaluation.
* `Subfactor.Tower.eval_starWord`: reflection.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}

/-! ### Rows of a slice -/

/-- The end points of a slice that fits below a row of `a` end points. -/
private theorem fits_cases {L : ℕ → Type u} {s : Bool} {a : ℕ} {g : Slice L}
    (hg : g.Fits s a) :
    g.top ≤ a ∧ ((g.top = 2 ∧ g.bot = 0) ∨ (g.top = 0 ∧ g.bot = 2) ∨ g.top = g.bot) := by
  rcases g with ⟨i, (_ | _) | x⟩
  · have h2 : i + 2 ≤ a := hg
    exact ⟨Nat.le_trans (Nat.le_add_left 2 i) h2, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨Nat.zero_le a, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · have h2 : i + x.1 ≤ a := hg.1
    exact ⟨Nat.le_trans (Nat.le_add_left _ _) h2, Or.inr (Or.inr rfl)⟩

/-! ### One more string on the right -/

/-- The zigzag behind a cup with one more string on its right. -/
private theorem cup_succ_aux (h : IsAlgebraicJonesTower T e tr) {i m N : ℕ}
    (hc : i + m + 2 ≤ N) :
    up e (i + 1) (m + 2) * padTo e (i + m + 3) (N + 1) * padTo e (i + m) N =
      tr (e 1) •
        (padTo e (i + m + 3) (N + 1) * (up e (i + 1) (m + 1) * padTo e (i + m + 2) N)) := by
  have h1 : padTo e (i + m) N = e (i + m + 1) * padTo e (i + m + 2) N := padTo_eq_e_mul e hc
  have h2 : up e (i + 1) (m + 2) = up e (i + 1) m * e (i + m + 1) * e (i + m + 2) := by
    rw [up_succ_right, up_succ_right, show i + 1 + m = i + m + 1 by omega,
      show i + 1 + (m + 1) = i + m + 2 by omega]
  have h3 : padTo e (i + m + 3) (N + 1) * e (i + m + 1) =
      e (i + m + 1) * padTo e (i + m + 3) (N + 1) :=
    padTo_mul_e_comm h (by omega) (by omega)
  have h4 : e (i + m + 1) * e (i + m + 2) * e (i + m + 1) = tr (e 1) • e (i + m + 1) :=
    h.e_mul_e_succ_mul_e (i + m)
  have h5 : up e (i + 1) (m + 1) = up e (i + 1) m * e (i + m + 1) := by
    rw [up_succ_right, show i + 1 + m = i + m + 1 by omega]
  have h6 : padTo e (i + m + 3) (N + 1) * up e (i + 1) (m + 1) =
      up e (i + 1) (m + 1) * padTo e (i + m + 3) (N + 1) :=
    padTo_mul_comm_of_mem h _ _ (h.mono_le (by omega) (up_mem h (by omega) (m + 1)))
  calc up e (i + 1) (m + 2) * padTo e (i + m + 3) (N + 1) * padTo e (i + m) N
      = up e (i + 1) m * e (i + m + 1) * e (i + m + 2) *
          (padTo e (i + m + 3) (N + 1) * e (i + m + 1)) * padTo e (i + m + 2) N := by
        rw [h1, h2]; simp only [mul_assoc]
    _ = up e (i + 1) m * (e (i + m + 1) * e (i + m + 2) * e (i + m + 1)) *
          padTo e (i + m + 3) (N + 1) * padTo e (i + m + 2) N := by
        rw [h3]; simp only [mul_assoc]
    _ = tr (e 1) • (up e (i + 1) (m + 1) * padTo e (i + m + 3) (N + 1) *
          padTo e (i + m + 2) N) := by
        rw [h4, h5]; simp only [mul_assoc, mul_smul_comm, smul_mul_assoc]
    _ = tr (e 1) • (padTo e (i + m + 3) (N + 1) * (up e (i + 1) (m + 1) *
          padTo e (i + m + 2) N)) := by
        rw [← h6]; simp only [mul_assoc]

/-- The commutation behind a cap with one more string on its right. -/
private theorem cap_succ_aux (h : IsAlgebraicJonesTower T e tr) {i m N : ℕ}
    (hc : i + m + 2 ≤ N) :
    down e (i + 1) (m + 2) * padTo e (i + m + 3) (N + 1) * padTo e (i + m + 2) N =
      padTo e (i + m + 1) (N + 1) * (down e (i + 1) (m + 1) * padTo e (i + m + 2) N) := by
  have h1 : padTo e (i + m + 1) (N + 1) = e (i + m + 2) * padTo e (i + m + 3) (N + 1) :=
    padTo_eq_e_mul e (by omega)
  have h2 : down e (i + 1) (m + 2) = e (i + m + 2) * down e (i + 1) (m + 1) := by
    rw [down_succ_right, show i + 1 + (m + 1) = i + m + 2 by omega]
  have h3 : padTo e (i + m + 3) (N + 1) * down e (i + 1) (m + 1) =
      down e (i + 1) (m + 1) * padTo e (i + m + 3) (N + 1) :=
    padTo_mul_comm_of_mem h _ _ (h.mono_le (by omega) (down_mem h (by omega) (m + 1)))
  rw [h1, h2]
  simp only [mul_assoc]
  rw [← mul_assoc (padTo e (i + m + 3) (N + 1)), h3]
  simp only [mul_assoc]

/-- A slice on a row with one more string on the right, completed to `N + 1` strings, and the
slice itself, completed to `N` strings, are intertwined by the products of the completions. -/
theorem sliceEl_succ_mul_padTo (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c : ℕ}
    {g : Slice (Label T)} (hg : g.Fits false c)
    (hN : Even (N + c)) (hc : c ≤ N) (hc' : c - g.top + g.bot ≤ N) :
    (δ : ℂ) ^ (g.top / 2) • (sliceEl T e tr δ (N + 1) (c + 1) g * padTo e (c - g.top + g.bot) N) =
      (δ : ℂ) ^ (g.bot / 2) • (padTo e (c + 1) (N + 1) * sliceEl T e tr δ N c g) := by
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · have hi : i + 2 ≤ c := hg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    change (δ : ℂ) ^ (2 / 2) • ((δ : ℂ) ^ (i + 2 + m + 1 - 2 - i) •
        (up e (i + 1) (i + 2 + m + 1 - 1 - i) * padTo e (i + 2 + m + 1) (N + 1)) *
          padTo e (i + 2 + m - 2 + 0) N) =
      (δ : ℂ) ^ (0 / 2) • (padTo e (i + 2 + m + 1) (N + 1) *
        ((δ : ℂ) ^ (i + 2 + m - 2 - i) •
          (up e (i + 1) (i + 2 + m - 1 - i) * padTo e (i + 2 + m) N)))
    rw [show i + 2 + m + 1 - 2 - i = m + 1 by omega, show i + 2 + m + 1 - 1 - i = m + 2 by omega,
      show i + 2 + m + 1 = i + m + 3 by omega, show i + 2 + m - 2 + 0 = i + m by omega,
      show i + 2 + m - 2 - i = m by omega, show i + 2 + m - 1 - i = m + 1 by omega,
      show i + 2 + m = i + m + 2 by omega]
    rw [smul_mul_assoc, cup_succ_aux h (by omega), mul_smul_comm, smul_smul, smul_smul, smul_smul,
      hτ]
    congr 1
    simp only [Nat.reduceDiv, pow_one, pow_zero, one_mul]
    field_simp
    ring
  · have hi : i ≤ c := hg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hc2 : i + m - 0 + 2 ≤ N := hc'
    change (δ : ℂ) ^ (0 / 2) • ((δ : ℂ) ^ (i + m + 1 + 1 - i) •
        (down e (i + 1) (i + m + 1 + 1 - i) * padTo e (i + m + 1 + 2) (N + 1)) *
          padTo e (i + m - 0 + 2) N) =
      (δ : ℂ) ^ (2 / 2) • (padTo e (i + m + 1) (N + 1) *
        ((δ : ℂ) ^ (i + m + 1 - i) • (down e (i + 1) (i + m + 1 - i) * padTo e (i + m + 2) N)))
    rw [show i + m + 1 + 1 - i = m + 2 by omega, show i + m + 1 + 2 = i + m + 3 by omega,
      show i + m - 0 + 2 = i + m + 2 by omega, show i + m + 1 - i = m + 1 by omega]
    rw [smul_mul_assoc, cap_succ_aux h (by omega), mul_smul_comm, smul_smul, smul_smul]
    congr 1
    simp only [Nat.reduceDiv, pow_one, pow_zero, one_mul]
    ring
  · have hi : i + k ≤ c := hg.1
    have hev : Even i := (shade_false_eq_false_iff i).1 hg.2
    change (δ : ℂ) ^ (k / 2) • (shiftBy T e tr i (x : B) * padTo e (c + 1) (N + 1) *
        padTo e (c - k + k) N) =
      (δ : ℂ) ^ (k / 2) • (padTo e (c + 1) (N + 1) * (shiftBy T e tr i (x : B) * padTo e c N))
    have hx : shiftBy T e tr i (x : B) ∈ T (c + 1) :=
      h.mono_le (by omega) (mem_of_mem_relativeCommutant (shiftBy_mem h hev (Nat.zero_le k) x.2))
    rw [Nat.sub_add_cancel (by omega), ← mul_assoc (padTo e (c + 1) (N + 1)),
      padTo_mul_comm_of_mem h (c + 1) (N + 1) hx]

/-- The element of a list of slices that begins with the slice `g`. -/
private theorem eval_cons_eq (N c : ℕ) (g : Slice (Label T)) (w : List (Slice (Label T))) :
    eval T e tr δ N c (g :: w) =
      sliceEl T e tr δ N c g * eval T e tr δ N (c - g.top + g.bot) w := rfl

omit [StarRing B] [StarModule ℂ B] in
/-- The step of the induction on a list of slices: two intertwining relations compose. -/
private theorem smul_mul_step_aux {s e' pb p1 e0 pa s0 p2 : B} {cA cA' ct cu cb : ℂ}
    (hpow : cA * cu = cA' * ct) (hne : cA' * ct ≠ 0)
    (ih : cA' • (e' * pb) = cb • (p1 * e0)) (h1 : ct • (s * pa) = cu • (p2 * s0))
    (h2 : pa * e0 = e0) (h3 : s * p1 = s) :
    cA • (s * e' * pb) = cb • (p2 * (s0 * e0)) := by
  apply smul_right_injective B hne
  show (cA' * ct) • cA • (s * e' * pb) = (cA' * ct) • cb • (p2 * (s0 * e0))
  have e1 : (cA' * ct) • cA • (s * e' * pb) = (ct * cA) • (s * (cA' • (e' * pb))) := by
    rw [mul_smul_comm, smul_smul, smul_smul]
    congr 1
    · ring
    · exact mul_assoc _ _ _
  have e2 : (ct * cA) • (s * (cb • (p1 * e0))) = (cA * cb) • ((ct • (s * pa)) * e0) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, ← mul_assoc s p1, h3,
      mul_assoc s pa, h2]
    congr 1
    ring
  have e3 : (cA * cb) • ((cu • (p2 * s0)) * e0) = (cA' * ct) • cb • (p2 * (s0 * e0)) := by
    rw [smul_mul_assoc, smul_smul, smul_smul, ← hpow]
    congr 1
    · ring
    · exact mul_assoc _ _ _
  rw [e1, ih, e2, h1, e3]

/-- A list of slices on a row with one more string on the right, completed to `N + 1` strings,
and the list itself, completed to `N` strings, are intertwined by the products of the
completions. -/
theorem eval_succ_mul_padTo (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N a b : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false a w b)
    (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) :
    (δ : ℂ) ^ (a / 2) • (eval T e tr δ (N + 1) (a + 1) w * padTo e b N) =
      (δ : ℂ) ^ (b / 2) • (padTo e (a + 1) (N + 1) * eval T e tr δ N a w) := by
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  induction w generalizing a with
  | nil =>
    have hab : a = b := hw
    subst hab
    rfl
  | cons g w ih =>
    obtain ⟨hg, hw'⟩ := hw
    obtain ⟨htop, hcases⟩ := fits_cases hg
    have hlen : a + 2 * (w.length + 1) ≤ N := hN'
    have hN2 : Even (N + (a - g.top + g.bot)) := by
      rw [Nat.even_iff] at hN ⊢
      omega
    have hrow : a - g.top + g.bot ≤ N := by omega
    have hlen2 : a - g.top + g.bot + 2 * w.length ≤ N := by omega
    have hrow' : a + 1 - g.top + g.bot = a - g.top + g.bot + 1 := by omega
    have harith : a / 2 + g.bot / 2 = (a - g.top + g.bot) / 2 + g.top / 2 := by omega
    have h3 := sliceEl_mul_padTo (δ := δ) h (hg.mono (Nat.le_succ a))
      (show Even (N + 1 + (a + 1)) by rw [Nat.even_iff] at hN ⊢; omega)
      (show a + 1 ≤ N + 1 by omega) (show a + 1 - g.top + g.bot ≤ N + 1 by omega)
    rw [hrow'] at h3
    rw [eval_cons_eq, eval_cons_eq, hrow']
    exact smul_mul_step_aux (by rw [← pow_add, ← pow_add, harith])
      (mul_ne_zero (pow_ne_zero _ hδ0) (pow_ne_zero _ hδ0)) (ih hw' hN2 hlen2)
      (sliceEl_succ_mul_padTo h hδ hτ hg hN (by omega) hrow) (padTo_mul_eval h hw' hlen2) h3

/-! ### Strings on the left -/

/-- An even number `i` of strings on the left of a slice applies the shift by `i`. -/
theorem sliceEl_shift (h : IsAlgebraicJonesTower T e tr) {i N c : ℕ} (hi : Even i)
    {g : Slice (Label T)} (hg : g.Fits false c)
    (hN : Even (N + c)) (hc : c ≤ N) (hc' : c - g.top + g.bot ≤ N) :
    sliceEl T e tr δ (N + i) (c + i) (g.shift i) = shiftBy T e tr i (sliceEl T e tr δ N c g) := by
  rcases g with ⟨j, (_ | _) | ⟨k, x⟩⟩
  · have hj : j + 2 ≤ c := hg
    have hu : up e (j + 1) (c - 1 - j) ∈ relativeCommutant (T 0) (T N) :=
      up_mem_relativeCommutant h (by omega) _ (by omega)
    have hp : padTo e c N ∈ relativeCommutant (T 0) (T N) := padTo_mem_relativeCommutant h hN hc
    change (δ : ℂ) ^ (c + i - 2 - (i + j)) •
        (up e (i + j + 1) (c + i - 1 - (i + j)) * padTo e (c + i) (N + i)) =
      shiftBy T e tr i ((δ : ℂ) ^ (c - 2 - j) • (up e (j + 1) (c - 1 - j) * padTo e c N))
    rw [shiftBy_smul h i _ (mul_mem hu hp), shiftBy_mul h i hu hp, shiftBy_up h hi (by omega),
      shiftBy_padTo h hi, show c + i - 2 - (i + j) = c - 2 - j by omega,
      show c + i - 1 - (i + j) = c - 1 - j by omega, show i + j + 1 = j + 1 + i by omega]
  · have hj : j ≤ c := hg
    have hc2 : c - 0 + 2 ≤ N := hc'
    have hd : down e (j + 1) (c + 1 - j) ∈ relativeCommutant (T 0) (T N) :=
      down_mem_relativeCommutant h (by omega) _ (by omega)
    have hp : padTo e (c + 2) N ∈ relativeCommutant (T 0) (T N) :=
      padTo_mem_relativeCommutant h (by rw [Nat.even_iff] at hN ⊢; omega) (by omega)
    change (δ : ℂ) ^ (c + i + 1 - (i + j)) •
        (down e (i + j + 1) (c + i + 1 - (i + j)) * padTo e (c + i + 2) (N + i)) =
      shiftBy T e tr i ((δ : ℂ) ^ (c + 1 - j) • (down e (j + 1) (c + 1 - j) * padTo e (c + 2) N))
    rw [shiftBy_smul h i _ (mul_mem hd hp), shiftBy_mul h i hd hp, shiftBy_down h hi (by omega),
      shiftBy_padTo h hi, show c + i + 1 - (i + j) = c + 1 - j by omega,
      show i + j + 1 = j + 1 + i by omega, show c + i + 2 = c + 2 + i by omega]
  · have hj : j + k ≤ c := hg.1
    have hev : Even j := (shade_false_eq_false_iff j).1 hg.2
    have hx : shiftBy T e tr j (x : B) ∈ relativeCommutant (T 0) (T N) :=
      mem_relativeCommutant_of_le (h.mono_le (Nat.zero_le _)) (h.mono_le (by omega))
        (shiftBy_mem h hev (Nat.zero_le k) x.2)
    have hp : padTo e c N ∈ relativeCommutant (T 0) (T N) := padTo_mem_relativeCommutant h hN hc
    change shiftBy T e tr (i + j) (x : B) * padTo e (c + i) (N + i) =
      shiftBy T e tr i (shiftBy T e tr j (x : B) * padTo e c N)
    rw [shiftBy_mul h i hx hp, shiftBy_padTo h hi, shiftBy_add T e tr hi hev]

/-- An even number `i` of strings on the left of a list of slices applies the shift by `i`. -/
theorem eval_map_shift (h : IsAlgebraicJonesTower T e tr) {i N a b : ℕ} (hi : Even i)
    {w : List (Slice (Label T))} (hw : Valid false a w b)
    (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) :
    eval T e tr δ (N + i) (a + i) (w.map (Slice.shift i)) =
      shiftBy T e tr i (eval T e tr δ N a w) := by
  induction w generalizing a with
  | nil => exact (shiftBy_padTo h hi a N).symm
  | cons g w ih =>
    obtain ⟨hg, hw'⟩ := hw
    obtain ⟨htop, hcases⟩ := fits_cases hg
    have hlen : a + 2 * (w.length + 1) ≤ N := hN'
    have hN2 : Even (N + (a - g.top + g.bot)) := by
      rw [Nat.even_iff] at hN ⊢
      omega
    have hrow : a - g.top + g.bot ≤ N := by omega
    have hlen2 : a - g.top + g.bot + 2 * w.length ≤ N := by omega
    rw [List.map_cons, eval_cons_eq, eval_cons_eq, Slice.top_shift, Slice.bot_shift,
      show a + i - g.top + g.bot = a - g.top + g.bot + i by omega, ih hw' hN2 hlen2,
      sliceEl_shift h hi hg hN (by omega) hrow,
      shiftBy_mul h i (sliceEl_mem h hg hN (by omega) hrow) (eval_mem h hw' hN2 hlen2)]

/-! ### Locality -/

/-- One more string on the right of a list of slices whose element is `y * p`. -/
private theorem eval_succ_eq (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N a : ℕ} {w : List (Slice (Label T))}
    (hw : Valid false a w a) (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) {y : B}
    (hy : y ∈ T a) (hye : eval T e tr δ N a w = y * padTo e a N) :
    eval T e tr δ (N + 1) (a + 1) w = y * padTo e (a + 1) (N + 1) := by
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hN1 : Even (N + 1 + (a + 1)) := by
    rw [Nat.even_iff] at hN ⊢
    omega
  obtain ⟨y₁, -, hy₁⟩ := exists_eval_eq (δ := δ) h (hw.add_right 1) hN1 (by omega)
  have h1 := smul_right_injective B (pow_ne_zero (a / 2) hδ0)
    (eval_succ_mul_padTo h hδ hτ hw hN hN')
  rw [hy₁, hye, ← mul_assoc, padTo_mul_comm_of_mem h (a + 1) (N + 1) (h.mono a hy)] at h1
  have h2 := congrArg (· * padTo e (a + 1) (N + 1)) h1
  simp only [mul_assoc] at h2
  rw [← mul_assoc (padTo e (a + 1) (N + 1)),
    padTo_succ_mul_padTo_mul_padTo_succ h hN (by omega), mul_smul_comm, mul_smul_comm] at h2
  rw [hy₁]
  exact smul_right_injective B (pow_ne_zero _ h.tau_ne_zero) h2

/-- Strings on the right of a list of slices whose element is `y * p`. -/
private theorem eval_add_eq (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N a : ℕ} {w : List (Slice (Label T))}
    (hw : Valid false a w a) (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) {y : B}
    (hy : y ∈ T a) (hye : eval T e tr δ N a w = y * padTo e a N) (d : ℕ) :
    eval T e tr δ (N + d) (a + d) w = y * padTo e (a + d) (N + d) := by
  induction d with
  | zero => exact hye
  | succ d ih =>
    exact eval_succ_eq h hδ hτ (hw.add_right d)
      (show Even (N + d + (a + d)) by rw [Nat.even_iff] at hN ⊢; omega)
      (show a + d + 2 * w.length ≤ N + d by omega) (h.mono_le (Nat.le_add_right a d) hy) ih

/-- Stabilisation of a list of slices whose element is `z * p`. -/
private theorem eval_add_two_mul_eq (h : IsAlgebraicJonesTower T e tr) {N c b : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false c w b) (hN : Even (N + c))
    (hN' : c + 2 * w.length ≤ N) {z : B} (hz : eval T e tr δ N c w = z * padTo e c N) (m : ℕ) :
    eval T e tr δ (N + 2 * m) c w = z * padTo e c (N + 2 * m) := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    have hN2 : Even (N + 2 * m + c) := by
      rw [Nat.even_iff] at hN ⊢
      omega
    rw [show N + 2 * (m + 1) = N + 2 * m + 2 by omega, eval_add_two h hw hN2 (by omega), ih,
      padTo_add_two e hN2 (by omega), mul_assoc]

/-- If the element of a list of slices is `y * p` for one number of strings of the completion,
it is for every number. -/
private theorem eval_eq_of_eval_eq (h : IsAlgebraicJonesTower T e tr) {N N' c : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false c w c) (hN : Even (N + c))
    (hNl : c + 2 * w.length ≤ N) (hN2 : Even (N' + c)) (hNl' : c + 2 * w.length ≤ N') {y : B}
    (hy : y ∈ T c) (hye : eval T e tr δ N c w = y * padTo e c N) :
    eval T e tr δ N' c w = y * padTo e c N' := by
  rcases le_total N N' with hle | hle
  · obtain ⟨m, rfl⟩ : ∃ m, N' = N + 2 * m := ⟨(N' - N) / 2, by
      rw [Nat.even_iff] at hN hN2
      omega⟩
    exact eval_add_two_mul_eq h hw hN hNl hye m
  · obtain ⟨m, rfl⟩ : ∃ m, N = N' + 2 * m := ⟨(N - N') / 2, by
      rw [Nat.even_iff] at hN hN2
      omega⟩
    obtain ⟨y', hy', hye'⟩ := exists_eval_eq (δ := δ) h hw hN2 hNl'
    have h1 := eval_add_two_mul_eq h hw hN2 hNl' hye' m
    rw [hye] at h1
    have h2 : (y - y') * padTo e c (N' + 2 * m) = 0 := by rw [sub_mul, h1, sub_self]
    have h3 := eq_zero_of_mul_padTo h (sub_mem hy (mem_of_mem_relativeCommutant hy')) h2
    rw [hye', ← sub_eq_zero.1 h3]

/-- Locality: a list of slices with `a` end points on both sides whose element is `y * p`, moved
an even number `i` of strings to the right and put on a row of `c` strings, has the element
`shiftBy i y * p`. -/
theorem eval_map_shift_eq (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {i a N₀ c N : ℕ} (hi : Even i)
    {w : List (Slice (Label T))} (hw : Valid false a w a) (hN₀ : Even (N₀ + a))
    (hN₀' : a + 2 * w.length ≤ N₀) {y : B} (hy : y ∈ relativeCommutant (T 0) (T a))
    (hye : eval T e tr δ N₀ a w = y * padTo e a N₀) (hc : i + a ≤ c) (hN : Even (N + c))
    (hN' : c + 2 * w.length ≤ N) :
    eval T e tr δ N c (w.map (Slice.shift i)) = shiftBy T e tr i y * padTo e c N := by
  have hw' : Valid false (a + i) (w.map (Slice.shift i)) (a + i) := by
    have := hw.shift_left i
    rwa [(shade_false_eq_false_iff i).2 hi] at this
  have hy' : shiftBy T e tr i y ∈ T (a + i) :=
    mem_of_mem_relativeCommutant (shiftBy_mem h hi (Nat.zero_le a) hy)
  have h1 : eval T e tr δ (N₀ + i) (a + i) (w.map (Slice.shift i)) =
      shiftBy T e tr i y * padTo e (a + i) (N₀ + i) := by
    rw [eval_map_shift h hi hw hN₀ hN₀', hye,
      shiftBy_mul h i (mem_relativeCommutant_of_le le_rfl (h.mono_le (by omega)) hy)
        (padTo_mem_relativeCommutant h hN₀ (by omega)), shiftBy_padTo h hi]
  obtain ⟨d, rfl⟩ : ∃ d, c = a + i + d := ⟨c - (a + i), by omega⟩
  have hlen : (w.map (Slice.shift i)).length = w.length := List.length_map _
  have h2 := eval_add_eq h hδ hτ hw'
    (show Even (N₀ + i + (a + i)) by rw [Nat.even_iff] at hN₀ ⊢; omega)
    (show a + i + 2 * (w.map (Slice.shift i)).length ≤ N₀ + i by rw [hlen]; omega) hy' h1 d
  exact eval_eq_of_eval_eq h (hw'.add_right d)
    (show Even (N₀ + i + d + (a + i + d)) by rw [Nat.even_iff] at hN₀ ⊢; omega)
    (show a + i + d + 2 * (w.map (Slice.shift i)).length ≤ N₀ + i + d by rw [hlen]; omega)
    hN (by rw [hlen]; exact hN') (h.mono_le (Nat.le_add_right _ d) hy') h2

/-! ### Reflection -/

/-- The element of a concatenation is the product of the elements, when the completion of the
middle row is absorbed by the element of the second list. -/
private theorem eval_append_of_padTo_mul {N a c : ℕ} {u v : List (Slice (Label T))}
    (hu : Valid false a u c)
    (hv : padTo e c N * eval T e tr δ N c v = eval T e tr δ N c v) :
    eval T e tr δ N a (u ++ v) = eval T e tr δ N a u * eval T e tr δ N c v := by
  induction u generalizing a with
  | nil =>
    have hac : a = c := hu
    subst hac
    exact hv.symm
  | cons g u ih => rw [List.cons_append, eval_cons_eq, eval_cons_eq, ih hu.2, mul_assoc]

/-- The element of the reflected slice is the adjoint, up to a power of `δ`. -/
private theorem sliceEl_star (h : IsAlgebraicJonesTower T e tr) {N a : ℕ}
    {g : Slice (Label T)} (hg : g.Fits false a) (hN : Even (N + a))
    (ha' : a - g.top + g.bot ≤ N) :
    (δ : ℂ) ^ ((a - g.top + g.bot) / 2) • sliceEl T e tr δ N (a - g.top + g.bot) g.star =
      (δ : ℂ) ^ (a / 2) • star (sliceEl T e tr δ N a g) := by
  have hstar : ∀ n : ℕ, star ((δ : ℂ) ^ n) = (δ : ℂ) ^ n := fun n => by
    rw [star_pow, Complex.star_def, Complex.conj_ofReal]
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · have hi : i + 2 ≤ a := hg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hd : down e (i + 1) (m + 1) ∈ T (i + m + 2) :=
      h.mono_le (by omega) (down_mem h (by omega) (m + 1))
    change (δ : ℂ) ^ ((i + 2 + m - 2 + 0) / 2) • ((δ : ℂ) ^ (i + 2 + m - 2 + 0 + 1 - i) •
        (down e (i + 1) (i + 2 + m - 2 + 0 + 1 - i) * padTo e (i + 2 + m - 2 + 0 + 2) N)) =
      (δ : ℂ) ^ ((i + 2 + m) / 2) • star ((δ : ℂ) ^ (i + 2 + m - 2 - i) •
        (up e (i + 1) (i + 2 + m - 1 - i) * padTo e (i + 2 + m) N))
    rw [show i + 2 + m - 2 + 0 + 1 - i = m + 1 by omega,
      show i + 2 + m - 2 + 0 + 2 = i + m + 2 by omega, show i + 2 + m - 2 - i = m by omega,
      show i + 2 + m - 1 - i = m + 1 by omega, show i + 2 + m - 2 + 0 = i + m by omega,
      show i + 2 + m = i + m + 2 by omega]
    rw [star_smul, star_mul, hstar, star_padTo h, star_up h (by omega), smul_smul, smul_smul,
      ← pow_add, ← pow_add, padTo_mul_comm_of_mem h _ _ hd,
      show (i + m) / 2 + (m + 1) = (i + m + 2) / 2 + m by omega]
  · have hi : i ≤ a := hg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hu : up e (i + 1) (m + 1) ∈ T (i + m + 2) :=
      h.mono_le (by omega) (up_mem h (by omega) (m + 1))
    change (δ : ℂ) ^ ((i + m - 0 + 2) / 2) • ((δ : ℂ) ^ (i + m - 0 + 2 - 2 - i) •
        (up e (i + 1) (i + m - 0 + 2 - 1 - i) * padTo e (i + m - 0 + 2) N)) =
      (δ : ℂ) ^ ((i + m) / 2) • star ((δ : ℂ) ^ (i + m + 1 - i) •
        (down e (i + 1) (i + m + 1 - i) * padTo e (i + m + 2) N))
    rw [show i + m - 0 + 2 - 2 - i = m by omega, show i + m - 0 + 2 - 1 - i = m + 1 by omega,
      show i + m - 0 + 2 = i + m + 2 by omega, show i + m + 1 - i = m + 1 by omega]
    rw [star_smul, star_mul, hstar, star_padTo h, star_down h (by omega), smul_smul, smul_smul,
      ← pow_add, ← pow_add, padTo_mul_comm_of_mem h _ _ hu,
      show (i + m + 2) / 2 + m = (i + m) / 2 + (m + 1) by omega]
  · have hi : i + k ≤ a := hg.1
    have hev : Even i := (shade_false_eq_false_iff i).1 hg.2
    have hx : star (shiftBy T e tr i (x : B)) ∈ T a :=
      star_mem (h.mono_le (by omega)
        (mem_of_mem_relativeCommutant (shiftBy_mem h hev (Nat.zero_le k) x.2)))
    change (δ : ℂ) ^ ((a - k + k) / 2) •
        (shiftBy T e tr i (star (x : B)) * padTo e (a - k + k) N) =
      (δ : ℂ) ^ (a / 2) • star (shiftBy T e tr i (x : B) * padTo e a N)
    rw [Nat.sub_add_cancel (by omega), star_mul, star_padTo h, shiftBy_star h i x.2,
      padTo_mul_comm_of_mem h _ _ hx]

/-- The element of the reflected list is the adjoint, up to a power of `δ`: a cup has norm
`δ⁻¹` times that of a cap. -/
theorem eval_starWord (h : IsAlgebraicJonesTower T e tr) {N a b : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false a w b)
    (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) :
    (δ : ℂ) ^ (b / 2) • eval T e tr δ N b (starWord w) =
      (δ : ℂ) ^ (a / 2) • star (eval T e tr δ N a w) := by
  induction w generalizing a with
  | nil =>
    have hab : a = b := hw
    subst hab
    change (δ : ℂ) ^ (a / 2) • padTo e a N = (δ : ℂ) ^ (a / 2) • star (padTo e a N)
    rw [star_padTo h]
  | cons g w ih =>
    obtain ⟨hg, hw'⟩ := hw
    obtain ⟨htop, hcases⟩ := fits_cases hg
    have hlen : a + 2 * (w.length + 1) ≤ N := hN'
    have hN2 : Even (N + (a - g.top + g.bot)) := by
      rw [Nat.even_iff] at hN ⊢
      omega
    have hrow : a - g.top + g.bot ≤ N := by omega
    have hlen2 : a - g.top + g.bot + 2 * w.length ≤ N := by omega
    have hgs : g.star.Fits false (a - g.top + g.bot) := hg.star
    have hrow2 : a - g.top + g.bot - g.star.top + g.star.bot ≤ N := by
      rw [Slice.top_star, Slice.bot_star]
      omega
    have h1 : padTo e (a - g.top + g.bot) N * eval T e tr δ N (a - g.top + g.bot) [g.star] =
        eval T e tr δ N (a - g.top + g.bot) [g.star] := by
      rw [eval_cons_eq, ← mul_assoc, padTo_mul_sliceEl h hgs hrow2]
    have h2 : eval T e tr δ N (a - g.top + g.bot) [g.star] =
        sliceEl T e tr δ N (a - g.top + g.bot) g.star :=
      sliceEl_mul_padTo h hgs hN2 hrow hrow2
    rw [starWord_cons, eval_append_of_padTo_mul hw'.star h1, h2, eval_cons_eq, star_mul,
      ← smul_mul_assoc, ih hw' hN2 hlen2, smul_mul_assoc, ← mul_smul_comm,
      sliceEl_star h hg hN hrow, mul_smul_comm]

end Tower

end Subfactor
