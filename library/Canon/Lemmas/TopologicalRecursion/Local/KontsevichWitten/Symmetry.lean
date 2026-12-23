/-
The one-point series of the intersection numbers are the derivatives of one series.
-/
import Canon.Lemmas.TopologicalRecursion.Local.KontsevichWitten.Series

/-!
# Symmetry of the solution of the loop equations

The difference `D k (u j) - D j (u k)` lies in every step of the filtration: if it lies in the
step `m`, the derivative of the equation of level `j` may be expanded by that of level `k`, and up
to the step `m + 1` what is not symmetric in `j, k` is `(j - k)` times the equation of level
`j + k - 1`.  This is the relation of the Virasoro operators.

## Main results

* `TopologicalRecursion.Local.oddDeriv_wittenSeries_comm`: the symmetry.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp

/-- The difference of the two mixed derivatives. -/
def wittenSkew (a b : ℕ) : Series :=
  oddDeriv a (wittenSeries b) - oddDeriv b (wittenSeries a)

/-- The linearised equation of level `j`. -/
def linearStep (j : ℕ) : Series →ₗ[ℂ] Series where
  toFun G := (1 / 2 : ℂ) • (hbar * pairSum j fun a b => oddDeriv a (oddDeriv b G)) +
    (pairSum j fun a b => wittenSeries a * oddDeriv b G) + shiftSum j fun x => oddDeriv x G
  map_add' G H := by
    simp only [map_add, mul_add, pairSum_add, shiftSum_add, smul_add]
    abel
  map_smul' c G := by
    simp only [Derivation.map_smul, mul_smul_comm, pairSum_smul, shiftSum_smul, smul_add,
      RingHom.id_apply, smul_comm c]

theorem linearStep_apply (j : ℕ) (G : Series) :
    linearStep j G = (1 / 2 : ℂ) • (hbar * pairSum j fun a b => oddDeriv a (oddDeriv b G)) +
      (pairSum j fun a b => wittenSeries a * oddDeriv b G) + shiftSum j fun x => oddDeriv x G :=
  rfl

theorem linearStep_hbar_mul (j : ℕ) (G : Series) :
    linearStep j (hbar * G) = hbar * linearStep j G := by
  simp only [linearStep_apply, oddDeriv_hbar_mul, pairSum_mul_left, mul_left_comm (wittenSeries _),
    shiftSum_mul_left, mul_add, mul_smul_comm]

theorem linearStep_pairSum (j k : ℕ) (f : ℕ → ℕ → Series) :
    linearStep j (pairSum k f) = pairSum k fun c e => linearStep j (f c e) :=
  map_sum ..

/-- The rule of the product. -/
theorem linearStep_mul (j : ℕ) (F G : Series) :
    linearStep j (F * G) = linearStep j F * G + F * linearStep j G +
      hbar * pairSum j fun a b => oddDeriv a F * oddDeriv b G := by
  have hD : ∀ (a : ℕ) (F G : Series), oddDeriv a (F * G) = oddDeriv a F * G + F * oddDeriv a G :=
      fun a F G => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have e1 : (fun a b => oddDeriv a (oddDeriv b (F * G))) = fun a b =>
      G * oddDeriv a (oddDeriv b F) + F * oddDeriv a (oddDeriv b G) +
          (oddDeriv a F * oddDeriv b G + oddDeriv b F * oddDeriv a G) := by
    funext a b
    rw [hD, map_add, hD, hD]
    ring
  have e2 : (fun a b => wittenSeries a * oddDeriv b (F * G)) = fun a b =>
      G * (wittenSeries a * oddDeriv b F) + F * (wittenSeries a * oddDeriv b G) := by
    funext a b
    rw [hD]
    ring
  have e3 : (fun x => oddDeriv x (F * G)) = fun x => G * oddDeriv x F + F * oddDeriv x G := by
    funext x
    rw [hD]
    ring
  simp only [linearStep_apply, e1, e2, e3, pairSum_add, shiftSum_add, pairSum_mul_left,
    shiftSum_mul_left]
  rw [pairSum_swap j fun a b => oddDeriv a F * oddDeriv b G]
  simp only [smul_eq_C_mul]
  have h2 : (C (1 / 2 : ℂ) : Series) + C (1 / 2 : ℂ) = 1 := by
    rw [← map_add, add_halves, map_one]
  linear_combination (hbar * pairSum j fun a b => oddDeriv a F * oddDeriv b G) * h2

/-- What arises when the derivatives meet the times in the equation of level `k`. -/
def shiftTerms (j k : ℕ) : Series :=
  hbar * pairSum j (fun a b =>
      (2 * (b : ℂ) + 1) • extZero (fun y => oddDeriv a (wittenSeries y)) ((k : ℤ) + b - 1)) +
    pairSum j (fun a b =>
        (2 * (b : ℂ) + 1) • (wittenSeries a * extZero wittenSeries ((k : ℤ) + b - 1))) +
    shiftSum j fun x => (2 * (x : ℂ) + 1) • extZero wittenSeries ((k : ℤ) + x - 1)

theorem linearStep_shiftSum (j k : ℕ) :
    linearStep j (shiftSum k wittenSeries) =
      (shiftSum k fun y => linearStep j (wittenSeries y)) + shiftTerms j k := by
  have e1 : (fun a b : ℕ => oddDeriv a (oddDeriv b (shiftSum k wittenSeries))) = fun a b : ℕ =>
      ((2 * (b : ℂ) + 1) • extZero (fun y => oddDeriv a (wittenSeries y)) ((k : ℤ) + b - 1) +
        (2 * (a : ℂ) + 1) • extZero (fun y => oddDeriv b (wittenSeries y)) ((k : ℤ) + a - 1)) +
        shiftSum k fun y => oddDeriv a (oddDeriv b (wittenSeries y)) := by
    funext a b
    rw [oddDeriv_shiftSum, map_add, Derivation.map_smul, map_extZero, oddDeriv_shiftSum, add_assoc]
  have e2 : (fun a b : ℕ => wittenSeries a * oddDeriv b (shiftSum k wittenSeries)) = fun a b : ℕ =>
      (2 * (b : ℂ) + 1) • (wittenSeries a * extZero wittenSeries ((k : ℤ) + b - 1)) +
        shiftSum k fun y => wittenSeries a * oddDeriv b (wittenSeries y) := by
    funext a b
    rw [oddDeriv_shiftSum, mul_add, mul_smul_comm, shiftSum_mul_left]
  have e3 : (fun x : ℕ => oddDeriv x (shiftSum k wittenSeries)) = fun x : ℕ =>
      (2 * (x : ℂ) + 1) • extZero wittenSeries ((k : ℤ) + x - 1) + shiftSum k fun y =>
          oddDeriv x (wittenSeries y) :=
    funext fun x => oddDeriv_shiftSum _ _ _
  simp only [linearStep_apply, shiftTerms, e1, e2, e3, pairSum_add, shiftSum_add,
    shiftSum_smul, shiftSum_mul_left, shiftSum_pairSum]
  rw [pairSum_swap j fun a b : ℕ =>
      (2 * (b : ℂ) + 1) • extZero (fun y => oddDeriv a (wittenSeries y)) ((k : ℤ) + b - 1),
    shiftSum_comm j k fun x y => oddDeriv x (wittenSeries y)]
  simp only [smul_eq_C_mul]
  have h2 : (C (1 / 2 : ℂ) : Series) + C (1 / 2 : ℂ) = 1 := by
    rw [← map_add, add_halves, map_one]
  linear_combination (hbar * pairSum j fun a b => C (2 * (b : ℂ) + 1) *
    extZero (fun y => oddDeriv a (wittenSeries y)) ((k : ℤ) + b - 1)) * h2

/-- The part of the second derivative that is symmetric up to the next step. -/
def symTerms (j k : ℕ) : Series :=
  (1 / 2 : ℂ) • (hbar * pairSum k fun c e => linearStep j (oddDeriv c (wittenSeries e))) +
    (pairSum k fun c e => wittenSeries c * linearStep j (wittenSeries e)) +
    (1 / 2 : ℂ) • (hbar * pairSum k fun c e => pairSum j fun a b => oddDeriv a (wittenSeries c) *
        oddDeriv b (wittenSeries e)) +
    shiftSum k fun y => linearStep j (wittenSeries y)

/-- The linearised equation at the equation of level `k`. -/
theorem linearStep_wittenSeries (j k : ℕ) :
    linearStep j (wittenSeries k) = symTerms j k + shiftTerms j k + linearStep j (wittenBase k) :=
        by
  conv_lhs => rw [← wittenStep_wittenSeries k, wittenStep]
  rw [map_add, map_add, linearStep_shiftSum, map_smul, map_add, linearStep_hbar_mul,
    linearStep_pairSum, linearStep_pairSum, symTerms]
  simp only [linearStep_mul, pairSum_add, pairSum_mul_left]
  rw [← pairSum_swap k fun c e => linearStep j (wittenSeries c) * wittenSeries e]
  simp only [mul_comm (linearStep j (wittenSeries _))]
  simp only [smul_eq_C_mul]
  have h2 : (C (1 / 2 : ℂ) : Series) + C (1 / 2 : ℂ) = 1 := by
    rw [← map_add, add_halves, map_one]
  linear_combination (pairSum k fun c e => wittenSeries c * linearStep j (wittenSeries e)) * h2

/-- Ten sums against ten. -/
theorem sub_mem_of_pairs (p : Submodule ℂ Series) {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a b₁ b₂ b₃ b₄ b₅ b₆
    b₇ b₈ b₉ b : Series} (h₁ : a₁ - b₁ ∈ p) (h₂ : a₂ - b₄ ∈ p) (h₃ : a₃ - b₈ ∈ p)
    (h₄ : a₄ - b₂ ∈ p) (h₅ : a₅ - b₅ ∈ p) (h₆ : a₆ - b₉ ∈ p) (h₇ : a₇ - b₇ ∈ p)
    (h₈ : a₈ - b₃ ∈ p) (h₉ : a₉ - b₆ ∈ p) (h : a - b ∈ p) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a -
      (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b) ∈ p := by
  rw [show a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a -
      (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b) = (a₁ - b₁) + (a₂ - b₄) + (a₃ - b₈) +
      (a₄ - b₂) + (a₅ - b₅) + (a₆ - b₉) + (a₇ - b₇) + (a₈ - b₃) + (a₉ - b₆) + (a - b) by ring]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem h₁ h₂) h₃)
    h₄) h₅) h₆) h₇) h₈) h₉) h

/-- The difference of two double sums in opposite orders. -/
theorem pairSum_pairSum_sub (j k : ℕ) (f g : ℕ → ℕ → ℕ → ℕ → Series) :
    (pairSum k fun c e => pairSum j fun a b => f a b c e) -
        (pairSum j fun a b => pairSum k fun c e => g a b c e) =
      pairSum k fun c e => pairSum j fun a b => f a b c e - g a b c e := by
  rw [pairSum_comm j k g, ← pairSum_sub]
  simp only [← pairSum_sub]

section Step

variable {m : ℕ}

/-- The first derivative of an equation is the linearised equation up to the next step. -/
theorem oddDeriv_wittenSeries_sub_mem_below (hm : ∀ a b, wittenSkew a b ∈ below m) (j k : ℕ) :
    oddDeriv k (wittenSeries j) -
        (linearStep j (wittenSeries k) +
        (2 * (k : ℂ) + 1) • extZero wittenSeries ((j : ℤ) + k - 1) +
      oddDeriv k (wittenBase j)) ∈ below (m + 1) := by
  have hD : ∀ (a : ℕ) (F G : Series), oddDeriv a (F * G) = oddDeriv a F * G + F * oddDeriv a G :=
      fun a F G => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have e : oddDeriv k (wittenSeries j) -
      (linearStep j (wittenSeries k) + (2 * (k : ℂ) + 1) • extZero wittenSeries ((j : ℤ) + k - 1) +
      oddDeriv k (wittenBase j)) =
      (1 / 2 : ℂ) • (hbar * pairSum j fun a b => oddDeriv a (wittenSkew k b)) +
        (pairSum j fun a b => wittenSeries a * wittenSkew k b) + shiftSum j fun x =>
            wittenSkew k x := by
    conv_lhs => arg 1; rw [← wittenStep_wittenSeries j]
    have hh : oddDeriv k hbar = 0 := by
      rw [← mul_one hbar, oddDeriv_hbar_mul, Derivation.map_one_eq_zero, mul_zero]
    simp only [wittenStep, map_add, Derivation.map_smul, oddDeriv_pairSum, hh, zero_mul, zero_add,
      oddDeriv_shiftSum, hD, linearStep_apply, pairSum_add, wittenSkew, map_sub, mul_sub,
      pairSum_sub, shiftSum_sub, smul_sub]
    rw [← pairSum_swap j fun a b => oddDeriv k (wittenSeries a) * wittenSeries b]
    simp only [mul_comm (oddDeriv k (wittenSeries _)), oddDeriv_comm k]
    simp only [smul_eq_C_mul]
    have h2 : (C (1 / 2 : ℂ) : Series) + C (1 / 2 : ℂ) = 1 := by
      rw [← map_add, add_halves, map_one]
    linear_combination (pairSum j fun a b => wittenSeries a * oddDeriv k (wittenSeries b)) * h2
  rw [e]
  refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) ?_) (shiftSum_mem_below j (hm k))
  · cases m with
    | zero => exact mul_mem_below hbar_mem_below (mem_below_zero _) (by norm_num)
    | succ p => exact mul_mem_below hbar_mem_below (pairSum_mem _ fun a b _ =>
        oddDeriv_mem_below (hm k b) a) (by omega)
  · exact pairSum_mem _ fun a b _ => mul_mem_below (wittenSeries_mem_below a) (hm k b) (by omega)

/-- Nine sums make the symmetric part. -/
theorem symTerms_eq (j k : ℕ) : symTerms j k =
    C (1 / 4 : ℂ) * (hbar * (hbar *
        pairSum k fun c e => pairSum j fun a b =>
            oddDeriv a (oddDeriv b (oddDeriv c (wittenSeries e))))) +
    C (1 / 2 : ℂ) *
        (hbar * pairSum k fun c e => pairSum j fun a b => wittenSeries a *
        oddDeriv b (oddDeriv c (wittenSeries e))) +
    C (1 / 2 : ℂ) *
        (hbar * pairSum k fun c e => shiftSum j fun x => oddDeriv x (oddDeriv c (wittenSeries e))) +
    C (1 / 2 : ℂ) *
        (hbar * pairSum k fun c e => pairSum j fun a b => wittenSeries c *
        oddDeriv a (oddDeriv b (wittenSeries e))) +
    (pairSum k fun c e => pairSum j fun a b => wittenSeries c *
        (wittenSeries a * oddDeriv b (wittenSeries e))) +
    (pairSum k fun c e => shiftSum j fun x => wittenSeries c * oddDeriv x (wittenSeries e)) +
    C (1 / 2 : ℂ) *
        (hbar * pairSum k fun c e => pairSum j fun a b => oddDeriv a (wittenSeries c) *
        oddDeriv b (wittenSeries e)) +
    C (1 / 2 : ℂ) *
        (hbar * pairSum j fun a b => shiftSum k fun y => oddDeriv a (oddDeriv b (wittenSeries y))) +
    (pairSum j fun a b => shiftSum k fun y => wittenSeries a * oddDeriv b (wittenSeries y)) +
    shiftSum k fun y => shiftSum j fun x => oddDeriv x (wittenSeries y) := by
  have h4 : (C (1 / 4 : ℂ) : Series) = C (1 / 2 : ℂ) * C (1 / 2 : ℂ) := by
    rw [← map_mul]
    norm_num
  simp only [symTerms, linearStep_apply, mul_add, pairSum_add, shiftSum_add, mul_smul_comm,
    pairSum_smul, shiftSum_smul]
  simp only [mul_left_comm (wittenSeries _) hbar, pairSum_mul_left, shiftSum_mul_left,
    shiftSum_pairSum, smul_eq_C_mul, h4]
  simp only [← pairSum_mul_left, ← shiftSum_mul_left]
  simp only [pairSum_mul_left, shiftSum_mul_left]
  ring

theorem symTerms_sub_mem_below (hm : ∀ a b, wittenSkew a b ∈ below m) (j k : ℕ) :
    symTerms j k - symTerms k j ∈ below (m + 1) := by
  have hU := wittenSeries_mem_below
  have hC : ∀ (c : ℂ) {F G : Series}, F - G ∈ below (m + 1) →
      C c * F - C c * G ∈ below (m + 1) := fun c _ _ hF => by
    rw [← mul_sub, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hF
  have hd : ∀ a b c, oddDeriv c (wittenSkew a b) ∈ below (m - 1) := fun a b c => by
    cases m with
    | zero => exact mem_below_zero _
    | succ p => exact oddDeriv_mem_below (hm a b) c
  have hdd : ∀ a b c d, oddDeriv d (oddDeriv c (wittenSkew a b)) ∈ below (m - 2) := fun a b c d =>
      by
    rcases Nat.lt_or_ge m 2 with h | h
    · exact below_antitone (by omega) (mem_below_zero _)
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
      exact oddDeriv_mem_below (oddDeriv_mem_below (hm a b) c) d
  -- the differences of the ten sums
  have h1 : ∀ a b c e, oddDeriv a (oddDeriv b (oddDeriv c (wittenSeries e))) -
      oddDeriv c (oddDeriv e (oddDeriv a (wittenSeries b))) ∈ below (m - 2) :=
    fun a b c e => by
      have := hdd b e a c
      simp only [wittenSkew, map_sub] at this
      rwa [oddDeriv_comm c a (oddDeriv b (wittenSeries e)), oddDeriv_comm c b,
          oddDeriv_comm a e] at this
  have h2 : ∀ a b c e, wittenSeries a * oddDeriv b (oddDeriv c (wittenSeries e)) - wittenSeries a *
      oddDeriv c (oddDeriv e (wittenSeries b)) ∈ below (m + 1 - 2) :=
    fun a b c e => by
      have := mul_mem_below (hU a) (hd b e c) (m := m + 1 - 2) (by omega)
      simp only [wittenSkew, map_sub, mul_sub] at this
      rwa [oddDeriv_comm c b] at this
  have h3 : ∀ x c e, oddDeriv x (oddDeriv c (wittenSeries e)) -
      oddDeriv c (oddDeriv e (wittenSeries x)) ∈ below (m - 1) := fun x c e => by
    have := hd x e c
    simp only [wittenSkew, map_sub] at this
    rwa [oddDeriv_comm c x] at this
  have h5 : ∀ a b c e, wittenSeries c * (wittenSeries a * oddDeriv b (wittenSeries e)) -
      wittenSeries a * (wittenSeries c * oddDeriv e (wittenSeries b)) ∈ below (m + 1) :=
    fun a b c e => by
      rw [mul_left_comm (wittenSeries c), ← mul_sub, ← mul_sub]
      exact mul_mem_below (hU a) (mul_mem_below (hU c) (hm b e) le_rfl) (by omega)
  have h6 : ∀ x c e, wittenSeries c * oddDeriv x (wittenSeries e) - wittenSeries c *
      oddDeriv e (wittenSeries x) ∈ below m := fun x c e => by
    rw [← mul_sub]
    exact mul_mem_below (hU c) (hm x e) (by omega)
  have h7 : ∀ a b c e, oddDeriv a (wittenSeries c) * oddDeriv b (wittenSeries e) -
      oddDeriv c (wittenSeries a) * oddDeriv e (wittenSeries b) ∈ below (m + 1) :=
    fun a b c e => by
      rw [show oddDeriv a (wittenSeries c) * oddDeriv b (wittenSeries e) -
          oddDeriv c (wittenSeries a) * oddDeriv e (wittenSeries b) =
        (oddDeriv a (wittenSeries c) - oddDeriv c (wittenSeries a)) * oddDeriv b (wittenSeries e) +
            oddDeriv c (wittenSeries a) *
            (oddDeriv b (wittenSeries e) - oddDeriv e (wittenSeries b)) by ring]
      exact add_mem (mul_mem_below (hm a c) (oddDeriv_mem_below (hU e) b) le_rfl)
        (mul_mem_below (oddDeriv_mem_below (hU a) c) (hm b e) (by omega))
  rw [symTerms_eq, symTerms_eq]
  refine sub_mem_of_pairs _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine hC _ ?_
    rw [← mul_sub, ← mul_sub, pairSum_pairSum_sub]
    exact mul_mem_below hbar_mem_below (mul_mem_below hbar_mem_below
      (pairSum_mem _ fun c e _ => pairSum_mem _ fun a b _ => h1 a b c e) le_rfl) (by omega)
  · refine hC _ ?_
    rw [← mul_sub, pairSum_pairSum_sub]
    exact mul_mem_below hbar_mem_below
      (pairSum_mem _ fun c e _ => pairSum_mem _ fun a b _ => h2 a b c e) (by omega)
  · refine hC _ ?_
    rw [← mul_sub, ← pairSum_sub]
    simp only [← shiftSum_sub]
    exact mul_mem_below hbar_mem_below
      (pairSum_mem _ fun c e _ => shiftSum_mem_below j fun x => h3 x c e) (by omega)
  · refine hC _ ?_
    rw [← neg_sub, Submodule.neg_mem_iff, ← mul_sub, pairSum_pairSum_sub]
    exact mul_mem_below hbar_mem_below
      (pairSum_mem _ fun a b _ => pairSum_mem _ fun c e _ => h2 c e a b) (by omega)
  · rw [pairSum_pairSum_sub]
    exact pairSum_mem _ fun c e _ => pairSum_mem _ fun a b _ => h5 a b c e
  · rw [← pairSum_sub]
    simp only [← shiftSum_sub]
    exact pairSum_mem _ fun c e _ => shiftSum_mem_below j fun x => h6 x c e
  · refine hC _ ?_
    rw [← mul_sub, pairSum_pairSum_sub]
    exact mul_mem_below hbar_mem_below
      (pairSum_mem _ fun c e _ => pairSum_mem _ fun a b _ => h7 a b c e) (by omega)
  · refine hC _ ?_
    rw [← neg_sub, Submodule.neg_mem_iff, ← mul_sub, ← pairSum_sub]
    simp only [← shiftSum_sub]
    exact mul_mem_below hbar_mem_below
      (pairSum_mem _ fun a b _ => shiftSum_mem_below k fun y => h3 y a b) (by omega)
  · rw [← neg_sub, Submodule.neg_mem_iff, ← pairSum_sub]
    simp only [← shiftSum_sub]
    exact pairSum_mem _ fun a b _ => shiftSum_mem_below k fun y => h6 y a b
  · rw [shiftSum_comm k j fun y x => oddDeriv x (wittenSeries y)]
    simp only [← shiftSum_sub]
    exact below_antitone (by omega)
      (shiftSum_mem_below j fun x => shiftSum_mem_below k fun y => hm x y)

/-- The symmetrised product of two modes. -/
def modeProduct (a b : ℕ) : Series :=
  (1 / 2 : ℂ) • (hbar * (oddDeriv a (wittenSeries b) + oddDeriv b (wittenSeries a))) +
      wittenSeries a * wittenSeries b

theorem modeProduct_comm (a b : ℕ) : modeProduct a b = modeProduct b a := by
  rw [modeProduct, modeProduct, add_comm (oddDeriv a (wittenSeries b)), mul_comm (wittenSeries a)]

/-- The terms from the times, with the two modes symmetrised. -/
def shiftTermsSymm (j k : ℕ) : Series :=
  pairSum j (fun a b => (2 * (b : ℂ) + 1) • extZero (modeProduct a) ((k : ℤ) + b - 1)) +
    shiftSum j fun x => (2 * (x : ℂ) + 1) • extZero wittenSeries ((k : ℤ) + x - 1)

theorem shiftTerms_sub_mem_below (hm : ∀ a b, wittenSkew a b ∈ below m) (j k : ℕ) :
    shiftTerms j k - shiftTermsSymm j k ∈ below (m + 1) := by
  have e : shiftTerms j k - shiftTermsSymm j k = pairSum j fun a b => (2 * (b : ℂ) + 1) •
      extZero (fun c => (1 / 2 : ℂ) • (hbar * wittenSkew a c)) ((k : ℤ) + b - 1) := by
    rw [shiftTerms, shiftTermsSymm, add_sub_add_right_eq_sub, ← pairSum_mul_left, ← pairSum_add,
      ← pairSum_sub]
    congr 1
    funext a b
    rw [mul_smul_comm, ← smul_add, ← smul_sub]
    congr 1
    rw [extZero, extZero, extZero, extZero]
    split_ifs
    · simp only [modeProduct, wittenSkew, smul_eq_C_mul]
      have h2 : (C (1 / 2 : ℂ) : Series) + C (1 / 2 : ℂ) = 1 := by
        rw [← map_add, add_halves, map_one]
      linear_combination -(hbar * oddDeriv a (wittenSeries ((k : ℤ) + b - 1).toNat)) * h2
    · simp
  rw [e]
  exact pairSum_mem _ fun a b _ => Submodule.smul_mem _ _ (extZero_mem _ fun c _ =>
    Submodule.smul_mem _ _ (mul_mem_below hbar_mem_below (hm a c) (by omega)))

end Step

/-- **The relation of the Virasoro operators**, on a symmetric family of pairs. -/
theorem pairSum_shift_sub (Z : ℕ → ℕ → Series) (hZ : ∀ a b, Z a b = Z b a) {j k n : ℕ}
    (h : k < j) (hn : n + 1 = j + k) :
    pairSum j (fun a b => (2 * (b : ℂ) + 1) • extZero (Z a) ((k : ℤ) + b - 1)) -
        pairSum k (fun a b => (2 * (b : ℂ) + 1) • extZero (Z a) ((j : ℤ) + b - 1)) =
      ((j : ℂ) - k) • pairSum n Z := by
  set f : ℕ → Series := fun a => Z a (n - 2 - a) with hf
  set g : ℕ → ℂ := fun a => 2 * ((j : ℂ) - a) - 3 with hg
  have hr : ∀ a, a < n - 1 → f (n - 2 - a) = f a := fun a ha => by
    simp only [hf]
    rw [show n - 2 - (n - 2 - a) = a by omega, hZ]
  have h1 : pairSum j (fun a b => (2 * (b : ℂ) + 1) • extZero (Z a) ((k : ℤ) + b - 1)) =
      ∑ a ∈ Finset.range (n - 1), if a < j - 1 then g a • f a else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij_ne_zero (fun a _ _ => a) (fun a ha hne => ?_) (fun _ _ _ _ _ _ e => e)
      (fun a ha hne => ?_) (fun a ha hne => ?_)
    · have ha' := Finset.mem_range.1 ha
      have h0 : 0 ≤ (k : ℤ) + ((j - 2 - a : ℕ) : ℤ) - 1 := by
        by_contra hlt
        exact hne (by dsimp only; rw [extZero, if_neg hlt, smul_zero])
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · simp only [Finset.mem_filter, Finset.mem_range] at ha
      refine ⟨a, Finset.mem_range.2 ha.2, ?_, rfl⟩
      dsimp only
      rw [extZero, if_pos (by omega), show ((k : ℤ) + ((j - 2 - a : ℕ) : ℤ) - 1).toNat = n - 2 - a
        by omega, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      convert hne using 2
      push_cast
      ring
    · have ha' := Finset.mem_range.1 ha
      have h0 : 0 ≤ (k : ℤ) + ((j - 2 - a : ℕ) : ℤ) - 1 := by
        by_contra hlt
        exact hne (by dsimp only; rw [extZero, if_neg hlt, smul_zero])
      dsimp only
      rw [extZero, if_pos h0, show ((k : ℤ) + ((j - 2 - a : ℕ) : ℤ) - 1).toNat = n - 2 - a
        by omega, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp only [hg, hf]
      push_cast
      ring_nf
  have h2 : pairSum k (fun a b => (2 * (b : ℂ) + 1) • extZero (Z a) ((j : ℤ) + b - 1)) =
      ∑ a ∈ Finset.range (n - 1), if a < j - 1 then 0 else -(g a) • f a := by
    rw [pairSum, ← Finset.sum_range_reflect (fun a => if a < j - 1 then 0 else -(g a) • f a),
      ← Finset.sum_subset (Finset.range_mono (show k - 1 ≤ n - 1 by omega)) ?_]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [if_neg (show ¬n - 1 - 1 - a < j - 1 by omega), show n - 1 - 1 - a = n - 2 - a by omega,
        hr a (by omega), extZero, if_pos (by omega),
        show ((j : ℤ) + ((k - 2 - a : ℕ) : ℤ) - 1).toNat = n - 2 - a by omega]
      simp only [hg, hf]
      congr 1
      have e : (n : ℂ) + 1 = j + k := by exact_mod_cast hn
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      push_cast
      linear_combination -2 * e
    · intro a ha hne
      have := Finset.mem_range.1 ha
      rw [Finset.mem_range] at hne
      rw [if_pos (show n - 1 - 1 - a < j - 1 by omega)]
  rw [h1, h2, ← Finset.sum_sub_distrib, pairSum, Finset.smul_sum]
  have h3 : ∑ a ∈ Finset.range (n - 1), g a • f a =
      ∑ a ∈ Finset.range (n - 1), g (n - 2 - a) • f a := by
    rw [← Finset.sum_range_reflect (fun a => g a • f a)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.1 ha
    rw [show n - 1 - 1 - a = n - 2 - a by omega, hr a this]
  refine smul_right_injective Series (two_ne_zero (α := ℂ)) ?_
  calc (2 : ℂ) • ∑ a ∈ Finset.range (n - 1),
        ((if a < j - 1 then g a • f a else 0) - if a < j - 1 then 0 else -(g a) • f a)
      = ∑ a ∈ Finset.range (n - 1), (g a • f a + g a • f a) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp [two_smul]
    _ = ∑ a ∈ Finset.range (n - 1), (g a + g (n - 2 - a)) • f a := by
        simp only [add_smul, Finset.sum_add_distrib]
        conv_lhs => arg 2; rw [h3]
    _ = _ := by
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have := Finset.mem_range.1 ha
        rw [smul_smul]
        congr 1
        simp only [hg]
        have e : (n : ℂ) + 1 = j + k := by exact_mod_cast hn
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        linear_combination -2 * e

/-- The same for the sums over the times. -/
theorem shiftSum_shift_sub (Y : ℕ → Series) {j k n : ℕ} (h : k < j) (hn : n + 1 = j + k) :
    shiftSum j (fun x => (2 * (x : ℂ) + 1) • extZero Y ((k : ℤ) + x - 1)) -
        shiftSum k (fun x => (2 * (x : ℂ) + 1) • extZero Y ((j : ℤ) + x - 1)) =
      (2 * ((j : ℂ) - k)) • shiftSum n Y -
        if k = 0 then X (timeVar 0) * extZero Y ((j : ℤ) - 2) else 0 := by
  have hx : (if k = 0 then X (timeVar 0) * extZero Y ((j : ℤ) - 2) else 0) =
      timeSum fun e => if k = 0 ∧ e = 0 then extZero Y ((j : ℤ) - 2) else 0 := by
    split_ifs with hk
    · simp [X_time_mul, hk]
    · simp [hk, timeSum_zero]
  rw [hx, shiftSum, shiftSum, shiftSum, ← timeSum_smul, ← timeSum_sub, ← timeSum_sub]
  congr 1
  funext d
  obtain ⟨x, hxd⟩ : ∃ x : ℕ, (j : ℤ) + d - 1 = x := ⟨((j : ℤ) + d - 1).toNat, by omega⟩
  rw [hxd, extZero_natCast]
  by_cases hd : k = 0 ∧ d = 0
  · obtain ⟨rfl, rfl⟩ := hd
    rw [if_pos ⟨rfl, rfl⟩, extZero_of_neg _ (show ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1 < 0 by simp),
      show ((0 : ℕ) : ℤ) + (x : ℤ) - 1 = (j : ℤ) - 2 by omega,
      show (n : ℤ) + ((0 : ℕ) : ℤ) - 1 = (j : ℤ) - 2 by omega]
    have ex : (x : ℂ) + 1 = j := by
      have : x + 1 = j := by omega
      exact_mod_cast this
    simp only [invOdd, Finset.range_zero, Finset.prod_empty, inv_one, one_smul, smul_zero,
      sub_zero, Nat.cast_zero]
    rw [show 2 * (x : ℂ) + 1 = 2 * (j : ℂ) - 1 by linear_combination 2 * ex, sub_smul, one_smul]
  · obtain ⟨y, hyd⟩ : ∃ y : ℕ, (k : ℤ) + d - 1 = y := ⟨((k : ℤ) + d - 1).toNat, by omega⟩
    rw [if_neg hd, sub_zero, hyd, extZero_natCast,
      show (k : ℤ) + x - 1 = (n : ℤ) + d - 1 by omega,
      show (j : ℤ) + y - 1 = (n : ℤ) + d - 1 by omega, smul_smul, smul_smul, ← sub_smul,
      smul_smul]
    congr 1
    have ex : (x : ℂ) + k = y + j := by
      have : x + k = y + j := by omega
      exact_mod_cast this
    linear_combination 2 * invOdd d * ex

theorem oddDeriv_X_time_zero (b : ℕ) :
    oddDeriv b (X (timeVar 0) : Series) = if b = 0 then 1 else 0 := by
  rw [oddDeriv_apply]
  split_ifs with h
  · subst h
    rw [show dT 0 (X (timeVar 0) : Series) = 1 from pderiv_X_self, Nat.cast_zero, modeNum_zero,
      one_smul]
  · rw [show dT b (X (timeVar 0) : Series) = 0 from pderiv_X_of_ne (by simp [Ne.symm h]),
      smul_zero]

theorem oddDeriv_hbar (b : ℕ) : oddDeriv b hbar = 0 := by
  rw [← mul_one hbar, oddDeriv_hbar_mul, Derivation.map_one_eq_zero, mul_zero]

theorem oddDeriv_wittenBase_of_ne_zero {i b : ℕ} (h : i ≠ 0 ∨ b ≠ 0) :
    oddDeriv b (wittenBase i) = 0 := by
  rw [wittenBase]
  split_ifs with h0 h1
  · rw [Derivation.map_smul, Derivation.leibniz, oddDeriv_X_time_zero,
      if_neg (h.resolve_left (not_not.2 h0))]
    simp
  · rw [Derivation.map_smul, oddDeriv_hbar, smul_zero]
  · exact map_zero _

theorem oddDeriv_wittenBase_zero (b : ℕ) :
    oddDeriv b (wittenBase 0) = if b = 0 then X (timeVar 0) else 0 := by
  rw [wittenBase, if_pos rfl, Derivation.map_smul, Derivation.leibniz, oddDeriv_X_time_zero]
  split_ifs
  · rw [smul_eq_mul, mul_one, ← two_smul ℂ, smul_smul]
    norm_num
  · simp

theorem linearStep_wittenBase_of_ne_zero (j : ℕ) {i : ℕ} (h : i ≠ 0) :
    linearStep j (wittenBase i) = 0 := by
  simp only [linearStep_apply, oddDeriv_wittenBase_of_ne_zero (Or.inl h), map_zero, mul_zero,
    shiftSum_zero]
  simp [pairSum]

/-- The linearised equation at the base of level `0`. -/
theorem linearStep_wittenBase_zero {j : ℕ} (hj : 0 < j) :
    linearStep j (wittenBase 0) = (if j = 2 then (1 / 2 : ℂ) • hbar else 0) +
      X (timeVar 0) * extZero wittenSeries ((j : ℤ) - 2) +
      if j = 1 then X (timeVar 0) * X (timeVar 0) else 0 := by
  rw [linearStep_apply]
  simp only [oddDeriv_wittenBase_zero, apply_ite (oddDeriv _), oddDeriv_X_time_zero, map_zero,
      mul_ite,
    mul_zero]
  congr 1
  · congr 1
    · rw [pairSum]
      rcases eq_or_ne j 2 with rfl | h2
      · simp
      · rw [if_neg h2, Finset.sum_eq_zero fun a ha => ?_, mul_zero, smul_zero]
        have := Finset.mem_range.1 ha
        split_ifs <;> first | rfl | (exfalso; omega)
    · rw [pairSum]
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · rw [show j - 1 = 0 by omega, Finset.range_zero, Finset.sum_empty,
          extZero_of_neg _ (by omega), mul_zero]
      · rw [Finset.sum_eq_single (j - 2) (fun a ha hne => if_neg (by
            have := Finset.mem_range.1 ha
            omega)) (fun hh => absurd (Finset.mem_range.2 (by omega)) hh),
          if_pos (by omega), show (j : ℤ) - 2 = ((j - 2 : ℕ) : ℤ) by omega, extZero_natCast,
          mul_comm]
  · rw [shiftSum]
    rcases eq_or_ne j 1 with rfl | h1
    · rw [if_pos rfl, X_time_mul]
      congr 1
      funext d
      rw [show ((1 : ℕ) : ℤ) + d - 1 = (d : ℤ) by simp, extZero_natCast]
      split_ifs with hd <;> simp [hd, invOdd]
    · rw [if_neg h1]
      refine (congrArg timeSum (funext fun d => ?_)).trans timeSum_zero
      rw [extZero, if_pos (by omega), if_neg (by omega), smul_zero]

/-- One step of the induction, for `k < j`. -/
theorem wittenSkew_mem_below_succ {m : ℕ} (hm : ∀ a b, wittenSkew a b ∈ below m) {j k : ℕ}
    (h : k < j) : wittenSkew k j ∈ below (m + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = j + k := ⟨j + k - 1, by omega⟩
  have h1 := oddDeriv_wittenSeries_sub_mem_below hm j k
  have h2 := oddDeriv_wittenSeries_sub_mem_below hm k j
  have h3 := symTerms_sub_mem_below hm j k
  have h4 := sub_mem (shiftTerms_sub_mem_below hm j k) (shiftTerms_sub_mem_below hm k j)
  have hU : wittenSeries n = (1 / 2 : ℂ) • pairSum n modeProduct + shiftSum n wittenSeries +
      wittenBase n := by
    conv_lhs => rw [← wittenStep_wittenSeries n]
    rw [wittenStep]
    rw [show modeProduct = fun a b =>
      (1 / 2 : ℂ) • (hbar * (oddDeriv a (wittenSeries b) + oddDeriv b (wittenSeries a))) +
          wittenSeries a * wittenSeries b from rfl]
    simp only [pairSum_add, pairSum_smul, pairSum_mul_left,
      pairSum_swap n fun a b => oddDeriv a (wittenSeries b)]
    simp only [smul_eq_C_mul]
    have h2 : (C (1 / 2 : ℂ) : Series) + C (1 / 2 : ℂ) = 1 := by
      rw [← map_add, add_halves, map_one]
    linear_combination -(C (1 / 2 : ℂ) *
        (hbar * pairSum n fun a b => oddDeriv a (wittenSeries b))) * h2
  have key : (linearStep j (wittenSeries k) +
      (2 * (k : ℂ) + 1) • extZero wittenSeries ((j : ℤ) + k - 1) +
        oddDeriv k (wittenBase j)) -
      (linearStep k (wittenSeries j) + (2 * (j : ℂ) + 1) • extZero wittenSeries ((k : ℤ) + j - 1) +
        oddDeriv j (wittenBase k)) =
      (symTerms j k - symTerms k j) +
        ((shiftTerms j k - shiftTermsSymm j k) - (shiftTerms k j - shiftTermsSymm k j)) := by
    rw [linearStep_wittenSeries, linearStep_wittenSeries,
      linearStep_wittenBase_of_ne_zero k (show j ≠ 0 by omega),
      oddDeriv_wittenBase_of_ne_zero (Or.inl (show j ≠ 0 by omega)),
      oddDeriv_wittenBase_of_ne_zero (Or.inr (show j ≠ 0 by omega)),
      show (k : ℤ) + j - 1 = (n : ℤ) by omega, show (j : ℤ) + k - 1 = (n : ℤ) by omega,
      extZero_natCast]
    have hp := pairSum_shift_sub modeProduct modeProduct_comm h hn
    have hs := shiftSum_shift_sub wittenSeries h hn
    have hb : linearStep j (wittenBase k) =
        (if k = 0 then X (timeVar 0) * extZero wittenSeries ((j : ℤ) - 2) else 0) +
          (2 * ((j : ℂ) - k)) • wittenBase n := by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [linearStep_wittenBase_zero h, if_pos rfl, Nat.cast_zero, sub_zero, wittenBase]
        rcases (show j = 1 ∨ j = 2 ∨ 2 < j by omega) with rfl | rfl | hj
        · rw [if_neg (by omega), if_pos rfl, if_pos (by omega), zero_add, smul_smul]
          norm_num
        · rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero,
            smul_smul, add_comm]
          norm_num
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            smul_zero, zero_add]
      · rw [linearStep_wittenBase_of_ne_zero j hk, if_neg hk, wittenBase, if_neg (by omega),
          if_neg (by omega), smul_zero, add_zero]
    rw [shiftTermsSymm, shiftTermsSymm, hb]
    conv_lhs => rw [hU]
    simp only [smul_eq_C_mul] at hp hs ⊢
    simp only [map_mul, map_add, map_sub, map_ofNat, map_one] at hp hs ⊢
    have h2 : (C (1 / 2 : ℂ) : Series) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    linear_combination hp + hs -
      (C (j : ℂ) - C (k : ℂ)) * pairSum n modeProduct * h2
  have h5 := add_mem h3 h4
  rw [← key] at h5
  have h6 := add_mem (sub_mem h1 h2) h5
  rwa [show ∀ x y p q : Series, x - p - (y - q) + (p - q) = x - y from fun x y p q => by ring]
    at h6

/-- **The family is that of the derivatives of one series.** -/
theorem oddDeriv_wittenSeries_comm (a b : ℕ) : oddDeriv a (wittenSeries b) =
    oddDeriv b (wittenSeries a) := by
  suffices h : ∀ m a b, wittenSkew a b ∈ below m from
    sub_eq_zero.1 (eq_zero_of_mem_below fun m => h m a b)
  intro m
  induction m with
  | zero => exact fun _ _ => mem_below_zero _
  | succ m ih =>
    intro a b
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · exact wittenSkew_mem_below_succ ih h
    · rw [wittenSkew, sub_self]
      exact zero_mem _
    · rw [wittenSkew, ← neg_sub, Submodule.neg_mem_iff]
      exact wittenSkew_mem_below_succ ih h

end TopologicalRecursion.Local
