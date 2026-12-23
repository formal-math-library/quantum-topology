/-
The transport matrix of the n-triangulated triangle is a quantum matrix.
-/
import Canon.Lemmas.QuantumMatrix.CommutingProduct
import Canon.Lemmas.QuantumTrace.SLn.TriangleForm
import Canon.Lemmas.Skein.QuantumTorus

/-!
# The transport matrices of the triangle

Number the `2 n` small boundary segments of the left and bottom sides of the `n`-triangulated
triangle counterclockwise from the top, and the `n` segments of the right side from the top.  On
the line `M` (the small vertices `(i, j, k)` with `i + j = M`) a path is in a position
`c < 2 n - M`; the points of the line on its left are the first `min (M + 1) (c + M + 1 - n)`.
A step from the line `m` to the line `m + 1` keeps the position or lowers it by one.

`SLnTriangle.transport n x I j` is the sum over the paths from `I` to `j` of the values of `x`
at their exponents.  If `x` multiplies like the monomials of a quantum torus of the form of the
triangle on exponents vanishing at the corners, the rows `I < n` and the rows `n ≤ I` form
quantum matrices, and the two blocks satisfy the braided relations: this is the theorem of
Chekhov and Shapiro for the corner arcs of a triangle.  The proof writes the matrix, over the
auxiliary torus `SLnTriangle.chipForm`, as a product of staircase matrices, one for each strip.
-/

open Finset

namespace SLnTriangle

/-- The number of points of the line `M` on the left of the position `c`. -/
def lineState (n M c : ℕ) : ℕ := min (M + 1) (c + M + 1 - n)

/-- The steps from the position `c` on the line `m` to the position `c'` on the line `m + 1`. -/
def IsStep (n m c c' : ℕ) : Prop :=
  (c' = c ∧ c < n) ∨ (c' + 1 = c ∧ n ≤ c + m ∧ c + m < 2 * n)

instance (n m c c' : ℕ) : Decidable (IsStep n m c c') := by
  unfold IsStep
  infer_instance

/-- The paths from `I` to the position `c` on the line `M`, as sequences of positions. -/
def paths (n : ℕ) : ℕ → ℕ → ℕ → List (ℕ → ℕ)
  | 0, I, c => if c = I then [fun _ => I] else []
  | M + 1, I, c =>
    ((if IsStep n M c c then paths n M I c else []) ++
      (if IsStep n M (c + 1) c then paths n M I (c + 1) else [])).map
        fun p => Function.update p (M + 1) c

/-- The exponents on the chips, on the small vertices and the degree. -/
abbrev Exponent : Type := (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) × ℤ

/-- The pairing of the chips of the strip `m`: consecutive chips pair to `1`. -/
def chipPairing (m : ℕ) (a b : ℕ → ℤ) : ℤ :=
  ∑ t ∈ range (2 * m + 1), (a t * b (t + 1) - a (t + 1) * b t)

/-- The form of the auxiliary torus: the sum of the pairings of the chips. -/
def chipForm (n : ℕ) : Exponent →+ Exponent →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk' (fun b => ∑ m ∈ range n, chipPairing m (a.1 m) (b.1 m))
      (fun b b' => by
        simp only [chipPairing, Prod.fst_add, Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun m _ => sum_congr rfl fun t _ => by ring))
    (fun a a' => by
      ext b
      simp only [chipPairing, Prod.fst_add, Pi.add_apply, AddMonoidHom.mk'_apply,
        AddMonoidHom.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => sum_congr rfl fun t _ => by ring)

/-- The form of the chips is the sum of the pairings. -/
theorem chipForm_apply (n : ℕ) (a b : Exponent) :
    chipForm n a b = ∑ m ∈ range n, chipPairing m (a.1 m) (b.1 m) := rfl

/-- The chips of the step from `c` to `c'` in the strip `m`. -/
def chipVec (n m c c' : ℕ) (m' t : ℕ) : ℤ :=
  if m' = m ∧ t + 1 = lineState n m c + lineState n (m + 1) c' ∧
      1 ≤ lineState n (m + 1) c' ∧ lineState n (m + 1) c' ≤ m + 1 then 1 else 0

/-- The points of the line `M` left of the position `c`. -/
def rowVec (n M c : ℕ) (M' j : ℕ) : ℤ := if M' = M ∧ j < lineState n M c then 1 else 0

/-- The weight of a step. -/
def stepVec (n m c c' : ℕ) : Exponent := (chipVec n m c c', rowVec n (m + 1) c', 0)

/-- The weight of the start of a path. -/
def startVec (n I : ℕ) : Exponent := (0, rowVec n 0 I, 1)

/-- The weight of the first `M` steps of a path. -/
def pathWeight (n : ℕ) : ℕ → (ℕ → ℕ) → Exponent
  | 0, p => startVec n (p 0)
  | M + 1, p => pathWeight n M p + stepVec n M (p M) (p (M + 1))

/-- The exponent on the small vertices of a weight. -/
def pathExponent (n : ℕ) : Exponent →+ (ℕ → ℕ → ℤ) :=
  AddMonoidHom.mk'
    (fun a M j => n * a.2.1 M j + a.2.1 0 0 * ((M : ℤ) - n) + a.2.2 * ((j : ℤ) - M))
    (fun a b => by
      ext M j
      simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
      ring)

/-- An exponent vanishes at the three corners of the triangle. -/
def VanishesAtCorners (n : ℕ) (a : ℕ → ℕ → ℤ) : Prop := a 0 0 = 0 ∧ a n 0 = 0 ∧ a n n = 0

/-- The transport matrix: the sum of the values of `x` at the exponents of the paths. -/
def transport {B : Type*} [AddCommMonoid B] (n : ℕ) (x : (ℕ → ℕ → ℤ) → B) (I j : ℕ) : B :=
  ((paths n n I j).map fun p => x (pathExponent n (pathWeight n n p))).sum

/-! ### Weights of paths -/

/-- The weight up to a line ignores later points. -/
theorem pathWeight_update (n c : ℕ) : ∀ (M : ℕ) (p : ℕ → ℕ) (N : ℕ), M < N →
    pathWeight n M (Function.update p N c) = pathWeight n M p
  | 0, p, N, h => by simp [pathWeight, Function.update_of_ne (by omega : 0 ≠ N)]
  | M + 1, p, N, h => by
    simp [pathWeight, pathWeight_update n c M p N (by omega),
      Function.update_of_ne (by omega : M ≠ N), Function.update_of_ne (by omega : M + 1 ≠ N)]

/-- The sequences of positions that are paths from `I` to `c` on the line `M`. -/
theorem eq_and_isStep_of_mem_paths (n : ℕ) : ∀ (M I c : ℕ) (p : ℕ → ℕ), p ∈ paths n M I c →
    p 0 = I ∧ p M = c ∧ ∀ m, m < M → IsStep n m (p m) (p (m + 1))
  | 0, I, c, p, hp => by
    by_cases h : c = I
    · simp only [paths, h, if_true, List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, h.symm, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    · simp [paths, h] at hp
  | M + 1, I, c, p, hp => by
    simp only [paths, List.mem_map, List.mem_append] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    obtain ⟨d, hd, hstep⟩ : ∃ d, p₀ ∈ paths n M I d ∧ IsStep n M d c := by
      rcases hp₀ with h | h
      · split_ifs at h with hs
        · exact ⟨c, h, hs⟩
        · simp at h
      · split_ifs at h with hs
        · exact ⟨c + 1, h, hs⟩
        · simp at h
    obtain ⟨h0, hM, hsteps⟩ := eq_and_isStep_of_mem_paths n M I d p₀ hd
    refine ⟨by rw [Function.update_of_ne (by omega), h0], Function.update_self .., fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hsteps m h
    · rw [Function.update_of_ne (by omega), Function.update_self, hM]
      exact hstep

/-- The chips of a path in the strip `m`. -/
theorem fst_pathWeight (n : ℕ) (p : ℕ → ℕ) : ∀ M m t, (pathWeight n M p).1 m t =
    if m < M then chipVec n m (p m) (p (m + 1)) m t else 0
  | 0, m, t => by simp [pathWeight, startVec]
  | M + 1, m, t => by
    simp only [pathWeight, stepVec, Prod.fst_add, Pi.add_apply, fst_pathWeight n p M m t]
    rcases lt_trichotomy m M with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, chipVec, h.ne]
    · simp
    · simp [h.not_gt, (show ¬ m < M + 1 by omega), chipVec, h.ne']

/-- The degree of a path is `1`. -/
theorem degree_pathWeight (n : ℕ) (p : ℕ → ℕ) : ∀ M, (pathWeight n M p).2.2 = 1
  | 0 => rfl
  | M + 1 => by simp [pathWeight, stepVec, degree_pathWeight n p M]

/-- The points of each line left of a path. -/
theorem rows_pathWeight (n : ℕ) (p : ℕ → ℕ) : ∀ M M' j, (pathWeight n M p).2.1 M' j =
    if M' ≤ M ∧ j < lineState n M' (p M') then 1 else 0
  | 0, M', j => by
    by_cases h : M' = 0
    · subst h
      simp [pathWeight, startVec, rowVec]
    · simp [pathWeight, startVec, rowVec, h]
  | M + 1, M', j => by
    simp only [pathWeight, stepVec, Prod.snd_add, Prod.fst_add, Pi.add_apply,
      rows_pathWeight n p M M' j, rowVec]
    by_cases h : M' = M + 1
    · subst h
      simp
    · by_cases h' : M' ≤ M
      · simp [h', h, Nat.le_succ_of_le h']
      · simp [h', h, (show ¬ M' ≤ M + 1 by omega)]

/-- The prefix counts of a path satisfy `SLnTriangle.IsPath`. -/
theorem isPath_lineState {n : ℕ} {p : ℕ → ℕ} (hend : p n < n)
    (hsteps : ∀ m, m < n → IsStep n m (p m) (p (m + 1))) :
    IsPath n fun M => lineState n M (p M) := by
  refine ⟨by simp [lineState], fun M hM => ?_, ?_, ?_⟩
  · rcases hsteps M hM with ⟨h, _⟩ | ⟨h, _, _⟩ <;> simp only [lineState] <;> omega
  · simp only [lineState]
    omega
  · simp only [lineState]
    omega

/-- The pairing of two chips. -/
theorem chipPairing_single (m A B : ℕ) (hA : A ≤ 2 * m + 2) (hB : B ≤ 2 * m + 2) :
    chipPairing m (fun t => if t + 1 = A then 1 else 0) (fun t => if t + 1 = B then 1 else 0) =
      (if 1 ≤ A ∧ B = A + 1 then 1 else 0) - (if 1 ≤ B ∧ A = B + 1 then 1 else 0) := by
  have h : ∀ C : ℕ, C ≤ 2 * m + 2 → ∀ D : ℕ, D ≤ 2 * m + 2 →
      ∑ t ∈ range (2 * m + 1),
          (if t + 1 = C then (1 : ℤ) else 0) * (if t + 1 + 1 = D then 1 else 0) =
        if 1 ≤ C ∧ D = C + 1 then 1 else 0 := by
    intro C hC D hD
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · simp [h0]
    · rw [sum_eq_single (C - 1)]
      · split_ifs <;> omega
      · intro t _ ht
        rw [if_neg (by omega), zero_mul]
      · intro ht
        rw [mem_range] at ht
        split_ifs <;> omega
  rw [chipPairing, sum_sub_distrib, h A hA B hB]
  simp only [mul_comm (ite (_ + 1 + 1 = A) (1 : ℤ) 0)]
  rw [h B hB A hA]

/-- The crossing numbers of two paths are their pairings in the auxiliary torus. -/
theorem chipForm_pathWeight (n : ℕ) (p p' : ℕ → ℕ) :
    chipForm n (pathWeight n n p) (pathWeight n n p') =
      ∑ m ∈ range n,
        crossing (fun M => lineState n M (p M)) (fun M => lineState n M (p' M)) m := by
  rw [chipForm_apply]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have e : ∀ r : ℕ → ℕ, (pathWeight n n r).1 m = fun t =>
      if t + 1 = (if 1 ≤ lineState n (m + 1) (r (m + 1)) ∧
          lineState n (m + 1) (r (m + 1)) ≤ m + 1 then
          lineState n m (r m) + lineState n (m + 1) (r (m + 1)) else 0) then 1 else 0 := by
    intro r
    funext t
    rw [fst_pathWeight, if_pos hm, chipVec]
    by_cases hr : 1 ≤ lineState n (m + 1) (r (m + 1)) ∧ lineState n (m + 1) (r (m + 1)) ≤ m + 1
    · simp [hr]
    · simp [hr]
  have hl : ∀ M c, lineState n M c ≤ M + 1 := fun M c => Nat.min_le_left _ _
  have := hl m (p m)
  have := hl m (p' m)
  rw [e p, e p', chipPairing_single]
  · have := hl (m + 1) (p (m + 1))
    have := hl (m + 1) (p' (m + 1))
    simp only [crossing]
    split_ifs <;> first | omega | tauto
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- The exponent of a path is `SLnTriangle.pathVec` of its prefix counts. -/
theorem pathExponent_pathWeight {n : ℕ} (p : ℕ → ℕ) {M : ℕ} (hM : M ≤ n) (j : ℕ) :
    pathExponent n (pathWeight n n p) M j =
      pathVec n (fun M => lineState n M (p M)) M j := by
  simp only [pathExponent, AddMonoidHom.mk'_apply, rows_pathWeight, degree_pathWeight, pathVec,
    prefixVec, hM, Nat.zero_le, true_and]
  have h0 : lineState n 0 (p 0) ≤ 1 := by simp [lineState]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h0 with h | h <;> simp [h] <;> ring

/-- The form depends on the values on the triangle only. -/
theorem form_congr {n : ℕ} {f f' g g' : ℕ → ℕ → ℤ} (hf : ∀ M, M ≤ n → f M = f' M)
    (hg : ∀ M, M ≤ n → g M = g' M) : form n f g = form n f' g' := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun j _ => ?_
  rw [mem_range] at hm
  rw [hf m (by omega), hf (m + 1) (by omega), hg m (by omega), hg (m + 1) (by omega)]

/-- The exponent of a path vanishes at the corners. -/
theorem vanishesAtCorners_pathExponent {n : ℕ} (hn : 0 < n) {p : ℕ → ℕ} (hend : p n < n)
    (hsteps : ∀ m, m < n → IsStep n m (p m) (p (m + 1))) :
    VanishesAtCorners n (pathExponent n (pathWeight n n p)) := by
  obtain ⟨h0, -, h1, h2⟩ := isPath_lineState hend hsteps
  beta_reduce at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> rw [pathExponent_pathWeight p (by omega)] <;>
    simp only [pathVec, prefixVec]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h0 with h | h <;> simp [h]
  · simp [show 0 < lineState n n (p n) by omega]
  · simp [show ¬ n < lineState n n (p n) by omega]

/-! ### The auxiliary torus -/

section Aux

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] (u : Rˣ) (n : ℕ)

/-- The staircase matrix of the strip `m`. -/
noncomputable def stepMatrix (m : ℕ) (c c' : Fin (2 * n)) :
    Skein.QuantumTorus R u (chipForm n) :=
  if IsStep n m c c' then e u (chipForm n) (stepVec n m c c') else 0

/-- The product of the first `M` staircase matrices. -/
noncomputable def partialTransport : ℕ → Fin (2 * n) → Fin (2 * n) →
    Skein.QuantumTorus R u (chipForm n)
  | 0, I, c => if I = c then e u (chipForm n) (startVec n I) else 0
  | M + 1, I, c => ∑ d, partialTransport M I d * stepMatrix u n M d c

/-- The form on two steps lives on a common line. -/
theorem chipForm_stepVec (m m' a a' b b' : ℕ) :
    chipForm n (stepVec n m a a') (stepVec n m' b b') =
      if m = m' ∧ m < n then chipPairing m (chipVec n m a a' m) (chipVec n m b b' m) else 0 := by
  rw [chipForm_apply]
  by_cases h : m = m'
  · subst h
    by_cases hm : m < n
    · rw [if_pos ⟨rfl, hm⟩, sum_eq_single m]
      · rfl
      · intro k _ hk
        simp [chipPairing, stepVec, chipVec, hk]
      · intro hk
        exact absurd (mem_range.2 hm) hk
    · rw [if_neg (by omega)]
      refine sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk
      simp [chipPairing, stepVec, chipVec, (show k ≠ m by omega)]
  · rw [if_neg (fun h' => h h'.1)]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k = m
    · subst hk
      simp [chipPairing, stepVec, chipVec, h]
    · simp [chipPairing, stepVec, chipVec, hk]

/-- The form is antisymmetric. -/
theorem chipForm_swap (a b : Exponent) : chipForm n b a = -chipForm n a b := by
  simp only [chipForm_apply, chipPairing, ← sum_neg_distrib]
  exact sum_congr rfl fun m _ => sum_congr rfl fun t _ => by ring

/-- Monomials with zero pairing commute. -/
theorem commute_e_of_form_eq_zero {a b : Exponent} (h : chipForm n a b = 0) :
    Commute (e (R := R) u (chipForm n) a) (e u (chipForm n) b) := by
  rw [Commute, SemiconjBy, e_mul_e, e_mul_e, chipForm_swap n a b, h, neg_zero, add_comm]

/-- Monomials pairing to `1` commute up to the square of the parameter. -/
theorem e_mul_e_of_form_eq_one {a b : Exponent} (h : chipForm n a b = 1) :
    e (R := R) u (chipForm n) b * e u (chipForm n) a =
      ((u ^ 2)⁻¹ : Rˣ) • (e u (chipForm n) a * e u (chipForm n) b) := by
  rw [e_mul_e, e_mul_e, chipForm_swap n a b, h, Units.smul_def, smul_smul, add_comm b a,
    ← Units.val_mul]
  congr 2
  group

/-- A step matrix is a quantum matrix. -/
theorem isQMatrix_stepMatrix {m : ℕ} (hm : m < n) :
    QuantumGroup.IsQMatrix (u ^ 2)⁻¹ (stepMatrix (R := R) u n m) := by
  have pairing : ∀ a a' b b' : ℕ, IsStep n m a a' → IsStep n m b b' →
      chipForm n (stepVec n m a a') (stepVec n m b b') =
        (if (1 ≤ lineState n (m + 1) a' ∧ lineState n (m + 1) a' ≤ m + 1 ∧
            1 ≤ lineState n (m + 1) b' ∧ lineState n (m + 1) b' ≤ m + 1) ∧
            lineState n m b + lineState n (m + 1) b' =
              lineState n m a + lineState n (m + 1) a' + 1 then 1 else 0) -
        (if (1 ≤ lineState n (m + 1) a' ∧ lineState n (m + 1) a' ≤ m + 1 ∧
            1 ≤ lineState n (m + 1) b' ∧ lineState n (m + 1) b' ≤ m + 1) ∧
            lineState n m a + lineState n (m + 1) a' =
              lineState n m b + lineState n (m + 1) b' + 1 then 1 else 0) := by
    intro a a' b b' ha hb
    have hl : ∀ M c, lineState n M c ≤ M + 1 := fun M c => Nat.min_le_left _ _
    have := hl m a
    have := hl m b
    have := hl (m + 1) a'
    have := hl (m + 1) b'
    have e : ∀ x x', chipVec n m x x' m = fun t =>
        if t + 1 = (if 1 ≤ lineState n (m + 1) x' ∧ lineState n (m + 1) x' ≤ m + 1 then
          lineState n m x + lineState n (m + 1) x' else 0) then 1 else 0 := by
      intro x x'
      funext t
      unfold chipVec
      by_cases hx : 1 ≤ lineState n (m + 1) x' ∧ lineState n (m + 1) x' ≤ m + 1 <;> simp [hx]
    rw [chipForm_stepVec, if_pos ⟨rfl, hm⟩, e, e, chipPairing_single]
    · split_ifs <;> first | omega | tauto
    · split_ifs <;> omega
    · split_ifs <;> omega
  refine QuantumGroup.isQMatrix_of_staircase ?_ ?_ ?_ ?_
  · intro i k h1 h2
    exact if_neg (by rintro (⟨h, -⟩ | ⟨h, -, -⟩) <;> omega)
  · intro i k hik
    by_cases h : IsStep n m i i ∧ IsStep n m i k
    · rw [stepMatrix, if_pos h.1, stepMatrix, if_pos h.2,
        e_mul_e_of_form_eq_one u n (a := stepVec n m i k) (b := stepVec n m i i), Units.smul_def]
      rw [pairing _ _ _ _ h.2 h.1]
      unfold IsStep at h
      unfold lineState
      split_ifs <;> omega
    · rcases not_and_or.1 h with h' | h' <;> simp [stepMatrix, h']
  · intro i k hik
    by_cases h : IsStep n m i k ∧ IsStep n m k k
    · rw [stepMatrix, if_pos h.1, stepMatrix, if_pos h.2,
        e_mul_e_of_form_eq_one u n (a := stepVec n m k k) (b := stepVec n m i k), Units.smul_def]
      rw [pairing _ _ _ _ h.2 h.1]
      unfold IsStep at h
      unfold lineState
      split_ifs <;> omega
    · rcases not_and_or.1 h with h' | h' <;> simp [stepMatrix, h']
  · intro i j k l hij hkl
    by_cases h : IsStep n m i k ∧ IsStep n m j l
    · rw [stepMatrix, if_pos h.1, stepMatrix, if_pos h.2]
      refine commute_e_of_form_eq_zero u n ?_
      rw [pairing _ _ _ _ h.1 h.2]
      unfold IsStep at h
      have hij' : (i : ℕ) < j := hij
      have hkl' : (k : ℕ) < l := hkl
      unfold lineState
      split_ifs <;> omega
    · rcases not_and_or.1 h with h' | h' <;> simp [stepMatrix, h']

/-- Every entry of a partial product is a sum of monomials of the earlier strips. -/
theorem partialTransport_eq_sum : ∀ (M : ℕ), M ≤ n → ∀ I c : Fin (2 * n),
    partialTransport (R := R) u n M I c =
      ((paths n M I c).map fun p => e u (chipForm n) (pathWeight n M p)).sum
  | 0, _, I, c => by
    by_cases h : I = c
    · subst h
      simp [partialTransport, paths, pathWeight]
    · simp [partialTransport, paths, h, Fin.val_ne_of_ne (Ne.symm h)]
  | M + 1, hM, I, c => by
    have key : ∀ (d : Fin (2 * n)), IsStep n M d c →
        ((paths n M I d).map fun p => e (R := R) u (chipForm n) (pathWeight n M p)).sum *
            e u (chipForm n) (stepVec n M d c) =
          (((paths n M I d).map fun p => Function.update p (M + 1) (c : ℕ)).map
            fun p => e u (chipForm n) (pathWeight n (M + 1) p)).sum := by
      intro d hd
      rw [← List.sum_map_mul_right, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      obtain ⟨-, hpM, -⟩ := eq_and_isStep_of_mem_paths n M I d p hp
      simp only [Function.comp_apply, pathWeight, pathWeight_update n c M p (M + 1) (by omega),
        Function.update_self, Function.update_of_ne (by omega : M ≠ M + 1), hpM]
      rw [e_mul_e]
      have h0 : chipForm n (pathWeight n M p) (stepVec n M d c) = 0 := by
        rw [chipForm_apply]
        refine sum_eq_zero fun k _ => ?_
        by_cases hk : k < M
        · simp [chipPairing, stepVec, chipVec, hk.ne]
        · simp [chipPairing, fst_pathWeight, hk]
      simp [h0]
    simp only [partialTransport, partialTransport_eq_sum M (by omega), paths, stepMatrix,
      List.map_append, List.sum_append]
    have hzero : ∀ d : Fin (2 * n), d ≠ c → (d : ℕ) ≠ c + 1 → ¬ IsStep n M d c := by
      rintro d h1 h2 (⟨h, -⟩ | ⟨h, -, -⟩)
      · exact h1 (Fin.ext h.symm)
      · exact h2 h.symm
    by_cases hc : (c : ℕ) + 1 < 2 * n
    · rw [Fintype.sum_eq_add c ⟨c + 1, hc⟩ (fun h => by simp [Fin.ext_iff] at h)]
      · congr 1 <;> split_ifs with hs
        · exact key c hs
        · simp
        · exact key ⟨c + 1, hc⟩ hs
        · simp
      · rintro d ⟨h1, h2⟩
        rw [if_neg (hzero d h1 (fun h => h2 (Fin.ext h))), mul_zero]
    · rw [Fintype.sum_eq_single c]
      · have hs' : ¬ IsStep n M ((c : ℕ) + 1) c := by
          rintro (⟨h, -⟩ | ⟨-, -, h⟩) <;> omega
        simp only [if_neg hs', List.map_nil, List.sum_nil, add_zero]
        split_ifs with hs
        · exact key c hs
        · simp
      · intro d h1
        rw [if_neg (hzero d h1 (by omega)), mul_zero]

/-- Partial transports are quantum matrices. -/
theorem isQMatrix_partialTransport : ∀ (M : ℕ), M ≤ n →
    QuantumGroup.IsQMatrix (u ^ 2)⁻¹ (partialTransport (R := R) u n M)
  | 0, _ => by
    refine QuantumGroup.isQMatrix_diagonal (R := R) _
      (fun I : Fin (2 * n) => e u (chipForm n) (startVec n I)) fun i j => ?_
    exact commute_e_of_form_eq_zero u n (by simp [chipForm_apply, chipPairing, startVec])
  | M + 1, hM => by
    refine (isQMatrix_partialTransport M (by omega)).mul_of_commute
      (isQMatrix_stepMatrix u n (by omega)) fun i j k l => ?_
    rw [partialTransport_eq_sum u n M (by omega), stepMatrix]
    split_ifs
    · refine Commute.list_sum_left _ _ fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨p, -, rfl⟩ := hx
      refine commute_e_of_form_eq_zero u n ?_
      rw [chipForm_apply]
      refine sum_eq_zero fun r _ => ?_
      by_cases hr : r < M
      · simp [chipPairing, stepVec, chipVec, hr.ne]
      · simp [chipPairing, fst_pathWeight, hr]
    · exact Commute.zero_right _

end Aux

/-! ### The transport matrix -/

section Transport

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- The bottom block. -/
def sideOf (n I : ℕ) : ℤ := if n ≤ I then 1 else 0

/-- The values of two entries of the transport matrix multiply as the entries of the auxiliary
product, twisted by the sides on which the two rows lie. -/
theorem transport_mul_transport {n : ℕ} (hn : 0 < n) (ω : Rˣ) (x : (ℕ → ℕ → ℤ) → B)
    (hx : ∀ a b, VanishesAtCorners n a → VanishesAtCorners n b →
      x a * x b = ((ω ^ form n a b : Rˣ) : R) • x (a + b))
    (I K : Fin (2 * n)) (j l : Fin (2 * n)) (hj : (j : ℕ) < n) (hl : (l : ℕ) < n) :
    transport n x I j * transport n x K l =
      ((ω ^ ((n : ℤ) * (sideOf n I - sideOf n K)) : Rˣ) : R) •
        (basis (ω ^ n ^ 2) (chipForm n)).constr R (fun a => x (pathExponent n a))
          (partialTransport (ω ^ n ^ 2) n n I j * partialTransport (ω ^ n ^ 2) n n K l) := by
  rw [partialTransport_eq_sum _ n n le_rfl, partialTransport_eq_sum _ n n le_rfl]
  simp only [transport, ← List.sum_map_mul_right, map_list_sum, List.smul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_apply, ← List.sum_map_mul_left, map_list_sum, List.smul_sum,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p' hp' => ?_)
  obtain ⟨hp0, hpn, hps⟩ := eq_and_isStep_of_mem_paths n n I j p hp
  obtain ⟨hp0', hpn', hps'⟩ := eq_and_isStep_of_mem_paths n n K l p' hp'
  simp only [Function.comp_apply]
  rw [e_mul_e, map_smul, ← basis_apply, Module.Basis.constr_basis, map_add,
    hx _ _ (vanishesAtCorners_pathExponent hn (by omega) hps)
      (vanishesAtCorners_pathExponent hn (by omega) hps'),
    form_congr (f' := pathVec n fun M => lineState n M (p M))
      (g' := pathVec n fun M => lineState n M (p' M))
      (fun M hM => funext (pathExponent_pathWeight p hM))
      (fun M hM => funext (pathExponent_pathWeight p' hM)),
    form_pathVec hn (isPath_lineState (by omega) hps) (isPath_lineState (by omega) hps'),
    chipForm_pathWeight n p p', smul_smul, ← Units.val_mul]
  congr 2
  have hside : ∀ J : Fin (2 * n), (lineState n 0 J : ℤ) = sideOf n J := fun J => by
    simp only [lineState, sideOf]
    split_ifs <;> omega
  rw [hp0, hp0', hside, hside, ← zpow_natCast ω (n ^ 2), ← zpow_mul, ← zpow_add]
  push_cast
  ring_nf

/-- **The relations of the transport matrix**: in a row, in a column, and in the two diagonals
of a `2 × 2` minor, twisted by `ω ^ (2 n)` when the two rows lie on different sides. -/
theorem transport_relations {n : ℕ} (hn : 0 < n) (ω : Rˣ) (x : (ℕ → ℕ → ℤ) → B)
    (hx : ∀ a b, VanishesAtCorners n a → VanishesAtCorners n b →
      x a * x b = ((ω ^ form n a b : Rˣ) : R) • x (a + b))
    {I K j l : ℕ} (hIK : I < K) (hK : K < 2 * n) (hjl : j < l) (hl : l < n) :
    transport n x I j * transport n x I l =
        ((ω ^ (2 * n ^ 2) : Rˣ) : R) • (transport n x I l * transport n x I j) ∧
      transport n x K j * transport n x K l =
        ((ω ^ (2 * n ^ 2) : Rˣ) : R) • (transport n x K l * transport n x K j) ∧
      transport n x I j * transport n x K j =
        ((ω ^ ((2 * n ^ 2 : ℕ) + 2 * n * (sideOf n I - sideOf n K)) : Rˣ) : R) •
          (transport n x K j * transport n x I j) ∧
      transport n x I l * transport n x K l =
        ((ω ^ ((2 * n ^ 2 : ℕ) + 2 * n * (sideOf n I - sideOf n K)) : Rˣ) : R) •
          (transport n x K l * transport n x I l) ∧
      transport n x I l * transport n x K j =
        ((ω ^ (2 * n * (sideOf n I - sideOf n K)) : Rˣ) : R) •
          (transport n x K j * transport n x I l) ∧
      transport n x I j * transport n x K l =
        ((ω ^ (2 * n * (sideOf n I - sideOf n K)) : Rˣ) : R) •
            (transport n x K l * transport n x I j) +
          (((ω ^ (2 * n ^ 2) : Rˣ) : R) - ((ω ^ (2 * n ^ 2))⁻¹ : Rˣ)) •
            (transport n x I l * transport n x K j) := by
  have h := isQMatrix_partialTransport (R := R) (ω ^ n ^ 2) n n le_rfl
  have hq : ((ω ^ n ^ 2) ^ 2)⁻¹ = (ω ^ (2 * n ^ 2))⁻¹ := by rw [← pow_mul, mul_comm]
  rw [hq] at h
  have m := fun (P Q : Fin (2 * n)) (s t : Fin (2 * n)) (hs : (s : ℕ) < n) (ht : (t : ℕ) < n) =>
    transport_mul_transport hn ω x hx P Q s t hs ht
  let I' : Fin (2 * n) := ⟨I, by omega⟩
  let K' : Fin (2 * n) := ⟨K, hK⟩
  let j' : Fin (2 * n) := ⟨j, by omega⟩
  let l' : Fin (2 * n) := ⟨l, by omega⟩
  have hIK' : I' < K' := hIK
  have hjl' : j' < l' := hjl
  have hj' : (j' : ℕ) < n := hjl.trans hl
  have hl' : (l' : ℕ) < n := hl
  have inv : ∀ {a b : Skein.QuantumTorus R (ω ^ n ^ 2) (chipForm n)},
      a = (((ω ^ (2 * n ^ 2))⁻¹ : Rˣ) : R) • b → b = ((ω ^ (2 * n ^ 2) : Rˣ) : R) • a := by
    intro a b hab
    rw [hab, smul_smul, Units.mul_inv, one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m I' I' j' l' hj' hl', m I' I' l' j' hl' hj', inv (h.row I' hjl'), map_smul,
      sub_self, mul_zero, zpow_zero, Units.val_one, one_smul, one_smul]
  · rw [m K' K' j' l' hj' hl', m K' K' l' j' hl' hj', inv (h.row K' hjl'), map_smul,
      sub_self, mul_zero, zpow_zero, Units.val_one, one_smul, one_smul]
  · rw [m I' K' j' j' hj' hj', m K' I' j' j' hj' hj',
      inv (h.col hIK' j'), map_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← zpow_natCast, ← zpow_add, ← zpow_add]
    congr 3
    push_cast
    ring
  · rw [m I' K' l' l' hl' hl', m K' I' l' l' hl' hl', inv (h.col hIK' l'), map_smul, smul_smul,
      smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_add, ← zpow_add]
    congr 3
    push_cast
    ring
  · rw [m I' K' l' j' hl' hj', m K' I' j' l' hj' hl', h.anti hIK' hjl', smul_smul,
      ← Units.val_mul, ← zpow_add]
    congr 3
    ring
  · rw [m I' K' j' l' hj' hl', m K' I' l' j' hl' hj',
      m I' K' l' j' hl' hj', h.diag hIK' hjl', map_add, map_smul, smul_add, inv_inv,
      smul_smul, smul_smul, smul_smul, ← Units.val_mul, ← zpow_add]
    congr 1
    · congr 3
      ring
    · rw [mul_comm]

end Transport

end SLnTriangle
