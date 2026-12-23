import Canon.Other.Proofs.Lemmas.Algebra.HandleShear
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Powers of products of hyperbolic shears

The matrix `!![1 + n², n; n, 1]` is symmetric, of determinant one and trace `n² + 2`, so for
`n ≠ 0` its powers have symmetric matrices with nonzero corner and a trace that grows with the
power and with `|n|`. So a power of a product of these has no fixed vector, a complementary pair
of invariant subgroups consists of coordinate subgroups when the traces differ, and conjugate
powers have the same traces.

## Main results

* `Canon.HandleShear.eq_zero_of_iterate_eq`;
* `Canon.HandleShear.exists_eq_supportedOn`;
* `Canon.HandleShear.dvd_of_iterate_sub_eq_sum`;
* `Canon.HandleShear.range_eq_of_conj_iterate`.
-/

namespace Canon.HandleShear

variable {ι : Type*}

/-- The coefficient `u m` in `P ^ (m + 1) = u (m + 1) • P - u m • 1` for `P` of determinant one
and trace `T`. -/
def powerCoeff (T : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 => T * powerCoeff T (m + 1) - powerCoeff T m

/-- The trace of `P ^ (m + 1)` for `P` of determinant one and trace `T`. -/
def powerTrace (T : ℤ) (m : ℕ) : ℤ :=
  powerCoeff T (m + 1) * T - 2 * powerCoeff T m

/-- The determinant of the powers is one. -/
theorem powerCoeff_sq (T : ℤ) (m : ℕ) :
    powerCoeff T (m + 1) ^ 2 - T * powerCoeff T (m + 1) * powerCoeff T m + powerCoeff T m ^ 2 =
      1 := by
  induction m with
  | zero => simp [powerCoeff]
  | succ m ih => simp only [powerCoeff]; linear_combination ih

/-- The coefficients increase. -/
theorem powerCoeff_lt_succ {T : ℤ} (hT : 3 ≤ T) (m : ℕ) :
    0 ≤ powerCoeff T m ∧ powerCoeff T m < powerCoeff T (m + 1) := by
  induction m with
  | zero => simp [powerCoeff]
  | succ m ih =>
    simp only [powerCoeff]
    exact ⟨by omega, by nlinarith⟩

/-- The traces of the powers increase. -/
theorem powerTrace_lt_succ {T : ℤ} (hT : 3 ≤ T) (m : ℕ) :
    powerTrace T m < powerTrace T (m + 1) := by
  have := powerCoeff_lt_succ hT m
  simp only [powerTrace, powerCoeff]
  nlinarith [mul_pos (show 0 < T - 2 by omega)
    (show 0 < (T + 1) * powerCoeff T (m + 1) - powerCoeff T m by nlinarith)]

/-- The trace grows with the power. -/
theorem strictMono_powerTrace {T : ℤ} (hT : 3 ≤ T) : StrictMono (powerTrace T) :=
  strictMono_nat_of_lt_succ (powerTrace_lt_succ hT)

/-- The coefficients grow with the trace. -/
theorem powerCoeff_diff {T T' : ℤ} (hT : 3 ≤ T) (hT' : T < T') (m : ℕ) :
    0 ≤ powerCoeff T' m - powerCoeff T m ∧
      powerCoeff T' m - powerCoeff T m ≤ powerCoeff T' (m + 1) - powerCoeff T (m + 1) ∧
      powerCoeff T' m - powerCoeff T m < powerCoeff T' (m + 2) - powerCoeff T (m + 2) := by
  induction m with
  | zero => simp [powerCoeff]; omega
  | succ m ih =>
    have h0 := powerCoeff_lt_succ hT m
    have h1 := powerCoeff_lt_succ hT (m + 1)
    simp only [powerCoeff] at ih h1 ⊢
    exact ⟨by omega, by nlinarith, by nlinarith⟩

/-- The trace of a power grows with the trace. -/
theorem powerTrace_lt_of_lt {T T' : ℤ} (hT : 3 ≤ T) (hT' : T < T') (m : ℕ) :
    powerTrace T m < powerTrace T' m := by
  have := (powerCoeff_diff hT hT' m).2.2
  simp only [powerTrace, powerCoeff] at *
  linarith

/-- The trace of a power determines the trace. -/
theorem eq_of_powerTrace_eq {T T' : ℤ} (hT : 3 ≤ T) (hT' : 3 ≤ T') {m : ℕ}
    (h : powerTrace T m = powerTrace T' m) : T = T' := by
  rcases lt_trichotomy T T' with h' | h' | h'
  · exact absurd h (powerTrace_lt_of_lt hT h' m).ne
  · exact h'
  · exact absurd h (powerTrace_lt_of_lt hT' h' m).ne'

/-- The trace of a power is monotone in the trace. -/
theorem powerTrace_le_of_le {T T' : ℤ} (hT : 3 ≤ T) (h : T ≤ T') (m : ℕ) :
    powerTrace T m ≤ powerTrace T' m :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun e => (powerTrace_lt_of_lt hT e m).le

/-- The powers are hyperbolic. -/
theorem two_lt_powerTrace {T : ℤ} (hT : 3 ≤ T) (m : ℕ) : 2 < powerTrace T m :=
  lt_of_lt_of_le (by simp [powerTrace, powerCoeff]; omega)
    ((strictMono_powerTrace hT).monotone m.zero_le)

/-- The powers of a pair shear. -/
theorem iterate_pairShear (n : ℤ) (m : ℕ) (v : ℤ × ℤ) :
    (pairShear n)^[m + 1] v =
      powerCoeff (n ^ 2 + 2) (m + 1) • pairShear n v - powerCoeff (n ^ 2 + 2) m • v := by
  induction m with
  | zero => simp [powerCoeff]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext <;> simp [powerCoeff] <;> ring

/-- A power of a pair shear satisfies its characteristic equation. -/
theorem iterate_pairShear_quadratic (n : ℤ) (m : ℕ) (v : ℤ × ℤ) :
    (pairShear n)^[m + 1] ((pairShear n)^[m + 1] v) + v =
      powerTrace (n ^ 2 + 2) m • (pairShear n)^[m + 1] v := by
  have h := powerCoeff_sq (n ^ 2 + 2) m
  simp only [iterate_pairShear]
  ext <;> simp [powerTrace]
  · linear_combination -v.1 * h
  · linear_combination -v.2 * h

/-- The pair shears are injective. -/
theorem pairShear_injective (n : ℤ) : Function.Injective (pairShear n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [pairShear_apply, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  obtain rfl : a = c := by linear_combination h₁ - n * h₂
  simpa using h₂

/-- A pair shear by a nonzero number is hyperbolic. -/
theorem three_le_trace {n : ℤ} (hn : n ≠ 0) : 3 ≤ n ^ 2 + 2 := by
  have : 0 < n ^ 2 := by positivity
  omega

/-- A power of a pair shear has no eigenvector of eigenvalue `±1`. -/
theorem pairShear_iterate_eq_zero {n : ℤ} (hn : n ≠ 0) {m : ℕ} {v : ℤ × ℤ} {ε : ℤ}
    (hε : ε ^ 2 = 1) (h : (pairShear n)^[m + 1] v = ε • v) : v = 0 := by
  have hq := iterate_pairShear_quadratic n m v
  have hlin : (pairShear n)^[m + 1] (ε • v) = ε • (pairShear n)^[m + 1] v := by
    rw [iterate_pairShear, iterate_pairShear, map_zsmul]
    ext <;> simp <;> ring
  rw [h, hlin, h, smul_smul, ← sq, hε, one_smul, smul_smul] at hq
  have hne : powerTrace (n ^ 2 + 2) m * ε - 2 ≠ 0 := by
    intro h0
    have := two_lt_powerTrace (three_le_trace hn) m
    have h4 : powerTrace (n ^ 2 + 2) m ^ 2 = 4 := by
      linear_combination (powerTrace (n ^ 2 + 2) m * ε + 2) * h0 -
        powerTrace (n ^ 2 + 2) m ^ 2 * hε
    nlinarith
  have h' : (powerTrace (n ^ 2 + 2) m * ε - 2) • v = 0 := by
    rw [sub_smul, ← hq, two_smul, sub_self]
  exact (smul_eq_zero.1 h').resolve_left hne

variable {k : ι → ℤ}

/-- The powers of a product of pair shears act in each pair. -/
theorem iterate_handleShear_apply (k : ι → ℤ) (m : ℕ) (v : ι → ℤ × ℤ) (j : ι) :
    (handleShear k)^[m] v j = (pairShear (2 * k j))^[m] (v j) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- The powers of a product of pair shears are injective. -/
theorem handleShear_iterate_injective (k : ι → ℤ) (m : ℕ) :
    Function.Injective ((handleShear k)^[m]) :=
  Function.Injective.iterate
    (fun _ _ h => funext fun j => pairShear_injective (2 * k j) (congrFun h j)) m

/-- A power of the shears has no fixed vector but zero. -/
theorem eq_zero_of_iterate_eq (hk : ∀ j, k j ≠ 0) {m : ℕ} (hm : m ≠ 0) {v : ι → ℤ × ℤ}
    (h : (handleShear k)^[m] v = v) : v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  funext j
  refine pairShear_iterate_eq_zero (n := 2 * k j) (by simp [hk j]) (m := m) (one_pow 2) ?_
  simpa [iterate_handleShear_apply] using congrFun h j

/-- A geometric sum of a multiple of `(1, 0)` lies in the range of `A ^ m - 1` in a pair only if
the factor is a multiple of the shear. -/
theorem dvd_of_iterate_sub_eq_sum {j : ι} (hk : k j ≠ 0) {m : ℕ} (hm : m ≠ 0) {a : ℤ}
    {w : ℤ × ℤ} (h : (pairShear (2 * k j))^[m] w - w =
      ∑ i ∈ Finset.range m, (pairShear (2 * k j))^[i] (a, 0)) : 2 * k j ∣ a := by
  set P := pairShear (2 * k j)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hs : ∀ N, P (∑ i ∈ Finset.range N, P^[i] (a, 0)) -
      ∑ i ∈ Finset.range N, P^[i] (a, 0) = P^[N] (a, 0) - (a, 0) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add, ← Function.iterate_succ_apply' P]
      calc _ = (P (∑ i ∈ Finset.range N, P^[i] (a, 0)) - ∑ i ∈ Finset.range N, P^[i] (a, 0)) +
            (P^[N + 1] (a, 0) - P^[N] (a, 0)) := by abel
        _ = _ := by rw [ih]; abel
  have e := hs (m + 1)
  rw [← h, map_sub, ← Function.iterate_succ_apply' P, Function.iterate_succ_apply] at e
  have hsub : ∀ x y, P^[m + 1] (x - y) = P^[m + 1] x - P^[m + 1] y := fun x y => by
    simp only [P, iterate_pairShear, map_sub, smul_sub]; abel
  have h0 : P w - w - (a, 0) = 0 := by
    refine pairShear_iterate_eq_zero (n := 2 * k j) (by simp [hk]) (m := m) (one_pow 2) ?_
    rw [one_smul, ← sub_eq_zero, hsub, hsub]
    calc _ = (P^[m + 1] (P w) - P w - (P^[m + 1] w - w)) - (P^[m + 1] (a, 0) - (a, 0)) := by abel
      _ = 0 := sub_eq_zero.2 e
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp [P] at h1 h2
  obtain h2 : w.1 = 0 := h2.resolve_left hk
  exact ⟨w.2, by rw [h2] at h1; linear_combination -h1⟩

/-- The subgroup of vectors supported on given pairs. -/
def supportedOn (T : Set ι) : AddSubgroup (ι → ℤ × ℤ) where
  carrier := {v | ∀ j ∉ T, v j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hv hw j hj => by simp [hv j hj, hw j hj]
  neg_mem' := fun hv j hj => by simp [hv j hj]

/-- A vector is supported on the pairs when it vanishes at all others. -/
@[simp]
theorem mem_supportedOn {T : Set ι} {v : ι → ℤ × ℤ} :
    v ∈ supportedOn T ↔ ∀ j ∉ T, v j = 0 :=
  .rfl

/-- Powers of the shears commute with integer multiples. -/
theorem iterate_handleShear_zsmul (k : ι → ℤ) (m : ℕ) (c : ℤ) (v : ι → ℤ × ℤ) :
    (handleShear k)^[m] (c • v) = c • (handleShear k)^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zsmul, Function.iterate_succ_apply']

/-- A power of the shears takes a vector in one pair to one in that pair. -/
theorem iterate_handleShear_single [DecidableEq ι] (k : ι → ℤ) (m : ℕ) (j : ι) (x : ℤ × ℤ) :
    (handleShear k)^[m] (Pi.single j x) = Pi.single j ((pairShear (2 * k j))^[m] x) := by
  funext i
  rw [iterate_handleShear_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hij, Function.iterate_fixed (map_zero (pairShear (2 * k i)))]

/-- A vector in one pair satisfies the characteristic equation of that pair. -/
theorem iterate_handleShear_single_quadratic [DecidableEq ι] (k : ι → ℤ) (m : ℕ) (j : ι)
    (x : ℤ × ℤ) :
    (handleShear k)^[m + 1] ((handleShear k)^[m + 1] (Pi.single j x)) + Pi.single j x =
      powerTrace ((2 * k j) ^ 2 + 2) m • (handleShear k)^[m + 1] (Pi.single j x) := by
  rw [iterate_handleShear_single, iterate_handleShear_single, ← Pi.single_add,
    iterate_pairShear_quadratic]
  funext i
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [Pi.single_eq_of_ne hij]

/-- A vector that satisfies the characteristic equation of a power in one pair is supported on
the pairs of the same trace. -/
theorem apply_eq_zero_of_quadratic {m : ℕ} {t : ℤ} {v : ι → ℤ × ℤ}
    (h : (handleShear k)^[m + 1] ((handleShear k)^[m + 1] v) + v =
      t • (handleShear k)^[m + 1] v) {i : ι}
    (hi : powerTrace ((2 * k i) ^ 2 + 2) m ≠ t) : v i = 0 := by
  have h1 := congrFun h i
  simp only [Pi.add_apply, Pi.smul_apply, iterate_handleShear_apply,
    iterate_pairShear_quadratic] at h1
  have h2 : (powerTrace ((2 * k i) ^ 2 + 2) m - t) • (pairShear (2 * k i))^[m + 1] (v i) = 0 := by
    rw [sub_smul, h1, sub_self]
  have h3 := (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hi)
  refine (pairShear_injective (2 * k i)).iterate (m + 1) ?_
  rw [h3, Function.iterate_fixed (map_zero _)]

/-- Positive turns with powers of the same trace are equal. -/
theorem eq_of_powerTrace_eq_of_pos {c d : ℤ} (hc : 0 < c) (hd : 0 < d) {m : ℕ}
    (h : powerTrace ((2 * c) ^ 2 + 2) m = powerTrace ((2 * d) ^ 2 + 2) m) : c = d := by
  have := eq_of_powerTrace_eq (three_le_trace (by omega)) (three_le_trace (by omega)) h
  have h2 : (c - d) * (c + d) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega

/-- A subgroup with vectors in one pair contains their combinations in that pair. -/
theorem single_combination_mem [DecidableEq ι] {L : AddSubgroup (ι → ℤ × ℤ)} {j : ι}
    {u w : ℤ × ℤ} (hu : Pi.single j u ∈ L) (hw : Pi.single j w ∈ L) (c d : ℤ) :
    Pi.single j (c • u + d • w) ∈ L := by
  have e : Pi.single (M := fun _ : ι => ℤ × ℤ) j (c • u + d • w) =
      c • Pi.single j u + d • Pi.single j w := by
    funext i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Pi.single_eq_of_ne hij]
  exact e ▸ L.add_mem (L.zsmul_mem hu c) (L.zsmul_mem hw d)

/-- In a complementary pair of subgroups the parts of a sum are unique. -/
theorem eq_and_eq_of_add_eq_add {G : Type*} [AddCommGroup G] {L L' : AddSubgroup G}
    (hinf : L ⊓ L' = ⊥) {a a' b b' : G} (ha : a ∈ L) (ha' : a' ∈ L) (hb : b ∈ L') (hb' : b' ∈ L')
    (e : a + b = a' + b') : a = a' ∧ b = b' := by
  have h : a - a' ∈ L ⊓ L' := ⟨L.sub_mem ha ha', by
    rw [show a - a' = b' - b by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]]
    exact L'.sub_mem hb' hb⟩
  rw [hinf, AddSubgroup.mem_bot, sub_eq_zero] at h
  exact ⟨h, by rwa [h, add_right_inj] at e⟩

/-- A complementary pair of subgroups kept by a power of shears with distinct traces splits the
vectors in one pair into such vectors. -/
theorem exists_single_split [DecidableEq ι] (hk : ∀ j, 0 < k j) (hinj : Function.Injective k)
    {m : ℕ} {L L' : AddSubgroup (ι → ℤ × ℤ)}
    (hL : ∀ v ∈ L, (handleShear k)^[m + 1] v ∈ L) (hL' : ∀ v ∈ L', (handleShear k)^[m + 1] v ∈ L')
    (hsup : L ⊔ L' = ⊤) (hinf : L ⊓ L' = ⊥) (j : ι) (x : ℤ × ℤ) :
    ∃ a b, a + b = x ∧ Pi.single j a ∈ L ∧ Pi.single j b ∈ L' := by
  obtain ⟨a, ha, b, hb, e⟩ := AddSubgroup.mem_sup.1 (hsup ▸ AddSubgroup.mem_top (Pi.single j x))
  have hq := iterate_handleShear_single_quadratic k m j x
  rw [← e, iterate_map_add, iterate_map_add, smul_add, add_add_add_comm] at hq
  obtain ⟨qa, qb⟩ := eq_and_eq_of_add_eq_add hinf (L.add_mem (hL _ (hL _ ha)) ha)
    (L.zsmul_mem (hL _ ha) _) (L'.add_mem (hL' _ (hL' _ hb)) hb) (L'.zsmul_mem (hL' _ hb) _) hq
  have hs : ∀ {v}, (handleShear k)^[m + 1] ((handleShear k)^[m + 1] v) + v =
      powerTrace ((2 * k j) ^ 2 + 2) m • (handleShear k)^[m + 1] v → v = Pi.single j (v j) := by
    intro v hv
    funext i
    rcases eq_or_ne i j with rfl | hij
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hij]
      exact apply_eq_zero_of_quadratic hv fun heq =>
        hij (hinj (eq_of_powerTrace_eq_of_pos (hk i) (hk j) heq))
  exact ⟨a j, b j, by simpa using congrFun e j, hs qa ▸ ha, hs qb ▸ hb⟩

/-- Complementary subgroups kept by a power of shears with distinct traces contain all vectors in
one pair, one or the other: the projection commutes with a symmetric matrix of nonzero corner. -/
theorem single_mem_or_single_mem [DecidableEq ι] (hk : ∀ j, 0 < k j) (hinj : Function.Injective k)
    {m : ℕ} {L L' : AddSubgroup (ι → ℤ × ℤ)}
    (hL : ∀ v ∈ L, (handleShear k)^[m + 1] v ∈ L) (hL' : ∀ v ∈ L', (handleShear k)^[m + 1] v ∈ L')
    (hsup : L ⊔ L' = ⊤) (hinf : L ⊓ L' = ⊥) (j : ι) :
    (∀ x, Pi.single j x ∈ L) ∨ ∀ x, Pi.single j x ∈ L' := by
  obtain ⟨a₁, b₁, e₁, ha₁, hb₁⟩ := exists_single_split hk hinj hL hL' hsup hinf j (1, 0)
  obtain ⟨a₂, b₂, e₂, ha₂, hb₂⟩ := exists_single_split hk hinj hL hL' hsup hinf j (0, 1)
  have hun : ∀ {a a' b b' : ℤ × ℤ}, Pi.single j a ∈ L → Pi.single j a' ∈ L →
      Pi.single j b ∈ L' → Pi.single j b' ∈ L' → a + b = a' + b' → a = a' :=
    fun ha ha' hb hb' e => Pi.single_injective j (eq_and_eq_of_add_eq_add hinf ha ha' hb hb'
      (by rw [← Pi.single_add, e, Pi.single_add])).1
  set n := 2 * k j
  set c := powerCoeff (n ^ 2 + 2) (m + 1)
  set d := powerCoeff (n ^ 2 + 2) m
  have hP : ∀ x, (handleShear k)^[m + 1] (Pi.single j x) =
      Pi.single j (c • pairShear n x - d • x) := fun x => by
    rw [iterate_handleShear_single, iterate_pairShear]
  have f₁ : c • pairShear n a₁ - d • a₁ = (c * (1 + n ^ 2) - d) • a₁ + (c * n) • a₂ := by
    refine hun (b := c • pairShear n b₁ - d • b₁)
      (b' := (c * (1 + n ^ 2) - d) • b₁ + (c * n) • b₂) (hP a₁ ▸ hL _ ha₁)
      (single_combination_mem ha₁ ha₂ _ _) (hP b₁ ▸ hL' _ hb₁)
      (single_combination_mem hb₁ hb₂ _ _) ?_
    rw [eq_sub_of_add_eq' e₁, eq_sub_of_add_eq' e₂]
    ext <;> simp [Prod.smul_def] <;> ring
  have f₂ : a₁ = a₁.1 • a₁ + a₁.2 • a₂ := by
    refine hun (b := 0) (b' := a₁.1 • b₁ + a₁.2 • b₂) ha₁ (single_combination_mem ha₁ ha₂ _ _)
      (by rw [Pi.single_zero]; exact L'.zero_mem) (single_combination_mem hb₁ hb₂ _ _) ?_
    rw [eq_sub_of_add_eq' e₁, eq_sub_of_add_eq' e₂]
    ext <;> simp <;> ring
  obtain ⟨p, q⟩ := a₁
  obtain ⟨r, s⟩ := a₂
  simp only [pairShear_apply, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul,
    Prod.mk.injEq] at f₁ f₂
  obtain ⟨f₁, f₁'⟩ := f₁
  obtain ⟨f₂, -⟩ := f₂
  have hn : n ≠ 0 := by have := hk j; omega
  have hc := powerCoeff_lt_succ (three_le_trace hn) m
  have hcn : c * n ≠ 0 := mul_ne_zero (hc.1.trans_lt hc.2).ne' hn
  obtain rfl : q = r := mul_left_cancel₀ hcn (by linear_combination f₁)
  have hp : p = 0 ∨ p = 1 := by
    have : p ^ 2 ≤ p := by nlinarith [sq_nonneg q]
    have : 0 ≤ p := by nlinarith [sq_nonneg p]
    have : p ≤ 1 := by nlinarith
    omega
  obtain rfl : q = 0 := by rcases hp with rfl | rfl <;> simpa using f₂.symm
  obtain rfl : p = s := mul_left_cancel₀ hcn (by linear_combination f₁')
  have hexp : ∀ x : ℤ × ℤ, x.1 • ((1, 0) : ℤ × ℤ) + x.2 • ((0, 1) : ℤ × ℤ) = x := fun x => by
    simp
  rcases hp with rfl | rfl
  · refine .inr fun x => hexp x ▸ single_combination_mem ?_ ?_ _ _
    · rwa [← e₁, show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, zero_add]
    · rwa [← e₂, show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, zero_add]
  · exact .inl fun x => hexp x ▸ single_combination_mem ha₁ ha₂ _ _

/-- Complementary subgroups that a power of shears with distinct traces keeps are those of the
vectors supported on a set of pairs and on its complement. -/
theorem exists_eq_supportedOn [Fintype ι] [DecidableEq ι] (hk : ∀ j, 0 < k j)
    (hinj : Function.Injective k) {m : ℕ} (hm : m ≠ 0) {L L' : AddSubgroup (ι → ℤ × ℤ)}
    (hL : ∀ v ∈ L, (handleShear k)^[m] v ∈ L) (hL' : ∀ v ∈ L', (handleShear k)^[m] v ∈ L')
    (hsup : L ⊔ L' = ⊤) (hinf : L ⊓ L' = ⊥) :
    ∃ T : Set ι, L = supportedOn T ∧ L' = supportedOn Tᶜ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  let T : Set ι := {j | ∀ x, Pi.single j x ∈ L}
  have hT : ∀ j ∉ T, ∀ x, Pi.single j x ∈ L' := fun j hj =>
    (single_mem_or_single_mem hk hinj hL hL' hsup hinf j).resolve_left hj
  have hle : supportedOn T ≤ L ∧ supportedOn Tᶜ ≤ L' := by
    constructor <;> intro v hv <;> rw [← Finset.univ_sum_single v] <;> refine sum_mem fun j _ => ?_
    · by_cases hj : j ∈ T
      · exact hj _
      · rw [mem_supportedOn.1 hv j hj, Pi.single_zero]; exact L.zero_mem
    · by_cases hj : j ∈ T
      · rw [mem_supportedOn.1 hv j (not_not.2 hj), Pi.single_zero]; exact L'.zero_mem
      · exact hT j hj _
  classical
  have hsplit : ∀ v : ι → ℤ × ℤ, ∃ u ∈ supportedOn T, ∃ w ∈ supportedOn Tᶜ, u + w = v := fun v =>
    ⟨fun j => if j ∈ T then v j else 0, fun j hj => if_neg hj,
      fun j => if j ∈ T then 0 else v j, fun j hj => if_pos (not_not.1 hj),
      funext fun j => by by_cases hj : j ∈ T <;> simp [hj]⟩
  refine ⟨T, le_antisymm (fun v hv => ?_) hle.1, le_antisymm (fun v hv => ?_) hle.2⟩
  · obtain ⟨u, hu, w, hw, e⟩ := hsplit v
    have := (eq_and_eq_of_add_eq_add hinf hv (hle.1 hu) L'.zero_mem (hle.2 hw)
      (by rw [add_zero, e])).1
    rwa [this]
  · obtain ⟨u, hu, w, hw, e⟩ := hsplit v
    have := (eq_and_eq_of_add_eq_add hinf L.zero_mem (hle.1 hu) hv (hle.2 hw)
      (by rw [zero_add, e])).2
    rwa [this]

/-- An isomorphism between powers of shears takes every trace to one of the other side. -/
theorem exists_powerTrace_eq {κ : Type*} [DecidableEq ι] {k' : κ → ℤ} {a b : ℕ}
    (T : (ι → ℤ × ℤ) ≃+ (κ → ℤ × ℤ))
    (hT : (∀ v, T ((handleShear k)^[a + 1] v) = (handleShear k')^[b + 1] (T v)) ∨
      ∀ v, (handleShear k')^[b + 1] (T ((handleShear k)^[a + 1] v)) = T v) (j : ι) :
    ∃ i, powerTrace ((2 * k' i) ^ 2 + 2) b = powerTrace ((2 * k j) ^ 2 + 2) a := by
  by_contra hne
  push Not at hne
  have hq := congrArg T (iterate_handleShear_single_quadratic k a j (1, 0))
  rw [map_add, map_zsmul] at hq
  set x : ι → ℤ × ℤ := Pi.single j (1, 0) with hx
  set A := (handleShear k)^[a + 1]
  set B := (handleShear k')^[b + 1]
  set t := powerTrace ((2 * k j) ^ 2 + 2) a
  have hTx : B (B (T x)) + T x = t • B (T x) := by
    rcases hT with h | h
    · rwa [h, h] at hq
    · have hd : ∀ y z, B (y + z) = B y + B z := iterate_map_add (handleShear k') (b + 1)
      have hs : ∀ (c : ℤ) y, B (c • y) = c • B y := iterate_handleShear_zsmul k' (b + 1)
      have e₃ := congrArg B hq
      rw [hd, hs, h (A x), h x, add_comm] at e₃
      have e₄ := congrArg B e₃
      rw [hd, hs, h x] at e₄
      exact e₄
  have hTx0 : T x = 0 := funext fun i => apply_eq_zero_of_quadratic hTx (hne i)
  have := congrFun (hx ▸ (T.map_eq_zero_iff).1 hTx0) j
  simp at this

/-- Conjugate powers of two products of shears that share the least turn have the same turns. -/
theorem range_eq_of_conj_iterate {κ : Type*} [DecidableEq ι] [DecidableEq κ] {k' : κ → ℤ}
    {i₀ : ι} {i₀' : κ} (hk : ∀ j, k i₀ ≤ k j) (hk' : ∀ j, k' i₀' ≤ k' j) (h0 : k i₀ = k' i₀')
    (hpos : 0 < k i₀) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (T : (ι → ℤ × ℤ) ≃+ (κ → ℤ × ℤ))
    (hT : (∀ v, T ((handleShear k)^[a] v) = (handleShear k')^[b] (T v)) ∨
      ∀ v, (handleShear k')^[b] (T ((handleShear k)^[a] v)) = T v) :
    Set.range k = Set.range k' := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  have hT' : (∀ v, T.symm ((handleShear k')^[b + 1] v) = (handleShear k)^[a + 1] (T.symm v)) ∨
      ∀ v, (handleShear k)^[a + 1] (T.symm ((handleShear k')^[b + 1] v)) = T.symm v := by
    rcases hT with h | h
    · exact .inl fun v => T.injective (by rw [T.apply_symm_apply, h, T.apply_symm_apply])
    · refine .inr fun v => T.injective (handleShear_iterate_injective k' (b + 1) ?_)
      rw [h, T.apply_symm_apply, T.apply_symm_apply]
  have hkpos : ∀ j, 0 < k j := fun j => hpos.trans_le (hk j)
  have hk'pos : ∀ i, 0 < k' i := fun i => (h0 ▸ hpos).trans_le (hk' i)
  have hmono : ∀ {c d : ℤ} (m : ℕ), 0 < c → c ≤ d →
      powerTrace ((2 * c) ^ 2 + 2) m ≤ powerTrace ((2 * d) ^ 2 + 2) m := fun {c d} m hc hcd =>
    powerTrace_le_of_le (three_le_trace (by omega)) (by nlinarith) m
  obtain ⟨i, hi⟩ := exists_powerTrace_eq T hT i₀
  obtain ⟨j, hj⟩ := exists_powerTrace_eq T.symm hT' i₀'
  have u₁ := hmono b (h0 ▸ hpos) (hk' i)
  have u₂ := hmono a hpos (hk j)
  rw [hi, ← h0] at u₁
  rw [hj, ← h0] at u₂
  obtain rfl : a = b := (strictMono_powerTrace
      (three_le_trace (n := 2 * k i₀) (by omega))).injective
    (le_antisymm u₂ u₁)
  ext c
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := exists_powerTrace_eq T hT j
    exact ⟨i, eq_of_powerTrace_eq_of_pos (hk'pos i) (hkpos j) hi⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := exists_powerTrace_eq T.symm hT' i
    exact ⟨j, eq_of_powerTrace_eq_of_pos (hkpos j) (hk'pos i) hj⟩

end Canon.HandleShear
