import Canon.Other.Proofs.Lemmas.Braid.Traced.Congruence
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure

/-!
# The full twist of the open strands

The crossing of the last strands with as many new closed ones turns into a power of a path, so the
full twist of the open strands commutes with every traced braid, and so does the passage of the
last open strand round the others with braids on the strands after the first.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {n p q a : ℕ}

/-- The block of the strands at the `q` places from `a` on crosses the block of the `m` next
ones. -/
def cross (n a q : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | m + 1 => path n a (a + q) * cross n (a + 1) q m

/-- The full twist of the first `q` strands. -/
def twist (n q : ℕ) : BraidGroup n := path n 0 (q - 1) ^ q

theorem cross_add_right (a q m m' : ℕ) :
    cross n a q (m + m') = cross n a q m * cross n (a + m) q m' := by
  induction m generalizing a with
  | zero => simp [cross]
  | succ m ih =>
    rw [show m + 1 + m' = m + m' + 1 by omega, cross, cross, ih, mul_assoc,
      show a + 1 + m = a + (m + 1) by omega]

theorem commute_gen_cross {l m : ℕ} (h : l + 2 ≤ a ∨ a + q + m ≤ l) :
    Commute (gen n l) (cross n a q m) := by
  induction m generalizing a with
  | zero => exact Commute.one_right _
  | succ m ih => exact (commute_gen_path (by omega)).mul_right (ih (by omega))

theorem gen_mul_cross_left {j m : ℕ} (hj : j + 1 < q) (h : a + q + m ≤ n) :
    gen n (a + j) * cross n a q m = cross n a q m * gen n (a + m + j) := by
  induction m generalizing a with
  | zero => simp [cross]
  | succ m ih =>
    rw [cross, ← mul_assoc, ← path_mul_gen (Nat.le_add_right a j) (by omega) (by omega),
      mul_assoc, show a + j + 1 = a + 1 + j by omega, ih (by omega), ← mul_assoc,
      show a + 1 + m = a + (m + 1) by omega]

theorem gen_mul_cross_right {j m : ℕ} (hj : j + 1 < m) (h : a + q + m ≤ n) :
    gen n (a + q + j) * cross n a q m = cross n a q m * gen n (a + j) := by
  induction m generalizing a j with
  | zero => omega
  | succ m ih =>
    rw [cross]
    rcases j with _ | j
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hc : Commute (gen n a) (cross n (a + 1 + 1) q m) := commute_gen_cross (Or.inl le_rfl)
      have := path_mul_path (n := n) (a := a) (b := a + q + 1) (c := a) (d := a + q) le_rfl le_rfl
        (by omega)
      rw [cross, add_zero, add_zero, ← mul_assoc, ← path_succ (Nat.le_add_right a q),
        ← mul_assoc, show a + 1 + q = a + q + 1 by omega, this,
        path_succ_left (show a < a + q + 1 by omega), mul_assoc, mul_assoc, mul_assoc, mul_assoc,
        hc.eq]
    · rw [← mul_assoc, (commute_gen_path (Or.inr (by omega))).eq, mul_assoc,
        show a + q + (j + 1) = a + 1 + q + j by omega, ih (by omega) (by omega), ← mul_assoc,
        show a + 1 + j = a + (j + 1) by omega]

theorem cross_add_left (a k m : ℕ) (h : a + k + q + m ≤ n) :
    cross n a (k + q) m = cross n (a + k) q m * cross n a k m := by
  induction m generalizing a with
  | zero => simp [cross]
  | succ m ih =>
    have hc : Commute (path n a (a + k)) (cross n (a + k + 1) q m) := by
      have : ∀ b, b ≤ a + k → Commute (path n a b) (cross n (a + k + 1) q m) := by
        intro b hb
        induction b with
        | zero => exact Commute.one_left _
        | succ b ih' =>
          rcases Nat.lt_or_ge b a with hba | hba
          · simp [path_of_le (show b + 1 ≤ a by omega)]
          · rw [path_succ hba]
            exact (commute_gen_cross (Or.inl (by omega))).mul_left (ih' (by omega))
      exact this _ le_rfl
    rw [cross, cross, cross, ih (a + 1) (by omega), show a + 1 + k = a + k + 1 by omega,
      ← path_mul_path_of_le (show a ≤ a + k by omega) (show a + k ≤ a + (k + q) by omega),
      show a + k + q = a + (k + q) by omega, mul_assoc, ← mul_assoc (path n a (a + k)), hc.eq]
    simp only [mul_assoc]

theorem inclusion_gen {m i : ℕ} (h : m ≤ n) (hi : i + 1 < m) :
    inclusion h (gen m i) = gen n i := by
  rw [gen_of_lt hi, gen_of_lt (by omega : i + 1 < n), inclusion_σ]

theorem inclusion_widen {m : ℕ} (h : m + 1 ≤ n) (h' : m ≤ n) (β : BraidGroup m) :
    inclusion h (widen β) = inclusion h' β := by
  induction β using induction_gen with
  | one => simp
  | gen_mul i β hi ih => simp [ih, hi, inclusion_gen _ hi,
      inclusion_gen _ (show i + 1 < m + 1 by omega)]
  | inv_gen_mul i β hi ih =>
    simp [ih, hi, inclusion_gen _ hi, inclusion_gen _ (show i + 1 < m + 1 by omega)]

theorem inclusion_path {m b : ℕ} (h : m ≤ n) (hb : b < m ∨ b ≤ a) :
    inclusion h (path m a b) = path n a b := by
  induction b with
  | zero => simp [path]
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hba | hba
    · simp [path_of_le (show b + 1 ≤ a by omega)]
    · simp [path_succ hba, ih (by omega), inclusion_gen h (show b + 1 < m by omega)]

theorem shift_path {m b k : ℕ} (h : k + m ≤ n) (hb : b < m) :
    shift k h (path m a b) = path n (k + a) (k + b) := by
  induction b with
  | zero => simp [path_of_le (Nat.zero_le a), path_of_le (Nat.le_add_right k a)]
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hba | hba
    · simp [path_of_le (show b + 1 ≤ a by omega), path_of_le (show k + (b + 1) ≤ k + a by omega)]
    · rw [path_succ hba, map_mul, shift_gen h hb, ih (by omega), ← add_assoc,
        path_succ (show k + a ≤ k + b by omega)]

theorem inclusion_cross {m l : ℕ} (h : m ≤ n) (hm : a + q + l ≤ m) :
    inclusion h (cross m a q l) = cross n a q l := by
  induction l generalizing a with
  | zero => simp [cross]
  | succ l ih =>
    simp [cross, inclusion_path h (show a + q < m ∨ a + q ≤ a by omega),
      ih (show a + 1 + q + l ≤ m by omega)]

theorem shift_cross {m l k : ℕ} (h : k + m ≤ n) (hm : a + q + l ≤ m) :
    shift k h (cross m a q l) = cross n (k + a) q l := by
  induction l generalizing a with
  | zero => simp [cross]
  | succ l ih =>
    simp [cross, shift_path h (show a + q < m by omega), ih (show a + 1 + q + l ≤ m by omega),
      add_assoc]

/-- Closing the new strands turns the crossing with them into a power of a path. -/
theorem equiv_cross {M : ℕ} : ∀ (m : ℕ) {N a q : ℕ}, a + q = N → p ≤ N → 0 < q →
    ∀ (h : N ≤ M), N + m = M → ∀ (α β : BraidGroup N),
    Equiv p ⟨M, inclusion h α * cross M a q m * inclusion h β⟩
      ⟨N, α * path N a (N - 1) ^ m * β⟩
  | 0, N, a, q, _, _, _, h, hM, α, β => by
    obtain rfl : N = M := by omega
    exact .mk_congr (by simp [cross, inclusion_le_refl])
  | m + 1, N, a, q, haq, hp, hq, h, hM, α, β => by
    have hN : N + 1 ≤ M := by omega
    have hslide : SemiconjBy (path (N + 1) a N) (path (N + 1) (a + 1) N)
        (path (N + 1) a (N - 1)) := by
      have := path_mul_path (n := N + 1) (a := a) (b := N) (c := a) (d := N - 1) le_rfl (by omega)
        (Nat.lt_succ_self N)
      rwa [show N - 1 + 1 = N by omega] at this
    have hpath : inclusion hN (path (N + 1) a N) = path M a (a + q) := by
      rw [haq, inclusion_path hN (Or.inl (Nat.lt_succ_self N))]
    refine .trans (.mk_congr ?_) (.trans (equiv_cross (M := M) m (N := N + 1) (a := a + 1) (q := q)
      (by omega) (by omega) hq hN (by omega) (widen α * path (N + 1) a N) (widen β))
      (.trans (.mk_congr ?_) (.trans (equiv_stab_pos hp (by omega) (α * path N a (N - 1) ^ m)
        (path N a (N - 1) * β)) (.mk_congr ?_))))
    · simp only [map_mul, inclusion_widen hN h, hpath, cross, mul_assoc]
    · have e : path (N + 1) a N = gen (N + 1) (N - 1) * path (N + 1) a (N - 1) := by
        rw [← path_succ (by omega), show N - 1 + 1 = N by omega]
      simp only [Nat.add_sub_cancel, map_mul, map_pow,
        widen_path (n := N) (show N - 1 < N ∨ N - 1 ≤ a by omega)]
      rw [mul_assoc (widen α), (hslide.pow_right m).eq, e]
      simp only [mul_assoc]
    · rw [pow_succ]
      simp only [mul_assoc]

theorem semiconjBy_of_gen {G : Type*} [Group G] {m : ℕ} {f g : BraidGroup m →* G} {x : G}
    (h : ∀ i, i + 1 < m → x * f (gen m i) = g (gen m i) * x) (γ : BraidGroup m) :
    x * f γ = g γ * x := by
  induction γ using induction_gen with
  | one => simp
  | gen_mul i γ hi ih => rw [map_mul, map_mul, ← mul_assoc, h i hi, mul_assoc, ih, mul_assoc]
  | inv_gen_mul i γ hi ih =>
    have hi' : x * (f (gen m i))⁻¹ = (g (gen m i))⁻¹ * x := SemiconjBy.inv_right (h i hi)
    rw [map_mul, map_mul, map_inv, map_inv, ← mul_assoc, hi', mul_assoc, ih, mul_assoc]

/-- A braid on the closed strands slides round them. -/
theorem equiv_shift_comm {M m k : ℕ} (hk : p ≤ k) (h : k + m ≤ M) (γ : BraidGroup m)
    (x : BraidGroup M) : Equiv p ⟨M, shift k h γ * x⟩ ⟨M, x * shift k h γ⟩ := by
  induction γ using induction_gen generalizing x with
  | one => exact .mk_congr (by simp)
  | gen_mul i γ hi ih =>
    rw [map_mul, shift_gen h hi]
    exact (Equiv.mk_congr (mul_assoc _ _ _)).trans ((equiv_comm (k + i) (by omega) _).trans
      ((Equiv.mk_congr (mul_assoc _ _ _)).trans ((ih (x * gen M (k + i))).trans
        (.mk_congr (mul_assoc _ _ _)))))
  | inv_gen_mul i γ hi ih =>
    rw [map_mul, map_inv, shift_gen h hi]
    exact (Equiv.mk_congr (mul_assoc _ _ _)).trans ((equiv_comm_inv (k + i) (by omega) _).trans
      ((Equiv.mk_congr (mul_assoc _ _ _)).trans ((ih (x * (gen M (k + i))⁻¹)).trans
        (.mk_congr (mul_assoc _ _ _)))))

/-- The full twist of the open strands commutes with every traced braid. -/
theorem equiv_twist_comm {k : ℕ} (hq : 0 < q) (β : BraidGroup (k + q)) :
    Equiv q ⟨k + q, twist _ q * β⟩ ⟨k + q, β * twist _ q⟩ := by
  have hi : k + q ≤ k + q + q := Nat.le_add_right _ _
  have hs : q + (k + q) ≤ k + q + q := le_of_eq (add_comm _ _)
  have e : k + q - 1 = k + (q - 1) := by omega
  set L := cross (k + q) 0 q k with hL
  set L' := cross (k + q) 0 k q with hL'
  have h₁ : twist (k + q) q = L * path (k + q) k (k + q - 1) ^ q * L⁻¹ := by
    have := semiconjBy_of_gen (f := shift k (le_refl _)) (g := inclusion (by omega)) (x := L)
      (fun i hi => by
        rw [shift_gen _ hi, inclusion_gen _ hi]
        have := gen_mul_cross_left (n := k + q) (a := 0) (m := k) hi (by omega)
        rw [zero_add, zero_add] at this
        exact this.symm) (path q 0 (q - 1))
    rw [shift_path _ (by omega), inclusion_path _ (by omega), add_zero, ← e] at this
    rw [twist, eq_mul_inv_iff_mul_eq, ((show SemiconjBy L _ _ from this).pow_right q).eq]
  have h₂ : twist (k + q) q = L'⁻¹ * path (k + q) k (k + q - 1) ^ q * L' := by
    have := semiconjBy_of_gen (f := inclusion (by omega)) (g := shift k (le_refl _)) (x := L')
      (fun i hi => by
        rw [shift_gen _ hi, inclusion_gen _ hi]
        have := gen_mul_cross_right (n := k + q) (a := 0) (q := k) hi (by omega)
        rw [zero_add, zero_add] at this
        exact this.symm) (path q 0 (q - 1))
    rw [shift_path _ (by omega), inclusion_path _ (by omega), add_zero, ← e] at this
    rw [twist, mul_assoc, eq_inv_mul_iff_mul_eq,
        ((show SemiconjBy L' _ _ from this).pow_right q).eq]
  have hD : ∀ γ : BraidGroup (k + q), cross (k + q + q) 0 q (k + q) * inclusion hi γ =
      shift q hs γ * cross (k + q + q) 0 q (k + q) := semiconjBy_of_gen fun i hi' => by
    rw [shift_gen _ hi', inclusion_gen _ hi']
    have := gen_mul_cross_right (n := k + q + q) (a := 0) (q := q) hi' (by omega)
    rw [zero_add, zero_add] at this
    exact this.symm
  have hD' : ∀ γ : BraidGroup (k + q), cross (k + q + q) 0 (k + q) q * shift q hs γ =
      inclusion hi γ * cross (k + q + q) 0 (k + q) q := semiconjBy_of_gen fun i hi' => by
    rw [shift_gen _ hi', inclusion_gen _ hi']
    have := gen_mul_cross_left (n := k + q + q) (a := 0) (m := q) hi' (by omega)
    rw [zero_add, zero_add] at this
    exact this.symm
  have c₁ : inclusion hi L * cross (k + q + q) k q q = cross (k + q + q) 0 q (k + q) := by
    rw [hL, inclusion_cross hi (by omega), cross_add_right, zero_add]
  have c₂ : cross (k + q + q) 0 q (k + q) = cross (k + q + q) 0 q q * shift q hs L := by
    rw [hL, shift_cross hs (by omega), add_zero, add_comm k q, cross_add_right, zero_add]
  have c₃ : cross (k + q + q) k q q * inclusion hi L' = cross (k + q + q) 0 (k + q) q := by
    rw [hL', inclusion_cross hi (by omega), cross_add_left (h := by omega), zero_add]
  have c₄ : cross (k + q + q) 0 (k + q) q = shift q hs L' * cross (k + q + q) 0 q q := by
    rw [hL', shift_cross hs (by omega), add_zero, add_comm k q, cross_add_left (h := by omega),
      zero_add]
  have r := fun α β : BraidGroup (k + q) => (equiv_cross (p := q) q (N := k + q) (a := k) (q := q)
    rfl (Nat.le_add_left q k) hq hi rfl α β).symm
  have hl : Equiv q ⟨k + q, twist _ q * β⟩
      ⟨k + q + q, cross _ 0 q q * shift q hs β⟩ := by
    refine (Equiv.mk_congr ?_).trans ((r L (L⁻¹ * β)).trans ((Equiv.mk_congr ?_).trans
      ((equiv_shift_comm le_rfl hs (L⁻¹ * β) (cross _ 0 q (k + q))).trans (Equiv.mk_congr ?_))))
    · rw [h₁]; simp only [mul_assoc]
    · rw [c₁, hD]
    · rw [c₂, mul_assoc, ← map_mul, mul_inv_cancel_left]
  have hr : Equiv q ⟨k + q, β * twist _ q⟩
      ⟨k + q + q, cross _ 0 q q * shift q hs β⟩ := by
    refine (Equiv.mk_congr ?_).trans ((r (β * L'⁻¹) L').trans ((Equiv.mk_congr ?_).trans
      ((equiv_shift_comm le_rfl hs L'
        (cross _ 0 q q * (shift q hs β * (shift q hs L')⁻¹))).trans (Equiv.mk_congr ?_))))
    · rw [h₂]; simp only [mul_assoc]
    · rw [mul_assoc, c₃, ← hD' (β * L'⁻¹), c₄, map_mul, map_inv, mul_assoc]
    · group
  exact hl.trans hr.symm

/-- The strand at the place `l` passes under all those on its left up to the first place. -/
def ascent (n : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | l + 1 => ascent n l * gen n l

/-- The open strand at the place `l` goes once round all those on its left. -/
def passage (n l : ℕ) : BraidGroup n := ascent n l * path n 0 l

theorem isOpen_ascent {l : ℕ} (h : l < p) : IsOpen p fun n => ascent n l := by
  induction l with
  | zero => exact isOpen_one
  | succ l ih => exact (ih (by omega)).mul (isOpen_letter (by omega) true)

theorem isOpen_passage {l : ℕ} (h : l < p) : IsOpen p fun n => passage n l :=
  (isOpen_ascent h).mul (isOpen_path h)

theorem isOpen_path_pow {b : ℕ} (h : b < p) (k : ℕ) : IsOpen p fun n => path n a b ^ k := by
  induction k with
  | zero => simpa using isOpen_one
  | succ k ih => simpa [pow_succ] using ih.mul (isOpen_path h)

theorem twist_succ (hp : p ≤ n) :
    twist (n + 1) (p + 1) = path (n + 1) 1 p ^ p * passage (n + 1) p := by
  have step : ∀ j, j + 1 ≤ p →
      ascent (n + 1) j * path (n + 1) 0 p = path (n + 1) 1 p * ascent (n + 1) (j + 1) := by
    intro j hj
    induction j with
    | zero => simp [ascent, path_succ_left (show 0 < p by omega)]
    | succ j ih =>
      rw [ascent, mul_assoc, ← path_mul_gen (Nat.zero_le j) (by omega) (by omega), ← mul_assoc,
        ih (by omega), mul_assoc, ← ascent]
  have main : ∀ j, j ≤ p →
      path (n + 1) 0 p ^ j = path (n + 1) 1 p ^ j * ascent (n + 1) j := by
    intro j hj
    induction j with
    | zero => simp [ascent]
    | succ j ih => rw [pow_succ, ih (by omega), mul_assoc, step j hj, pow_succ, mul_assoc]
  rw [twist, Nat.add_sub_cancel, pow_succ, main p le_rfl, passage, mul_assoc]

/-- The passage of the last open strand commutes with braids on the strands after the first. -/
theorem equiv_passage_comm (hq : q ≤ n) (β : BraidGroup n) :
    Equiv (q + 1) ⟨n + 1, passage _ q * shift 1 (add_comm 1 n).le β⟩
      ⟨n + 1, shift 1 (add_comm 1 n).le β * passage _ q⟩ := by
  have key : ∀ {m r : ℕ} (γ : BraidGroup m), r ≤ m →
      Equiv r ⟨m, twist m r * γ⟩ ⟨m, γ * twist m r⟩ := by
    intro m r γ hr
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · exact .mk_congr (by simp [twist])
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + r := ⟨m - r, by omega⟩
      exact equiv_twist_comm hr' γ
  have hE : ∀ γ : BraidGroup n, cup 0 0 ⟨n, γ⟩ = ⟨n + 1, shift 1 (add_comm 1 n).le γ⟩ := fun γ => by
    simp [cup]
  have hs : shift 1 (add_comm 1 n).le (twist n q) = path (n + 1) 1 q ^ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq'
    · simp [twist]
    · rw [twist, map_pow, shift_path _ (by omega), add_zero, show 1 + (q - 1) = q by omega]
  have h₁ := (key β hq).cup (i := 0) (j := 0) (Nat.zero_le _) (Nat.zero_le _)
  simp only [hE, map_mul, hs] at h₁
  have h₂ := key (shift 1 (add_comm 1 n).le β) (show q + 1 ≤ n + 1 by omega)
  set S := shift 1 (add_comm 1 n).le β
  have ho := isOpen_path_pow (a := 1) (show q < q + 1 by omega) q
  refine (Equiv.mk_congr ?_).trans (((h₂.mul_left ho.inv).trans ((Equiv.mk_congr ?_).trans
    ((h₁.symm.mul ho.inv (isOpen_passage (show q < q + 1 by omega))).trans (.mk_congr ?_)))))
  · rw [twist_succ hq]; group
  · simp only [twist_succ hq, mul_assoc]
  · group

/-- Two crossings of the last open strand with the first closed one, at the top and undone at the
bottom, do not change a traced braid that misses that open strand. -/
theorem equiv_gen_gen_conj (hq : q + 1 ≤ n) (β : BraidGroup n) :
    Equiv (q + 1) ⟨n + 1, gen _ q * gen _ q *
        (path _ 0 q * shift 1 (add_comm 1 n).le β * (path _ 0 q)⁻¹) * ((gen _ q)⁻¹ * (gen _ q)⁻¹)⟩
      ⟨n + 1, path _ 0 q * shift 1 (add_comm 1 n).le β * (path _ 0 q)⁻¹⟩ := by
  have h₀ := equiv_passage_comm (show q ≤ n by omega) β
  have h₁ := equiv_passage_comm hq β
  set S := shift 1 (add_comm 1 n).le β
  have e : gen (n + 1) q * gen (n + 1) q =
      path (n + 1) 0 q * (passage _ q)⁻¹ * passage _ (q + 1) * (path (n + 1) 0 q)⁻¹ := by
    rw [passage, passage, ascent, path_succ (Nat.zero_le q)]
    group
  have h₂ : Equiv (q + 1) ⟨n + 1, passage _ (q + 1) * S * (passage _ (q + 1))⁻¹⟩ ⟨n + 1, S⟩ :=
    ((h₁.mul_right (isOpen_passage (show q + 1 < q + 1 + 1 by omega)).inv).trans
      (.mk_congr (by group))).mono (Nat.le_succ _)
  have h₃ : Equiv (q + 1) ⟨n + 1, (passage _ q)⁻¹ * S * passage _ q⟩ ⟨n + 1, S⟩ :=
    (Equiv.mk_congr (by group)).trans
      ((h₀.symm.mul_left (isOpen_passage (show q < q + 1 by omega)).inv).trans
        (.mk_congr (by group)))
  have hc := isOpen_path (a := 0) (show q < q + 1 by omega)
  refine (Equiv.mk_congr ?_).trans ((h₂.mul (hc.mul (isOpen_passage (show q < q + 1 by omega)).inv)
    ((isOpen_passage (show q < q + 1 by omega)).mul hc.inv)).trans ((Equiv.mk_congr ?_).trans
      (h₃.mul hc hc.inv)))
  · rw [show (gen (n + 1) q)⁻¹ * (gen (n + 1) q)⁻¹ = (gen (n + 1) q * gen (n + 1) q)⁻¹ by group, e]
    group
  · group

end Canon.TracedBraid
