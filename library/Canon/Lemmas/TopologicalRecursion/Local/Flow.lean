/-
The loop operators along the flow of the Chern characters.
-/
import Canon.Lemmas.TopologicalRecursion.Local.ModeOperators

/-!
# The flow of the loop operators

Let `R = exp (∑ a l z ^ l)`, with only odd `l`, have coefficients `r`.  The modes of the field at
the ramification point, moved by `R`, are `∑ m, u ^ m r m T (n + m)`, and the loop operator of
level `j` is the normally ordered coefficient of their square, with its anomaly.  If the series `S`
moves by the generators, `∂ u S = ∑ l, l a l u ^ (l - 1) gen l 1`, and its loop equations hold at
`u = 0`, then they hold for all `u`.

## Main definitions

* `TopologicalRecursion.Local.modeNum`: the numbers `(2 i + 1)!!`, continued to negative `i`.
* `TopologicalRecursion.Local.IsExpSeries`: `r` is the exponential of the odd series `a`.
* `TopologicalRecursion.Local.levelCoeff`, `TopologicalRecursion.Local.loopOp`.

## Main results

* `TopologicalRecursion.Local.loopOp_one_eq_zero`: the loop equations along the flow.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp

/-- `(2 i + 1)!!` for `i ≥ 0` and `(-1) ^ k / (2 k - 1)!!` at `i = -1 - k`. -/
def modeNum (i : ℤ) : ℂ :=
  if 0 ≤ i then ∏ p ∈ Finset.range (i.toNat + 1), (2 * (p : ℂ) + 1)
  else (-1) ^ (-1 - i).toNat / ∏ p ∈ Finset.range (-1 - i).toNat, (2 * (p : ℂ) + 1)

theorem modeNum_zero : modeNum 0 = 1 := by
  simp [modeNum]

theorem modeNum_neg_one : modeNum (-1) = 1 := by
  simp [modeNum]

/-- The sequence `r` is the exponential of the series with the coefficients `a`, all odd. -/
structure IsExpSeries (a r : ℕ → ℂ) : Prop where
  zero : r 0 = 1
  succ : ∀ m : ℕ, ((m : ℂ) + 1) * r (m + 1) =
    ∑ L ∈ Finset.range (m + 1), ((L : ℂ) + 1) * a (L + 1) * r (m - L)
  even : ∀ l : ℕ, Even l → a l = 0

/-- The coefficient of `u ^ M` in the product of the moved modes `i` and `s - i`, `s = j + M - 2`. -/
def levelCoeff (r : ℕ → ℂ) (j M : ℕ) (i : ℤ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1),
    r m * r (M - m) * modeNum (i - m) * modeNum ((j : ℤ) + M - 2 - i - (M - m : ℕ))

theorem levelCoeff_symm (r : ℕ → ℂ) (j M : ℕ) (i : ℤ) :
    levelCoeff r j M ((j : ℤ) + M - 2 - i) = levelCoeff r j M i := by
  rw [levelCoeff, levelCoeff, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := Finset.mem_range.1 hm
  rw [show M + 1 - 1 - m = M - m by omega, show M - (M - m) = m by omega,
    show ((j : ℤ) + M - 2 - ((j : ℤ) + M - 2 - i) - (m : ℕ)) = i - m by ring]
  ring

/-- The anomaly of the loop operator. -/
def loopConst (r : ℕ → ℂ) (j M : ℕ) : ℂ :=
  if j = 1 ∧ M = 0 then 1 / 4 else if j = 0 ∧ M = 1 then r 1 else 0

/-- The loop operator of level `j`. -/
def loopOp (S : Series) (r : ℕ → ℂ) (j : ℕ) (F : Series) : Series :=
  uSum fun M => quad S ((j : ℤ) + M - 2) (levelCoeff r j M) F + loopConst r j M • (hbar * F)

/-- The generator of the flow, `∑ l, l a l u ^ (l - 1) gen l`. -/
def flowGen (S : Series) (a : ℕ → ℂ) (F : Series) : Series :=
  uSum fun L => (((L : ℂ) + 1) * a (L + 1)) • gen S (L + 1) F

/-- The derivative in `u` twisted by `exp (S / ħ)`, times `ħ`. -/
def flowDeriv (S F : Series) : Series :=
  hbar * dU F + dU S * F

/-! ### Sums over powers of `u` and the operators -/

/-- The two kinds of sums commute. -/
theorem qSum_uSum (Y : ℕ → ℕ → Series) :
    qSum (fun d => uSum (Y d)) = uSum fun M => qSum fun d => Y d M := by
  classical
  ext n
  obtain ⟨s, hs, h1⟩ := exists_timeSupport_subset n
  have hn : n flowVar < n flowVar + 1 := Nat.lt_succ_self _
  have e1 : ∀ d, shiftedTime d * uSum (Y d) = uSum fun M => shiftedTime d * Y d M :=
    fun d => (uSum_mul_left _ _).symm
  rw [coeff_qSum_eq_sum _ hs h1, coeff_uSum_eq_sum _ hn, map_sum, map_sum]
  simp only [e1, coeff_uSum_eq_sum _ hn, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← map_sum, ← Finset.mul_sum, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [coeff_qSum_eq_sum _ (n := p.2) ?_ h1]
  intro e he
  refine hs (mem_timeSupport.2 fun h => mem_timeSupport.1 he ?_)
  rw [← Finset.mem_antidiagonal.1 hp, Finsupp.add_apply] at h
  omega

/-- An iterated sum over powers of `u`. -/
theorem uSum_uSum (W : ℕ → ℕ → Series) :
    uSum (fun L => uSum (W L)) = uSum fun N => ∑ L ∈ Finset.range (N + 1), W L (N - L) := by
  classical
  ext n
  have e : ∀ L M, L + M ≤ n flowVar →
      coeff (n - single flowVar L - single flowVar M) (W L M) =
        coeff (n - single flowVar (L + M)) (W L M) := by
    intro L M _
    rw [tsub_tsub, Finsupp.single_add]
  simp only [coeff_uSum, map_sum, Finsupp.tsub_apply, Finsupp.single_eq_same]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => (⟨p.1 + p.2, p.1⟩ : (_ : ℕ) × ℕ))
    (fun q _ => (⟨q.2, q.1 - q.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · intro p hp
    simp
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    simp [Nat.add_sub_cancel' (by omega : q.2 ≤ q.1)]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    rw [e p.1 p.2 (by omega), Nat.add_sub_cancel_left]

theorem uSum_smul (c : ℂ) (Y : ℕ → Series) : uSum (fun M => c • Y M) = c • uSum Y := by
  simp only [smul_eq_C_mul, uSum_mul_left]

theorem uSum_zero : uSum (fun _ => 0) = 0 := by
  ext n
  simp [coeff_uSum]

theorem uSum_finset_sum {ι : Type*} (t : Finset ι) (Y : ι → ℕ → Series) :
    uSum (fun M => ∑ i ∈ t, Y i M) = ∑ i ∈ t, uSum (Y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [uSum_zero]
  | insert i t hi ih => simp only [Finset.sum_insert hi, uSum_add, ih]

variable {S : Series} {a r : ℕ → ℂ}

theorem quad_uSum (s : ℤ) (C : ℤ → ℂ) (Y : ℕ → Series) :
    quad S s C (uSum Y) = uSum fun M => quad S s C (Y M) := by
  have h : (fun d : ℕ => if 0 ≤ s + 1 + d then
      (2 * (-1 : ℂ) ^ d * C (-1 - d)) • twist S (s + 1 + d).toNat (uSum Y) else 0) =
      fun d : ℕ => uSum fun M => if 0 ≤ s + 1 + d then
        (2 * (-1 : ℂ) ^ d * C (-1 - d)) • twist S (s + 1 + d).toNat (Y M) else 0 := by
    funext d
    split_ifs <;> simp [twist_uSum, uSum_smul, uSum_zero]
  simp only [quad]
  rw [h, qSum_uSum]
  simp only [twist_uSum, ← uSum_smul, ← uSum_mul_left, ← uSum_finset_sum, uSum_add]
  split_ifs <;> simp [uSum_zero, uSum_smul]

theorem gen_uSum (l : ℕ) (Y : ℕ → Series) :
    gen S l (uSum Y) = uSum fun M => gen S l (Y M) := by
  have hneg : ∀ Z : ℕ → Series, uSum (fun M => -Z M) = -uSum Z := fun Z => by
    rw [← neg_one_smul ℂ (uSum Z), ← uSum_smul]
    exact congrArg uSum (funext fun d => (neg_one_smul ℂ (Z d)).symm)
  simp only [gen, twist_uSum, qSum_uSum, ← uSum_smul, ← uSum_finset_sum, uSum_add, hneg]

/-! ### The twisted derivative in `u` -/

theorem flowDeriv_one : flowDeriv S 1 = dU S := by
  simp [flowDeriv, Derivation.map_one_eq_zero]

theorem flowDeriv_twist (k : ℕ) (F : Series) :
    flowDeriv S (twist S k F) = twist S k (flowDeriv S F) := by
  simp only [flowDeriv, twist, map_add, dT_hbar_mul, dU_hbar_mul]
  simp only [Derivation.leibniz, smul_eq_mul, dT, dU]
  rw [pderiv_comm flowVar (timeVar k) F, pderiv_comm flowVar (timeVar k) S]
  ring

theorem flowDeriv_smul (c : ℂ) (F : Series) : flowDeriv S (c • F) = c • flowDeriv S F := by
  simp only [flowDeriv, Derivation.map_smul, mul_smul_comm, smul_add]

theorem flowDeriv_qSum (Y : ℕ → Series) :
    flowDeriv S (qSum Y) = qSum fun d => flowDeriv S (Y d) := by
  simp only [flowDeriv, dU_qSum, qSum_add, qSum_mul_left]

theorem flowDeriv_shiftedTime_mul (d : ℕ) (F : Series) :
    flowDeriv S (shiftedTime d * F) = shiftedTime d * flowDeriv S F := by
  simp only [flowDeriv, Derivation.leibniz, dU_shiftedTime, smul_eq_mul]
  ring

theorem flowDeriv_quad (s : ℤ) (C : ℤ → ℂ) (F : Series) :
    flowDeriv S (quad S s C F) = quad S s C (flowDeriv S F) := by
  have hadd : ∀ G H : Series, flowDeriv S (G + H) = flowDeriv S G + flowDeriv S H := fun G H => by
    simp only [flowDeriv, map_add]
    ring
  have h0 : flowDeriv S 0 = 0 := by simp [flowDeriv]
  have hsum : ∀ (t : Finset ℕ) (G : ℕ → Series),
      flowDeriv S (∑ i ∈ t, G i) = ∑ i ∈ t, flowDeriv S (G i) := fun t G => by
    simp only [flowDeriv, map_sum, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [quad, hadd, hsum, flowDeriv_smul, flowDeriv_twist, flowDeriv_qSum,
    apply_ite (flowDeriv S), h0, flowDeriv_shiftedTime_mul]

theorem flowDeriv_uSum (Y : ℕ → Series) :
    flowDeriv S (uSum Y) = uSum (fun M => flowDeriv S (Y M)) +
      hbar * uSum fun M => ((M : ℂ) + 1) • Y (M + 1) := by
  simp only [flowDeriv, dU_uSum, uSum_add, uSum_mul_left]
  ring

/-! ### The loop equations along the flow -/

/-- The recursion of the exponential moves the coefficients of the loop operator. -/
theorem levelCoeff_succ (hr : IsExpSeries a r) (j N : ℕ) (i : ℤ) :
    ((N : ℂ) + 1) * levelCoeff r j (N + 1) i = ∑ L ∈ Finset.range (N + 1),
      ((L : ℂ) + 1) * a (L + 1) *
        (levelCoeff r j (N - L) (i - (L + 1 : ℕ)) + levelCoeff r j (N - L) i) := by
  set s : ℤ := (j : ℤ) + (N + 1 : ℕ) - 2 with hs
  set f : ℕ → ℕ → ℂ := fun m m' => modeNum (i - m) * modeNum (s - i - m') with hf
  have hder : ∀ m : ℕ, (m : ℂ) * r m =
      ∑ L ∈ Finset.range m, ((L : ℂ) + 1) * a (L + 1) * r (m - 1 - L) := by
    intro m
    cases m with
    | zero => simp
    | succ m => simpa using hr.succ m
  have hsplit : ((N : ℂ) + 1) * levelCoeff r j (N + 1) i =
      (∑ m ∈ Finset.range (N + 2), (m : ℂ) * r m * r (N + 1 - m) * f m (N + 1 - m)) +
        ∑ m ∈ Finset.range (N + 2), r (N + 1 - m) * ((m : ℂ) * r m) * f (N + 1 - m) m := by
    rw [← Finset.sum_range_reflect (fun m => r (N + 1 - m) * ((m : ℂ) * r m) * f (N + 1 - m) m),
      ← Finset.sum_add_distrib, levelCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ N + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [show N + 2 - 1 - m = N + 1 - m by omega, Nat.sub_sub_self hm']
    have e : ((N + 1 - m : ℕ) : ℂ) = (N : ℂ) + 1 - m := by
      rw [Nat.cast_sub hm']
      push_cast
      ring
    simp only [hf, hs, e]
    ring
  rw [hsplit]
  simp only [mul_add, Finset.sum_add_distrib, levelCoeff, Finset.mul_sum]
  simp only [hder, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  congr 1
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => (⟨p.2, p.1 - 1 - p.2⟩ : (_ : ℕ) × ℕ))
      (fun q _ => (⟨q.2 + q.1 + 1, q.1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp [show p.1 - 1 - p.2 + p.2 + 1 = p.1 by omega]
    · intro q hq
      simp
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [show N - p.2 - (p.1 - 1 - p.2) = N + 1 - p.1 by omega]
      simp only [hf, hs]
      rw [show i - (p.2 + 1 : ℕ) - ((p.1 - 1 - p.2 : ℕ) : ℤ) = i - p.1 by omega,
        show (j : ℤ) + (N - p.2 : ℕ) - 2 - (i - (p.2 + 1 : ℕ)) - ((N + 1 - p.1 : ℕ) : ℤ) =
          (j : ℤ) + (N + 1 : ℕ) - 2 - i - ((N + 1 - p.1 : ℕ) : ℤ) by omega]
      ring
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => (⟨p.2, N + 1 - p.1⟩ : (_ : ℕ) × ℕ))
      (fun q _ => (⟨N + 1 - q.2, q.1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp [show N + 1 - (N + 1 - p.1) = p.1 by omega]
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp [show N + 1 - (N + 1 - q.2) = q.2 by omega]
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [show N - p.2 - (N + 1 - p.1) = p.1 - 1 - p.2 by omega]
      simp only [hf, hs]
      rw [show (j : ℤ) + (N - p.2 : ℕ) - 2 - i - ((p.1 - 1 - p.2 : ℕ) : ℤ) =
          (j : ℤ) + (N + 1 : ℕ) - 2 - i - (p.1 : ℤ) by omega]
      ring

/-- The flow moves a loop operator as the commutator with its generator. -/
theorem flowDeriv_loopOp (hr : IsExpSeries a r) (j : ℕ) (F : Series) :
    flowDeriv S (loopOp S r j F) + loopOp S r j (flowGen S a F) =
      loopOp S r j (flowDeriv S F) + flowGen S a (loopOp S r j F) := by
  set Z : ℕ → Series → Series := fun M G =>
    quad S ((j : ℤ) + M - 2) (levelCoeff r j M) G + loopConst r j M • (hbar * G) with hZ
  have hloop : ∀ G, loopOp S r j G = uSum fun M => Z M G := fun G => rfl
  have hZd : ∀ M G, flowDeriv S (Z M G) = Z M (flowDeriv S G) := by
    intro M G
    have e : flowDeriv S (hbar * G) = hbar * flowDeriv S G := by
      simp only [flowDeriv, dU_hbar_mul]
      ring
    simp only [hZ]
    rw [show flowDeriv S (quad S ((j : ℤ) + M - 2) (levelCoeff r j M) G +
        loopConst r j M • (hbar * G)) = flowDeriv S (quad S ((j : ℤ) + M - 2) (levelCoeff r j M) G) +
        flowDeriv S (loopConst r j M • (hbar * G)) by simp only [flowDeriv, map_add]; ring,
      flowDeriv_quad, flowDeriv_smul, e]
  have hZu : ∀ M (Y : ℕ → Series), Z M (uSum Y) = uSum fun L => Z M (Y L) := by
    intro M Y
    simp only [hZ, quad_uSum, ← uSum_mul_left, ← uSum_smul, uSum_add]
  set b : ℕ → ℂ := fun L => ((L : ℂ) + 1) * a (L + 1) with hb
  have hZs : ∀ M (c : ℂ) G, Z M (c • G) = c • Z M G := by
    intro M c G
    simp only [hZ, quad, twist_smul, mul_smul_comm, smul_add]
    rw [show (fun d : ℕ => if 0 ≤ (j : ℤ) + M - 2 + 1 + d then
      (2 * (-1 : ℂ) ^ d * levelCoeff r j M (-1 - d)) •
        c • twist S ((j : ℤ) + M - 2 + 1 + d).toNat G else 0) = fun d : ℕ =>
      c • if 0 ≤ (j : ℤ) + M - 2 + 1 + d then (2 * (-1 : ℂ) ^ d * levelCoeff r j M (-1 - d)) •
        twist S ((j : ℤ) + M - 2 + 1 + d).toNat G else 0 from funext fun d => by
        split_ifs <;> simp [smul_comm c], qSum_smul]
    simp only [Finset.smul_sum, smul_comm c]
    congr 2
    split_ifs <;> simp [smul_comm c]
  rw [hloop, flowDeriv_uSum]
  simp only [hZd, hloop]
  simp only [flowGen, gen_uSum, hZu, hZs, ← uSum_smul]
  rw [uSum_uSum fun L M => b L • gen S (L + 1) (Z M F),
    uSum_uSum fun M L => b L • Z M (gen S (L + 1) F)]
  rw [add_assoc]
  congr 1
  rw [← uSum_mul_left, ← uSum_add]
  congr 1
  funext N
  rw [← Finset.sum_range_reflect (fun L => b (N - L) • Z L (gen S (N - L + 1) F))]
  rw [Nat.add_sub_cancel]
  have hstep : ∀ L ∈ Finset.range (N + 1), b L • gen S (L + 1) (Z (N - L) F) =
      b L • Z (N - L) (gen S (L + 1) F) +
        hbar * (quad S ((j : ℤ) + (N + 1 : ℕ) - 2) (fun i => b L *
          (levelCoeff r j (N - L) (i - (L + 1 : ℕ)) + levelCoeff r j (N - L) i)) F +
          (b L * if (j : ℤ) + (N - L : ℕ) - 2 = -2 ∧ L + 1 = 1 then
            levelCoeff r j (N - L) (-1) else 0) • (hbar * F)) := by
    intro L hL
    have hLN : L ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hL)
    rcases Nat.even_or_odd (L + 1) with he | ho
    · have hb0 : b L = 0 := by simp [hb, hr.even _ he]
      have h : quad S ((j : ℤ) + (N + 1 : ℕ) - 2) (fun _ => 0) F = 0 := by
        simpa using quad_const_mul_coeff (S := S) ((j : ℤ) + (N + 1 : ℕ) - 2) 0 (fun _ => 0) F
      push_cast at h
      simp [hb0, h]
    · have hs : -2 ≤ (j : ℤ) + (N - L : ℕ) - 2 := by omega
      simp only [hZ]
      rw [gen_add, gen_smul, gen_hbar_mul, gen_quad ho hs _ (levelCoeff_symm r j _),
        show (j : ℤ) + (N - L : ℕ) - 2 + (L + 1 : ℕ) = (j : ℤ) + (N + 1 : ℕ) - 2 by omega,
        quad_const_mul_coeff]
      simp only [mul_ite, mul_zero, ite_smul, zero_smul, smul_add, mul_add, mul_smul_comm,
        mul_smul, smul_ite, smul_zero]
      split_ifs <;> simp <;> ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun L hL => by
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.1 (Finset.mem_range.1 hL))]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← quad_sum_coeff, ← Finset.sum_smul]
  simp only [hZ, smul_add, ← quad_const_mul_coeff, smul_smul]
  congr 2
  · funext i
    exact levelCoeff_succ hr j N i
  · rw [Finset.sum_eq_single 0 (fun L _ hL => by simp [hL]) (by simp)]
    simp only [loopConst, hb, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
      Nat.sub_zero, Nat.cast_zero, zero_add, Nat.add_eq_right]
    rcases eq_or_ne j 0 with rfl | hj
    · rcases eq_or_ne N 0 with rfl | hN
      · have h1 : r 1 = a 1 := by simpa [hr.zero] using hr.succ 0
        simp [levelCoeff, hr.zero, modeNum_neg_one, h1]
      · simp [hN]
    · simp [hj, show ¬((j : ℤ) + N = 0) by omega]

/-- All coefficients up to the power `M` of `u` vanish. -/
def VanishesUpTo (M : ℕ) (F : Series) : Prop :=
  ∀ n : Var →₀ ℕ, n flowVar ≤ M → coeff n F = 0

theorem VanishesUpTo.mul_left {M : ℕ} {F : Series} (h : VanishesUpTo M F) (G : Series) :
    VanishesUpTo M (G * F) := by
  classical
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [h p.2 (le_trans ?_ hn), mul_zero]
  rw [← Finset.mem_antidiagonal.1 hp, Finsupp.add_apply]
  omega

theorem VanishesUpTo.twist {M : ℕ} {F : Series} (h : VanishesUpTo M F) (k : ℕ) :
    VanishesUpTo M (twist S k F) := by
  have hd : VanishesUpTo M (dT k F) := fun n hn => by
    rw [coeff_pderiv, h _ (by simpa using hn), zero_mul]
  intro n hn
  rw [Local.twist, map_add, hd.mul_left hbar n hn, h.mul_left _ n hn, add_zero]

theorem VanishesUpTo.flowGen {M : ℕ} {F : Series} (h : VanishesUpTo M F) (a : ℕ → ℂ) :
    VanishesUpTo M (flowGen S a F) := by
  intro n hn
  have hle : ∀ m : Var →₀ ℕ, m ≤ n → m flowVar ≤ M := fun m hm => le_trans (hm flowVar) hn
  have hg : ∀ l, ∀ m, m ≤ n → coeff m (gen S l F) = 0 := by
    intro l m hm
    rw [gen, map_add, map_neg, coeff_qSum, map_smul, map_sum]
    simp only [map_smul]
    rw [(h.twist (1 + l)) m (hle m hm), Finset.sum_eq_zero fun d _ =>
      (h.twist (d + l)) _ (hle _ (le_trans tsub_le_self hm)), Finset.sum_eq_zero fun i _ => by
      rw [((h.twist (l - 1 - i)).twist i) m (hle m hm), smul_zero]]
    simp
  rw [Local.flowGen, coeff_uSum]
  refine Finset.sum_eq_zero fun L _ => ?_
  rw [map_smul, hg _ _ tsub_le_self, smul_zero]

/-- A solution of the linear flow that vanishes at `u = 0` vanishes. -/
theorem eq_zero_of_flowDeriv_eq {F : Series} (hF : flowDeriv S F = flowGen S a F)
    (h0 : ∀ n : Var →₀ ℕ, n flowVar = 0 → coeff n F = 0) : F = 0 := by
  have h : ∀ M, VanishesUpTo M F := by
    intro M
    induction M with
    | zero => exact fun n hn => h0 n (Nat.le_zero.1 hn)
    | succ M ih =>
      intro n hn
      rcases Nat.lt_or_ge (n flowVar) (M + 1) with hlt | hge
      · exact ih n (Nat.lt_succ_iff.1 hlt)
      set n' := n - single flowVar 1 + single genusVar 1 with hn'
      have hn'u : n' flowVar ≤ M := by
        simp [hn']
        omega
      have h1 : coeff n' (flowDeriv S F) = coeff n' (flowGen S a F) := by rw [hF]
      rw [flowDeriv, map_add, ih.mul_left _ n' hn'u, ih.flowGen a n' hn'u, add_zero, hbar,
        coeff_X_mul', if_pos (by simp [hn']), hn', add_tsub_cancel_right, coeff_pderiv,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))] at h1
      rcases mul_eq_zero.1 h1 with h1 | h1
      · exact h1
      · exact absurd h1 (Nat.cast_add_one_ne_zero _)
  ext n
  simpa using h (n flowVar) n le_rfl

/-- **The loop equations along the flow.** -/
theorem loopOp_one_eq_zero (hr : IsExpSeries a r) (hS : dU S = flowGen S a 1) (j : ℕ)
    (h0 : ∀ n : Var →₀ ℕ, n flowVar = 0 → coeff n (loopOp S r j 1) = 0) :
    loopOp S r j 1 = 0 := by
  refine eq_zero_of_flowDeriv_eq (S := S) (a := a) ?_ h0
  have h := flowDeriv_loopOp (S := S) hr j 1
  rw [flowDeriv_one, hS] at h
  rw [← add_right_inj (loopOp S r j (flowGen S a 1)), add_comm, h]

end TopologicalRecursion.Local
