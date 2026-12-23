import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Growth

/-!
# Elementary functions of small q-growth

Functions that a shift multiplies by a power `t ^ (a · n)`, such as geometric and Gaussian ones,
functions of one variable cut off at zero with a recursion of first order, and compositions of
them with integral linear forms.
-/

noncomputable section

namespace Canon.QHolonomicity

open Module Submodule

variable {K : Type*} [Field K] {t : Kˣ} {ι : Type*} [Fintype ι]

/-- A function that every shift multiplies by a scalar times a small power of `t`. -/
theorem isQBounded_of_shift (f : (ι → ℤ) → K) (N : ℕ)
    (h : ∀ m, ∀ b ∈ box ι m, ∃ c : K, ∃ a ∈ box ι (N * m),
      ∀ n, f (n + b) = c * ((t ^ (a ⬝ᵥ n) : Kˣ) : K) * f n) :
    IsQBounded t f := by
  refine ⟨(2 * N + 3) ^ Fintype.card ι, fun m => ?_⟩
  let u : box ι (m + N * m) → (ι → ℤ) → K := fun a => qShift t a.1 0 f
  have : FiniteDimensional K (span K (Set.range u)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  calc finrank K (growthSpace t f m) ≤ finrank K (span K (Set.range u)) := by
        refine Submodule.finrank_mono (growthSpace_le fun a ha b hb => ?_)
        obtain ⟨c, a', ha', hc⟩ := h m b hb
        have e : qShift t a b f = c • qShift t (a + a') 0 f := by
          ext n
          simp [hc, add_dotProduct, zpow_add₀ t.ne_zero]
          ring
        rw [e]
        exact smul_mem _ _ (subset_span ⟨⟨_, add_mem_box ha ha'⟩, rfl⟩)
    _ ≤ _ := finrank_range_le_card _
    _ ≤ (2 * N + 3) ^ Fintype.card ι * (m + 1) ^ Fintype.card ι := by
      classical
      rw [Fintype.card_coe, box, Fintype.card_piFinset, Finset.prod_const, ← mul_pow]
      refine Nat.pow_le_pow_left ?_ _
      rw [Int.card_Icc, show ((↑(m + N * m) : ℤ) + 1 - -↑(m + N * m)).toNat =
        2 * (m + N * m) + 1 by omega]
      calc 2 * (m + N * m) + 1 ≤ (2 * N + 3) * m + (2 * N + 3) := by
            linarith [show 0 ≤ m from Nat.zero_le m]
        _ = (2 * N + 3) * (m + 1) := by ring

/-- A geometric progression has small growth. -/
theorem isQBounded_zpow (ζ : Kˣ) :
    IsQBounded t fun x : Fin 1 → ℤ => ((ζ ^ x 0 : Kˣ) : K) :=
  isQBounded_of_shift _ 0 fun _ b _ => ⟨((ζ ^ b 0 : Kˣ) : K), 0, zero_mem_box _, fun n => by
    simp [zpow_add₀ ζ.ne_zero, mul_comm]⟩

/-- The function `t ^ (N x y)` has small growth. -/
theorem isQBounded_zpow_mul (N : ℤ) :
    IsQBounded t fun x : Fin 2 → ℤ => ((t ^ (N * x 0 * x 1) : Kˣ) : K) :=
  isQBounded_of_shift _ N.natAbs fun m b hb =>
    ⟨((t ^ (N * b 0 * b 1) : Kˣ) : K), ![N * b 1, N * b 0], mem_box.2 fun i => by
      have h0 := mem_box.1 hb 0
      have h1 := mem_box.1 hb 1
      fin_cases i <;> simp [abs_mul] <;>
        exact mul_le_mul_of_nonneg_left (by assumption) (abs_nonneg N), fun n => by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, ← Units.val_mul, ← zpow_add]
      congr 2
      ring⟩

/-- The functions `x ↦ t ^ (l x) G x` for `|l| ≤ L`, cut off at `2 m`. -/
def tailSpace (t : Kˣ) (m : ℕ) (G : ℤ → K) (L : ℕ) : Submodule K (ℤ → K) :=
  span K (Set.range fun l : Finset.Icc (-(L : ℤ)) L => fun x : ℤ =>
    if 2 * (m : ℤ) < x then ((t ^ (l.1 * x) : Kˣ) : K) * G x else 0)

theorem tailSpace_mul_mem {m L : ℕ} {G : ℤ → K} {k : ℤ} {L' : ℕ} (hL : L + k.natAbs ≤ L')
    {F : ℤ → K} (hF : F ∈ tailSpace t m G L) :
    (fun x => ((t ^ (k * x) : Kˣ) : K) * F x) ∈ tailSpace t m G L' := by
  induction hF using span_induction with
  | mem F hF =>
    obtain ⟨⟨l, hl⟩, rfl⟩ := hF
    rw [Finset.mem_Icc] at hl
    refine subset_span ⟨⟨k + l, Finset.mem_Icc.2 (by omega)⟩, funext fun x => ?_⟩
    dsimp only
    split_ifs
    · simp [add_mul, zpow_add₀ t.ne_zero, mul_assoc]
    · simp
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add F F' _ _ h h' =>
    simp only [Pi.add_apply, mul_add]
    exact add_mem h h'
  | smul c F _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
    exact smul_mem _ c h

/-- A function cut off at zero whose shifts are, far from zero, combinations of few powers of
`t ^ x` times one function. -/
theorem isQBounded_of_tail (f : ℤ → K) (hneg : ∀ x < 0, f x = 0) (L : ℕ)
    (h : ∀ m : ℕ, ∃ G : ℤ → K, ∀ b : ℤ, |b| ≤ m →
      (fun x : ℤ => if 2 * (m : ℤ) < x then f (x + b) else 0) ∈ tailSpace t m G (L * m)) :
    IsQBounded t fun x : Fin 1 → ℤ => f (x 0) := by
  classical
  refine ⟨2 * L + 11, fun m => ?_⟩
  obtain ⟨G, hG⟩ := h m
  let u : Finset.Icc (-(2 * m : ℤ)) (2 * m) → (Fin 1 → ℤ) → K :=
    fun p x => if x 0 = p.1 then 1 else 0
  let w : Finset.Icc (-(↑((L + 1) * m) : ℤ)) ↑((L + 1) * m) → (Fin 1 → ℤ) → K :=
    fun l x => if 2 * (m : ℤ) < x 0 then ((t ^ (l.1 * x 0) : Kˣ) : K) * G (x 0) else 0
  have : FiniteDimensional K (span K (Set.range (Sum.elim u w))) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  calc finrank K (growthSpace t (fun x : Fin 1 → ℤ => f (x 0)) m)
      ≤ finrank K (span K (Set.range (Sum.elim u w))) := by
        refine Submodule.finrank_mono (growthSpace_le fun a ha b hb => ?_)
        set F := qShift t a b fun x : Fin 1 → ℤ => f (x 0) with hF
        have hF' : ∀ x, F x = ((t ^ (a 0 * x 0) : Kˣ) : K) * f (x 0 + b 0) := fun x => by
          simp [hF, dotProduct]
        have hb0 := mem_box.1 hb 0
        have ha0 := mem_box.1 ha 0
        have hb0' := abs_le.1 hb0
        have ha0' := abs_le.1 ha0
        have hhead : ∀ x : Fin 1 → ℤ, F x = (∑ p, F (fun _ => p.1) • u p) x +
            if 2 * (m : ℤ) < x 0 then F x else 0 := by
          intro x
          have ex : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
          simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hx : 2 * (m : ℤ) < x 0
          · rw [if_pos hx, Finset.sum_eq_zero fun p _ => if_neg ?_, zero_add]
            have := Finset.mem_Icc.1 p.2
            omega
          · rw [if_neg hx, add_zero]
            by_cases hx' : -(2 * m : ℤ) ≤ x 0
            · rw [Finset.sum_eq_single ⟨x 0, Finset.mem_Icc.2 ⟨hx', by omega⟩⟩, if_pos rfl, ← ex]
              · intro p _ hp
                exact if_neg fun e => hp (Subtype.ext e.symm)
              · simp
            · rw [Finset.sum_eq_zero fun p _ => if_neg ?_, hF', hneg _ (by omega), mul_zero]
              have := Finset.mem_Icc.1 p.2
              omega
        rw [funext hhead]
        refine add_mem (sum_mem fun p _ => smul_mem _ _ (subset_span ⟨.inl p, rfl⟩)) ?_
        have key := tailSpace_mul_mem (k := a 0) (L' := (L + 1) * m)
          (by rw [add_mul, one_mul]; omega) (hG (b 0) hb0)
        have hmap : tailSpace t m G ((L + 1) * m) ≤
            (span K (Set.range (Sum.elim u w))).comap
              (LinearMap.funLeft K K fun x : Fin 1 → ℤ => x 0) :=
          span_le.2 (by rintro _ ⟨l, rfl⟩; exact subset_span ⟨.inr l, rfl⟩)
        have hk := hmap key
        rw [mem_comap] at hk
        convert hk using 1
        ext x
        simp [LinearMap.funLeft, hF']
    _ ≤ _ := finrank_range_le_card _
    _ ≤ (2 * L + 11) * (m + 1) ^ Fintype.card (Fin 1) := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Int.card_Icc, Int.card_Icc,
        Fintype.card_fin, pow_one,
        show ((2 * m : ℤ) + 1 - -(2 * m)).toNat = 4 * m + 1 by omega,
        show ((↑((L + 1) * m) : ℤ) + 1 - -↑((L + 1) * m)).toNat = 2 * ((L + 1) * m) + 1 by omega]
      calc 4 * m + 1 + (2 * ((L + 1) * m) + 1) ≤ (2 * L + 11) * m + (2 * L + 11) := by
            linarith [show 0 ≤ m from Nat.zero_le m]
        _ = (2 * L + 11) * (m + 1) := by ring

/-- The tail of the first-order recursion with the factor `α t ^ (M x) + β t ^ (N x)`. -/
theorem tailSpace_recursion (m : ℕ) (G : ℤ → K) {α β : K} {M N : ℤ} (F : ℕ → ℤ → K) (d : ℕ → ℤ)
    (h0 : ∀ x, F 0 x = if 2 * (m : ℤ) < x then G x else 0)
    (hs : ∀ s < 2 * m, ∀ x, F (s + 1) x =
      (α * ((t ^ (M * (x + d s)) : Kˣ) : K) + β * ((t ^ (N * (x + d s)) : Kˣ) : K)) * F s x) :
    ∀ s ≤ 2 * m, F s ∈ tailSpace t m G ((M.natAbs + N.natAbs) * s) := by
  intro s
  induction s with
  | zero =>
    refine fun _ => subset_span ⟨⟨0, by simp⟩, funext fun x => ?_⟩
    simp [h0]
  | succ s ih =>
    intro hle
    have h1 := ih (by omega)
    have h2 : M.natAbs ≤ M.natAbs + N.natAbs := Nat.le_add_right _ _
    have e : F (s + 1) = (α * ((t ^ (M * d s) : Kˣ) : K)) •
        (fun x => ((t ^ (M * x) : Kˣ) : K) * F s x) +
        (β * ((t ^ (N * d s) : Kˣ) : K)) • fun x => ((t ^ (N * x) : Kˣ) : K) * F s x := by
      ext x
      simp [hs s (by omega), mul_add, zpow_add₀ t.ne_zero]
      ring
    rw [e]
    exact add_mem (smul_mem _ _ (tailSpace_mul_mem (by rw [Nat.mul_succ]; omega) h1))
      (smul_mem _ _ (tailSpace_mul_mem (by rw [Nat.mul_succ]; omega) h1))

theorem tailSpace_mono {m L L' : ℕ} {G : ℤ → K} (h : L ≤ L') :
    tailSpace t m G L ≤ tailSpace t m G L' :=
  span_le.2 (by
    rintro _ ⟨⟨l, hl⟩, rfl⟩
    rw [Finset.mem_Icc] at hl
    exact subset_span ⟨⟨l, Finset.mem_Icc.2 (by omega)⟩, rfl⟩)

/-- A function cut off at zero with `f (x + 1) = (α t ^ (M x) + β t ^ (N x)) f x` from zero on. -/
theorem isQBounded_of_step (f : ℤ → K) (hneg : ∀ x < 0, f x = 0) (α β : K) (M N : ℤ)
    (hrec : ∀ x, 0 ≤ x → f (x + 1) =
      (α * ((t ^ (M * x) : Kˣ) : K) + β * ((t ^ (N * x) : Kˣ) : K)) * f x) :
    IsQBounded t fun x : Fin 1 → ℤ => f (x 0) := by
  refine isQBounded_of_tail f hneg ((M.natAbs + N.natAbs) * 2) fun m => ⟨fun x => f (x - m),
    fun b hb => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, b = -m + s := ⟨(b + m).toNat, by have := abs_le.1 hb; omega⟩
  have hs : s ≤ 2 * m := by have := abs_le.1 hb; omega
  refine tailSpace_mono (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs)
    (tailSpace_recursion (α := α) (β := β) m _
    (fun s x => if 2 * (m : ℤ) < x then f (x + (-m + s)) else 0) (fun s => -m + s)
    (fun x => ?_) (fun s _ x => ?_) s hs)
  · split_ifs <;> simp [sub_eq_add_neg]
  · split_ifs
    · rw [← hrec _ (by omega)]
      congr 1
      push_cast
      ring
    · simp

/-- A function cut off at zero with `f x = (α t ^ (M x) + β t ^ (N x)) f (x + 1)` from zero on. -/
theorem isQBounded_of_step_back (f : ℤ → K) (hneg : ∀ x < 0, f x = 0) (α β : K) (M N : ℤ)
    (hrec : ∀ x, 0 ≤ x → f x =
      (α * ((t ^ (M * x) : Kˣ) : K) + β * ((t ^ (N * x) : Kˣ) : K)) * f (x + 1)) :
    IsQBounded t fun x : Fin 1 → ℤ => f (x 0) := by
  refine isQBounded_of_tail f hneg ((M.natAbs + N.natAbs) * 2) fun m => ⟨fun x => f (x + m),
    fun b hb => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, b = m - s := ⟨(m - b).toNat, by have := abs_le.1 hb; omega⟩
  have hs : s ≤ 2 * m := by have := abs_le.1 hb; omega
  refine tailSpace_mono (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs)
    (tailSpace_recursion (α := α) (β := β) m _
    (fun s x => if 2 * (m : ℤ) < x then f (x + (m - s)) else 0) (fun s => (m : ℤ) - (s + 1 : ℕ))
    (fun x => ?_) (fun k hk x => ?_) s hs)
  · split_ifs <;> simp
  · split_ifs
    · rw [hrec _ (by omega)]
      congr 2
      push_cast
      ring
    · simp

/-- The composition with a linear form of a function of one variable of small growth. -/
theorem IsQBounded.comp_linearForm (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) {f : ℤ → K}
    (hf : IsQBounded t fun x : Fin 1 → ℤ => f (x 0)) (l : (ι → ℤ) →+ ℤ) (c : ℤ) :
    IsQBounded t fun n : ι → ℤ => f (l n + c) :=
  hf.comp_affine ht
    { toFun := fun n _ => l n
      map_zero' := by ext; simp
      map_add' := fun n n' => by ext; simp } fun _ => c

end Canon.QHolonomicity
