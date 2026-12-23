import Canon.Lemmas.SUnitEquation.Determinant
import Canon.Lemmas.SUnitEquation.Minkowski
import Canon.Lemmas.SUnitEquation.MinkowskiSecond

/-!
# Davenport's lemma for boxes of `S`-integral points

Let `x 0, x 1, …` be a minimal chain of a box `A` with the successive minima `μ 0 ≤ μ 1 ≤ …`, and
let `ρ 0 ≥ ρ 1 ≥ … > 0` be such that `ρ k * μ k` increases.  Dividing the bounds of the box by
the `ρ k`, in an order `τ v` that depends on the place `v`, gives a box `A'` whose successive
minima are the `ρ k * μ k` up to constants, and in which every `S`-integral point outside the
span of `x 0, …, x (k - 1)` has gauge at least a constant times `ρ k * μ k`.

The order `τ v` is given by the domination of the forms along the flag of the chain: on the span
of `x 0, …, x (k - 1)` a bound for the forms `τ v 0, …, τ v (k - 1)` gives a bound for all forms,
up to a constant.  The upper
bound for the new minima follows from the weak form of Minkowski's second theorem for `A'` and
the determinant bound for `A`.

* `SUnitEquation.exists_equiv_davenport_of`: Davenport's lemma, from the monotonicity of the
  minima, the determinant bound, the domination along flags and the weak form of Minkowski's
  second theorem.
* `SUnitEquation.exists_equiv_davenport`: Davenport's lemma for forms with non-zero
  determinants.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι]

/-- **Davenport's lemma**, from the monotonicity of the minima of minimal chains, the
determinant bound, the domination of the forms along flags and the weak form of Minkowski's
second theorem.  For a minimal chain of the box `A` and positive reals `ρ 0 ≥ ρ 1 ≥ …` such that
`ρ k * μ k` increases, the bounds of the box can be divided by the `ρ k`, in an order `τ v`
depending on the place, so that the new box has the minima `ρ k * μ k` up to constants, and
every `S`-integral point outside the span of the first `k` points of the old chain has gauge at
least `c₃ * ρ k * μ k` in the new box. -/
theorem exists_equiv_davenport_of (L : Place K S → Matrix ι ι ℤ)
    (hmono : ∀ (A : Place K S → ι → ℝ) (c : MinimalChain L A), Monotone c.mu)
    (hN1 : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      ∀ (y : Fin (Fintype.card ι) → ι → K) (t : Fin (Fintype.card ι) → ℝ),
        LinearIndependent K y → (∀ k, InBox L A (t k) (y k)) →
        c₁ ≤ (∏ k, t k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i)
    (hN3 : ∃ C : ℝ, 0 < C ∧ ∀ (v : Place K S) (a : ι → ℝ), (∀ i, 0 < a i) →
      ∀ y : Fin (Fintype.card ι) → ι → K,
      ∃ τ : Fin (Fintype.card ι) ≃ ι, ∀ (k : ℕ) (x : ι → K),
        x ∈ Submodule.span K (y '' {j | (j : ℕ) < k}) → ∀ B : ℝ, 0 ≤ B →
        (∀ j : Fin (Fintype.card ι), (j : ℕ) < k → formAbv L v (τ j) x ≤ B * a (τ j)) →
        ∀ i, formAbv L v i x ≤ C * B * a i)
    (hN4 : ∃ C₂ : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) → ∀ c : MinimalChain L A,
      (∏ k, c.mu k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i ≤ C₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ C₃ : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      ∀ (c : MinimalChain L A) (ρ : Fin (Fintype.card ι) → ℝ), (∀ k, 0 < ρ k) → Antitone ρ →
        Monotone (fun k => ρ k * c.mu k) →
        ∃ τ : Place K S → (Fin (Fintype.card ι) ≃ ι),
          (∀ (k : Fin (Fintype.card ι)) (x : ι → K) (t : ℝ),
            InBox L (fun v i => A v i / ρ ((τ v).symm i)) t x → x ∉ c.flag k →
            c₃ * (ρ k * c.mu k) ≤ t) ∧
          ∀ (c' : MinimalChain L (fun v i => A v i / ρ ((τ v).symm i)))
            (k : Fin (Fintype.card ι)),
            c₃ * (ρ k * c.mu k) ≤ c'.mu k ∧ c'.mu k ≤ C₃ * (ρ k * c.mu k) := by
  classical
  obtain ⟨c₁, hc₁, h1⟩ := hN1
  obtain ⟨C, hC, h3⟩ := hN3
  obtain ⟨C₂, h4⟩ := hN4
  have hP : Nonempty (Place K S) := ⟨Sum.inl (Classical.arbitrary (InfinitePlace K))⟩
  have hs : Fintype.card (Place K S) ≠ 0 := Fintype.card_ne_zero
  set c₃ := C⁻¹ with hc₃def
  have hc₃ : 0 < c₃ := inv_pos.2 hC
  refine ⟨c₃, hc₃, max 1 (C₂ / c₁) / c₃ ^ (Fintype.card ι - 1), ?_⟩
  intro A hA c ρ hρ hanti hρμ
  choose τ hτ using fun v => h3 v (A v) (hA v) c.pt
  have hA' : ∀ v i, 0 < A v i / ρ ((τ v).symm i) := fun v i => div_pos (hA v i) (hρ _)
  -- the gauge of a point outside the span of the first `k` points
  have key : ∀ (k : Fin (Fintype.card ι)) (x : ι → K) (t : ℝ),
      InBox L (fun v i => A v i / ρ ((τ v).symm i)) t x → x ∉ c.flag k →
      c₃ * (ρ k * c.mu k) ≤ t := by
    intro k x t hx hxk
    have hex : ∃ n, x ∈ c.flag n := ⟨Fintype.card ι, by rw [c.flag_card]; trivial⟩
    have hn₀ : x ∈ c.flag (Nat.find hex) := Nat.find_spec hex
    have hkn : (k : ℕ) < Nat.find hex := by
      by_contra hle
      exact hxk (c.flag_mono (not_lt.1 hle) hn₀)
    have hnM : Nat.find hex ≤ Fintype.card ι :=
      Nat.find_min' hex (by rw [c.flag_card]; trivial)
    let k' : Fin (Fintype.card ι) := ⟨Nat.find hex - 1, by omega⟩
    have hkk' : k ≤ k' := Fin.le_def.2 (by show (k : ℕ) ≤ Nat.find hex - 1; omega)
    have hxnk' : x ∉ Submodule.span K (c.pt '' {j | j < k'}) := by
      have h5 : {j : Fin (Fintype.card ι) | j < k'} =
          {j : Fin (Fintype.card ι) | (j : ℕ) < Nat.find hex - 1} := by
        ext j
        show j < k' ↔ (j : ℕ) < Nat.find hex - 1
        rw [Fin.lt_def]
      rw [h5]
      exact Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    have hι : Nonempty ι := Fintype.card_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) k.2)
    have ht : 0 ≤ t := by
      obtain ⟨i⟩ := hι
      obtain ⟨v⟩ := hP
      have h5 := hx.2 v i
      have h6 : 0 ≤ formAbv L v i x := abv_nonneg v _
      by_contra hneg
      push Not at hneg
      have h7 : t * (A v i / ρ ((τ v).symm i)) < 0 := mul_neg_of_neg_of_pos hneg (hA' v i)
      linarith
    -- in the box `A` the point `x` has gauge at most `C * (t / ρ k')`
    have hB : ∀ (v : Place K S) (j : Fin (Fintype.card ι)), (j : ℕ) < Nat.find hex →
        formAbv L v (τ v j) x ≤ t / ρ k' * A v (τ v j) := by
      intro v j hj
      have hxj : formAbv L v (τ v j) x ≤ t * (A v (τ v j) / ρ ((τ v).symm (τ v j))) :=
        hx.2 v (τ v j)
      rw [Equiv.symm_apply_apply] at hxj
      have hjk' : j ≤ k' := Fin.le_def.2 (by show (j : ℕ) ≤ Nat.find hex - 1; omega)
      calc formAbv L v (τ v j) x ≤ t * (A v (τ v j) / ρ j) := hxj
        _ = t / ρ j * A v (τ v j) := by ring
        _ ≤ t / ρ k' * A v (τ v j) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht (hρ k') (hanti hjk'))
              (hA _ _).le
    have hbox : InBox L A (C * (t / ρ k')) x :=
      ⟨hx.1, fun v i => hτ v (Nat.find hex) x hn₀ (t / ρ k') (div_nonneg ht (hρ k').le)
        (hB v) i⟩
    have hμ : c.mu k' ≤ C * (t / ρ k') := c.le_of_notMem k' x _ hbox hxnk'
    have h8 : ρ k' * c.mu k' ≤ C * t := by
      calc ρ k' * c.mu k' ≤ ρ k' * (C * (t / ρ k')) := mul_le_mul_of_nonneg_left hμ (hρ k').le
        _ = C * t := by field_simp [(hρ k').ne']
    calc c₃ * (ρ k * c.mu k) ≤ c₃ * (ρ k' * c.mu k') :=
          mul_le_mul_of_nonneg_left (hρμ hkk') hc₃.le
      _ ≤ c₃ * (C * t) := mul_le_mul_of_nonneg_left h8 hc₃.le
      _ = t := by rw [hc₃def, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  refine ⟨τ, key, fun c' k => ?_⟩
  -- the lower bound for the new minima
  have hlow : ∀ k : Fin (Fintype.card ι), c₃ * (ρ k * c.mu k) ≤ c'.mu k := by
    intro k
    obtain ⟨j, hjk, hj⟩ : ∃ j : Fin (Fintype.card ι), j ≤ k ∧ c'.pt j ∉ c.flag k := by
      by_contra hcon
      push Not at hcon
      have hli : LinearIndependent K fun j : {j : Fin (Fintype.card ι) // j ≤ k} => c'.pt j :=
        c'.linearIndependent.comp _ Subtype.val_injective
      have hle : Submodule.span K (Set.range fun j : {j : Fin (Fintype.card ι) // j ≤ k} =>
          c'.pt j) ≤ c.flag k :=
        Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hcon j j.2)
      have h5 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hli] at h5
      have h6 := c.finrank_flag_le k
      have h7 : Fintype.card {j : Fin (Fintype.card ι) // j ≤ k} = (k : ℕ) + 1 := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun j : Fin (Fintype.card ι) => j ≤ k) = Finset.Iic k := by
          ext j; simp
        rw [this, Fin.card_Iic]
      omega
    exact (key k (c'.pt j) (c'.mu j) (c'.inBox j) hj).trans (hmono _ c' hjk)
  refine ⟨hlow k, ?_⟩
  -- the upper bound
  have hμpos : ∀ j, 0 < c.mu j := by
    have h5 := h1 A hA c.pt c.mu c.linearIndependent c.inBox
    have hV : 0 < ∏ v, ∏ i, A v i := Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => hA v i
    have h6 : (∏ j, c.mu j) ^ Fintype.card (Place K S) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h5
      linarith
    have h7 : ∏ j, c.mu j ≠ 0 := fun h0 => h6 (by rw [h0, zero_pow hs])
    intro j
    exact lt_of_le_of_ne (c.mu_nonneg hA j)
      (Ne.symm (Finset.prod_ne_zero_iff.1 h7 j (Finset.mem_univ j)))
  have hρμpos : ∀ j, 0 < ρ j * c.mu j := fun j => mul_pos (hρ j) (hμpos j)
  have hμ'pos : ∀ j, 0 < c'.mu j := fun j =>
    lt_of_lt_of_le (mul_pos hc₃ (hρμpos j)) (hlow j)
  set s := Fintype.card (Place K S) with hsdef
  set V := ∏ v, ∏ i, A v i with hVdef
  have hV : 0 < V := Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => hA v i
  have hPρ : 0 < ∏ j, ρ j := Finset.prod_pos fun j _ => hρ j
  have hPμ : 0 < ∏ j, c.mu j := Finset.prod_pos fun j _ => hμpos j
  have hPμ' : 0 < ∏ j, c'.mu j := Finset.prod_pos fun j _ => hμ'pos j
  have hvol : ∏ v, ∏ i, A v i / ρ ((τ v).symm i) = V / (∏ j, ρ j) ^ s := by
    have h5 : ∀ v : Place K S, ∏ i, A v i / ρ ((τ v).symm i) = (∏ i, A v i) / ∏ j, ρ j := by
      intro v
      rw [Finset.prod_div_distrib, Equiv.prod_comp (τ v).symm ρ]
    rw [Finset.prod_congr rfl fun v _ => h5 v, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ]
  have hN4' := h4 _ hA' c'
  rw [hvol] at hN4'
  have hN1' : c₁ ≤ (∏ j, c.mu j) ^ s * V := h1 A hA c.pt c.mu c.linearIndependent c.inBox
  set D := max 1 (C₂ / c₁) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hpow : (∏ j, c'.mu j) ^ s ≤ (D * ((∏ j, ρ j) * ∏ j, c.mu j)) ^ s := by
    have h5 : (∏ j, c'.mu j) ^ s * V ≤ C₂ * (∏ j, ρ j) ^ s := by
      have := hN4'
      rwa [← mul_div_assoc, div_le_iff₀ (pow_pos hPρ s)] at this
    have hC₂ : 0 ≤ C₂ := by
      by_contra hneg
      push Not at hneg
      have h6 : C₂ * (∏ j, ρ j) ^ s < 0 := mul_neg_of_neg_of_pos hneg (pow_pos hPρ s)
      have h7 : 0 < (∏ j, c'.mu j) ^ s * V := mul_pos (pow_pos hPμ' s) hV
      linarith
    have h6 : (∏ j, c'.mu j) ^ s * c₁ ≤ C₂ * (∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s := by
      calc (∏ j, c'.mu j) ^ s * c₁ ≤ (∏ j, c'.mu j) ^ s * ((∏ j, c.mu j) ^ s * V) :=
            mul_le_mul_of_nonneg_left hN1' (pow_pos hPμ' s).le
        _ = (∏ j, c'.mu j) ^ s * V * (∏ j, c.mu j) ^ s := by ring
        _ ≤ C₂ * (∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s :=
            mul_le_mul_of_nonneg_right h5 (pow_pos hPμ s).le
    have h7 : (∏ j, c'.mu j) ^ s ≤ C₂ / c₁ * ((∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
      calc (∏ j, c'.mu j) ^ s * c₁ ≤ C₂ * (∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s := h6
        _ = C₂ * ((∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s) := by ring
    have h8 : 0 ≤ (∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s :=
      (mul_pos (pow_pos hPρ s) (pow_pos hPμ s)).le
    calc (∏ j, c'.mu j) ^ s ≤ C₂ / c₁ * ((∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s) := h7
      _ ≤ D * ((∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h8
      _ ≤ D ^ s * ((∏ j, ρ j) ^ s * (∏ j, c.mu j) ^ s) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hD1 hs) h8
      _ = (D * ((∏ j, ρ j) * ∏ j, c.mu j)) ^ s := by rw [mul_pow, mul_pow]
  have hprod : ∏ j, c'.mu j ≤ D * ∏ j, ρ j * c.mu j := by
    have h5 : 0 ≤ D * ((∏ j, ρ j) * ∏ j, c.mu j) :=
      mul_nonneg (le_trans zero_le_one hD1) (mul_pos hPρ hPμ).le
    have := le_of_pow_le_pow_left₀ hs h5 hpow
    rwa [← Finset.prod_mul_distrib] at this
  -- isolate the factor of index `k`
  have hk : k ∈ (Finset.univ : Finset (Fin (Fintype.card ι))) := Finset.mem_univ k
  set E := ∏ j ∈ Finset.univ.erase k, ρ j * c.mu j with hE
  have hEpos : 0 < E := Finset.prod_pos fun j _ => hρμpos j
  have herase : c₃ ^ (Fintype.card ι - 1) * E ≤ ∏ j ∈ Finset.univ.erase k, c'.mu j := by
    have h5 : ∏ j ∈ Finset.univ.erase k, c₃ * (ρ j * c.mu j) = c₃ ^ (Fintype.card ι - 1) * E := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hk,
        Finset.card_univ, Fintype.card_fin]
    rw [← h5]
    exact Finset.prod_le_prod (fun j _ => (mul_pos hc₃ (hρμpos j)).le) fun j _ => hlow j
  have h9 : c'.mu k * (c₃ ^ (Fintype.card ι - 1) * E) ≤ D * (ρ k * c.mu k * E) := by
    calc c'.mu k * (c₃ ^ (Fintype.card ι - 1) * E)
        ≤ c'.mu k * ∏ j ∈ Finset.univ.erase k, c'.mu j :=
          mul_le_mul_of_nonneg_left herase (hμ'pos k).le
      _ = ∏ j, c'.mu j := Finset.mul_prod_erase _ _ hk
      _ ≤ D * ∏ j, ρ j * c.mu j := hprod
      _ = D * (ρ k * c.mu k * E) := by rw [← Finset.mul_prod_erase _ _ hk]
  have hc₃pow : 0 < c₃ ^ (Fintype.card ι - 1) := pow_pos hc₃ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₃pow]
  have h10 : c'.mu k * c₃ ^ (Fintype.card ι - 1) * E ≤ D * (ρ k * c.mu k) * E := by
    calc c'.mu k * c₃ ^ (Fintype.card ι - 1) * E
        = c'.mu k * (c₃ ^ (Fintype.card ι - 1) * E) := by ring
      _ ≤ D * (ρ k * c.mu k * E) := h9
      _ = D * (ρ k * c.mu k) * E := by ring
  exact le_of_mul_le_mul_right h10 hEpos

/-- Flag domination with one constant for all places: the constant `((M - 1)!) ^ 2`, where `M`
is the number of forms. -/
theorem exists_pos_forall_exists_equiv_forall_formAbv_le (L : Place K S → Matrix ι ι ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Place K S) (a : ι → ℝ), (∀ i, 0 < a i) →
      ∀ y : Fin (Fintype.card ι) → ι → K,
      ∃ τ : Fin (Fintype.card ι) ≃ ι, ∀ (k : ℕ) (x : ι → K),
        x ∈ Submodule.span K (y '' {j | (j : ℕ) < k}) → ∀ B : ℝ, 0 ≤ B →
        (∀ j : Fin (Fintype.card ι), (j : ℕ) < k → formAbv L v (τ j) x ≤ B * a (τ j)) →
        ∀ i, formAbv L v i x ≤ C * B * a i := by
  have hfac : (1 : ℝ) ≤ ((Fintype.card ι - 1).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  refine ⟨((Fintype.card ι - 1).factorial : ℝ) ^ 2, pow_pos (lt_of_lt_of_le one_pos hfac) 2,
    fun v a ha y => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_equiv_forall_formAbv_le L v y a ha
  refine ⟨τ, fun k x hx B hB hj i => (hτ k x hx B hB hj i).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hfac v.mult_le_two) hB) (ha i).le

/-- (GN-N5) **Davenport's lemma.**  For a minimal chain of the box `A` and positive reals
`ρ 0 ≥ ρ 1 ≥ …` such that `ρ k * μ k` increases, the bounds of the box can be divided by the
`ρ k`, in an order `τ v` depending on the place, so that the new box has the minima `ρ k * μ k`
up to constants, and every `S`-integral point outside the span of the first `k` points of the
old chain has gauge at least `c₃ * ρ k * μ k` in the new box. -/
theorem exists_equiv_davenport [DecidableEq ι] (L : Place K S → Matrix ι ι ℤ)
    (hL : ∀ v, (L v).det ≠ 0) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ C₃ : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      ∀ (c : MinimalChain L A) (ρ : Fin (Fintype.card ι) → ℝ), (∀ k, 0 < ρ k) → Antitone ρ →
        Monotone (fun k => ρ k * c.mu k) →
        ∃ τ : Place K S → (Fin (Fintype.card ι) ≃ ι),
          (∀ (k : Fin (Fintype.card ι)) (x : ι → K) (t : ℝ),
            InBox L (fun v i => A v i / ρ ((τ v).symm i)) t x → x ∉ c.flag k →
            c₃ * (ρ k * c.mu k) ≤ t) ∧
          ∀ (c' : MinimalChain L (fun v i => A v i / ρ ((τ v).symm i)))
            (k : Fin (Fintype.card ι)),
            c₃ * (ρ k * c.mu k) ≤ c'.mu k ∧ c'.mu k ≤ C₃ * (ρ k * c.mu k) := by
  obtain ⟨C₁, hC₁⟩ := exists_ne_zero_inBox L hL
  exact exists_equiv_davenport_of L (fun _ c => c.mu_mono)
    (exists_pos_le_of_linearIndependent L hL) (exists_pos_forall_exists_equiv_forall_formAbv_le L)
    (exists_prod_mu_le_of_forall_exists_ne_zero_inBox L hL hC₁)

end SUnitEquation
