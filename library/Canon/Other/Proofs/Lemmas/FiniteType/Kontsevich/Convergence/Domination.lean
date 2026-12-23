import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Majorant

/-!
# Domination of a product of chord rates by nearest partners

Each rate has singularities of order one half at all values, and of order one at some of them,
only where another chord touching that value lies nearer. Values that a chord can receive while
it is itself singular of order one at another stay apart by a fixed gap. Then the product of the
rates is bounded by one integrable function of each level, with a constant that depends on the
gap but not on the values.
-/

noncomputable section

open Finset

namespace Canon.Kontsevich

/-- A power less than one of `1` plus a sum is at most `1` plus the sum of the powers. -/
lemma one_add_sum_rpow_le {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (1 + ∑ i ∈ s, x i) ^ a ≤ 1 + ∑ i ∈ s, x i ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, add_left_comm, add_left_comm (1 : ℝ)]
    exact (Real.rpow_add_le_add_rpow (hx i)
      (add_nonneg zero_le_one (sum_nonneg fun j _ => hx j)) ha0.le ha1).trans
      (add_le_add le_rfl ih)

/-- The domination by nearest partners. The constant depends on the gap, the number of values, the
number of chords and `C` alone. -/
theorem exists_prod_le_of_partner (ι : Type*) [Fintype ι] (m : ℕ) {C g : ℝ} (hC : 0 ≤ C)
    (hg : 0 < g) :
    ∃ K, 0 ≤ K ∧ ∀ (v : ι → ℝ) (t f : Fin m → ℝ) (S : Fin m → Finset ι)
      (Touch : ι → Fin m → Prop),
      (∀ j i, t j ≠ v i) →
      (∀ j, 0 ≤ f j ∧ f j ≤ C * (1 + ∑ i, |t j - v i| ^ (-(1 / 2 : ℝ)) +
        ∑ i ∈ S j, |t j - v i|⁻¹)) →
      (∀ j, ∀ i ∈ S j, ∃ k, Touch i k ∧ |t k - v i| < |t j - v i|) →
      (∀ k i i', Touch i k → i' ∈ S k → i ≠ i' → g ≤ |v i - v i'|) →
      ∏ j, f j ≤ K * ∏ j, (1 + ∑ i, |t j - v i| ^ (-majorantExponent m)) := by
  classical
  set η : ℝ := 1 / (4 * (m + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηm : η * m ≤ 1 / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hη4 : η ≤ 1 / 4 := by
    rw [hη, div_le_iff₀ (by positivity)]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have ha : majorantExponent m = 1 - η := rfl
  set D : ℝ := max 1 (2 / g) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨Fintype.card (Fin m → Option (ι ⊕ ι)) * (C * D ^ (m + 1)) ^ m, by positivity,
    fun v t f S Touch hne hf hpart hgap => ?_⟩
  set G : Fin m → ℝ := fun j => 1 + ∑ i, |t j - v i| ^ (-majorantExponent m) with hG
  have hG0 : ∀ j, 0 ≤ G j := fun j =>
    add_nonneg zero_le_one (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  let term : Fin m → Option (ι ⊕ ι) → ℝ := fun j o => match o with
    | none => 1
    | some (.inl i) => |t j - v i| ^ (-(1 / 2 : ℝ))
    | some (.inr i) => if i ∈ S j then |t j - v i|⁻¹ else 0
  have hterm : ∀ j, f j ≤ C * ∑ o, term j o := fun j => (hf j).2.trans (le_of_eq (by
    rw [Fintype.sum_option, Fintype.sum_sum_type, add_assoc]
    simp [term, Finset.sum_ite_mem]))
  suffices H : ∀ σ : Fin m → Option (ι ⊕ ι),
      ∏ j, term j (σ j) ≤ (D ^ (m + 1)) ^ m * ∏ j, G j by
    calc ∏ j, f j ≤ ∏ j, (C * ∑ o, term j o) :=
          prod_le_prod (fun j _ => (hf j).1) fun j _ => hterm j
      _ = C ^ m * ∑ σ : Fin m → Option (ι ⊕ ι), ∏ j, term j (σ j) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.prod_sum]
      _ ≤ C ^ m * ∑ _σ : Fin m → Option (ι ⊕ ι), (D ^ (m + 1)) ^ m * ∏ j, G j :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => H σ) (by positivity)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]; ring
  intro σ
  by_cases hS : ∀ j i, σ j = some (.inr i) → i ∈ S j
  swap
  · push Not at hS
    obtain ⟨j, i, hσ, hi⟩ := hS
    rw [prod_eq_zero (mem_univ j) (by simp [hσ, term, hi])]
    exact mul_nonneg (by positivity) (prod_nonneg fun j _ => hG0 j)
  -- for each value the nearest chord touching it
  have hN : ∀ i, ∃ k? : Option (Fin m), (∀ k ∈ k?, Touch i k) ∧
      ∀ k, Touch i k → ∃ k' ∈ k?, |t k' - v i| ≤ |t k - v i| := fun i => by
    rcases (univ.filter (Touch i)).eq_empty_or_nonempty with he | he
    · refine ⟨none, by simp, fun k hk => ?_⟩
      exact absurd (mem_filter.2 ⟨mem_univ k, hk⟩) (he ▸ notMem_empty k)
    · obtain ⟨k, hk, hmin⟩ := (univ.filter (Touch i)).exists_min_image (fun k => |t k - v i|) he
      exact ⟨some k, fun k' hk' => Option.some_injective _ hk' ▸ (mem_filter.1 hk).2,
        fun k' hk' => ⟨k, rfl, hmin k' (mem_filter.2 ⟨mem_univ _, hk'⟩)⟩⟩
  choose N hNT hNmin using hN
  let own : Fin m → ℝ := fun j => match σ j with
    | none => 1
    | some (.inl i) => |t j - v i| ^ (-(1 / 2 : ℝ))
    | some (.inr i) => |t j - v i| ^ (-(1 - η))
  let pass : Fin m → Fin m → ℝ := fun j k => match σ j with
    | some (.inr i) => if N i = some k then |t k - v i| ^ (-η) else 1
    | _ => 1
  have hpass0 : ∀ j k, 0 ≤ pass j k := fun j k => by
    simp only [pass]; split <;> [split; skip] <;>
      first | exact zero_le_one | exact Real.rpow_nonneg (abs_nonneg _) _
  have hown0 : ∀ j, 0 ≤ own j := fun j => by
    simp only [own]; split <;> first | exact zero_le_one | exact Real.rpow_nonneg (abs_nonneg _) _
  have hstep : ∀ j, term j (σ j) ≤ own j * ∏ k, pass j k := by
    intro j
    rcases hσ : σ j with _ | i | i
    · simp [term, own, pass, hσ]
    · simp [term, own, pass, hσ]
    · obtain ⟨k, hk, hlt⟩ := hpart j i (hS j i hσ)
      obtain ⟨k', hk', hle⟩ := hNmin i k hk
      rw [Option.mem_def] at hk'
      simp only [term, own, pass, hσ, hS j i hσ, if_true, hk', Option.some.injEq, prod_ite_eq,
        mem_univ]
      have hpos : 0 < |t j - v i| := abs_pos.2 (sub_ne_zero.2 (hne j i))
      rw [← Real.rpow_neg_one, show (-1 : ℝ) = -(1 - η) + -η by ring, Real.rpow_add hpos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (abs_pos.2 (sub_ne_zero.2 (hne k' i))) (hle.trans hlt.le) (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hterm0 : ∀ j, 0 ≤ term j (σ j) := fun j => by
    simp only [term]
    split <;> first
      | exact zero_le_one
      | exact Real.rpow_nonneg (abs_nonneg _) _
      | (split <;> first | exact inv_nonneg.2 (abs_nonneg _) | exact le_rfl)
  refine (prod_le_prod (fun j _ => hterm0 j) fun j _ => hstep j).trans ?_
  rw [prod_mul_distrib, prod_comm, ← prod_mul_distrib,
    show (D ^ (m + 1)) ^ m = ∏ _k : Fin m, D ^ (m + 1) by simp, ← prod_mul_distrib]
  refine prod_le_prod (fun k _ => mul_nonneg (hown0 k) (prod_nonneg fun j _ => hpass0 j k))
    fun k _ => ?_
  set X : ℝ := 1 + ∑ i, |t k - v i|⁻¹ with hX
  have hX1 : 1 ≤ X := le_add_of_nonneg_right (sum_nonneg fun i _ => inv_nonneg.2 (abs_nonneg _))
  have hXi : ∀ i (e : ℝ), 0 ≤ e → |t k - v i| ^ (-e) ≤ X ^ e := fun i e he => by
    rw [Real.rpow_neg (abs_nonneg _), ← Real.inv_rpow (abs_nonneg _)]
    refine Real.rpow_le_rpow (inv_nonneg.2 (abs_nonneg _)) ?_ he
    linarith [single_le_sum (fun j _ => inv_nonneg.2 (abs_nonneg (t k - v j))) (mem_univ i)]
  have hXG : X ^ (1 - η) ≤ G k := by
    refine (one_add_sum_rpow_le univ (fun i => inv_nonneg.2 (abs_nonneg _)) (by linarith)
      (by linarith)).trans (le_of_eq ?_)
    simp only [hG, ha]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
  have hall : ∏ j, pass j k ≤ X ^ (η * m) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    refine (prod_le_prod (fun j _ => hpass0 j k) (g := fun _ => X ^ η) fun j _ => ?_).trans
      (by simp)
    simp only [pass]
    split
    · split
      · exact hXi _ _ hη0.le
      · exact Real.one_le_rpow hX1 hη0.le
    · exact Real.one_le_rpow hX1 hη0.le
  have hG1 : X ^ (η * m) ≤ G k :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hXG
  have hDm : 1 ≤ D ^ (m + 1) := one_le_pow₀ hD1
  rcases hσ : σ k with _ | i | i'
  · simp only [own, hσ, one_mul]
    exact (hall.trans hG1).trans (le_mul_of_one_le_left (hG0 k) hDm)
  · simp only [own, hσ]
    refine (mul_le_mul (hXi i _ (by norm_num)) hall (prod_nonneg fun j _ => hpass0 j k)
      (Real.rpow_nonneg (by linarith) _)).trans ?_
    rw [← Real.rpow_add (by linarith)]
    exact ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hXG).trans
      (le_mul_of_one_le_left (hG0 k) hDm)
  · simp only [own, hσ]
    rcases le_or_gt (g / 2) |t k - v i'| with hfar | hnear
    · have h1 : |t k - v i'| ^ (-(1 - η)) ≤ D := by
        rw [Real.rpow_neg (abs_nonneg _), ← Real.inv_rpow (abs_nonneg _)]
        refine (Real.rpow_le_rpow (inv_nonneg.2 (abs_nonneg _)) ?_ (by linarith)).trans
          (Real.rpow_le_self_of_one_le hD1 (by linarith))
        refine le_max_of_le_right ?_
        rw [← one_div_div g 2, ← one_div]
        exact one_div_le_one_div_of_le (half_pos hg) hfar
      exact (mul_le_mul h1 (hall.trans hG1) (prod_nonneg fun j _ => hpass0 j k)
        (by linarith)).trans (mul_le_mul_of_nonneg_right
          (le_self_pow₀ hD1 (Nat.succ_ne_zero m)) (hG0 k))
    · have h2 : ∏ j, pass j k ≤ D ^ m := by
        refine (prod_le_prod (fun j _ => hpass0 j k) (g := fun _ => D) fun j _ => ?_).trans
          (by simp)
        simp only [pass]
        split
        · rename_i i hσj
          split
          · rename_i hNk
            have hii : i ≠ i' := by
              rintro rfl
              obtain ⟨l, hl, hlt⟩ := hpart k i (hS k i hσ)
              obtain ⟨k', hk', hle⟩ := hNmin i l hl
              rw [Option.mem_def, hNk, Option.some.injEq] at hk'
              subst hk'
              linarith
            have hge : g / 2 ≤ |t k - v i| := by
              have := hgap k i i' (hNT i k hNk) (hS k i' hσ) hii
              linarith [abs_sub_le (v i) (t k) (v i'), abs_sub_comm (v i) (t k)]
            rw [Real.rpow_neg (abs_nonneg _), ← Real.inv_rpow (abs_nonneg _)]
            refine (Real.rpow_le_rpow (inv_nonneg.2 (abs_nonneg _)) ?_ hη0.le).trans
              (Real.rpow_le_self_of_one_le hD1 (by linarith))
            refine le_max_of_le_right ?_
            rw [← one_div_div g 2, ← one_div]
            exact one_div_le_one_div_of_le (half_pos hg) hge
          · exact hD1
        · exact hD1
      calc |t k - v i'| ^ (-(1 - η)) * ∏ j, pass j k ≤ G k * D ^ m :=
            mul_le_mul ((hXi i' _ (by linarith)).trans hXG) h2
              (prod_nonneg fun j _ => hpass0 j k) (hG0 k)
        _ ≤ D ^ (m + 1) * G k := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 m.le_succ) (hG0 k)

end Canon.Kontsevich
