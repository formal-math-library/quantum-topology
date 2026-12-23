/-
Flag domination: along a flag of subspaces, all the forms of a system are dominated, at one
place, by as many of them as the dimension of the subspace.
-/
import Canon.Lemmas.SUnitEquation.AbsoluteValue
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Flag domination

Let `ℓ i`, `i : ι`, be linear forms on a vector space over the number field `K`, let `v` be a
place, and let `W 0 ≤ W 1 ≤ …` be subspaces with `W k` of dimension at most `k`.  On a subspace of
dimension less than `k`, any `k` forms satisfy a linear relation; the form whose coefficient is
largest, with respect to given weights, is then bounded at `v` by the other forms.  Removing one
form for each step of the flag, from the top, orders the forms so that on `W k` the first `k` of
them bound all the others, up to a constant that depends only on the number of forms
(`SUnitEquation.exists_equiv_forall_abv_le`).

For the forms of a system of integer matrices and the flag spanned by the first points of a
family this is `SUnitEquation.exists_equiv_forall_formAbv_le`: the tool that compares the
successive minima of a box with those of a box whose bounds are scaled, form by form, along a
minimal chain.

## Main results

* `SUnitEquation.exists_forall_abv_le_of_finrank_lt`: on a subspace of dimension less than their
  number, one of the forms is bounded by the others.
* `SUnitEquation.exists_equiv_forall_abv_le`: flag domination for linear forms.
* `SUnitEquation.exists_equiv_forall_formAbv_le`: flag domination for the forms of a system and
  the flag of a family of points.
-/

open NumberField Module

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {V : Type*} [AddCommGroup V] [Module K V]

/-- On a subspace of dimension less than their number, one of finitely many linear forms is
bounded by the others: for positive weights `b` there is an index `j₀` such that at every point
`x` of the subspace, if `|g j x|_v ≤ B * b j` for all `j ≠ j₀` then
`|g j₀ x|_v ≤ (n - 1) ^ m * B * b j₀`, with `n` the number of forms and `m` the multiplicity of
the place. -/
theorem exists_forall_abv_le_of_finrank_lt [FiniteDimensional K V] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (v : Place K S) (g : κ → V →ₗ[K] K) (W : Submodule K V)
    (hW : finrank K W < Fintype.card κ) (b : κ → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ j₀ : κ, ∀ x ∈ W, ∀ B : ℝ, 0 ≤ B → (∀ j, j ≠ j₀ → abv v (g j x) ≤ B * b j) →
      abv v (g j₀ x) ≤ ((Fintype.card κ - 1 : ℕ) : ℝ) ^ v.mult * B * b j₀ := by
  classical
  -- a non-zero linear relation between the forms on `W`
  have hlt : W.map (LinearMap.pi g) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have h1 : finrank K (W.map (LinearMap.pi g)) ≤ finrank K W := Submodule.finrank_map_le _ _
    rw [h, finrank_top, finrank_fintype_fun_eq_card] at h1
    omega
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  set α : κ → K := fun j => φ (Pi.single j 1) with hα
  have hφα : ∀ z : κ → K, φ z = ∑ j, z j * α j := fun z => by
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hα, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hrel : ∀ x ∈ W, ∑ j, g j x * α j = 0 := fun x hx => by
    have h1 : LinearMap.pi g x ∈ LinearMap.ker φ := hker (Submodule.mem_map_of_mem hx)
    rw [LinearMap.mem_ker, hφα] at h1
    exact h1
  have hne : ∃ j, α j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    refine hφ (LinearMap.ext fun z => ?_)
    rw [hφα, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero]
  obtain ⟨j₁, hj₁⟩ := hne
  -- the coefficient of largest weight
  obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => abv v (α j) * b j)
    ⟨j₁, Finset.mem_univ _⟩
  have hpos : 0 < abv v (α j₀) * b j₀ :=
    lt_of_lt_of_le (mul_pos (abv_pos hj₁) (hb j₁)) (hmax j₁ (Finset.mem_univ _))
  have hα₀ : 0 < abv v (α j₀) := by
    rcases (abv_nonneg v (α j₀)).eq_or_lt with h | h
    · rw [← h, zero_mul] at hpos
      exact absurd hpos (lt_irrefl _)
    · exact h
  refine ⟨j₀, fun x hx B hB hle => ?_⟩
  have h1 : g j₀ x * α j₀ = -∑ j ∈ Finset.univ.erase j₀, g j x * α j := by
    have h2 := hrel x hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h3 : abv v (g j₀ x) * abv v (α j₀) ≤
      ((Fintype.card κ - 1 : ℕ) : ℝ) ^ v.mult * (B * (abv v (α j₀) * b j₀)) := by
    rw [← abv_mul, h1, abv_neg]
    have h4 := abv_sum_le v (Finset.univ.erase j₀) (fun j => g j x * α j)
      (mul_nonneg hB hpos.le) (fun j hj => by
        rw [abv_mul]
        calc abv v (g j x) * abv v (α j) ≤ B * b j * abv v (α j) :=
              mul_le_mul_of_nonneg_right (hle j (Finset.ne_of_mem_erase hj)) (abv_nonneg v _)
          _ = B * (abv v (α j) * b j) := by ring
          _ ≤ B * (abv v (α j₀) * b j₀) :=
              mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ _)) hB)
    rwa [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ] at h4
  have h5 : abv v (g j₀ x) * abv v (α j₀) ≤
      (((Fintype.card κ - 1 : ℕ) : ℝ) ^ v.mult * B * b j₀) * abv v (α j₀) := by
    calc abv v (g j₀ x) * abv v (α j₀)
        ≤ ((Fintype.card κ - 1 : ℕ) : ℝ) ^ v.mult * (B * (abv v (α j₀) * b j₀)) := h3
      _ = (((Fintype.card κ - 1 : ℕ) : ℝ) ^ v.mult * B * b j₀) * abv v (α j₀) := by ring
  exact le_of_mul_le_mul_right h5 hα₀

/-- A transposition of two indices below `k` keeps the indices below `k' ≥ k` below `k'`. -/
private theorem swap_val_lt {M k k' : ℕ} (p q : Fin M) (hp : (p : ℕ) < k) (hq : (q : ℕ) < k)
    (hk : k ≤ k') (j : Fin M) (hj : (j : ℕ) < k') : (Equiv.swap p q j : ℕ) < k' := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The transposition of an index `p` below `k` with the index `k - 1` sends the indices below
`k` other than `p` to indices below `k - 1`. -/
private theorem swap_val_lt_pred {M k : ℕ} (p q : Fin M) (hp : (p : ℕ) < k)
    (hq : (q : ℕ) = k - 1) (j : Fin M) (hj : (j : ℕ) < k) (hjp : j ≠ p) :
    (Equiv.swap p q j : ℕ) < k - 1 := by
  have h1 : (j : ℕ) ≠ (p : ℕ) := fun h => hjp (Fin.ext h)
  rw [Equiv.swap_apply_def]
  split_ifs with h2 h3
  · exact absurd h2 hjp
  · have h4 : (j : ℕ) = (q : ℕ) := congrArg _ h3
    omega
  · have h4 : (j : ℕ) ≠ (q : ℕ) := fun h => h3 (Fin.ext h)
    omega

variable {ι : Type*} [Fintype ι]

/-- **Flag domination for linear forms.**  Let `W 0 ≤ W 1 ≤ …` be subspaces, `W k` of dimension
at most `k`, let `ℓ i` be linear forms and `a i` positive weights.  The forms can be put in an
order `τ` such that, at the place `v`, on `W k` the first `k` forms bound all the forms: if
`|ℓ (τ j) x|_v ≤ B * a (τ j)` for all `j < k`, then `|ℓ i x|_v ≤ ((M - 1)!) ^ m * B * a i` for
all `i`, where `M` is the number of forms and `m` the multiplicity of the place. -/
theorem exists_equiv_forall_abv_le [FiniteDimensional K V] (v : Place K S)
    (ℓ : ι → V →ₗ[K] K) (W : ℕ → Submodule K V) (hW : Monotone W)
    (hdim : ∀ k, finrank K (W k) ≤ k) (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ τ : Fin (Fintype.card ι) ≃ ι, ∀ (k : ℕ) (x : V), x ∈ W k → ∀ B : ℝ, 0 ≤ B →
      (∀ j : Fin (Fintype.card ι), (j : ℕ) < k → abv v (ℓ (τ j) x) ≤ B * a (τ j)) →
      ∀ i, abv v (ℓ i x) ≤ ((Fintype.card ι - 1).factorial : ℝ) ^ v.mult * B * a i := by
  classical
  generalize hM : Fintype.card ι = M at *
  -- the subspace `W 0` is zero
  have hzero : ∀ x ∈ W 0, x = 0 := fun x hx => by
    have h0 : W 0 = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (hdim 0))
    rw [h0] at hx
    exact (Submodule.mem_bot K).1 hx
  -- the forms are removed one by one, from the top: after `n` steps the levels `k ≥ M - n`
  have key : ∀ n, n + 1 ≤ M → ∃ τ : Fin M ≃ ι, ∀ (k : ℕ), M ≤ k + n → ∀ x ∈ W k,
      ∀ B : ℝ, 0 ≤ B → (∀ j : Fin M, (j : ℕ) < k → abv v (ℓ (τ j) x) ≤ B * a (τ j)) →
      ∀ i, abv v (ℓ i x) ≤ (((M - 1).descFactorial n : ℕ) : ℝ) ^ v.mult * B * a i := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨(Fintype.equivFinOfCardEq hM).symm, fun k hk x _ B _ h i => ?_⟩
      have h1 := h (Fintype.equivFinOfCardEq hM i) (lt_of_lt_of_le (Fin.is_lt _) (by omega))
      simpa using h1
    | succ n ih =>
      intro hn
      obtain ⟨τ, hτ⟩ := ih (by omega)
      -- the level `k = M - n`, where a form is removed
      obtain ⟨k, hk⟩ : ∃ k, k + n = M := ⟨M - n, by omega⟩
      have hkM : k ≤ M := by omega
      obtain ⟨j₀, hj₀⟩ := exists_forall_abv_le_of_finrank_lt v
        (fun j : Fin k => ℓ (τ (Fin.castLE hkM j))) (W (k - 1))
        (by rw [Fintype.card_fin]; exact lt_of_le_of_lt (hdim (k - 1)) (by omega))
        (fun j => a (τ (Fin.castLE hkM j))) (fun j => ha _)
      simp only [Fintype.card_fin] at hj₀
      set p : Fin M := Fin.castLE hkM j₀ with hp_def
      set q : Fin M := ⟨k - 1, by omega⟩ with hq_def
      have hp : (p : ℕ) < k := j₀.is_lt
      have hq : (q : ℕ) = k - 1 := rfl
      refine ⟨(Equiv.swap p q).trans τ, fun k' hk' x hx B hB h i => ?_⟩
      have hτ' : ∀ j, (Equiv.swap p q).trans τ (Equiv.swap p q j) = τ j := fun j => by
        rw [Equiv.trans_apply, Equiv.swap_apply_self]
      by_cases hkk : k ≤ k'
      · -- a level treated before: the same forms come first
        have h1 := hτ k' (by omega) x hx B hB (fun j hj => by
          have h2 := h (Equiv.swap p q j) (swap_val_lt p q hp (by omega) hkk j hj)
          rwa [hτ' j] at h2) i
        refine h1.trans ?_
        have h3 : (((M - 1).descFactorial n : ℕ) : ℝ) ≤
            (((M - 1).descFactorial (n + 1) : ℕ) : ℝ) := by
          rw [Nat.descFactorial_succ]
          exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
        have h4 : (((M - 1).descFactorial n : ℕ) : ℝ) ^ v.mult ≤
            (((M - 1).descFactorial (n + 1) : ℕ) : ℝ) ^ v.mult :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hB) (ha i).le
      · -- the new level `k - 1`: the form of index `p` is bounded by the others
        obtain rfl : k' = k - 1 := by omega
        have hother : ∀ j : Fin M, (j : ℕ) < k → j ≠ p →
            abv v (ℓ (τ j) x) ≤ B * a (τ j) := fun j hj hne => by
          have h4 := h (Equiv.swap p q j) (swap_val_lt_pred p q hp hq j hj hne)
          rwa [hτ' j] at h4
        have h2 : ∀ j : Fin M, (j : ℕ) < k →
            abv v (ℓ (τ j) x) ≤ ((k - 1 : ℕ) : ℝ) ^ v.mult * B * a (τ j) := by
          intro j hj
          by_cases hjp : j = p
          · rw [hjp]
            exact hj₀ x hx B hB fun j' hj' => hother (Fin.castLE hkM j') j'.is_lt
              fun h5 => hj' (Fin.castLE_injective hkM h5)
          · refine (hother j hj hjp).trans ?_
            have h6 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ v.mult :=
              one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k - 1))
            calc B * a (τ j) = 1 * (B * a (τ j)) := (one_mul _).symm
              _ ≤ ((k - 1 : ℕ) : ℝ) ^ v.mult * (B * a (τ j)) :=
                  mul_le_mul_of_nonneg_right h6 (mul_nonneg hB (ha _).le)
              _ = ((k - 1 : ℕ) : ℝ) ^ v.mult * B * a (τ j) := by ring
        have h3 := hτ k (by omega) x (hW (Nat.sub_le k 1) hx) _
          (mul_nonneg (by positivity) hB) h2 i
        have h7 : (((M - 1).descFactorial (n + 1) : ℕ) : ℝ) =
            ((k - 1 : ℕ) : ℝ) * (((M - 1).descFactorial n : ℕ) : ℝ) := by
          rw [Nat.descFactorial_succ, (by omega : M - 1 - n = k - 1), Nat.cast_mul]
        rw [h7, mul_pow]
        calc abv v (ℓ i x)
            ≤ (((M - 1).descFactorial n : ℕ) : ℝ) ^ v.mult *
                (((k - 1 : ℕ) : ℝ) ^ v.mult * B) * a i := h3
          _ = ((k - 1 : ℕ) : ℝ) ^ v.mult * (((M - 1).descFactorial n : ℕ) : ℝ) ^ v.mult * B *
                a i := by ring
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · refine ⟨(Fintype.equivFinOfCardEq hM).symm, fun k x hx B hB h i => ?_⟩
    exact (Fintype.card_eq_zero_iff.1 (hM.trans h0)).elim i
  · obtain ⟨τ, hτ⟩ := key (M - 1) (by omega)
    refine ⟨τ, fun k x hx B hB h i => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hzero x hx, map_zero, abv_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hB) (ha i).le
    · have h1 := hτ k (by omega) x hx B hB h i
      rwa [Nat.descFactorial_self] at h1

/-- **Flag domination.**  For the forms of the system `L v` at a place `v`, points `y 0, y 1, …`
and positive weights `a i`, the forms can be put in an order `τ` such that on the span of the
first `k` points the first `k` forms bound all the forms: if `|L_{v,τ j}(x)|_v ≤ B * a (τ j)`
for all `j < k`, then `|L_{v,i}(x)|_v ≤ ((M - 1)!) ^ m * B * a i` for all `i`, where `M` is the
number of forms and `m` the multiplicity of the place. -/
theorem exists_equiv_forall_formAbv_le (L : Place K S → Matrix ι ι ℤ) (v : Place K S)
    (y : Fin (Fintype.card ι) → ι → K) (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ τ : Fin (Fintype.card ι) ≃ ι, ∀ (k : ℕ) (x : ι → K),
      x ∈ Submodule.span K (y '' {j | (j : ℕ) < k}) → ∀ B : ℝ, 0 ≤ B →
        (∀ j : Fin (Fintype.card ι), (j : ℕ) < k → formAbv L v (τ j) x ≤ B * a (τ j)) →
        ∀ i, formAbv L v i x ≤ ((Fintype.card ι - 1).factorial : ℝ) ^ v.mult * B * a i := by
  classical
  have hℓ : ∀ i (x : ι → K),
      (∑ j, (L v i j : K) • (LinearMap.proj j : (ι → K) →ₗ[K] K)) x = ∑ j, (L v i j : K) * x j :=
    fun i x => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hmono : Monotone fun k : ℕ => Submodule.span K (y '' {j | (j : ℕ) < k}) :=
    fun k k' hkk' => Submodule.span_mono (Set.image_mono fun j hj => lt_of_lt_of_le hj hkk')
  have hdim : ∀ k, finrank K (Submodule.span K (y '' {j | (j : ℕ) < k})) ≤ k := fun k => by
    have h1 : y '' {j | (j : ℕ) < k} =
        ((Finset.univ.filter fun j : Fin (Fintype.card ι) => (j : ℕ) < k).image y :
          Finset (ι → K)) := by
      simp
    rw [h1]
    refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
    calc (Finset.univ.filter fun j : Fin (Fintype.card ι) => (j : ℕ) < k).card
        ≤ (Finset.range k).card :=
          Finset.card_le_card_of_injOn (fun j => (j : ℕ)) (fun j hj => by simpa using hj)
            Fin.val_injective.injOn
      _ = k := Finset.card_range k
  obtain ⟨τ, hτ⟩ := exists_equiv_forall_abv_le v
    (fun i => ∑ j, (L v i j : K) • (LinearMap.proj j : (ι → K) →ₗ[K] K)) _ hmono hdim a ha
  refine ⟨τ, fun k x hx B hB h i => ?_⟩
  have h1 := hτ k x hx B hB (fun j hj => by
    rw [hℓ]
    exact h j hj) i
  rwa [hℓ] at h1

end SUnitEquation
