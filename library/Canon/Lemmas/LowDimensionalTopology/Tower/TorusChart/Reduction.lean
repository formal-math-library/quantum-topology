/-
Every paired disc on a torus gives a chart.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Fold
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.NormalForms
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.SideCount

/-!
# Reduction to the normal forms

Folding and merging remove two sides at a time.  When neither applies, every vertex is the end of
at least three sides, so by the count of sides on a torus four or six sides remain, opposite ones
paired.

## Main results

* `LowDimensionalTopology.Tower.PairedDisc.exists_chart`.
-/

open Set Metric Relation Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W} {n K : ℕ}

/-- Four sides without a fold have opposite ones paired. -/
theorem pair_eq_of_four {p : Fin 4 → Fin 4} (hinv : ∀ i, p (p i) = i) (hne : ∀ i, p i ≠ i)
    (h1 : ∀ i, p i + 1 ≠ i) (i : Fin 4) : p i = i + 2 := by
  have c : p i ≠ i + 1 := fun e => h1 (i + 1) (by rw [← e, hinv, e])
  have key : ∀ i j : Fin 4, j ≠ i → j + 1 ≠ i → j ≠ i + 1 → j = i + 2 := by decide
  exact key i (p i) (hne i) (h1 i) c

/-- Six sides without a fold or merge have opposite ones paired. -/
theorem pair_eq_of_six_aux : ∀ a b c d e f : Fin 3,
    let p : Fin 6 → Fin 6 := fun i => i + 2 + (![a, b, c, d, e, f] i).castLE (by norm_num)
    (∀ i, p (p i) = i) → (∀ i, p (p i + 1) + 1 ≠ i) → ∀ i, p i = i + 3 := by
  decide

/-- Six sides without a fold or merge have opposite ones paired. -/
theorem pair_eq_of_six {p : Fin 6 → Fin 6} (hinv : ∀ i, p (p i) = i) (hne : ∀ i, p i ≠ i)
    (h1 : ∀ i, p i + 1 ≠ i) (h2 : ∀ i, p (p i + 1) + 1 ≠ i) (i : Fin 6) : p i = i + 3 := by
  have hoff : ∀ i, ∃ k : Fin 3, p i = i + 2 + k.castLE (by norm_num) := fun i => by
    have a := hne i
    have b := h1 i
    have c : p i ≠ i + 1 := fun e => h1 (i + 1) (by rw [← e, hinv, e])
    have key : ∀ i j : Fin 6, j ≠ i → j + 1 ≠ i → j ≠ i + 1 →
        ∃ k : Fin 3, j = i + 2 + k.castLE (by norm_num) := by decide
    exact key i (p i) a b c
  choose k hk using hoff
  have e : p = fun i => i + 2 + (![k 0, k 1, k 2, k 3, k 4, k 5] i).castLE (by norm_num) :=
    funext fun i => by
      rw [show ![k 0, k 1, k 2, k 3, k 4, k 5] = k from funext fun j => by fin_cases j <;> rfl]
      exact hk i
  subst e
  exact pair_eq_of_six_aux _ _ _ _ _ _ hinv h2 i

/-- **Reduction.**  A paired disc on a torus gives a chart. -/
theorem PairedDisc.exists_chart {c : C(ℂ, T)} (hc : IsLatticeCover c) :
    ∀ {n K : ℕ} (_ : PairedDisc T n K), ∃ (e : ℂ → W) (d : W → ℂ), Continuous e ∧ range e = T ∧
      (∀ z w, e z = e w ↔ ∃ a b : ℤ, z - w = a + b * I) ∧
      HasPiecesOn (chartBound (stepBound ^ n * K)) e (Icc 0 1 ×ℂ Icc 0 1) ∧
      HasPiecesOn (chartBound (stepBound ^ n * K)) d T ∧
      ∀ x ∈ T, e (d x) = x ∧ d x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K D
    have h2 := D.two_lt hc
    have : NeZero n := ⟨by omega⟩
    have hpos : 1 ≤ stepBound := by unfold stepBound coneBound; norm_num
    have hstep : ∀ (m : ℕ), m + 2 = n → ∀ D' : PairedDisc T m (stepBound * (stepBound * K)),
        ∃ (e : ℂ → W) (d : W → ℂ), Continuous e ∧ range e = T ∧
          (∀ z w, e z = e w ↔ ∃ a b : ℤ, z - w = a + b * I) ∧
          HasPiecesOn (chartBound (stepBound ^ n * K)) e (Icc 0 1 ×ℂ Icc 0 1) ∧
          HasPiecesOn (chartBound (stepBound ^ n * K)) d T ∧
          ∀ x ∈ T, e (d x) = x ∧ d x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
      rintro m rfl D'
      obtain ⟨e, d, h1, h2, h3, h4, h5, h6⟩ := ih m (by omega) D'
      have e' : stepBound ^ m * (stepBound * (stepBound * K)) = stepBound ^ (m + 2) * K := by ring
      rw [e'] at h4 h5
      exact ⟨e, d, h1, h2, h3, h4, h5, h6⟩
    by_cases hfold : ∃ i, D.pair i + 1 = i
    · obtain ⟨i, hi⟩ := hfold
      obtain ⟨D₁, h₁⟩ := D.exists_rotate (D.pair i)
      have h01 : D₁.pair 0 = 1 := by
        rw [h₁, zero_add, D.pair_pair]; exact sub_eq_iff_eq_add.2 (by rw [add_comm]; exact hi.symm)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨D₂⟩ := D₁.exists_fold (by omega) h01
      exact hstep m rfl D₂
    push Not at hfold
    by_cases hmerge : ∃ i, D.pair (D.pair i + 1) + 1 = i
    · obtain ⟨i, hi⟩ := hmerge
      obtain ⟨D₁, h₁⟩ := D.exists_rotate (i - 1)
      have hpred : D.pair (i - 1) = D.pair i + 1 := by
        conv_lhs => rw [show i - 1 = D.pair (D.pair i + 1) from sub_eq_iff_eq_add.2 hi.symm]
        exact D.pair_pair _
      have a1 : D₁.pair 1 = D.pair i + 1 - i := by
        rw [h₁, add_sub_cancel]; abel
      have a0 : D₁.pair 0 = D₁.pair 1 + 1 := by
        rw [a1, h₁, zero_add, hpred]; abel
      have n0 : D₁.pair 1 ≠ 0 := fun e => hfold i (by rw [a1, sub_eq_zero] at e; exact e)
      have v1 : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have n1 : (D₁.pair 1 : ℕ) ≠ 1 := fun e => D₁.pair_ne 1 (Fin.ext (by rw [e, v1]))
      have hlast : (D₁.pair 1 : ℕ) + 1 < n := by
        by_contra h
        apply D₁.pair_ne 0
        rw [a0]
        exact Fin.ext (by
          rw [Fin.val_add, v1, show (D₁.pair 1 : ℕ) + 1 = n by
            have := (D₁.pair 1).isLt; omega, Nat.mod_self, Fin.val_zero])
      have hp : 2 ≤ (D₁.pair 1 : ℕ) := by
        have : (D₁.pair 1 : ℕ) ≠ 0 := fun e => n0 (Fin.ext (by simpa using e))
        omega
      have a0' : (D₁.pair 0 : ℕ) = (D₁.pair 1 : ℕ) + 1 := by
        rw [a0, Fin.val_add, v1, Nat.mod_eq_of_lt hlast]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨D₂⟩ := D₁.exists_merge hp rfl a0'
      exact hstep m rfl D₂
    push Not at hmerge
    classical
    have h3 : 3 * D.vertices.card ≤ n := by
      have hsame : ∀ i, D.map (side n (D.pair i + 1) 0) = D.map (side n i 0) := fun i => by
        rw [D.map_side i 0 (left_mem_Icc.2 zero_le_one), sub_zero]
        refine congrArg D.map (Eq.symm ?_)
        rw [side, show ((D.pair i : ℕ) : ℝ) + 1 = ((D.pair i + 1 : ℕ) : ℝ) + 0 by push_cast; ring]
        exact perimeter_eq_side (by rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]) 0
      refine le_of_le_of_eq ?_ (Fintype.card_fin n)
      rw [mul_comm, ← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := fun i => D.map (side n i 0)) (t := D.vertices)
          fun i _ => D.map_side_zero_mem i, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      set j := D.pair i + 1 with hj
      calc 3 = Finset.card {i, j, D.pair j + 1} := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (hfold j).symm]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(hfold i).symm, (hmerge i).symm⟩
        _ ≤ _ := Finset.card_le_card fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hk with rfl | rfl | rfl
            exacts [rfl, hsame i, (hsame j).trans (hsame i)]
    have hev : Even n := by
      have := Finset.sum_involution (s := Finset.univ) (f := fun _ : Fin n => (1 : ZMod 2))
        (fun i _ => D.pair i) (fun _ _ => by decide) (fun i _ _ => D.pair_ne i)
        (fun _ _ => Finset.mem_univ _) fun i _ => D.pair_pair i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at this
      exact (ZMod.natCast_eq_zero_iff_even).1 this
    have hle := D.card_le hc
    have h1' : 1 ≤ stepBound ^ n := Nat.one_le_pow _ _ hpos
    have hbd : chartBound K ≤ chartBound (stepBound ^ n * K) := by
      unfold chartBound; gcongr; exact Nat.le_mul_of_pos_left K h1'
    obtain rfl | rfl : n = 4 ∨ n = 6 := by obtain ⟨m, rfl⟩ := hev; omega
    · obtain ⟨e, d, h1, h2, h3, h4, h5, h6⟩ :=
        D.exists_chart_of_four (pair_eq_of_four D.pair_pair D.pair_ne hfold)
      exact ⟨e, d, h1, h2, h3, h4.mono hbd, h5.mono hbd, h6⟩
    · obtain ⟨e, d, h1, h2, h3, h4, h5, h6⟩ :=
        D.exists_chart_of_six (pair_eq_of_six D.pair_pair D.pair_ne hfold hmerge)
      exact ⟨e, d, h1, h2, h3, h4.mono hbd, h5.mono hbd, h6⟩

end LowDimensionalTopology.Tower
