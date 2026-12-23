/-
The weights of level at most `k` of a Cartan datum, and the positivity of the projector traces.
-/
import Canon.Verlinde.Basic
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.PositiveRoots

/-!
# Weights of level at most `k` and positivity of the projector traces

A Cartan datum that has a weight of level at most `k` is of finite type and has a highest root
`θ`, and for such a weight `σ` and every positive root `β` the number `2 (β, σ + ρ)` lies
strictly between `0` and `(k + h^∨) (θ, θ)`.  So the angles of the sines in the projector trace
`S_{0σ}²` lie strictly between `0` and `π`, and the projector trace is positive.

## Main results

* `Verlinde.LevelWeights.isGreatest_highestRoot`: a datum with a weight of level at most `k` is
  of finite type and its highest root is the greatest root.
* `Verlinde.LevelWeights.projectorTrace_pos`: the projector traces at the weights of level at
  most `k` are positive.
-/

namespace Verlinde

namespace LevelWeights

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

omit [Fintype I] in
/-- The dominant weights of a datum on a nonempty index type are infinitely many. -/
theorem infinite_setOf_isDominant [Nonempty I] : {x : I → ℤ | C.IsDominant x}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun (n : ℕ) (_ : I) => (n : ℤ)) ?_ ?_
  · intro m n h
    have := congrFun h (Classical.arbitrary I)
    simpa using this
  · intro n i
    exact Int.natCast_nonneg n

/-- A datum with a weight `σ` of level at most `k` is of finite type, its highest root `θ` is
the greatest of its roots, and `σ` is dominant with `2 (θ, σ + ρ) < (k + h^∨) (θ, θ)`. -/
theorem isGreatest_highestRoot (k : ℕ) {σ : I → ℤ} (hσ : σ ∈ levelWeights C k) :
    C.IsFiniteType ∧ IsGreatest C.roots C.highestRoot ∧ C.IsDominant σ ∧
      2 * C.form C.highestRoot (σ + C.rho) <
        ((k + C.dualCoxeterNumber : ℕ) : ℤ) * C.rootNorm C.highestRoot := by
  classical
  unfold levelWeights at hσ
  rw [CartanDatum.levelWeights_eq_alcoveLong] at hσ
  split_ifs at hσ with hfin
  swap
  · simp at hσ
  obtain ⟨hFT, hInd, hdom, hlt⟩ := (Set.Finite.mem_toFinset hfin).1 hσ
  have : Nonempty I := hInd.1
  by_cases hθ : ∃ θ, IsGreatest C.roots θ
  · have hg : IsGreatest C.roots C.highestRoot := isGreatest_greatestRoot hθ
    refine ⟨hFT, hg, hdom, ?_⟩
    have hpos : 0 < C.rootNorm C.highestRoot := hFT _ (ne_zero_of_mem_roots hg.1)
    exact (Int.ediv_lt_iff_lt_mul hpos).1 hlt
  · exfalso
    have h0 : C.highestRoot = 0 := greatestRoot_eq_zero hθ
    refine (infinite_setOf_isDominant C) (hfin.subset fun x hx => ⟨hFT, hInd, hx, ?_⟩)
    rw [h0, corootPairing, form_zero_left, mul_zero, Int.zero_ediv]
    have : 0 < C.dualCoxeterNumber := Nat.succ_pos _
    exact_mod_cast Nat.add_pos_right k this

/-- For a weight `σ` of level at most `k` and a positive root `β` the number `2 (β, σ + ρ)` lies
strictly between `0` and `(k + h^∨) (θ, θ)`. -/
theorem form_lt (k : ℕ) {σ : I → ℤ} (hσ : σ ∈ levelWeights C k) {β : I → ℤ}
    (hβ : β ∈ C.positiveRoots) :
    0 < 2 * C.form β (σ + C.rho) ∧ 2 * C.form β (σ + C.rho) <
      ((k + C.dualCoxeterNumber : ℕ) : ℤ) * C.rootNorm C.highestRoot := by
  obtain ⟨-, hg, hdom, hlt⟩ := isGreatest_highestRoot C k hσ
  have hx : ∀ i, 0 < (σ + C.rho) i := fun i => by
    have := hdom i
    simp only [Pi.add_apply, rho]
    omega
  have h1 : 0 < C.form β (σ + C.rho) := form_pos C hβ.2 (ne_zero_of_mem_roots hβ.1) hx
  have h3 : 0 ≤ C.form (C.highestRoot - β) (σ + C.rho) :=
    form_nonneg C (sub_nonneg.2 (hg.2 hβ.1)) fun i => (hx i).le
  rw [form_sub_left] at h3
  constructor <;> linarith

/-- **The projector traces are positive.** For every weight `σ` of level at most `k` the trace
`S_{0σ}²` is a positive real number: the angles `π (β, σ + ρ) / (k + h^∨)` of the positive roots
`β`, for the form in which the highest root has square length `2`, lie strictly between `0` and
`π`. -/
theorem projectorTrace_pos [DecidableEq I] (k : ℕ) {σ : I → ℤ} (hσ : σ ∈ levelWeights C k) :
    0 < projectorTrace C k σ := by
  obtain ⟨hFT, hg, -, -⟩ := isGreatest_highestRoot C k hσ
  have hnorm : 0 < C.rootNorm C.highestRoot := hFT _ (ne_zero_of_mem_roots hg.1)
  have hnormR : (0 : ℝ) < (C.rootNorm C.highestRoot : ℝ) := by exact_mod_cast hnorm
  have hk : (0 : ℝ) < (k : ℝ) + (C.dualCoxeterNumber : ℝ) := by
    have : 0 < C.dualCoxeterNumber := Nat.succ_pos _
    have h2 : (0 : ℝ) < (C.dualCoxeterNumber : ℝ) := by exact_mod_cast this
    positivity
  unfold projectorTrace
  refine div_pos ?_ (mul_pos (mul_pos (pow_pos hk _) ?_) (Finset.prod_pos fun i _ => ?_))
  · rw [finprod_mem_eq_finite_toFinset_prod _ hFT.finite_positiveRoots]
    refine Finset.prod_pos fun β hβ => ?_
    rw [Set.Finite.mem_toFinset] at hβ
    obtain ⟨h1, h4⟩ := form_lt C k hσ hβ
    have h5 : (2 * (C.form β (σ + C.rho) : ℝ)) <
        ((k : ℝ) + (C.dualCoxeterNumber : ℝ)) * (C.rootNorm C.highestRoot : ℝ) := by
      exact_mod_cast h4
    have h6 : (0 : ℝ) < 2 * (C.form β (σ + C.rho) : ℝ) := by exact_mod_cast h1
    have hden : (0 : ℝ) < (C.rootNorm C.highestRoot : ℝ) *
        ((k : ℝ) + (C.dualCoxeterNumber : ℝ)) := mul_pos hnormR hk
    refine pow_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)) 2
    · exact div_pos (mul_pos Real.pi_pos h6) hden
    · rw [div_lt_iff₀ hden]
      have := mul_lt_mul_of_pos_left h5 Real.pi_pos
      linarith [this]
  · exact_mod_cast hFT.det_cartan_pos
  · have hd : (0 : ℝ) < (C.d i : ℝ) := by exact_mod_cast C.d_pos i
    positivity

end LevelWeights

end Verlinde
