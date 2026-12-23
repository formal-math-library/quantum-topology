/-
The leading terms of the words in the generators `B_i`.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.Basic
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The leading term of `B_J`

Let `Φ_n` be the span of the `p F_J` with `p` in `U⁺U⁰` and words `J` of length less than `n`.
When every `T_w (E_(τ i))`, `i ∉ X`, lies in `U⁺U⁰`, the product `B_J` is `F_J` modulo `Φ_|J|`
(`Uq.coidealWord_sub_negWord_mem`).
-/

namespace QuantumGroup.Uq

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

variable (k q C) in
/-- The span of the `p F_J` with `p` in `U⁺U⁰` and `|J| < n`. -/
noncomputable def negFiltration (n : ℕ) : Submodule k (Uq k q (RootDatum.rootLattice C)) :=
  Submodule.span k {x | ∃ p ∈ borelPart k q C, ∃ J : List I, J.length < n ∧
    x = p * negWord k q C J}

theorem mul_negWord_mem_negFiltration {p : (Uq k q (RootDatum.rootLattice C))} (hp : p ∈ borelPart
    k q C) {J : List I} {n : ℕ}
    (hJ : J.length < n) : p * negWord k q C J ∈ negFiltration k q C n :=
  Submodule.subset_span ⟨p, hp, J, hJ, rfl⟩

theorem negFiltration_mono {m n : ℕ} (h : m ≤ n) :
    negFiltration k q C m ≤ negFiltration k q C n := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨p, hp, J, hJ, rfl⟩
  exact mul_negWord_mem_negFiltration hp (hJ.trans_le h)

theorem mul_mem_negFiltration {p : (Uq k q (RootDatum.rootLattice C))} (hp : p ∈ borelPart k q C)
    {n : ℕ} {x : (Uq k q (RootDatum.rootLattice C))}
    (hx : x ∈ negFiltration k q C n) : p * x ∈ negFiltration k q C n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p', hp', J, hJ, rfl⟩ := hx
    rw [← mul_assoc]
    exact mul_negWord_mem_negFiltration (mul_mem hp hp') hJ
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- `F_i U⁺U⁰ ⊆ U⁺U⁰ F_i + U⁺U⁰`. -/
theorem F_mul_mem_borelPart (i : I) {p : (Uq k q (RootDatum.rootLattice C))} (hp : p ∈ borelPart k
    q C) :
    ∃ p₁ ∈ borelPart k q C, ∃ p₀ ∈ borelPart k q C,
      F k q (RootDatum.rootLattice C) i * p = p₁ * F k q (RootDatum.rootLattice C) i + p₀ := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩ | ⟨μ, rfl⟩
    · have hK : ∀ μ, K k q (RootDatum.rootLattice C) μ ∈ borelPart k q C := fun μ =>
        Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
      refine ⟨E k q (RootDatum.rootLattice C) j, Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩), ?_⟩
      by_cases hji : j = i
      · subst hji
        refine ⟨-((((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ •
          (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) - K k q
              (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root j))),
          neg_mem (Subalgebra.smul_mem _ (sub_mem (hK _) (hK _)) _), ?_⟩
        rw [← E_mul_F_sub]
        abel
      · exact ⟨0, zero_mem _, by rw [add_zero, E_mul_F_comm hji]⟩
    · refine ⟨((q ^ (RootDatum.rootLattice C).pairing i μ : kˣ) : k) • K k q (RootDatum.rootLattice
        C) μ,
        Subalgebra.smul_mem (borelPart k q C) (Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)) _, 0,
        zero_mem _, ?_⟩
      rw [add_zero, smul_mul_assoc, K_mul_F, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  | algebraMap r =>
    exact ⟨_, Subalgebra.algebraMap_mem _ r, 0, zero_mem _, by rw [add_zero, Algebra.commutes]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, h₁, a₀, h₀, h⟩ := hx
    obtain ⟨b₁, g₁, b₀, g₀, g⟩ := hy
    exact ⟨_, add_mem h₁ g₁, _, add_mem h₀ g₀, by rw [mul_add, h, g, add_mul]; abel⟩
  | mul x y _ hyP hx hy =>
    obtain ⟨a₁, h₁, a₀, h₀, h⟩ := hx
    obtain ⟨b₁, g₁, b₀, g₀, g⟩ := hy
    refine ⟨a₁ * b₁, mul_mem h₁ g₁, a₁ * b₀ + a₀ * y, add_mem (mul_mem h₁ g₀) (mul_mem h₀ hyP), ?_⟩
    rw [← mul_assoc, h, add_mul, mul_assoc, g, mul_add, ← mul_assoc]
    abel

theorem F_mul_mem_negFiltration (i : I) {n : ℕ} {x : (Uq k q (RootDatum.rootLattice C))} (hx : x ∈
    negFiltration k q C n) :
    F k q (RootDatum.rootLattice C) i * x ∈ negFiltration k q C (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, J, hJ, rfl⟩ := hx
    obtain ⟨p₁, hp₁, p₀, hp₀, h⟩ := F_mul_mem_borelPart i hp
    rw [← mul_assoc, h, add_mul, mul_assoc, ← negWord_cons]
    exact add_mem (mul_negWord_mem_negFiltration hp₁ (Nat.succ_lt_succ hJ))
      (mul_negWord_mem_negFiltration hp₀ (Nat.lt_succ_of_lt hJ))
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

variable [DecidableEq I] {X : Set I} {τ : Equiv.Perm I} {w : List I} {c s : {i // i ∉ X} → k}

/-- The leading term of `B_J` is `F_J`. -/
theorem coidealWord_sub_negWord_mem
    (hT : ∀ i ∉ X, braidImageE k q C w (τ i) ∈ borelPart k q C) (J : List I) :
    coidealWord k q C X τ w c s J - negWord k q C J ∈ negFiltration k q C J.length := by
  induction J with
  | nil => simp
  | cons i J ih =>
    have hp : coidealGen k q C X τ w c s i - F k q (RootDatum.rootLattice C) i ∈ borelPart k q C :=
        by
      by_cases hi : i ∈ X
      · rw [coidealGen_of_mem hi, sub_self]
        exact zero_mem _
      · have hK : K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ∈ borelPart k q C :=
          Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
        rw [coidealGen_of_notMem hi, add_assoc, add_sub_cancel_left]
        exact add_mem (Subalgebra.smul_mem _ (mul_mem (hT i hi) hK) _)
          (Subalgebra.smul_mem _ hK _)
    set B := coidealGen k q C X τ w c s i
    set BJ := coidealWord k q C X τ w c s J
    have hBJ : BJ ∈ negFiltration k q C (J.length + 1) := by
      have h := add_mem (negFiltration_mono (Nat.le_succ _) ih)
        (mul_negWord_mem_negFiltration (one_mem (borelPart k q C)) (Nat.lt_succ_self J.length))
      rwa [one_mul, sub_add_cancel] at h
    have key : coidealWord k q C X τ w c s (i :: J) - negWord k q C (i :: J) =
        F k q (RootDatum.rootLattice C) i * (BJ - negWord k q C J) + (B - F k q
            (RootDatum.rootLattice C) i) * BJ := by
      rw [coidealWord_cons, negWord_cons, mul_sub, sub_mul]
      abel
    rw [key, List.length_cons]
    exact add_mem (F_mul_mem_negFiltration i ih) (mul_mem_negFiltration hp hBJ)

end QuantumGroup.Uq
