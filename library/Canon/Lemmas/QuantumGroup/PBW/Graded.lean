/-
The positive part of the quantum group of a root lattice: degrees and the skew derivations.
-/
import Canon.Lemmas.QuantumGroup.PBW.Positive

/-!
# Degrees in the positive part

For the quantum group `U` of the root lattice datum of a Cartan datum, with `q` not a root of
unity and the radical of the form on words killed in `U⁺` (hypothesis `hrad`), this file relates
the skew derivations of `U⁺` to the grading of `U` by the root lattice.

## Main results

* `Uq.exists_wt_lift`: a nonzero homogeneous element of `U⁺` is the image of a homogeneous
  element of the space of words.
* `Uq.derRU_mem_gradedPart`, `Uq.derLU_mem_gradedPart`: the skew derivations `derR j`, `derL j`
  lower the degree by `α_j`.
* `Uq.exists_conjK_eq_smul`, `Uq.conjK_mem_of_graded`: conjugation by `K μ` is a scalar on each
  homogeneous part, so it preserves the graded subspaces.
* `Uq.exists_sum_mul_E_pow`: every homogeneous element of `U⁺` is a sum `∑ n < N, s_n E_i ^ n`
  with homogeneous `s_n` in the kernel of `derR i`.
-/

namespace QuantumGroup

namespace Uq

open Words

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- A nonzero homogeneous element of the positive part is the image of a homogeneous element of
the space of words. -/
theorem exists_wt_lift {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ posSub q (RootDatum.rootLattice C)) {μ : I →₀ ℤ}
    (hμ : u ∈ gradedPart k q (RootDatum.rootLattice C) μ) (h0 : u ≠ 0) :
    ∃ (ν : Multiset I) (x : List I →₀ k), x ∈ Words.wt k ν ∧
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = u ∧
      (ν.map (RootDatum.rootLattice C).root).sum = μ := by
  classical
  obtain ⟨x', rfl⟩ := hu
  by_contra hcon
  apply h0
  rw [← Words.sum_comp x', map_sum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [eval_E_comp, degreeProj_of_mem k q _ hμ]
  split_ifs with h
  · exact absurd ⟨ν, Words.comp ν x', Words.comp_mem_wt ν x',
      by rw [eval_E_comp, degreeProj_of_mem k q _ hμ, if_pos h], h.symm⟩ hcon
  · rfl

section der

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
include hq hrad

/-- The skew derivation `derR j` lowers the degree by `α_j`. -/
theorem derRU_mem_gradedPart (j : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ posSub q (RootDatum.rootLattice C)) {μ : I →₀ ℤ}
    (hμ : u ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    derRU q (RootDatum.rootLattice C) j u ∈
      gradedPart k q (RootDatum.rootLattice C) (μ - (RootDatum.rootLattice C).root j) := by
  by_cases h0 : u = 0
  · rw [h0, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨ν, x, hx, rfl, rfl⟩ := exists_wt_lift hu hμ h0
  rw [derRU_eval hq (eval_E_eq_zero_iff hq hrad)]
  by_cases hj : j ∈ ν
  · obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem hj
    rw [Multiset.map_cons, Multiset.sum_cons, add_sub_cancel_left]
    exact eval_E_mem_gradedPart q _ (Words.derR_mem_wt q C hx)
  · rw [Words.derR_eq_zero_of_notMem q C hx hj, map_zero]
    exact Submodule.zero_mem _

/-- The skew derivation `derL j` lowers the degree by `α_j`. -/
theorem derLU_mem_gradedPart (j : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ posSub q (RootDatum.rootLattice C)) {μ : I →₀ ℤ}
    (hμ : u ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    derLU q (RootDatum.rootLattice C) j u ∈
      gradedPart k q (RootDatum.rootLattice C) (μ - (RootDatum.rootLattice C).root j) := by
  by_cases h0 : u = 0
  · rw [h0, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨ν, x, hx, rfl, rfl⟩ := exists_wt_lift hu hμ h0
  rw [derLU_eval hq (eval_E_eq_zero_iff hq hrad)]
  by_cases hj : j ∈ ν
  · obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem hj
    rw [Multiset.map_cons, Multiset.sum_cons, add_sub_cancel_left]
    exact eval_E_mem_gradedPart q _ (Words.derL_mem_wt q C hx)
  · rw [Words.derL_eq_zero_of_notMem q C hx hj, map_zero]
    exact Submodule.zero_mem _

/-- Every homogeneous element of the positive part is a sum `∑ n < N, s_n E_i ^ n` with
coefficients `s_n` in the kernel of `derR i`, homogeneous of degree `μ - n α_i`. -/
theorem exists_sum_mul_E_pow (i : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ posSub q (RootDatum.rootLattice C)) {μ : I →₀ ℤ}
    (hμ : u ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    ∃ (N : ℕ) (s : ℕ → Uq k q (RootDatum.rootLattice C)),
      u = ∑ n ∈ Finset.range N, s n * E k q (RootDatum.rootLattice C) i ^ n ∧
      ∀ n, s n ∈ kerR q (RootDatum.rootLattice C) i ∧
        s n ∈ gradedPart k q (RootDatum.rootLattice C)
          (μ - n • (RootDatum.rootLattice C).root i) := by
  have hker := eval_E_eq_zero_iff hq hrad
  by_cases h0 : u = 0
  · exact ⟨0, fun _ => 0, by simpa using h0, fun n => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
  obtain ⟨ν, x, hx, rfl, rfl⟩ := exists_wt_lift hu hμ h0
  obtain ⟨N, s, hs, hs'⟩ := Words.exists_sum_snocR_pow q C i
    (Words.sum_zpow_pairing_ne_zero hq i) ν x hx
  refine ⟨N, fun n => Words.eval (k := k) (E k q (RootDatum.rootLattice C)) (s n), ?_,
    fun n => ⟨⟨LinearMap.mem_range_self _ _, ?_⟩, ?_⟩⟩
  · conv_lhs => rw [hs, map_sum]
    exact Finset.sum_congr rfl fun n _ => eval_E_snocR_pow i n (s n)
  · show derRU q (RootDatum.rootLattice C) i
      (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) (s n)) = 0
    rw [derRU_eval hq hker, hker]
    exact (hs' n).1
  · show Words.eval (k := k) (E k q (RootDatum.rootLattice C)) (s n) ∈ _
    rcases (hs' n).2 with h | ⟨ν', hν', hsn⟩
    · rw [h, map_zero]
      exact Submodule.zero_mem _
    · have h1 := eval_E_mem_gradedPart q (RootDatum.rootLattice C) hsn
      have h2 : (ν.map (RootDatum.rootLattice C).root).sum -
          n • (RootDatum.rootLattice C).root i = (ν'.map (RootDatum.rootLattice C).root).sum := by
        rw [hν', Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
          Multiset.sum_replicate, add_sub_cancel_right]
      rw [h2]
      exact h1

end der

section conj

variable (q C)

omit [DecidableEq I] in
/-- Conjugation by `K μ` multiplies every homogeneous element of degree `ν` by one and the same
power of `q`. -/
theorem exists_conjK_eq_smul (μ ν : I →₀ ℤ) :
    ∃ c : kˣ, ∀ u ∈ gradedPart k q (RootDatum.rootLattice C) ν,
      conjK q (RootDatum.rootLattice C) μ u = (c : k) • u := by
  let P : (I →₀ ℤ) →+ ℤ :=
    Finsupp.liftAddHom fun j => zmultiplesHom ℤ ((RootDatum.rootLattice C).pairing j μ)
  have key : ∀ l : List (I ⊕ I ⊕ (I →₀ ℤ)),
      conjK q (RootDatum.rootLattice C) μ (l.map (generator k q (RootDatum.rootLattice C))).prod =
        ((q ^ P (l.map (symbolDegree (RootDatum.rootLattice C))).sum : kˣ) : k) •
          (l.map (generator k q (RootDatum.rootLattice C))).prod := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      have hs : conjK q (RootDatum.rootLattice C) μ (generator k q (RootDatum.rootLattice C) s) =
          ((q ^ P (symbolDegree (RootDatum.rootLattice C) s) : kˣ) : k) •
            generator k q (RootDatum.rootLattice C) s := by
        have hP : ∀ i : I, P ((RootDatum.rootLattice C).root i) =
            (RootDatum.rootLattice C).pairing i μ := fun i => by
          rw [LatticeDatum.rootLattice_root]
          simp [P]
        rcases s with i | i | ν'
        · show conjK q (RootDatum.rootLattice C) μ (E k q (RootDatum.rootLattice C) i) =
            ((q ^ P ((RootDatum.rootLattice C).root i) : kˣ) : k) •
              E k q (RootDatum.rootLattice C) i
          rw [hP, conjK_E]
        · show conjK q (RootDatum.rootLattice C) μ (F k q (RootDatum.rootLattice C) i) =
            ((q ^ P (-(RootDatum.rootLattice C).root i) : kˣ) : k) •
              F k q (RootDatum.rootLattice C) i
          rw [map_neg, hP, conjK_F]
        · show conjK q (RootDatum.rootLattice C) μ (K k q (RootDatum.rootLattice C) ν') =
            ((q ^ P 0 : kˣ) : k) • K k q (RootDatum.rootLattice C) ν'
          rw [map_zero, zpow_zero, Units.val_one, one_smul, conjK_K]
      rw [List.map_cons, List.prod_cons, map_mul, hs, ih, smul_mul_smul_comm, List.map_cons,
        List.sum_cons, map_add, zpow_add, Units.val_mul]
  refine ⟨q ^ P ν, fun u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    exact key l
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

variable {q C}

omit [DecidableEq I] in
/-- Conjugation by `K μ` preserves every graded subspace. -/
theorem conjK_mem_of_graded (B : Submodule k (Uq k q (RootDatum.rootLattice C)))
    (hgr : ∀ (ν : I →₀ ℤ) (u : Uq k q (RootDatum.rootLattice C)), u ∈ B →
      degreeProj k q (RootDatum.rootLattice C) ν u ∈ B)
    (μ : I →₀ ℤ) {u : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ B) :
    conjK q (RootDatum.rootLattice C) μ u ∈ B := by
  rw [← sum_coeff_degreeHom k q (RootDatum.rootLattice C) u, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ν _ => ?_
  obtain ⟨c, hc⟩ := exists_conjK_eq_smul q C μ ν
  rw [hc _ (coeff_degreeHom_mem k q (RootDatum.rootLattice C) u ν)]
  exact Submodule.smul_mem _ _ (hgr ν u hu)

end conj

end Uq

end QuantumGroup
