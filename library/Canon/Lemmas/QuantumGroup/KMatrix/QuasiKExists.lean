/-
Existence of the components of the quasi-K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKSerre

/-!
# Existence of the components of the quasi-K-matrix

For an admissible pair and admissible parameters there is a family `Υ_μ` in `U⁺_μ` with
`Υ_0 = 1` satisfying the recursion of the quasi-K-matrix (Balagović and Kolb, Theorem 6.10).  It
is built degree by degree: the prescribed derivatives are compatible and satisfy the Serre
condition, so they determine the component.  No condition beyond admissibility is needed on the
parameters, as no bar involution is used.

## Main results

* `Uq.IsQuasiKUpTo.exists_succ`: extension by one height.
* `Uq.exists_isQuasiKFamily`: existence.
-/

namespace QuantumGroup.Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I} {w : List I} {c t : {i // i ∉ X} → k}
  {σ : RatFunc ℚ →+* k} (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
  (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)

include hσ hC hadm hw

/-- The family that is `1` in degree zero and zero elsewhere satisfies the recursion up to
height zero. -/
theorem isQuasiKUpTo_zero :
    IsQuasiKUpTo k q C X τ w c t 0 fun μ => if μ = 0 then 1 else 0 := by
  have hq := pow_ne_one_of_map_X hσ
  have hker := eval_E_eq_zero_iff_mem_radical (k := k) (q := q) hC hq
  set Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) := fun μ => if μ = 0 then 1 else 0
    with hΥ
  have h0 : ∀ ν, ¬ 0 ≤ ν → Υ ν = 0 := fun ν hν => if_neg fun e => hν (by rw [e])
  have hcase : ∀ ν, height ν ≤ ((0 : ℕ) : ℤ) → Υ ν = 0 ∨ ν = 0 := fun ν _ => by
    by_cases e : ν = 0
    · exact Or.inr e
    · exact Or.inl (if_neg e)
  have hone : Υ 0 = 1 := if_pos rfl
  have hQ : ∀ ν, height ν ≤ ((0 : ℕ) : ℤ) → ∀ i,
      quasiKRight k q C X τ w c t Υ ν i = 0 ∧ quasiKLeft k q C X τ w c t Υ ν i = 0 := by
    intro ν hν i
    by_cases hnn : 0 ≤ ν
    · obtain rfl := eq_zero_of_height_eq_zero hnn
        (le_antisymm (by simpa using hν) (height_nonneg hnn))
      by_cases hi : i ∈ X
      · exact ⟨quasiKRight_of_mem hi, quasiKLeft_of_mem hi⟩
      · exact quasiK_eq_zero_of_apply_lt h0 hi
          (one_pos.trans_le (hadm.one_le_satakeShift_apply hw hi)) (Or.inr one_pos)
    · exact quasiK_of_not_nonneg hadm hw h0 hnn i
  refine ⟨hone, h0, fun ν hν => ?_, fun ν hν => ?_, fun ν hν i => ?_, fun ν hν i => ?_,
    fun ν hν hne => ?_, fun ν hν l _ => ?_⟩ <;> rcases hcase ν hν with e | e
  · rw [e]; exact zero_mem _
  · subst e; rw [hone]; exact one_mem_posSub
  · rw [e]; exact zero_mem _
  · subst e; rw [hone]; exact SetLike.GradedOne.one_mem
  · rw [e, map_zero, (hQ ν hν i).1]
  · subst e; rw [hone, derRU_one' hq hker, (hQ 0 hν i).1]
  · rw [e, map_zero, (hQ ν hν i).2]
  · subst e; rw [hone, derLU_one hq hker, (hQ 0 hν i).2]
  · exact absurd e hne
  · subst e; simp
  · rw [e]; exact Commute.zero_right _
  · subst e; rw [hone]; exact Commute.one_right _

variable (hcs : C.IsWordAdmissibleParameters X τ w c t)
include hcs

/-- A family satisfying the recursion up to height `N` extends to one satisfying it up to height
`N + 1`. -/
theorem IsQuasiKUpTo.exists_succ {N : ℕ} {Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiKUpTo k q C X τ w c t N Υ) :
    ∃ Υ', IsQuasiKUpTo k q C X τ w c t (N + 1) Υ' ∧
      ∀ μ, height μ ≤ (N : ℤ) → Υ' μ = Υ μ := by
  classical
  have hq := pow_ne_one_of_map_X hσ
  have hct : ∀ l, t l ≠ 0 → τ l = l ∧ ∀ a ∈ X, C.cartan l a = 0 := fun l hl => (hcs.2.2 l hl).1
  have hne : ∀ μ : I →₀ ℤ, height μ = (N : ℤ) + 1 → μ ≠ 0 := fun μ hμ e => by
    rw [e, map_zero] at hμ
    omega
  have hex : ∀ μ, ∃ x, height μ = (N : ℤ) + 1 → 0 ≤ μ →
      x ∈ posSub q (RootDatum.rootLattice C) ∧
      x ∈ gradedPart k q (RootDatum.rootLattice C) μ ∧
      (∀ i, derRU q (RootDatum.rootLattice C) i x = quasiKRight k q C X τ w c t Υ μ i) ∧
      ∀ i, derLU q (RootDatum.rootLattice C) i x = quasiKLeft k q C X τ w c t Υ μ i := by
    intro μ
    by_cases hμ : height μ = (N : ℤ) + 1
    · obtain ⟨x, hx, -⟩ := existsUnique_skewSystem hq
        (fun y hy => (eval_E_eq_zero_iff_mem_radical hC hq y).mpr hy) (μ := μ)
        (fun i => (h.quasiK_mem hσ hC hadm hw hμ.le i).1)
        (fun i => (h.quasiK_mem hσ hC hadm hw hμ.le i).2)
        (fun i hi => by
          rw [hi]
          exact quasiKRight_single_eq_quasiKLeft hadm hw h.apply_of_not_nonneg i)
        (fun i j => h.derRU_quasiKLeft hσ hC hadm hw hμ.le i j) (hne μ hμ)
        (fun i j hij hdeg => h.skewFunctional_serreWords hσ hC hadm hw hcs hμ.le hij hdeg)
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun e => absurd e hμ⟩
  choose g hg using hex
  set Υ' : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) := fun μ =>
    if height μ = (N : ℤ) + 1 ∧ 0 ≤ μ then g μ else Υ μ with hΥ'
  have heq : ∀ μ, height μ ≤ (N : ℤ) → Υ' μ = Υ μ := fun μ hμ =>
    if_neg fun e => by
      have := e.1
      omega
  have hnn : ∀ μ, ¬ 0 ≤ μ → Υ' μ = Υ μ := fun μ hμ => if_neg fun e => hμ e.2
  -- the right hand sides only see the components of lower height
  have hR : ∀ μ, height μ ≤ (N : ℤ) + 1 → ∀ i,
      quasiKRight k q C X τ w c t Υ' μ i = quasiKRight k q C X τ w c t Υ μ i ∧
      quasiKLeft k q C X τ w c t Υ' μ i = quasiKLeft k q C X τ w c t Υ μ i := fun μ hμ i =>
    ⟨quasiKRight_congr (heq _ (height_sub_single_le hμ i))
        fun hi => heq _ (height_sub_satakeShift_le hadm hw hμ hi),
      quasiKLeft_congr (heq _ (height_sub_single_le hμ i))
        fun hi => heq _ (height_sub_satakeShift_le hadm hw hμ hi)⟩
  -- the properties at every degree of height at most `N + 1`
  have key : ∀ μ, height μ ≤ ((N + 1 : ℕ) : ℤ) →
      Υ' μ ∈ posSub q (RootDatum.rootLattice C) ∧
      Υ' μ ∈ gradedPart k q (RootDatum.rootLattice C) μ ∧
      (∀ i, derRU q (RootDatum.rootLattice C) i (Υ' μ) = quasiKRight k q C X τ w c t Υ μ i) ∧
      (∀ i, derLU q (RootDatum.rootLattice C) i (Υ' μ) = quasiKLeft k q C X τ w c t Υ μ i) ∧
      (Υ' μ ≠ 0 → C.thetaWord τ w μ = -μ) ∧
      ∀ l ∈ X, Commute (E k q (RootDatum.rootLattice C) l) (Υ' μ) := fun μ hμ => by
    push_cast at hμ
    by_cases hlow : height μ ≤ (N : ℤ)
    · rw [heq μ hlow]
      exact ⟨h.mem_posSub μ hlow, h.mem_gradedPart μ hlow, h.derRU_apply μ hlow,
        h.derLU_apply μ hlow, h.thetaWord_eq_neg μ hlow, h.commute_E μ hlow⟩
    have htop : height μ = (N : ℤ) + 1 := by omega
    by_cases hpos : 0 ≤ μ
    · rw [show Υ' μ = g μ from if_pos ⟨htop, hpos⟩]
      obtain ⟨hx, hxd, hr, hl⟩ := hg μ htop hpos
      exact ⟨hx, hxd, hr, hl,
        fun hx0 => h.thetaWord_eq_neg_of_derRU_eq hσ hC hadm hw hμ hct (hne μ htop) hx hxd hr hx0,
        fun l hlX => h.commute_E_of_derRU_eq hσ hC hadm hw hμ hct hpos (hne μ htop) hx hxd hr hlX⟩
    · rw [hnn μ hpos, h.apply_of_not_nonneg μ hpos]
      refine ⟨zero_mem _, zero_mem _, fun i => ?_, fun i => ?_, fun e => absurd rfl e,
        fun l _ => Commute.zero_right _⟩
      · rw [map_zero, (quasiK_of_not_nonneg hadm hw h.apply_of_not_nonneg hpos i).1]
      · rw [map_zero, (quasiK_of_not_nonneg hadm hw h.apply_of_not_nonneg hpos i).2]
  refine ⟨Υ', ⟨?_, ?_, fun μ hμ => (key μ hμ).1, fun μ hμ => (key μ hμ).2.1, fun μ hμ i => ?_,
    fun μ hμ i => ?_, fun μ hμ => (key μ hμ).2.2.2.2.1, fun μ hμ => (key μ hμ).2.2.2.2.2⟩, heq⟩
  · rw [heq 0 (by simp), h.apply_zero]
  · intro μ hμ
    rw [hnn μ hμ, h.apply_of_not_nonneg μ hμ]
  · rw [(key μ hμ).2.2.1 i, (hR μ (by push_cast at hμ; omega) i).1]
  · rw [(key μ hμ).2.2.2.1 i, (hR μ (by push_cast at hμ; omega) i).2]

/-- **The components of the quasi-K-matrix exist** for an admissible pair and admissible
parameters. -/
theorem exists_isQuasiKFamily :
    ∃ Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C), IsQuasiKFamily k q C X τ w c t Υ := by
  choose next hnext using fun (N : ℕ) (Υ : {Υ // IsQuasiKUpTo k q C X τ w c t N Υ}) =>
    Υ.2.exists_succ hσ hC hadm hw hcs
  let F : (N : ℕ) → {Υ // IsQuasiKUpTo k q C X τ w c t N Υ} := fun N =>
    Nat.rec ⟨_, isQuasiKUpTo_zero hσ hC hadm hw⟩ (fun M ΥM => ⟨next M ΥM, (hnext M ΥM).1⟩) N
  have hF : ∀ M N : ℕ, M ≤ N → ∀ μ, height μ ≤ (M : ℤ) → (F N).1 μ = (F M).1 μ := by
    intro M N hMN
    induction N, hMN using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ N hMN ih =>
      intro μ hμ
      exact ((hnext N (F N)).2 μ (hμ.trans (by exact_mod_cast hMN))).trans (ih μ hμ)
  set Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) := fun μ => (F (height μ).toNat).1 μ
    with hΥ
  have hagree : ∀ (N : ℕ) μ, height μ ≤ (N : ℤ) → Υ μ = (F N).1 μ := fun N μ hμ =>
    (hF _ N (by omega) μ (Int.self_le_toNat _)).symm
  have hQ : ∀ μ i,
      quasiKRight k q C X τ w c t Υ μ i =
        quasiKRight k q C X τ w c t (F (height μ).toNat).1 μ i ∧
      quasiKLeft k q C X τ w c t Υ μ i =
        quasiKLeft k q C X τ w c t (F (height μ).toNat).1 μ i := fun μ i => by
    have hμ : height μ ≤ ((height μ).toNat : ℤ) + 1 := by omega
    exact ⟨quasiKRight_congr (hagree _ _ (height_sub_single_le hμ i))
        fun hi => hagree _ _ (height_sub_satakeShift_le hadm hw hμ hi),
      quasiKLeft_congr (hagree _ _ (height_sub_single_le hμ i))
        fun hi => hagree _ _ (height_sub_satakeShift_le hadm hw hμ hi)⟩
  refine ⟨Υ, ⟨?_, fun μ => (F _).2.mem_posSub μ (Int.self_le_toNat _),
    fun μ => (F _).2.mem_gradedPart μ (Int.self_le_toNat _),
    fun μ hμ => (F _).2.apply_of_not_nonneg μ hμ, fun μ i => ?_, fun μ i => ?_⟩⟩
  · exact (F _).2.apply_zero
  · rw [(hQ μ i).1]
    exact (F _).2.derRU_apply μ (Int.self_le_toNat _) i
  · rw [(hQ μ i).2]
    exact (F _).2.derLU_apply μ (Int.self_le_toNat _) i

end QuantumGroup.Uq
