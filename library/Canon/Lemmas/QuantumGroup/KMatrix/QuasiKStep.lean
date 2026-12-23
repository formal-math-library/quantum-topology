/-
One step of the recursion of the quasi-K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKRoots
import Canon.Lemmas.QuantumGroup.KMatrix.RootVectorSymmetry
import Canon.Lemmas.QuantumGroup.KMatrix.SkewSystem

/-!
# One step of the recursion of the quasi-K-matrix

Let `Υ` satisfy the recursion of the quasi-K-matrix up to height `N`, together with the properties
that follow from it: a nonzero component has degree negated by `Θ` and commutes with the `E_l`,
`l` in `X`.  For a degree `μ` of height at most `N + 1` the right hand sides of the recursion lie
in the right degrees and satisfy the compatibility `derR i A'_j = derL j A_i`; an element of
`U⁺_μ` with these derivatives has the same two properties.

## Main definitions

* `Uq.IsQuasiKUpTo`: the recursion up to a height.

## Main results

* `Uq.IsQuasiKUpTo.commute_E_of_derRU_eq`: the step keeps the commutation with `E_l`, `l` in `X`.
* `Uq.IsQuasiKUpTo.derRU_quasiKLeft`: the compatibility of the right hand sides.
-/

namespace QuantumGroup

namespace Uq

open Finsupp

variable {I : Type*} [DecidableEq I]

/-- The components of height at most `N` satisfy the recursion of the quasi-K-matrix, have degree
negated by `Θ` when nonzero and commute with the `E_l`, `l` in `X`. -/
structure IsQuasiKUpTo (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I) (X : Set I)
    (τ : Equiv.Perm I) (w : List I) (c t : {i // i ∉ X} → k) (N : ℕ)
    (Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)) : Prop where
  /-- The component of degree zero is `1`. -/
  apply_zero : Υ 0 = 1
  /-- There are only components of nonnegative degree. -/
  apply_of_not_nonneg : ∀ μ, ¬ 0 ≤ μ → Υ μ = 0
  /-- The components lie in `U⁺`. -/
  mem_posSub : ∀ μ, height μ ≤ (N : ℤ) → Υ μ ∈ posSub q (RootDatum.rootLattice C)
  /-- The component of index `μ` has degree `μ`. -/
  mem_gradedPart : ∀ μ, height μ ≤ (N : ℤ) →
    Υ μ ∈ gradedPart k q (RootDatum.rootLattice C) μ
  /-- The recursion for `derR`. -/
  derRU_apply : ∀ μ, height μ ≤ (N : ℤ) → ∀ i,
    derRU q (RootDatum.rootLattice C) i (Υ μ) = quasiKRight k q C X τ w c t Υ μ i
  /-- The recursion for `derL`. -/
  derLU_apply : ∀ μ, height μ ≤ (N : ℤ) → ∀ i,
    derLU q (RootDatum.rootLattice C) i (Υ μ) = quasiKLeft k q C X τ w c t Υ μ i
  /-- A nonzero component has degree negated by `Θ`. -/
  thetaWord_eq_neg : ∀ μ, height μ ≤ (N : ℤ) → Υ μ ≠ 0 → C.thetaWord τ w μ = -μ
  /-- The components commute with the `E_l`, `l` in `X`. -/
  commute_E : ∀ μ, height μ ≤ (N : ℤ) → ∀ l ∈ X,
    Commute (E k q (RootDatum.rootLattice C) l) (Υ μ)

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I}
  {w : List I} {c t : {i // i ∉ X} → k}
  {Υ Υ' : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)} {N : ℕ} {μ : I →₀ ℤ}

theorem quasiKRight_of_mem {i : I} (hi : i ∈ X) : quasiKRight k q C X τ w c t Υ μ i = 0 :=
  dif_pos hi

theorem quasiKLeft_of_mem {i : I} (hi : i ∈ X) : quasiKLeft k q C X τ w c t Υ μ i = 0 :=
  dif_pos hi

theorem quasiKRight_of_notMem {i : I} (hi : i ∉ X) :
    quasiKRight k q C X τ w c t Υ μ i =
      -(Words.cst q C i)⁻¹ • (coidealBarCoeff k q C X τ w c i •
          (Υ (μ - (single i 1 - C.thetaWord τ w (single i 1))) * coidealBarRoot k q C τ w i) +
        t ⟨i, hi⟩ • Υ (μ - single i 1)) :=
  dif_neg hi

theorem quasiKLeft_of_notMem {i : I} (hi : i ∉ X) :
    quasiKLeft k q C X τ w c t Υ μ i =
      -(Words.cst q C i)⁻¹ • ((((q ^ (-(RootDatum.rootLattice C).pairing i
            (C.thetaWord τ w (single i 1))) : kˣ) : k) * c ⟨i, hi⟩) •
          (braidImageE k q C w (τ i) * Υ (μ - (single i 1 - C.thetaWord τ w (single i 1)))) +
        t ⟨i, hi⟩ • Υ (μ - single i 1)) :=
  dif_neg hi

/-- The right hand sides for `derR` depend on the components at two degrees. -/
theorem quasiKRight_congr {i : I} (h₁ : Υ (μ - single i 1) = Υ' (μ - single i 1))
    (h₂ : i ∉ X → Υ (μ - (single i 1 - C.thetaWord τ w (single i 1))) =
      Υ' (μ - (single i 1 - C.thetaWord τ w (single i 1)))) :
    quasiKRight k q C X τ w c t Υ μ i = quasiKRight k q C X τ w c t Υ' μ i := by
  by_cases hi : i ∈ X
  · rw [quasiKRight_of_mem hi, quasiKRight_of_mem hi]
  · rw [quasiKRight_of_notMem hi, quasiKRight_of_notMem hi, h₁, h₂ hi]

/-- The right hand sides for `derL` depend on the components at two degrees. -/
theorem quasiKLeft_congr {i : I} (h₁ : Υ (μ - single i 1) = Υ' (μ - single i 1))
    (h₂ : i ∉ X → Υ (μ - (single i 1 - C.thetaWord τ w (single i 1))) =
      Υ' (μ - (single i 1 - C.thetaWord τ w (single i 1)))) :
    quasiKLeft k q C X τ w c t Υ μ i = quasiKLeft k q C X τ w c t Υ' μ i := by
  by_cases hi : i ∈ X
  · rw [quasiKLeft_of_mem hi, quasiKLeft_of_mem hi]
  · rw [quasiKLeft_of_notMem hi, quasiKLeft_of_notMem hi, h₁, h₂ hi]

omit [DecidableEq I] in
/-- The height drops by one along a simple root. -/
theorem height_sub_single_le (hμ : height μ ≤ (N : ℤ) + 1) (i : I) :
    height (μ - single i 1) ≤ (N : ℤ) := by
  rw [map_sub, height_single]
  omega

variable [Fintype I]

omit [DecidableEq I] in
/-- The height drops along a step `β_i`. -/
theorem height_sub_satakeShift_le (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hμ : height μ ≤ (N : ℤ) + 1) {i : I} (hi : i ∉ X) :
    height (μ - (single i 1 - C.thetaWord τ w (single i 1))) ≤ (N : ℤ) := by
  rw [map_sub]
  have := hadm.two_le_height_satakeShift hw hi
  omega

/-- The right hand sides vanish in degrees that are not nonnegative. -/
theorem quasiK_of_not_nonneg (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hΥ : ∀ ν, ¬ 0 ≤ ν → Υ ν = 0) (hμ : ¬ 0 ≤ μ) (i : I) :
    quasiKRight k q C X τ w c t Υ μ i = 0 ∧ quasiKLeft k q C X τ w c t Υ μ i = 0 := by
  by_cases hi : i ∈ X
  · exact ⟨quasiKRight_of_mem hi, quasiKLeft_of_mem hi⟩
  have h1 : Υ (μ - single i 1) = 0 :=
    hΥ _ fun h => hμ (by simpa using add_nonneg h (single_nonneg.mpr (zero_le_one (α := ℤ)) :
      (0 : I →₀ ℤ) ≤ single i 1))
  have h2 : Υ (μ - (single i 1 - C.thetaWord τ w (single i 1))) = 0 :=
    hΥ _ fun h => hμ (by simpa using add_nonneg h (hadm.satakeShift_nonneg hw hi))
  rw [quasiKRight_of_notMem hi, quasiKLeft_of_notMem hi, h1, h2]
  simp

section

variable {σ : RatFunc ℚ →+* k} (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
  (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
include hσ hC hw

/-- `Y_i = σ X_i`. -/
theorem coidealBarRoot_eq_sigma (i : I) :
    coidealBarRoot k q C τ w i =
      sigma k q (RootDatum.rootLattice C) (braidImageE k q C w (τ i)) := by
  rw [coidealBarRoot, braidImageE_eq_of_isLongestWordIn hσ hC hw.reverse hw]

include hadm

/-- `X_i` lies in `U⁺`, in degree `-Θ α_i`. -/
theorem braidImageE_apply_mem {i : I} (hi : i ∉ X) :
    braidImageE k q C w (τ i) ∈ posSub q (RootDatum.rootLattice C) ∧
      braidImageE k q C w (τ i) ∈
        gradedPart k q (RootDatum.rootLattice C) (-C.thetaWord τ w (single i 1)) := by
  rw [C.thetaWord_single, neg_neg]
  exact braidImageE_mem_posSub_and_gradedPart hC (pow_ne_one_of_map_X hσ)
    (hw.isReducedWord_append_singleton fun h => hi ((hadm.apply_mem_iff i).mp h))

/-- `Y_i` lies in `U⁺`, in degree `-Θ α_i`. -/
theorem coidealBarRoot_mem {i : I} (hi : i ∉ X) :
    coidealBarRoot k q C τ w i ∈ posSub q (RootDatum.rootLattice C) ∧
      coidealBarRoot k q C τ w i ∈
        gradedPart k q (RootDatum.rootLattice C) (-C.thetaWord τ w (single i 1)) := by
  rw [coidealBarRoot_eq_sigma hσ hC hw]
  exact ⟨sigma_mem_posSub (braidImageE_apply_mem hσ hC hadm hw hi).1,
    sigma_mem_gradedPart (braidImageE_apply_mem hσ hC hadm hw hi).2⟩

/-- `E_l Y_i = q ^ (α_l, α_i) Y_i E_l` for `l` in `X`. -/
theorem E_mul_coidealBarRoot {i l : I} (hi : i ∉ X) (hl : l ∈ X) :
    E k q (RootDatum.rootLattice C) l * coidealBarRoot k q C τ w i =
      ((q ^ C.pairing i l : kˣ) : k) •
        (coidealBarRoot k q C τ w i * E k q (RootDatum.rootLattice C) l) := by
  have hp : (RootDatum.rootLattice C).pairing l (single i (-1)) = -C.pairing i l := by
    rw [rootLattice_pairing_single, CartanDatum.pairing]
    ring
  have h := (commute_E_braidImageE_mul_K_of_isAdmissiblePair hσ hC hadm hw hi hl).eq
  rw [mul_assoc (braidImageE k q C w (τ i)), K_mul_E, hp, mul_smul_comm, ← mul_assoc,
    ← mul_assoc, ← smul_mul_assoc] at h
  have h' := congrArg (· * K k q (RootDatum.rootLattice C) (single i 1)) h
  simp only [mul_assoc, K_mul_K, ← single_add, neg_add_cancel, single_zero, K_zero, mul_one]
    at h'
  have h'' := congrArg (sigma k q (RootDatum.rootLattice C)) h'
  rw [map_smul, sigma_mul, sigma_mul, sigma_E, ← coidealBarRoot_eq_sigma hσ hC hw] at h''
  rw [h'', smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_smul]

variable (h : IsQuasiKUpTo k q C X τ w c t N Υ) (hμ : height μ ≤ (N : ℤ) + 1)
include h hμ

/-- The right hand sides of the recursion lie in `U⁺` in degree `μ - α_i`. -/
theorem IsQuasiKUpTo.quasiK_mem (i : I) :
    (quasiKRight k q C X τ w c t Υ μ i ∈ posSub q (RootDatum.rootLattice C) ∧
      quasiKRight k q C X τ w c t Υ μ i ∈
        gradedPart k q (RootDatum.rootLattice C) (μ - single i 1)) ∧
    (quasiKLeft k q C X τ w c t Υ μ i ∈ posSub q (RootDatum.rootLattice C) ∧
      quasiKLeft k q C X τ w c t Υ μ i ∈
        gradedPart k q (RootDatum.rootLattice C) (μ - single i 1)) := by
  classical
  by_cases hi : i ∈ X
  · rw [quasiKRight_of_mem hi, quasiKLeft_of_mem hi]
    exact ⟨⟨zero_mem _, zero_mem _⟩, zero_mem _, zero_mem _⟩
  have hν := height_sub_satakeShift_le hadm hw hμ hi
  have hν' := height_sub_single_le hμ i
  obtain ⟨hX, hXd⟩ := braidImageE_apply_mem hσ hC hadm hw hi
  obtain ⟨hY, hYd⟩ := coidealBarRoot_mem hσ hC hadm hw hi
  have hd : μ - (single i 1 - C.thetaWord τ w (single i 1)) +
      -C.thetaWord τ w (single i 1) = μ - single i 1 := by abel
  rw [quasiKRight_of_notMem hi, quasiKLeft_of_notMem hi]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> refine Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
  · exact mul_mem_posSub (h.mem_posSub _ hν) hY
  · exact h.mem_posSub _ hν'
  · exact hd ▸ SetLike.mul_mem_graded (h.mem_gradedPart _ hν) hYd
  · exact h.mem_gradedPart _ hν'
  · exact mul_mem_posSub hX (h.mem_posSub _ hν)
  · exact h.mem_posSub _ hν'
  · exact hd ▸ add_comm (-C.thetaWord τ w (single i 1)) _ ▸
      SetLike.mul_mem_graded hXd (h.mem_gradedPart _ hν)
  · exact h.mem_gradedPart _ hν'

variable (hct : ∀ j, t j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
include hct

/-- An element of `U⁺_μ` with the derivatives of the recursion has degree negated by `Θ` unless
it is zero. -/
theorem IsQuasiKUpTo.thetaWord_eq_neg_of_derRU_eq (hμ0 : μ ≠ 0)
    {x : Uq k q (RootDatum.rootLattice C)} (hx : x ∈ posSub q (RootDatum.rootLattice C))
    (hxd : x ∈ gradedPart k q (RootDatum.rootLattice C) μ)
    (hder : ∀ i, derRU q (RootDatum.rootLattice C) i x = quasiKRight k q C X τ w c t Υ μ i)
    (hx0 : x ≠ 0) : C.thetaWord τ w μ = -μ := by
  obtain ⟨i, hi⟩ : ∃ i, quasiKRight k q C X τ w c t Υ μ i ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hx0 (eq_zero_of_mem_gradedPart_of_derRU_eq_zero (pow_ne_one_of_map_X hσ)
      (fun y hy => (eval_E_eq_zero_iff_mem_radical hC (pow_ne_one_of_map_X hσ) y).mpr hy) hx hxd
      hμ0 fun j => (hder j).trans (hne j))
  have hiX : i ∉ X := fun hmem => hi (quasiKRight_of_mem hmem)
  exact thetaWord_eq_neg_of_quasiKRight_ne_zero hadm hw hct hi
    (h.thetaWord_eq_neg _ (height_sub_single_le hμ i))
    (h.thetaWord_eq_neg _ (height_sub_satakeShift_le hadm hw hμ hiX))

/-- An element of `U⁺_μ` with the derivatives of the recursion commutes with `E_l`, `l ∈ X`. -/
theorem IsQuasiKUpTo.commute_E_of_derRU_eq (hμnn : 0 ≤ μ) (hμ0 : μ ≠ 0)
    {x : Uq k q (RootDatum.rootLattice C)} (hx : x ∈ posSub q (RootDatum.rootLattice C))
    (hxd : x ∈ gradedPart k q (RootDatum.rootLattice C) μ)
    (hder : ∀ i, derRU q (RootDatum.rootLattice C) i x = quasiKRight k q C X τ w c t Υ μ i)
    {l : I} (hl : l ∈ X) : Commute (E k q (RootDatum.rootLattice C) l) x := by
  classical
  have hq := pow_ne_one_of_map_X hσ
  have hker := eval_E_eq_zero_iff_mem_radical (k := k) (q := q) hC hq
  have hconj : conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l) x = x := by
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]
    have hθ := h.thetaWord_eq_neg_of_derRU_eq hσ hC hadm hw hμ hct hμ0 hx hxd hder hx0
    rw [conjK_apply, K_mul_of_mem_gradedPart hxd, LatticeDatum.rootLattice_root,
      C.latticeForm_comm, latticeForm_single_left_eq_pairing, hadm.pairing_eq_zero_of_mem hw hθ hl,
      zpow_zero, Units.val_one, one_smul, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]
  show _ = _
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_gradedPart_of_derRU_eq_zero hq (fun y hy => (hker y).mpr hy)
    (μ := μ + (RootDatum.rootLattice C).root l) ?_ ?_ ?_ fun j => ?_
  · exact Submodule.sub_mem _ (E_mul_mem_posSub l hx) (mul_mem_posSub hx (E_mem_posSub l))
  · refine Submodule.sub_mem _ ?_ (SetLike.mul_mem_graded hxd (E_mem_gradedPart k q _ l))
    exact add_comm ((RootDatum.rootLattice C).root l) μ ▸
      SetLike.mul_mem_graded (E_mem_gradedPart k q _ l) hxd
  · intro h0
    have h1 := DFunLike.congr_fun h0 l
    have h2 := Finsupp.le_def.mp hμnn l
    rw [LatticeDatum.rootLattice_root, Finsupp.add_apply, single_eq_same] at h1
    simp only [Finsupp.zero_apply] at h1 h2
    omega
  rw [map_sub, derRU_E_mul hq hker j l hx, derRU_mul_E hq hker j l hx, hder]
  by_cases hj : j ∈ X
  · rw [quasiKRight_of_mem hj]
    split_ifs with hlj
    · subst hlj
      rw [hconj]
      simp
    · simp
  have hlj : l ≠ j := fun e => hj (e ▸ hl)
  rw [if_neg hlj, if_neg hlj, zero_add, zero_add, sub_eq_zero, quasiKRight_of_notMem hj,
    smul_mul_assoc, mul_smul_comm, smul_comm (_ : k) (-(Words.cst q C j)⁻¹)]
  refine congrArg _ ?_
  have hν := h.commute_E _ (height_sub_satakeShift_le hadm hw hμ hj) l hl
  rw [mul_add, add_mul, smul_add, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    ← mul_assoc, hν.eq, mul_assoc, E_mul_coidealBarRoot hσ hC hadm hw hj hl, mul_smul_comm,
    smul_comm (coidealBarCoeff k q C X τ w c j), mul_assoc]
  congr 1
  by_cases ht0 : t ⟨j, hj⟩ = 0
  · simp [ht0]
  have hjl : C.pairing j l = 0 := by
    rw [CartanDatum.pairing, (hct _ ht0).2 l hl, mul_zero]
  rw [hjl, zpow_zero, Units.val_one, one_smul,
    (h.commute_E _ (height_sub_single_le hμ j) l hl).eq]

omit hct in
/-- The compatibility `derR i A'_j = derL j A_i` of the right hand sides of the recursion. -/
theorem IsQuasiKUpTo.derRU_quasiKLeft (i j : I) :
    derRU q (RootDatum.rootLattice C) i (quasiKLeft k q C X τ w c t Υ μ j) =
      derLU q (RootDatum.rootLattice C) j (quasiKRight k q C X τ w c t Υ μ i) := by
  classical
  have hq := pow_ne_one_of_map_X hσ
  have hker := eval_E_eq_zero_iff_mem_radical (k := k) (q := q) hC hq
  by_cases hi : i ∈ X
  · rw [quasiKRight_of_mem hi, map_zero]
    by_cases hj : j ∈ X
    · rw [quasiKLeft_of_mem hj, map_zero]
    have hν := height_sub_satakeShift_le hadm hw hμ hj
    rw [quasiKLeft_of_notMem hj, map_smul, map_add, map_smul, map_smul,
      derRU_mul hq hker i (braidImageE_apply_mem hσ hC hadm hw hj).1 (h.mem_posSub _ hν),
      derRU_braidImageE_eq_zero hσ hC hw (fun e => hj ((hadm.apply_mem_iff j).mp e)) hi,
      h.derRU_apply _ hν, h.derRU_apply _ (height_sub_single_le hμ j), quasiKRight_of_mem hi,
      quasiKRight_of_mem hi]
    simp
  by_cases hj : j ∈ X
  · have hν := height_sub_satakeShift_le hadm hw hμ hi
    have hτi : τ i ∉ X := fun e => hi ((hadm.apply_mem_iff i).mp e)
    have hY : derLU q (RootDatum.rootLattice C) j (coidealBarRoot k q C τ w i) = 0 := by
      rw [coidealBarRoot_eq_sigma hσ hC hw,
        ← sigma_derRU hq hker j (braidImageE_apply_mem hσ hC hadm hw hi).1,
        derRU_braidImageE_eq_zero hσ hC hw hτi hj, map_zero]
    rw [quasiKLeft_of_mem hj, map_zero, quasiKRight_of_notMem hi, map_smul, map_add, map_smul,
      map_smul, derLU_mul hq hker j (h.mem_posSub _ hν) (coidealBarRoot_mem hσ hC hadm hw hi).1,
      hY, h.derLU_apply _ hν, h.derLU_apply _ (height_sub_single_le hμ i), quasiKLeft_of_mem hj,
      quasiKLeft_of_mem hj]
    simp
  have hνi := height_sub_satakeShift_le hadm hw hμ hi
  have hνj := height_sub_satakeShift_le hadm hw hμ hj
  have hτj : τ j ∉ X := fun e => hj ((hadm.apply_mem_iff j).mp e)
  -- the terms in which the root vectors are differentiated
  have hmid : ((Words.cst q C j)⁻¹ * (((q ^ (-(RootDatum.rootLattice C).pairing j
        (C.thetaWord τ w (single j 1))) : kˣ) : k) * c ⟨j, hj⟩)) •
      (derRU q (RootDatum.rootLattice C) i (braidImageE k q C w (τ j)) *
        conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
          (Υ (μ - (single j 1 - C.thetaWord τ w (single j 1))))) =
      ((Words.cst q C i)⁻¹ * coidealBarCoeff k q C X τ w c i) •
        (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j)
            (Υ (μ - (single i 1 - C.thetaWord τ w (single i 1)))) *
          derLU q (RootDatum.rootLattice C) j (coidealBarRoot k q C τ w i)) := by
    by_cases hij : i = τ j
    · obtain rfl : j = τ i := by rw [hij, hadm.involutive j]
      have hcst : Words.cst q C (τ i) = Words.cst q C i := by
        rw [Words.cst, Words.cst, hadm.isFormAutomorphism.d_apply]
      rw [hadm.satakeShift_apply hw i, derLU_coidealBarRoot hσ hC hadm hw hi, hadm.involutive i,
        hadm.pairing_satakeTheta_apply hw i, hcst, coidealBarCoeff_of_notMem hj]
      refine congrArg _ ?_
      set ν := μ - (single i 1 - C.thetaWord τ w (single i 1))
      set Z := derRU q (RootDatum.rootLattice C) i (braidImageE k q C w i) with hZ
      by_cases h0 : Υ ν = 0
      · simp [h0]
      have hZmem := derRU_braidImageE_mem_adjoin (k := k) hσ hC hw hi
      have hcomm : Commute Z (Υ ν) :=
        (Subalgebra.mem_centralizer_iff k).mp
          (Algebra.adjoin_le (S := Subalgebra.centralizer k {Υ ν}) (by
            rintro _ ⟨l, hl, rfl⟩
            refine (Subalgebra.mem_centralizer_iff k).mpr fun y hy => ?_
            rw [Set.mem_singleton_iff.mp hy]
            exact (h.commute_E ν hνi l hl).eq.symm) hZmem) _ rfl |>.symm
      rw [conjK_apply, conjK_apply, K_mul_of_mem_gradedPart (h.mem_gradedPart ν hνi),
        K_mul_of_mem_gradedPart (h.mem_gradedPart ν hνi), C.latticeForm_comm ν,
        C.latticeForm_comm ν, LatticeDatum.rootLattice_root, LatticeDatum.rootLattice_root,
        latticeForm_single_left_eq_pairing, latticeForm_single_left_eq_pairing,
        hadm.pairing_apply hw (h.thetaWord_eq_neg ν hνi h0) i]
      simp only [smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one,
        mul_smul_comm]
      rw [hcomm.eq]
    · have hji : j ≠ τ i := fun e => hij (by rw [e, hadm.involutive i])
      rw [derRU_braidImageE_of_ne hσ hC hw hτj hij, coidealBarRoot_eq_sigma hσ hC hw,
        ← sigma_derRU hq hker j (braidImageE_apply_mem hσ hC hadm hw hi).1,
        derRU_braidImageE_of_ne hσ hC hw (fun e => hi ((hadm.apply_mem_iff i).mp e)) hji]
      simp
  rw [quasiKLeft_of_notMem hj, quasiKRight_of_notMem hi, map_smul, map_add, map_smul, map_smul,
    derRU_mul hq hker i (braidImageE_apply_mem hσ hC hadm hw hj).1 (h.mem_posSub _ hνj),
    h.derRU_apply _ hνj, h.derRU_apply _ (height_sub_single_le hμ j), quasiKRight_of_notMem hi,
    quasiKRight_of_notMem hi, map_smul, map_add, map_smul, map_smul,
    derLU_mul hq hker j (h.mem_posSub _ hνi) (coidealBarRoot_mem hσ hC hadm hw hi).1,
    h.derLU_apply _ hνi, h.derLU_apply _ (height_sub_single_le hμ i), quasiKLeft_of_notMem hj,
    quasiKLeft_of_notMem hj]
  simp only [sub_right_comm μ _ (single i 1), sub_right_comm μ _ (single i 1 - _), mul_add,
    add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
  linear_combination (norm := module) -hmid

end

end Uq

end QuantumGroup
