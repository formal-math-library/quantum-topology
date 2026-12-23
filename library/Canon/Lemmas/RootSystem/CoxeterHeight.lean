/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.Components
import Canon.Lemmas.RootSystem.CoxeterNumberBound
import Canon.Lemmas.RootSystem.Relabel
import Canon.RootSystem.MaxCoxeter

/-!
# The Coxeter number and the height of the highest root

Let `C` be an indecomposable Cartan datum of finite type, with the highest root `θ = ∑ m_i α_i` and
the highest short root `φ`.  The Coxeter number is

`h = 1 + ∑ m_i = 1 + ⟨ρ, φ^∨⟩ = 1 + max ⟨ρ, β^∨⟩`,

where `β` runs over the roots.  The proof compares each of these numbers with the factor `h` in
`∑ ⟨x, β^∨⟩ (β, y) = h (x, y)`, with the sum over the positive roots `β`.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.isGreatest_height`: the Coxeter number is one more than the
  greatest height of a root.
* `QuantumGroup.CartanDatum.IsFiniteType.maxCoxeterNumber_eq_height_add_one`: the number
  `maxCoxeterNumber` is one more than the height of the highest root.
* `QuantumGroup.CartanDatum.IsFiniteType.isGreatest_height_add_one`: for a datum with several
  indecomposable components it is the greatest of these numbers.
-/

open Finset Function

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The positive roots of a datum of finite type, as a finite set. -/
private noncomputable def pos (hC : C.IsFiniteType) : Finset (I → ℤ) :=
  hC.finite_positiveRoots.toFinset

private theorem mem_pos (hC : C.IsFiniteType) {β : I → ℤ} : β ∈ pos hC ↔ β ∈ C.positiveRoots :=
  hC.finite_positiveRoots.mem_toFinset

/-- The sum of a function over the positive roots and over their images under `s_i`. -/
private theorem sum_pos_rootReflection [DecidableEq I] (hC : C.IsFiniteType) (i : I)
    (g : (I → ℤ) → ℤ) : ∑ β ∈ pos hC, g (C.rootReflection i β) =
      ∑ β ∈ pos hC, g β - g (Pi.single i 1) + g (-Pi.single i 1) := by
  have hi : Pi.single i 1 ∈ pos hC := (mem_pos hC).2 ⟨C.single_mem_roots i, fun j => by
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]⟩
  have hmem : ∀ β ∈ (pos hC).erase (Pi.single i 1),
      C.rootReflection i β ∈ (pos hC).erase (Pi.single i 1) := fun β hβ => by
    rw [mem_erase, mem_pos] at hβ ⊢
    refine ⟨fun h => ?_, hC.rootReflection_mem_positiveRoots hβ.2 hβ.1⟩
    have h1 : β = -Pi.single i 1 := by
      rw [← C.rootReflection_rootReflection i β, h, rootReflection_single]
    have h2 := hβ.2.2 i
    rw [h1] at h2
    simp at h2
  have h1 : ∑ β ∈ (pos hC).erase (Pi.single i 1), g (C.rootReflection i β) =
      ∑ β ∈ (pos hC).erase (Pi.single i 1), g β :=
    sum_nbij' (C.rootReflection i) (C.rootReflection i) hmem hmem
      (fun β _ => C.rootReflection_rootReflection i β)
      (fun β _ => C.rootReflection_rootReflection i β) fun _ _ => rfl
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, h1, rootReflection_single]
  ring

private theorem corootPairing_neg {β : I → ℤ} (hβ : β ∈ C.roots) (x : I → ℤ) :
    C.corootPairing (-β) x = -C.corootPairing β x :=
  Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne' (by
    have h := C.corootPairing_mul_rootNorm (neg_mem_roots hβ) x
    rw [rootNorm_neg, form_neg_left] at h
    rw [h, neg_mul, C.corootPairing_mul_rootNorm hβ]
    ring)

private theorem corootPairing_smul {β : I → ℤ} (hβ : β ∈ C.roots) (m : ℤ) (x : I → ℤ) :
    C.corootPairing β (m • x) = m * C.corootPairing β x :=
  Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne' (by
    rw [C.corootPairing_mul_rootNorm hβ, mul_assoc, C.corootPairing_mul_rootNorm hβ,
      form_smul_right]
    ring)

private theorem corootPairing_add {β : I → ℤ} (hβ : β ∈ C.roots) (x y : I → ℤ) :
    C.corootPairing β (x + y) = C.corootPairing β x + C.corootPairing β y :=
  Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne' (by
    rw [add_mul, C.corootPairing_mul_rootNorm hβ, C.corootPairing_mul_rootNorm hβ,
      C.corootPairing_mul_rootNorm hβ, form_add_right]
    ring)

/-- The form `∑ ⟨x, β^∨⟩ (β, y)`, with the sum over the positive roots. -/
private noncomputable def rootForm (hC : C.IsFiniteType) (γ δ : I → ℤ) : ℤ :=
  ∑ β ∈ pos hC, C.corootPairing β (C.toWeight γ) * C.form β (C.toWeight δ)

private theorem rootForm_comm (hC : C.IsFiniteType) (γ δ : I → ℤ) :
    rootForm hC γ δ = rootForm hC δ γ :=
  sum_congr rfl fun β hβ => by
    have hβ := ((mem_pos hC).1 hβ).1
    refine Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne' ?_
    linear_combination C.form β (C.toWeight δ) * C.corootPairing_mul_rootNorm hβ (C.toWeight γ) -
      C.form β (C.toWeight γ) * C.corootPairing_mul_rootNorm hβ (C.toWeight δ)

private theorem rootForm_add (hC : C.IsFiniteType) (γ δ δ' : I → ℤ) :
    rootForm hC γ (δ + δ') = rootForm hC γ δ + rootForm hC γ δ' := by
  rw [rootForm, rootForm, rootForm, ← sum_add_distrib]
  exact sum_congr rfl fun β _ => by rw [toWeight_add, form_add_right, mul_add]

private theorem rootForm_smul (hC : C.IsFiniteType) (m : ℤ) (γ δ : I → ℤ) :
    rootForm hC γ (m • δ) = m * rootForm hC γ δ := by
  rw [rootForm, rootForm, mul_sum]
  exact sum_congr rfl fun β _ => by rw [toWeight_smul, form_smul_right]; ring

private theorem rootForm_rootReflection [DecidableEq I] (hC : C.IsFiniteType) (i : I)
    (γ δ : I → ℤ) :
    rootForm hC (C.rootReflection i γ) (C.rootReflection i δ) = rootForm hC γ δ := by
  have h := sum_pos_rootReflection hC i fun β =>
    C.corootPairing β (C.toWeight γ) * C.form β (C.toWeight δ)
  rw [corootPairing_neg (C.single_mem_roots i), form_neg_left, neg_mul_neg, sub_add_cancel] at h
  exact (sum_congr rfl fun β _ => by
    rw [corootPairing_rootReflection, form_rootReflection, ← toWeight_rootReflection]).trans h

/-- The form is determined by its values on the simple roots. -/
private theorem two_mul_rootForm_single [DecidableEq I] (hC : C.IsFiniteType) (i : I) (δ : I → ℤ) :
    2 * rootForm hC δ (Pi.single i 1) =
      C.toWeight δ i * rootForm hC (Pi.single i 1) (Pi.single i 1) := by
  have h := rootForm_rootReflection hC i (Pi.single i 1) δ
  have h1 : C.rootReflection i δ = δ + (-C.toWeight δ i) • (Pi.single i 1 : I → ℤ) := by
    rw [rootReflection, neg_smul, sub_eq_add_neg]
  have h2 : C.rootReflection i (Pi.single i 1) = (-1 : ℤ) • (Pi.single i 1 : I → ℤ) := by
    rw [rootReflection_single, neg_one_smul]
  rw [h1, rootForm_add, rootForm_smul, rootForm_comm, rootForm_comm hC _ (Pi.single i 1), h2,
    rootForm_smul, rootForm_smul, rootForm_comm hC (Pi.single i 1) δ] at h
  linarith

/-- **The form is a multiple of the invariant form** of an indecomposable datum. -/
private theorem rootForm_mul_rootNorm (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (γ δ : I → ℤ) : rootForm hC γ γ * C.rootNorm δ = rootForm hC δ δ * C.rootNorm γ := by
  classical
  obtain ⟨⟨i₀⟩, hS⟩ := hind
  have hd : ∀ i, (C.d i : ℤ) ≠ 0 := fun i => by exact_mod_cast (C.d_pos i).ne'
  set t : I → ℤ := fun i => rootForm hC (Pi.single i 1) (Pi.single i 1) with ht
  have hadj : ∀ i j, C.cartan i j ≠ 0 → t i * C.d j = t j * C.d i := fun i j h => by
    have h1 := two_mul_rootForm_single hC i (Pi.single j 1)
    have h2 := two_mul_rootForm_single hC j (Pi.single i 1)
    rw [rootForm_comm, h1, toWeight_single, toWeight_single] at h2
    refine mul_left_cancel₀ h ?_
    change C.cartan i j * t i = C.cartan j i * t j at h2
    linear_combination (C.d j : ℤ) * h2 - t j * C.symm i j
  have hall : ∀ i, t i * C.d i₀ = t i₀ * C.d i := fun i => by
    have h : univ.filter (fun i => t i * C.d i₀ = t i₀ * C.d i) = univ := hS _ ⟨i₀, by simp⟩
      fun i hi j hj => by_contra fun hij => hj (mem_filter.2 ⟨mem_univ j, ?_⟩)
    · exact (mem_filter.1 (h.symm ▸ mem_univ i : i ∈ univ.filter _)).2
    · refine mul_left_cancel₀ (hd i) ?_
      linear_combination (C.d j : ℤ) * (mem_filter.1 hi).2 - (C.d i₀ : ℤ) * hadj i j hij
  have key : ∀ γ, 2 * rootForm hC γ γ * C.d i₀ = t i₀ * C.rootNorm γ := fun γ => by
    have h1 : ∀ δ, 2 * rootForm hC γ δ = ∑ i, δ i * (C.toWeight γ i * t i) := fun δ => by
      have h2 : rootForm hC γ δ = ∑ i, δ i * rootForm hC γ (Pi.single i 1) := by
        conv_lhs => rw [← univ_sum_single δ]
        rw [show (∑ i, Pi.single i (δ i) : I → ℤ) = ∑ i, δ i • (Pi.single i 1 : I → ℤ) from
          sum_congr rfl fun i _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]]
        induction (univ : Finset I) using Finset.induction with
        | empty => simp [rootForm, form_zero_right, C.toWeight_zero]
        | insert i s hi ih => rw [sum_insert hi, sum_insert hi, rootForm_add, rootForm_smul, ih]
      rw [h2, mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_left_comm, two_mul_rootForm_single]
    rw [h1, sum_mul, rootNorm, form, mul_sum]
    exact sum_congr rfl fun i _ => by linear_combination γ i * C.toWeight γ i * hall i
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (hd i₀)) ?_
  linear_combination C.rootNorm δ * key γ - C.rootNorm γ * key δ

/-- The sum of the positive coroots pairs with every simple root as `2`. -/
private theorem sum_corootPairing_toWeight (hC : C.IsFiniteType) (γ : I → ℤ) :
    ∑ β ∈ pos hC, C.corootPairing β (C.toWeight γ) = 2 * ∑ i, γ i := by
  classical
  have h1 : ∀ i, ∑ β ∈ pos hC, C.corootPairing β (C.toWeight (Pi.single i 1)) = 2 := fun i => by
    have h := sum_pos_rootReflection hC i fun β => C.corootPairing β (C.toWeight (Pi.single i 1))
    have hs := C.single_mem_roots i
    rw [corootPairing_neg hs, corootPairing_toWeight_self hs,
      show ∑ β ∈ pos hC, C.corootPairing (C.rootReflection i β) (C.toWeight (Pi.single i 1)) =
        -∑ β ∈ pos hC, C.corootPairing β (C.toWeight (Pi.single i 1)) by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun β hβ => by
          rw [corootPairing_rootReflection, rootReflection_single, ← neg_one_smul ℤ,
            toWeight_smul, corootPairing_smul ((mem_pos hC).1 hβ).1, neg_one_mul]] at h
    linarith
  have h2 : ∀ β ∈ pos hC, C.corootPairing β (C.toWeight γ) =
      ∑ i, γ i * C.corootPairing β (C.toWeight (Pi.single i 1)) := fun β hβ => by
    have hβ := ((mem_pos hC).1 hβ).1
    rw [show C.toWeight γ = ∑ i, γ i • C.toWeight (Pi.single i 1) from
      sum_congr rfl fun i _ => by rw [toWeight_single]]
    induction (univ : Finset I) using Finset.induction with
    | empty => simp [corootPairing, form_zero_right]
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, corootPairing_add hβ, corootPairing_smul hβ, ih]
  rw [sum_congr rfl h2, sum_comm, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, h1, mul_comm]

/-- The sum of the positive roots pairs with a coroot as twice the Weyl vector. -/
private theorem sum_corootPairing (hC : C.IsFiniteType) {γ : I → ℤ} (hγ : γ ∈ C.roots) :
    ∑ β ∈ pos hC, C.corootPairing γ (C.toWeight β) = 2 * C.corootPairing γ C.rho := by
  classical
  have h := hC.finsum_toWeight_positiveRoots
  rw [finsum_mem_eq_finite_toFinset_sum _ hC.finite_positiveRoots] at h
  rw [← corootPairing_smul hγ, show (2 : ℤ) • C.rho = ∑ β ∈ pos hC, C.toWeight β from
    (h.trans (by rw [← natCast_zsmul]; rfl)).symm]
  induction pos hC using Finset.induction with
  | empty => simp [corootPairing, form_zero_right]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, corootPairing_add hγ, ih]

private theorem two_mul_rootForm_self (hC : C.IsFiniteType) {γ : I → ℤ} (hγ : γ ∈ C.roots) :
    2 * rootForm hC γ γ = C.rootNorm γ * ∑ β ∈ pos hC,
      C.corootPairing β (C.toWeight γ) * C.corootPairing γ (C.toWeight β) := by
  rw [rootForm, mul_sum, mul_sum]
  exact sum_congr rfl fun β _ => by
    linear_combination -C.corootPairing β (C.toWeight γ) *
      C.corootPairing_mul_rootNorm hγ (C.toWeight β) +
      2 * C.corootPairing β (C.toWeight γ) * C.form_toWeight_comm β γ

/-- The pairings of a dominant root with the positive roots. -/
private theorem pairings_of_dominant (hC : C.IsFiniteType) {γ β : I → ℤ} (hγ : γ ∈ C.roots)
    (hdom : 0 ≤ C.toWeight γ) (hβ : β ∈ pos hC) :
    (C.corootPairing β (C.toWeight γ) = 0 ∧ C.corootPairing γ (C.toWeight β) = 0) ∨
      (1 ≤ C.corootPairing β (C.toWeight γ) ∧ 1 ≤ C.corootPairing γ (C.toWeight β)) := by
  obtain ⟨hβ, hβ0⟩ := (mem_pos hC).1 hβ
  have h1 := C.corootPairing_mul_rootNorm hβ (C.toWeight γ)
  have h2 := C.corootPairing_mul_rootNorm hγ (C.toWeight β)
  have h3 := C.rootNorm_pos_of_mem_roots hβ
  have h4 := C.rootNorm_pos_of_mem_roots hγ
  rw [C.form_toWeight_comm γ β] at h2
  rcases (C.form_nonneg hβ0 hdom).eq_or_lt with h | h
  · rw [← h, mul_zero] at h1 h2
    exact Or.inl ⟨(mul_eq_zero.1 h1).resolve_right h3.ne', (mul_eq_zero.1 h2).resolve_right h4.ne'⟩
  · exact Or.inr ⟨pos_of_mul_pos_left (by linarith) h3.le, pos_of_mul_pos_left (by linarith) h4.le⟩

/-- The height of the coroot of a dominant root is bounded by the factor of the form. -/
private theorem le_rootForm_of_dominant (hC : C.IsFiniteType) {γ : I → ℤ} (hγ : γ ∈ pos hC)
    (hdom : 0 ≤ C.toWeight γ) : C.rootNorm γ * (C.corootPairing γ C.rho + 1) ≤ rootForm hC γ γ := by
  classical
  have hγr := ((mem_pos hC).1 hγ).1
  refine le_of_mul_le_mul_left ?_ two_pos
  rw [two_mul_rootForm_self hC hγr, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (C.rootNorm_pos_of_mem_roots hγr).le
  rw [mul_add, ← sum_corootPairing hC hγr, ← add_sum_erase _ _ hγ, ← add_sum_erase _ _ hγ,
    corootPairing_toWeight_self hγr]
  have h : ∑ β ∈ (pos hC).erase γ, C.corootPairing γ (C.toWeight β) ≤
      ∑ β ∈ (pos hC).erase γ,
        C.corootPairing β (C.toWeight γ) * C.corootPairing γ (C.toWeight β) :=
    sum_le_sum fun β hβ => by
      rcases pairings_of_dominant hC hγr hdom (mem_of_mem_erase hβ) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, mul_zero]
      · exact le_mul_of_one_le_left (by linarith) h1
  linarith

/-- The factor of the form is one more than the height of the coroot of the highest short root. -/
private theorem rootForm_highestShortRoot (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    rootForm hC C.highestShortRoot C.highestShortRoot = C.rootNorm C.highestShortRoot *
      (C.corootPairing C.highestShortRoot C.rho + 1) := by
  classical
  obtain ⟨hφ, hle⟩ := hC.isGreatest_highestShortRoot hind
  have hdom : 0 ≤ C.toWeight C.highestShortRoot := fun i =>
    IsFiniteType.toWeight_nonneg_of_maximal (S := C.shortRoots)
      (fun i _ h => C.rootReflection_mem_shortRoots i h) ⟨hφ, fun _ h _ => hle h⟩ i
  have hpos : C.highestShortRoot ∈ pos hC :=
    (mem_pos hC).2 ⟨hφ.1, fun i => (hC.highestShortRoot_pos C hind i).le⟩
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [two_mul_rootForm_self hC hφ.1, mul_left_comm, mul_add, ← sum_corootPairing hC hφ.1,
    ← add_sum_erase _ _ hpos, ← add_sum_erase _ _ hpos, corootPairing_toWeight_self hφ.1]
  have h : ∑ β ∈ (pos hC).erase C.highestShortRoot,
      C.corootPairing β (C.toWeight C.highestShortRoot) *
        C.corootPairing C.highestShortRoot (C.toWeight β) =
      ∑ β ∈ (pos hC).erase C.highestShortRoot,
        C.corootPairing C.highestShortRoot (C.toWeight β) := sum_congr rfl fun β hβ => by
    have hβr := ((mem_pos hC).1 (mem_of_mem_erase hβ)).1
    rcases pairings_of_dominant hC hφ.1 hdom (mem_of_mem_erase hβ) with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [h1, h2, mul_zero]
    · rw [show C.corootPairing β (C.toWeight C.highestShortRoot) = 1 from le_antisymm ?_ h1,
        one_mul]
      by_contra hlt
      have h2 := C.corootPairing_mul_rootNorm hβr (C.toWeight C.highestShortRoot)
      have h3 := C.rootNorm_pos_of_mem_roots hβr
      have h4 := hC _ (sub_ne_zero.2 (ne_of_mem_erase hβ))
      rw [rootNorm_sub] at h4
      nlinarith [hφ.2 β hβr]
  rw [h]
  ring

/-- The factor of the form is one more than the height of the highest root. -/
private theorem rootForm_highestRoot (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    rootForm hC C.highestRoot C.highestRoot =
      C.rootNorm C.highestRoot * (∑ i, C.highestRoot i + 1) := by
  classical
  obtain ⟨hθ, hle⟩ := hC.isGreatest_highestRoot hind
  have hmax : Maximal (· ∈ C.roots) C.highestRoot := ⟨hθ, fun _ h _ => hle h⟩
  have hdom : 0 ≤ C.toWeight C.highestRoot := fun i =>
    IsFiniteType.toWeight_nonneg_of_maximal (fun i _ h => C.rootReflection_mem_roots i h) hmax i
  have hθ0 : 0 ≤ C.highestRoot := fun i => (hC.pos_of_maximal hind subset_rfl
    (fun i _ h => C.rootReflection_mem_roots i h) hmax i).le
  have hpos : C.highestRoot ∈ pos hC := (mem_pos hC).2 ⟨hθ, hθ0⟩
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [two_mul_rootForm_self hC hθ, mul_left_comm, mul_add, ← sum_corootPairing_toWeight hC,
    ← add_sum_erase _ _ hpos, ← add_sum_erase _ _ hpos, corootPairing_toWeight_self hθ]
  have h : ∑ β ∈ (pos hC).erase C.highestRoot, C.corootPairing β (C.toWeight C.highestRoot) *
        C.corootPairing C.highestRoot (C.toWeight β) =
      ∑ β ∈ (pos hC).erase C.highestRoot, C.corootPairing β (C.toWeight C.highestRoot) :=
    sum_congr rfl fun β hβ => by
    have hβr := ((mem_pos hC).1 (mem_of_mem_erase hβ)).1
    rcases pairings_of_dominant hC hθ hdom (mem_of_mem_erase hβ) with ⟨h1, h2⟩ | ⟨-, h1⟩
    · rw [h1, h2, mul_zero]
    · rw [show C.corootPairing C.highestRoot (C.toWeight β) = 1 from le_antisymm ?_ h1, mul_one]
      by_contra hlt
      have h2 := hle (neg_mem_roots (sub_corootPairing_smul_mem_roots hθ hβr))
      refine ne_of_mem_erase hβ (le_antisymm (hle hβr) fun i => ?_)
      have h3 := h2 i
      have h4 := hθ0 i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3 h4
      nlinarith
  rw [h]
  ring

/-- The coroot of the highest short root is the coroot of greatest height. -/
private theorem corootPairing_rho_le (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.corootPairing β C.rho ≤ C.corootPairing C.highestShortRoot C.rho := by
  classical
  obtain ⟨γ, hγ, hmax⟩ := hC.finite_roots.exists_maximalFor (fun β => C.corootPairing β C.rho) _
    ⟨β, hβ⟩
  have hmax : ∀ δ ∈ C.roots, C.corootPairing δ C.rho ≤ C.corootPairing γ C.rho := fun δ hδ =>
    (le_total _ _).elim id fun h => hmax hδ h
  have hγN := C.rootNorm_pos_of_mem_roots hγ
  have h3 := C.corootPairing_mul_rootNorm hγ C.rho
  have hdom : 0 ≤ C.toWeight γ := fun i => by
    have h1 := hmax _ (C.rootReflection_mem_roots i hγ)
    have h2 := C.corootPairing_mul_rootNorm (C.rootReflection_mem_roots i hγ) C.rho
    have h4 : C.form γ (C.simpleRoot i) = C.d i * C.toWeight γ i := by
      rw [← toWeight_single, form_toWeight_comm, form_single_left]
    rw [rootNorm_rootReflection, form_rootReflection, simpleReflection, form_sub_right, rho,
      one_smul, h4] at h2
    have h5 : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    refine nonneg_of_mul_nonneg_right (b := C.toWeight γ i) ?_ h5
    nlinarith
  have hφ := (hC.isGreatest_highestShortRoot hind).1.1
  have h1 := hC.one_le_corootPairing_highestShortRoot_rho hind
  have hpos : γ ∈ pos hC := (mem_pos hC).2 ⟨hγ, (hC.nonneg_or_nonpos_of_mem_roots hγ).resolve_right
    fun h => by
      have h4 : C.form γ C.rho ≤ 0 := by
        rw [← neg_nonneg, ← form_neg_left]
        exact C.form_nonneg (neg_nonneg.2 h) fun _ => zero_le_one
      nlinarith [hmax _ hφ]⟩
  have h4 := le_rootForm_of_dominant hC hpos hdom
  have h5 := rootForm_mul_rootNorm hC hind γ C.highestShortRoot
  have h6 := C.rootNorm_pos_of_mem_roots hφ
  rw [rootForm_highestShortRoot hC hind] at h5
  refine (hmax β hβ).trans ?_
  have h7 : rootForm hC γ γ = C.rootNorm γ * (C.corootPairing C.highestShortRoot C.rho + 1) :=
    mul_right_cancel₀ h6.ne' (by linear_combination h5)
  rw [h7] at h4
  linarith [le_of_mul_le_mul_left h4 hγN]

/-- The height of the highest root. -/
private theorem sum_highestRoot (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    ∑ i, C.highestRoot i = C.corootPairing C.highestShortRoot C.rho := by
  classical
  have h1 := rootForm_mul_rootNorm hC hind C.highestRoot C.highestShortRoot
  have h2 := C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestShortRoot hind).1.1
  have h3 := C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hind).1
  rw [rootForm_highestShortRoot hC hind, rootForm_highestRoot hC hind] at h1
  exact mul_right_cancel₀ (mul_pos h2 h3).ne' (by linear_combination h1)

/-- **The Coxeter number is one more than the greatest height of a root.** -/
theorem IsFiniteType.isGreatest_height (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    IsGreatest {n : ℤ | ∃ β ∈ C.roots, n = ∑ i, β i + 1} C.coxeterNumber := by
  classical
  have h := hC.isGreatest_highestRoot hind
  have h0 := hC.one_le_corootPairing_highestShortRoot_rho hind
  have hh : (C.coxeterNumber : ℤ) = ∑ i, C.highestRoot i + 1 := by
    rw [sum_highestRoot hC hind, coxeterNumber]
    omega
  refine ⟨⟨_, h.1, hh⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  rw [hh]
  gcongr
  exact h.2 hβ _

/-- The numbers whose greatest element is one less than `maxCoxeterNumber`. -/
private theorem isGreatest_corootPairing (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    ∃ m : ℕ, (m : ℤ) = ∑ i, C.highestRoot i ∧
      IsGreatest {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} m := by
  classical
  have hφ := (hC.isGreatest_highestShortRoot hind).1.1
  have h0 := hC.one_le_corootPairing_highestShortRoot_rho hind
  refine ⟨(C.corootPairing C.highestShortRoot C.rho).toNat, by rw [sum_highestRoot hC hind]; omega,
    ⟨_, hφ, by omega⟩, ?_⟩
  rintro n ⟨β, hβ, hn⟩
  have := corootPairing_rho_le hC hind hβ
  omega

/-- **The Coxeter number of a simple Lie algebra is one more than the height of its highest
root.** -/
theorem IsFiniteType.maxCoxeterNumber_eq_height_add_one (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) : (C.maxCoxeterNumber : ℤ) = ∑ i, C.highestRoot i + 1 := by
  obtain ⟨m, hm, h⟩ := isGreatest_corootPairing hC hind
  rw [maxCoxeterNumber, h.csSup_eq, Nat.cast_add, hm, Nat.cast_one]

/-- **The Coxeter number of a semisimple Lie algebra is the greatest one of its simple factors.**
Let the simple roots of `C` be divided into parts that are indecomposable and orthogonal to each
other.  Then `maxCoxeterNumber` is the greatest of the numbers `m + 1`, where `m` is the height of
the highest root of a part. -/
theorem IsFiniteType.isGreatest_height_add_one {J : Type*} [Finite J] [Nonempty J] {N : J → Type*}
    [∀ j, Fintype (N j)] (hC : C.IsFiniteType) (e : (Σ j, N j) ≃ I)
    (hind : ∀ j, (C.comap (fun i => e ⟨j, i⟩)
      (e.injective.comp sigma_mk_injective)).IsIndecomposable)
    (h0 : ∀ j j' i i', j ≠ j' → C.cartan (e ⟨j, i⟩) (e ⟨j', i'⟩) = 0) :
    IsGreatest (Set.range fun j => ∑ i, (C.comap (fun i => e ⟨j, i⟩)
      (e.injective.comp sigma_mk_injective)).highestRoot i + 1) (C.maxCoxeterNumber : ℤ) := by
  classical
  have := Fintype.ofFinite J
  let D : ∀ j, CartanDatum (N j) := fun j => C.comap (fun i => e ⟨j, i⟩)
    (e.injective.comp sigma_mk_injective)
  have hrel : IsRelabelled C (C.comap e e.injective) e := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hroots := roots_sigma (C.comap e e.injective) D (fun _ _ _ => rfl) h0
  have hw := toWeight_extend_sigmaMk (C.comap e e.injective) D (fun _ _ _ => rfl) h0
  have hform : ∀ j (β : N j → ℤ) (x : (Σ j, N j) → ℤ), (C.comap e e.injective).form
      (extend (Sigma.mk j) β 0) x = (D j).form β fun i => x ⟨j, i⟩ := fun j β x =>
    (Fintype.sum_of_injective (Sigma.mk j) sigma_mk_injective _ _
      (fun y hy => by simp [extend_apply' _ _ _ fun ⟨i', h⟩ => hy ⟨i', h⟩])
      fun i => by rw [sigma_mk_injective.extend_apply]; rfl).symm
  have hpair : ∀ j (β : N j → ℤ), (C.comap e e.injective).corootPairing (extend (Sigma.mk j) β 0)
      (C.comap e e.injective).rho = (D j).corootPairing β (D j).rho := fun j β => by
    rw [corootPairing, corootPairing, rootNorm, rootNorm, hw, hform, hform]
    simp only [sigma_mk_injective.extend_apply]
    rfl
  have hpair' : ∀ β : I → ℤ, (C.comap e e.injective).corootPairing (β ∘ e)
      (C.comap e e.injective).rho = C.corootPairing β C.rho := fun β => by
    rw [corootPairing, corootPairing, hrel.rootNorm_comp]
    exact congrArg (fun n => 2 * n / _) (Equiv.sum_comp e fun i => β i * (C.d i * C.rho i))
  choose m hm hmax using fun j =>
    isGreatest_corootPairing (C := D j) (hC.comap _ (e.injective.comp sigma_mk_injective)) (hind j)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max m
  have hgr : IsGreatest {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} (m j₀) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨β, hβ, h⟩ := (hmax j₀).1
      obtain ⟨γ, hγ, hγβ : γ ∘ e = extend (Sigma.mk j₀) β 0⟩ :=
        hrel.roots_eq.subset (hroots.superset (Set.mem_iUnion.2 ⟨j₀, β, hβ, rfl⟩))
      exact ⟨γ, hγ, by rw [h, ← hpair, ← hpair', ← hγβ]⟩
    · rintro n ⟨β, hβ, h⟩
      obtain ⟨j, β', hβ', hj : extend (Sigma.mk j) β' 0 = β ∘ e⟩ :=
        Set.mem_iUnion.1 (hroots.subset (hrel.comp_mem_roots hβ))
      exact ((hmax j).2 ⟨β', hβ', by rw [h, ← hpair, ← hpair', ← hj]⟩).trans (hj₀ j)
  rw [maxCoxeterNumber, hgr.csSup_eq]
  refine ⟨⟨j₀, ?_⟩, ?_⟩
  · change ∑ i, (D j₀).highestRoot i + 1 = _
    rw [← hm, Nat.cast_succ]
  · rintro _ ⟨j, rfl⟩
    change ∑ i, (D j).highestRoot i + 1 ≤ _
    rw [← hm]
    exact_mod_cast Nat.succ_le_succ (hj₀ j)

end CartanDatum

end QuantumGroup
