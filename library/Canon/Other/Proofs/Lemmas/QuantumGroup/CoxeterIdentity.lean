import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestRoot
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# The Coxeter number from the highest short root

In a simple Cartan datum the symmetric form `∑ 2 (x | β) (y | β) / (β | β)`, summed over the
positive roots `β`, is invariant under the simple reflections, hence a multiple of the invariant
form. Read at the highest root and at the highest short root, it shows that the pairing of `ρ`
with the coroot of the highest short root is the height of the highest root, one less than the
Coxeter number.

## Main results

* `Canon.CartanDatum.IsFiniteType.sum_form_div_form_self`: the sum of the coroots is `2ρ^∨`.
* `Canon.CartanDatum.IsHighestRoot.coxeterNumber_eq`
* `Canon.CartanDatum.IsSimple.two_mul_weightPairing_weylVector_highestShortRoot`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The pairing of `ρ` with an element is half its pairing with `2ρ`. -/
lemma IsFiniteType.two_mul_weightPairing_weylVector (h : D.IsFiniteType) (y : I →₀ ℤ) :
    2 * D.weightPairing D.weylVector y = D.form y D.twoRho := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]
  | single i n =>
    rw [weightPairing_single, show single i n = n • single i (1 : ℤ) by simp, map_smul,
      LinearMap.smul_apply, smul_eq_mul, form_single_one_left, h.coroot_twoRho, weylVector]
    ring

/-- A sum over the positive roots other than a simple one is unchanged by its reflection. -/
lemma IsFiniteType.sum_erase_simpleReflection {M : Type*} [AddCommMonoid M] [DecidableEq I]
    (h : D.IsFiniteType) (i : I) (f : (I →₀ ℤ) → M) :
    ∑ β ∈ h.finite_positiveRoots.toFinset.erase (single i 1), f (D.simpleReflection i β) =
      ∑ β ∈ h.finite_positiveRoots.toFinset.erase (single i 1), f β := by
  have hT : ∀ {β}, β ∈ h.finite_positiveRoots.toFinset.erase (single i 1) →
      D.simpleReflection i β ∈ h.finite_positiveRoots.toFinset.erase (single i 1) := fun hβ => by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hβ ⊢
    exact (h.reflection_mem_positiveRoots i hβ.2 hβ.1).symm
  have hinv : ∀ β, D.simpleReflection i (D.simpleReflection i β) = β := fun β => by
    rw [← LinearEquiv.mul_apply, simpleReflection_mul_self]; rfl
  exact Finset.sum_nbij' (D.simpleReflection i) (D.simpleReflection i) (fun _ => hT) (fun _ => hT)
    (fun β _ => hinv β) (fun β _ => hinv β) fun _ _ => rfl

/-- Half the sum of the coroots takes the value one on every simple root: the sum of
`(x | β) / (β | β)` over the positive roots is the sum of the coefficients of `x`. -/
theorem IsFiniteType.sum_form_div_form_self (h : D.IsFiniteType) (x : I →₀ ℤ) :
    ∑ β ∈ h.finite_positiveRoots.toFinset, (D.form x β : ℚ) / D.form β β =
      ((x.sum fun _ c => c : ℤ) : ℚ) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Int.cast_add, ← ha, ← hb,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by simp [add_div]
  | single i n =>
    have hi : single i 1 ∈ h.finite_positiveRoots.toFinset :=
      h.finite_positiveRoots.mem_toFinset.2 (single_one_mem_positiveRoots i)
    have hneg : ∀ β, D.form (single i n) (D.simpleReflection i β) = -D.form (single i n) β :=
      fun β => by
      have e : D.simpleReflection i (single i n) = -single i n := by
        rw [show single i n = n • single i (1 : ℤ) by simp, map_smul,
          simpleReflection_single_self, smul_neg]
      rw [← D.form_simpleReflection i, e, ← LinearEquiv.mul_apply, simpleReflection_mul_self]
      simp
    have h0 := h.sum_erase_simpleReflection i fun β => (D.form (single i n) β : ℚ) / D.form β β
    simp only [form_simpleReflection, hneg, Int.cast_neg, neg_div, Finset.sum_neg_distrib] at h0
    rw [← Finset.add_sum_erase _ _ hi, sum_single_index rfl]
    replace h0 : ∑ β ∈ h.finite_positiveRoots.toFinset.erase (single i 1),
        (D.form (single i n) β : ℚ) / D.form β β = 0 := by linarith
    have hd : (D.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos i).ne'
    rw [h0, add_zero, form_single, form_single, dot_self]
    push_cast
    field_simp

/-- A longer root pairs with a different shorter one, if positively, to half its length. -/
lemma IsFiniteType.two_mul_form_eq_of_form_pos (h : D.IsFiniteType) {γ δ : I →₀ ℤ}
    (hγ : γ ∈ D.positiveRoots) (hne : δ ≠ γ) (hle : D.form δ δ ≤ D.form γ γ)
    (hpos : 0 < D.form γ δ) : 2 * D.form γ δ = D.form γ γ := by
  obtain ⟨n, hn⟩ := form_self_dvd_two_mul_form hγ δ
  have hlt := h.2 (γ - δ) (sub_ne_zero.2 hne.symm)
  simp only [map_sub, LinearMap.sub_apply, D.form_comm δ γ] at hlt
  have hL := h.form_self_pos hγ
  obtain rfl : n = 1 := by
    have h0 : 0 < n := by nlinarith
    have h2 : n < 2 := by nlinarith
    omega
  rwa [mul_one] at hn

/-- The form `∑ 2 (x | β) (y | β) / (β | β)` over the positive roots. -/
private def rootForm (h : D.IsFiniteType) (x y : I →₀ ℤ) : ℚ :=
  ∑ β ∈ h.finite_positiveRoots.toFinset, 2 * D.form x β * D.form y β / D.form β β

private lemma rootForm_simpleReflection (h : D.IsFiniteType) (i : I) (x y : I →₀ ℤ) :
    rootForm h (D.simpleReflection i x) (D.simpleReflection i y) = rootForm h x y := by
  classical
  have hinv : ∀ z β, D.form (D.simpleReflection i z) β = D.form z (D.simpleReflection i β) :=
    fun z β => by
      rw [← D.form_simpleReflection i z, ← LinearEquiv.mul_apply (D.simpleReflection i),
        simpleReflection_mul_self]
      rfl
  have hi : single i 1 ∈ h.finite_positiveRoots.toFinset :=
    h.finite_positiveRoots.mem_toFinset.2 (single_one_mem_positiveRoots i)
  rw [rootForm, rootForm, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi,
    ← h.sum_erase_simpleReflection i fun β => 2 * (D.form x β : ℚ) * D.form y β / D.form β β]
  simp only [form_simpleReflection]
  simp only [hinv, simpleReflection_single_self, map_neg, Int.cast_neg]
  ring

private lemma rootForm_single_left (h : D.IsFiniteType) (i : I) (y : I →₀ ℤ) :
    2 * rootForm h (single i 1) y =
      D.rootLattice.coroot i y * rootForm h (single i 1) (single i 1) := by
  have e := rootForm_simpleReflection h i (single i 1) y
  have e2 : rootForm h (-single i 1) (D.simpleReflection i y) =
      -rootForm h (single i 1) y +
        D.rootLattice.coroot i y * rootForm h (single i 1) (single i 1) := by
    simp only [rootForm, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [simpleReflection_eq_sub_single, ← smul_single_one i (D.rootLattice.coroot i y)]
    simp only [map_neg, map_sub, map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [simpleReflection_single_self, e2] at e
  linarith

/-- In a simple datum the form over the roots is a multiple of the invariant form. -/
private lemma exists_rootForm_eq_mul (h : D.IsSimple) :
    ∃ c : ℚ, ∀ x y, rootForm h.1 x y = c * D.form x y := by
  obtain ⟨o⟩ := h.2.1
  set b : I → ℚ := fun i => rootForm h.1 (single i 1) (single i 1)
  have hd : ∀ i, (D.d i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (D.d_pos i).ne'
  have hconst : ∀ i, b i * D.d o = b o * D.d i := by
    suffices hu : {i | b i * D.d o = b o * D.d i} = Set.univ from Set.eq_univ_iff_forall.1 hu
    by_contra hu
    obtain ⟨i, hi, j, hj, ha⟩ := h.2.2 {i | b i * D.d o = b o * D.d i} ⟨o, rfl⟩ hu
    refine hj ?_
    have e1 := rootForm_single_left h.1 i (single j 1)
    have e2 := rootForm_single_left h.1 j (single i 1)
    have hcomm : rootForm h.1 (single j 1) (single i 1) =
        rootForm h.1 (single i 1) (single j 1) :=
      Finset.sum_congr rfl fun β _ => by ring
    rw [hcomm, e1, rootLattice_coroot_single, rootLattice_coroot_single, one_mul, one_mul] at e2
    have e3 : (D.d i : ℚ) * D.a i j = D.d j * D.a j i := by exact_mod_cast D.symmetrizable i j
    have ha' : (D.a i j : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
    change b i * D.d o = b o * D.d i at hi
    change b j * D.d o = b o * D.d j
    refine mul_left_cancel₀ (mul_ne_zero ha' (hd i)) ?_
    linear_combination ((D.a i j : ℚ) * D.d j) * hi -
      (D.d o : ℚ) * (D.d j) * e2 + (D.d o * b j) * e3
  refine ⟨b o / (2 * D.d o), fun x y => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp [rootForm]
  | add a a' ha ha' =>
    rw [map_add, LinearMap.add_apply, Int.cast_add, mul_add, ← ha, ← ha', rootForm, rootForm,
      rootForm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by simp; ring
  | single i n =>
    have e : rootForm h.1 (single i n) y = n * rootForm h.1 (single i 1) y := by
      rw [rootForm, rootForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← smul_single_one]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e, ← smul_single_one i n, map_smul, LinearMap.smul_apply, smul_eq_mul,
      form_single_one_left]
    push_cast
    have e1 := rootForm_single_left h.1 i y
    have e2 := hconst i
    field_simp [hd o]
    linear_combination ((n : ℚ) * D.d o) * e1 + ((n : ℚ) * D.rootLattice.coroot i y) * e2

/-- The Coxeter number is one more than the height of the highest root. -/
theorem IsHighestRoot.coxeterNumber_eq {θ : I →₀ ℤ} (hθ : D.IsHighestRoot θ) :
    (D.coxeterNumber : ℤ) = (θ.sum fun _ c => c) + 1 := by
  have hmono : ∀ β ∈ D.positiveRoots, (β.sum fun _ c => c) ≤ θ.sum fun _ c => c := fun β hβ => by
    classical
    rw [sum_of_support_subset β Finset.subset_union_left _ (fun _ _ => rfl),
      sum_of_support_subset θ (Finset.subset_union_right (s₁ := β.support)) _ (fun _ _ => rfl)]
    exact Finset.sum_le_sum fun i _ => hθ.2 β hβ i
  have hg : IsGreatest ((fun β : I →₀ ℤ => (β.sum fun _ c => c).toNat) '' D.positiveRoots)
      (θ.sum fun _ c => c).toNat := by
    refine ⟨⟨θ, hθ.1, rfl⟩, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    exact Int.toNat_le_toNat (hmono β hβ)
  rw [coxeterNumber, hg.csSup_eq, Nat.cast_add, Nat.cast_one,
    Int.toNat_of_nonneg (show 0 ≤ θ.sum fun _ c => c from Finset.sum_nonneg fun i _ => hθ.1.2 i)]

/-- In a simple datum the coroot of the highest short root takes the value `h - 1` on `ρ`, for `h`
the Coxeter number. -/
theorem IsSimple.two_mul_weightPairing_weylVector_highestShortRoot (h : D.IsSimple)
    {φ : I →₀ ℤ} (hφ : D.IsHighestShortRoot φ) :
    2 * D.weightPairing D.weylVector φ = ((D.coxeterNumber : ℤ) - 1) * D.form φ φ := by
  classical
  obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
  obtain ⟨c, hc⟩ := exists_rootForm_eq_mul h
  have hφp := hφ.mem_positiveRoots
  have hL : ∀ {γ : I →₀ ℤ}, γ ∈ D.positiveRoots → (D.form γ γ : ℚ) ≠ 0 := fun hγ =>
    Int.cast_ne_zero.2 (h.1.form_self_pos hγ).ne'
  -- the form read at the highest root
  have eθ : rootForm h.1 θ θ =
      D.form θ θ * ((θ.sum fun _ c => c : ℤ) : ℚ) + D.form θ θ := by
    rw [← h.1.sum_form_div_form_self θ, Finset.mul_sum, rootForm,
      ← Finset.add_sum_erase _ _ (h.1.finite_positiveRoots.mem_toFinset.2 hθ.1),
      ← Finset.add_sum_erase _ _ (h.1.finite_positiveRoots.mem_toFinset.2 hθ.1)]
    rw [Finset.sum_congr rfl fun β hβ => ?_]
    · field_simp [hL hθ.1]; ring
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hβ
    rcases (form_nonneg_of_dominant hβ.2.2 (hθ.coroot_nonneg h.1)).eq_or_lt with e | e <;>
      rw [D.form_comm β θ] at e
    · simp [← e]
    · have e2 : (2 : ℚ) * D.form θ β = D.form θ θ := by
        exact_mod_cast h.1.two_mul_form_eq_of_form_pos hθ.1 hβ.1
          (h.form_le_highestRoot hθ hβ.2) e
      rw [← e2]
  -- and at the highest short root
  have eφ : rootForm h.1 φ φ = D.form φ D.twoRho + D.form φ φ := by
    rw [twoRho, finsum_mem_eq_finite_toFinset_sum _ h.1.finite_positiveRoots, map_sum,
      Int.cast_sum, rootForm,
      ← Finset.add_sum_erase _ _ (h.1.finite_positiveRoots.mem_toFinset.2 hφp),
      ← Finset.add_sum_erase _ _ (h.1.finite_positiveRoots.mem_toFinset.2 hφp)]
    rw [Finset.sum_congr rfl fun β hβ => ?_]
    · field_simp [hL hφp]; ring
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hβ
    rcases (form_nonneg_of_dominant hβ.2.2 (hφ.coroot_nonneg h.1)).eq_or_lt with e | e
    · simp [D.form_comm φ β, ← e]
    · have e2 : (2 : ℚ) * D.form φ β = D.form β β := by
        rw [D.form_comm φ β]
        exact_mod_cast h.1.two_mul_form_eq_of_form_pos hβ.2 hβ.1.symm (hφ.1.2 β hβ.2) e
      have := hL hβ.2
      rw [← e2]
      field_simp
  rw [hc] at eθ eφ
  have ec : c = ((θ.sum fun _ c => c : ℤ) : ℚ) + 1 :=
    mul_right_cancel₀ (hL hθ.1) (by rw [eθ]; ring)
  rw [ec] at eφ
  rw [h.1.two_mul_weightPairing_weylVector, hθ.coxeterNumber_eq]
  have e : (D.form φ D.twoRho : ℚ) =
      ((θ.sum fun _ c => c : ℤ) : ℚ) * D.form φ φ := by linear_combination -eφ
  rw [add_sub_cancel_right]
  exact_mod_cast e

end Canon.CartanDatum

end
