/-
Characters of the torus part with small defect after a simple reflection.
-/
import Canon.Lemmas.QuantumGroup.DCK.SmallDefect
import Canon.Lemmas.RootSystem.LongestLength
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Reflections of characters with small defect

Let `v` be a highest weight vector on which the torus part acts by `χ`, a character with small
defect. The power `F_i ^ n v` that is not zero with the greatest `n` is a highest weight vector
after a reflection, on which the torus part acts by `reflectedCharacter C ζ χ i n`. This character
has a small defect, too, and `n` is `l - 1` up to the defect at the root `α_i`.

## Main results

* `QuantumGroup.CartanDatum.IsLongestWord.negativeSum_rootLatticeReflection`: the sum of the
  negative numbers `(β, y)` after a reflection of `y`.
* `QuantumGroup.IsSmallDefect.exists_reflection`: the defect after a reflection.
-/

noncomputable section

open Finsupp Multiplicative

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} {C : CartanDatum I} {u : List I}

/-- A simple reflection changes the sum of the negative numbers by the number of its root. -/
theorem IsLongestWord.negativeSum_rootLatticeReflection (hu : C.IsLongestWord u) (i : I)
    (y : I →₀ ℤ) : C.negativeSum u (C.rootLatticeReflection i y) =
      C.negativeSum u y - C.latticeForm (single i 1) y := by
  classical
  obtain ⟨r, hr⟩ := exists_wordRoot_eq_single C hu i
  let R := Finset.univ.image (C.wordRoot u)
  have hsum (f : (I →₀ ℤ) → ℤ) : ∑ r, f (C.wordRoot u r) = ∑ β ∈ R, f β :=
    (Finset.sum_image (IsReducedWord.wordRoot_injective C hu.1).injOn).symm
  have hR (β) : β ∈ R ↔ 0 ≤ β ∧ ∃ (x : List I) (j : I), C.wordProd x (single j 1) = β := by
    have h := Set.ext_iff.1 (range_wordRoot C hu) β
    rw [Set.mem_range] at h
    simpa [R] using h
  have hi : single i 1 ∈ R := Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩
  have hmem : ∀ β ∈ R.erase (single i 1), C.rootLatticeReflection i β ∈ R.erase (single i 1) := by
    intro β hβ
    obtain ⟨hβ, hβR⟩ := Finset.mem_erase.1 hβ
    obtain ⟨h₀, x, j, rfl⟩ := (hR β).1 hβR
    refine Finset.mem_erase.2 ⟨fun h => ?_, (hR _).2 ⟨?_, i :: x, j, rfl⟩⟩
    · rw [← C.rootLatticeReflection_rootLatticeReflection i (C.wordProd x _), h,
        C.rootLatticeReflection_single_self] at h₀
      simpa using h₀ i
    · exact (C.wordProd_single_nonneg_or_nonpos (i :: x) j).resolve_right fun h =>
        hβ (C.wordProd_single_eq_single_of_nonneg_of_nonpos x j i h₀ h)
  have hinv (β) : C.latticeForm β (C.rootLatticeReflection i y) =
      C.latticeForm (C.rootLatticeReflection i β) y := by
    rw [← C.latticeForm_rootLatticeReflection i, C.rootLatticeReflection_rootLatticeReflection]
  have h₁ := hinv (single i 1)
  rw [C.rootLatticeReflection_single_self, single_neg, map_neg, AddMonoidHom.neg_apply] at h₁
  rw [negativeSum, negativeSum, hsum fun β => min (C.latticeForm β (C.rootLatticeReflection i y)) 0,
    hsum fun β => min (C.latticeForm β y) 0, ← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase _ _ hi, h₁, Finset.sum_nbij' (C.rootLatticeReflection i)
      (C.rootLatticeReflection i) hmem hmem
      (fun _ _ => C.rootLatticeReflection_rootLatticeReflection i _)
      (fun _ _ => C.rootLatticeReflection_rootLatticeReflection i _)
      (g := fun β => min (C.latticeForm β y) 0) fun β _ => by rw [hinv]]
  grind

/-- The sum of the negative numbers is zero for a dominant element. -/
theorem IsLongestWord.negativeSum_eq_zero (hu : C.IsLongestWord u) {x : I →₀ ℤ}
    (hx : ∀ i, 0 ≤ C.latticeForm (single i 1) x) : C.negativeSum u x = 0 := by
  refine Finset.sum_eq_zero fun r _ => min_eq_right ?_
  have h := IsReducedWord.wordRoot_nonneg C hu.1 r
  rw [← sum_single (C.wordRoot u r), sum, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← smul_single_one, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul]
  exact mul_nonneg (h i) (hx i)

/-- The sum of the negative numbers is not positive. -/
theorem negativeSum_nonpos (u : List I) (x : I →₀ ℤ) : C.negativeSum u x ≤ 0 :=
  Finset.sum_nonpos fun _ _ => min_le_right _ _

end CartanDatum

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ}

/-- The action of the torus part on `F_i ^ n v` after the reflection `s_i`, if it acts on `v` by
`χ`. -/
def reflectedCharacter (C : CartanDatum I) (ζ : kˣ) (χ : (I →₀ ℤ) → k) (i : I) (n : ℕ)
    (μ : I →₀ ℤ) : k :=
  χ (C.rootLatticeReflection i μ) * ((ζ ^ (n * C.latticeForm (single i 1) μ) : kˣ) : k)

variable {χ : (I →₀ ℤ) → k} {A : (I →₀ ℤ) →+ ℚ} {ψ : Multiplicative (I →₀ ℤ) →* kˣ}

/-- The reflection takes the integral roots after the reflection to the integral roots before. -/
theorem isIntegralRoot_reflectedCharacter_iff (hζ : ζ ^ l = 1) (i : I) (n : ℕ) {β : I →₀ ℤ} :
    IsIntegralRoot C l (reflectedCharacter C ζ χ i n) β ↔
      IsIntegralRoot C l χ (C.rootLatticeReflection i β) := by
  have h : ((ζ ^ (n * C.latticeForm (single i 1) β) : kˣ) : k) ^ (2 * l) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm _ ((2 * l : ℕ) : ℤ),
      zpow_mul, zpow_natCast, mul_comm 2 l, pow_mul, hζ, one_pow, one_zpow, Units.val_one]
  rw [IsIntegralRoot, IsIntegralRoot, reflectedCharacter, mul_pow, h, mul_one]
  refine and_congr_left fun _ => ?_
  rw [C.coe_rootLatticeReflection]
  exact ⟨C.rootReflection_mem_roots i, fun h => by
    simpa [C.rootReflection_rootReflection] using C.rootReflection_mem_roots i h⟩

omit [Fintype I] [DecidableEq I] in
/-- The value of a character at a difference with a multiple of a simple root. -/
private theorem map_sub_single (i : I) (μ : I →₀ ℤ) (c : ℤ) :
    ψ (ofAdd (μ - single i c)) = ψ (ofAdd μ) * ψ (ofAdd (single i 1)) ^ (-c) := by
  rw [ofAdd_sub, map_div, ← smul_single_one i c, ofAdd_zsmul, map_zpow, zpow_neg, div_eq_mul_inv]

omit [Fintype I] [DecidableEq I] in
/-- The form with a simple root. -/
private theorem latticeForm_single_one (i : I) (μ : I →₀ ℤ) :
    C.latticeForm (single i 1) μ = C.d i * C.simpleCoroot i μ := by
  rw [C.latticeForm_single_left, one_mul]

/-- **The defect after a reflection.** The number `n` is the greatest one with `F_i ^ n v ≠ 0` for a
highest weight vector `v` on which the torus part acts by `χ`. -/
theorem IsSmallDefect.exists_reflection (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot ζ l) (hψ : ∀ μ, χ μ = ψ (.ofAdd μ))
    (hA : IsSmallDefect C ζ l χ A) (i : I) :
    ∃ n < l, (∀ m < n, χ (single i 1) ^ 2 ≠ ((ζ ^ (2 * C.d i * m) : kˣ) : k)) ∧
      (n + 1 = l ∨ χ (single i 1) ^ 2 = ((ζ ^ (2 * C.d i * n) : kˣ) : k)) ∧
      (IsIntegralRoot C l χ (single i 1) ∨ n + 1 = l) ∧
      ∃ A', IsSmallDefect C ζ l (reflectedCharacter C ζ χ i n) A' ∧
        ∀ y, A' (C.rootLatticeReflection i y) + 2 * (n + 1 - l) * C.latticeForm (single i 1) y =
          A y := by
  have hp := hζ.pow_of_coprime (2 * C.d i) (Nat.Coprime.mul_left
    (Nat.coprime_two_left.2 hodd) (hd i).symm)
  have hl₃ : 3 ≤ l := by obtain ⟨m, rfl⟩ := hodd; omega
  have hr : ⇑(single i (1 : ℤ)) ∈ C.roots := by
    rw [single_eq_pi_single]
    exact C.single_mem_roots i
  have hζl (m : ℤ) : ζ ^ (l * m) = 1 := by
    rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  by_cases hi : IsIntegralRoot C l χ (single i 1)
  · obtain ⟨a, ha, ha₀, hA₁, hχ₁⟩ := hA _ hi
    have ha₀ := ha₀ (single_nonneg.2 zero_le_one)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = l - 1 + a := ⟨(l - 1 + a).toNat, Int.toNat_of_nonneg (by
      have := neg_le_of_abs_le ha
      omega)⟩
    have hn₀ : n < l := by omega
    have hform : C.latticeForm (single i 1) (single i 1) = 2 * C.d i := by
      rw [C.latticeForm_single_single, C.cartan_diag]
      ring
    have hχ₂ : ψ (ofAdd (single i 1)) ^ 2 = ζ ^ (2 * C.d i * n) := by
      rw [hψ, ← Units.val_pow_eq_pow_val, Units.val_inj] at hχ₁
      rw [hχ₁, hform, C.rhoForm_single, ← zpow_natCast, ← mul_one (ζ ^ (_ : ℤ)),
        ← hζl (2 * C.d i), ← zpow_add]
      congr 1
      push_cast
      rw [hn]
      ring
    have hχ₃ : χ (single i 1) ^ 2 = ((ζ ^ (2 * C.d i * n) : kˣ) : k) := by
      rw [hψ, ← Units.val_pow_eq_pow_val, hχ₂]
    refine ⟨n, hn₀, fun m hm h => ?_, .inr hχ₃, .inl hi, A, ?_, fun y => ?_⟩
    · rw [hχ₃, Units.val_inj, pow_mul _ (2 * C.d i), pow_mul _ (2 * C.d i)] at h
      exact hm.ne' (hp.pow_inj hn₀ (hm.trans hn₀) h)
    · have h (μ) : reflectedCharacter C ζ χ i n μ ^ 2 = χ μ ^ 2 := by
        rw [reflectedCharacter, hψ, hψ, ← Units.val_mul, ← Units.val_pow_eq_pow_val,
          ← Units.val_pow_eq_pow_val, Units.val_inj, C.rootLatticeReflection_apply, map_sub_single,
          latticeForm_single_one, mul_pow, mul_pow, ← zpow_natCast (_ ^ (-_ : ℤ)), zpow_comm,
          zpow_natCast, hχ₂, mul_assoc, mul_eq_left, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
          ← zpow_mul, ← zpow_add]
        convert zpow_zero ζ using 2
        push_cast
        ring
      intro β hβ
      have hβ : IsIntegralRoot C l χ β := by
        rw [IsIntegralRoot, pow_mul, h, ← pow_mul] at hβ
        exact hβ
      rw [h]
      exact hA β hβ
    · rw [C.rootLatticeReflection_apply, map_sub, latticeForm_single_one,
        ← smul_single_one i (C.simpleCoroot i y), map_zsmul, hA₁, hform]
      have hn : (n : ℚ) = l - 1 + a := by exact_mod_cast hn
      rw [hn]
      push_cast
      rw [zsmul_eq_mul]
      ring
  · refine ⟨l - 1, by omega, fun m hm h => hi ⟨hr, ?_⟩, .inl (by omega), .inr (by omega),
      A.comp (C.rootLatticeReflection i), ?_, ?_⟩
    · rw [pow_mul, h, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
        one_pow, Units.val_one]
    · intro β hβ
      have hβ' := (isIntegralRoot_reflectedCharacter_iff hζ.pow_eq_one i _).1 hβ
      obtain ⟨a, ha, ha₀, h₁, h₂⟩ := hA _ hβ'
      refine ⟨a, ha, fun h₀ => ha₀ ?_, ?_, ?_⟩
      · rw [← coe_le_coe, C.coe_rootLatticeReflection]
        refine (hC.rootReflection_mem_positiveRoots ⟨hβ.1, h₀⟩ fun h => hi ⟨hr, ?_⟩).2
        obtain rfl : β = single i 1 :=
          DFunLike.coe_injective (h.trans (single_eq_pi_single _ _).symm)
        have h₃ := hβ'.2
        rwa [C.rootLatticeReflection_single_self, single_neg, hψ, ofAdd_neg, map_inv,
          Units.val_inv_eq_inv_val, inv_pow, inv_eq_one, ← hψ] at h₃
      · rw [C.latticeForm_rootLatticeReflection] at h₁
        exact h₁
      · rw [reflectedCharacter, mul_pow, h₂, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          Units.val_inj, C.latticeForm_rootLatticeReflection, C.rootLatticeReflection_apply,
          map_sub, C.rhoForm_single, latticeForm_single_one, ← zpow_natCast, ← zpow_mul, ← zpow_add,
          ← mul_one (ζ ^ (a * _ - _ : ℤ)), ← hζl (2 * C.d i * C.simpleCoroot i β), ← zpow_add]
        congr 1
        push_cast [Nat.cast_sub hl.le]
        ring
    · intro y
      simp [C.rootLatticeReflection_rootLatticeReflection, Nat.cast_sub hl.le]

end QuantumGroup
