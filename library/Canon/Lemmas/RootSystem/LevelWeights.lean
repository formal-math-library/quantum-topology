/-
The dominant weights of a given level, and the alcove of the highest root.
-/
import Canon.Lemmas.RootSystem.HighestRoot
import Canon.RootSystem.LevelWeights
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights of level `K` and the alcove of the highest root

The pairing `⟨x, β^∨⟩ = 2 (β, x) / (β, β)` of a weight with the coroot of a root `β` is an exact
quotient, since `(β, β) = (α_i, α_i)` for a simple root `α_i` and `(α_i, α_i) / 2` divides every
`(β, x)`.  So the pairing with the coroot of the highest root is additive in the weight, and
the dominant weights `x` with `⟨x, θ^∨⟩ ≤ K` are those with `⟨x + ρ, θ^∨⟩ < K + h^∨`.

## Main results

* `CartanDatum.corootPairing_mul_rootNorm`: `⟨x, β^∨⟩ (β, β) = 2 (β, x)` for a root `β`.
* `CartanDatum.corootPairing_highestRoot_add`: the pairing with the coroot of the highest root
  is additive.
* `CartanDatum.levelWeights_eq_alcoveLong`: the weights of level `K` are the weights of the
  alcove of the highest root at `K + h^∨`.
* `CartanDatum.finite_levelWeights`: a datum with a greatest root has finitely many weights of
  each level.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- A root has the square length `2 d i` of a simple root `α_i`, and `d i` divides its form with
every weight. -/
theorem exists_rootNorm_eq_and_dvd_form {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ i, C.rootNorm β = 2 * C.d i ∧ ∀ x, (C.d i : ℤ) ∣ C.form β x := by
  classical
  refine C.roots_induction (P := fun β => ∃ i, C.rootNorm β = 2 * C.d i ∧
    ∀ x, (C.d i : ℤ) ∣ C.form β x) (fun i => ⟨i, C.rootNorm_single i, fun x => ?_⟩)
    (fun k β _ => ?_) hβ
  · rw [form_single_left]
    exact dvd_mul_right _ _
  · rintro ⟨i, hnorm, hdvd⟩
    refine ⟨i, by rw [rootNorm_rootReflection, hnorm], fun x => ?_⟩
    rw [rootReflection, form_sub_left, form_smul_left, form_single_left]
    refine dvd_sub (hdvd x) ?_
    have h := hdvd (C.toWeight (Pi.single k 1))
    rw [form_toWeight_comm, form_single_left] at h
    calc (C.d i : ℤ) ∣ C.d k * C.toWeight β k := h
      _ ∣ C.toWeight β k * (C.d k * x k) := ⟨x k, by ring⟩

/-- The square length of a root is positive. -/
theorem rootNorm_pos_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) : 0 < C.rootNorm β := by
  obtain ⟨i, h, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  rw [h]
  have := C.d_pos i
  positivity

/-- The pairing of a weight with the coroot of a root is an exact quotient:
`⟨x, β^∨⟩ (β, β) = 2 (β, x)`. -/
theorem corootPairing_mul_rootNorm {β : I → ℤ} (hβ : β ∈ C.roots) (x : I → ℤ) :
    C.corootPairing β x * C.rootNorm β = 2 * C.form β x := by
  obtain ⟨i, h, hdvd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  rw [corootPairing, h]
  exact Int.ediv_mul_cancel (mul_dvd_mul_left 2 (hdvd x))

/-- The pairing with the coroot of the zero element of the root lattice is `0`. -/
theorem corootPairing_zero_left (x : I → ℤ) : C.corootPairing 0 x = 0 := by
  rw [corootPairing, rootNorm_zero, Int.ediv_zero]

/-- The highest root is zero or a root. -/
theorem highestRoot_eq_zero_or_mem_roots : C.highestRoot = 0 ∨ C.highestRoot ∈ C.roots := by
  by_cases h : ∃ θ, IsGreatest C.roots θ
  · exact Or.inr (isGreatest_greatestRoot h).1
  · exact Or.inl (greatestRoot_eq_zero h)

/-- The coefficients of the highest root on the simple roots are not negative. -/
theorem highestRoot_nonneg : 0 ≤ C.highestRoot := by
  classical
  by_cases h : ∃ θ, IsGreatest C.roots θ
  · intro j
    have hle := (isGreatest_greatestRoot h).2 (C.single_mem_roots j) j
    rw [Pi.single_eq_same] at hle
    exact le_trans zero_le_one hle
  · exact (greatestRoot_eq_zero h).ge

/-- The pairing with the coroot of the highest root is additive in the weight. -/
theorem corootPairing_highestRoot_add (x y : I → ℤ) :
    C.corootPairing C.highestRoot (x + y) =
      C.corootPairing C.highestRoot x + C.corootPairing C.highestRoot y := by
  rcases C.highestRoot_eq_zero_or_mem_roots with h | h
  · simp only [h, corootPairing_zero_left, add_zero]
  · apply Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots h).ne'
    rw [add_mul, corootPairing_mul_rootNorm C h, corootPairing_mul_rootNorm C h,
      corootPairing_mul_rootNorm C h, form_add_right]
    ring

/-- The pairing of a dominant weight with the coroot of the highest root is not negative. -/
theorem corootPairing_highestRoot_nonneg {x : I → ℤ} (hx : C.IsDominant x) :
    0 ≤ C.corootPairing C.highestRoot x := by
  have hnorm : 0 ≤ C.rootNorm C.highestRoot := by
    rcases C.highestRoot_eq_zero_or_mem_roots with h | h
    · rw [h, rootNorm_zero]
    · exact (C.rootNorm_pos_of_mem_roots h).le
  exact Int.ediv_nonneg (mul_nonneg zero_le_two (C.form_nonneg C.highestRoot_nonneg hx)) hnorm

/-- A weight has level `K` when the datum is of finite type and indecomposable, the weight is
dominant and its pairing with the coroot of the highest root is at most `K`: the lower bound
`0 ≤ ⟨x, θ^∨⟩` holds for every dominant weight. -/
theorem mem_levelWeights_iff {K : ℕ} {x : I → ℤ} :
    x ∈ C.levelWeights K ↔ C.IsFiniteType ∧ C.IsIndecomposable ∧ C.IsDominant x ∧
      C.corootPairing C.highestRoot x ≤ K :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, C.corootPairing_highestRoot_nonneg h.2.2.1, h.2.2.2⟩⟩

/-- The weights of level `K` are the weights of the alcove of the highest root at `K + h^∨`:
the dominant weights `x` with `⟨x + ρ, θ^∨⟩ < K + h^∨`, for the dual Coxeter number
`h^∨ = ⟨ρ, θ^∨⟩ + 1`. -/
theorem levelWeights_eq_alcoveLong (K : ℕ) :
    C.levelWeights K = C.alcoveLong (K + C.dualCoxeterNumber) := by
  ext x
  rw [mem_levelWeights_iff, alcoveLong, alcoveOf, Set.mem_ofPred_eq,
    corootPairing_highestRoot_add, dualCoxeterNumber]
  have hρ : 0 ≤ C.corootPairing C.highestRoot C.rho :=
    C.corootPairing_highestRoot_nonneg fun _ => zero_le_one
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  push_cast
  rw [Int.toNat_of_nonneg hρ]
  constructor <;> intro h <;> linarith

/-- If the datum has a greatest root, it has finitely many weights of each level: every
coordinate of such a weight `x` is at most `(θ, x)`, as the coefficients of the greatest root
`θ` on the simple roots are positive. -/
theorem finite_levelWeights (h : ∃ θ, IsGreatest C.roots θ) (K : ℕ) :
    (C.levelWeights K).Finite := by
  classical
  have hg : IsGreatest C.roots C.highestRoot := isGreatest_greatestRoot h
  have hθ : ∀ i, 1 ≤ C.highestRoot i := fun i => by
    have := hg.2 (C.single_mem_roots i) i
    rwa [Pi.single_eq_same] at this
  refine (Set.Finite.pi' fun _ : I =>
    Set.finite_Icc (0 : ℤ) (K * C.rootNorm C.highestRoot)).subset fun x hx j => ?_
  obtain ⟨-, -, hdom, -, hle⟩ := hx
  have hterm : ∀ i, 0 ≤ C.highestRoot i * (C.d i * x i) := fun i =>
    mul_nonneg (le_trans zero_le_one (hθ i)) (mul_nonneg (Int.natCast_nonneg _) (hdom i))
  have hj : x j ≤ C.highestRoot j * (C.d j * x j) := by
    have hd : (1 : ℤ) ≤ C.d j := by exact_mod_cast C.d_pos j
    nlinarith [hθ j, hdom j, mul_nonneg (sub_nonneg.2 hd) (hdom j),
      mul_nonneg (sub_nonneg.2 (hθ j)) (mul_nonneg (Int.natCast_nonneg (C.d j)) (hdom j))]
  have hform : x j ≤ C.form C.highestRoot x :=
    hj.trans (Finset.single_le_sum (f := fun i => C.highestRoot i * (C.d i * x i))
      (fun i _ => hterm i) (Finset.mem_univ j))
  have hmul := C.corootPairing_mul_rootNorm hg.1 x
  have hpos := C.rootNorm_pos_of_mem_roots hg.1
  refine ⟨hdom j, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hle hpos.le, hdom j]

end CartanDatum

end QuantumGroup
