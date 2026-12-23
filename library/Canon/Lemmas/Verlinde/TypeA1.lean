/-
Root data of the Cartan datum of type `A₁`.
-/
import Canon.RootSystem.Alcove
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.SmallRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval

/-!
# The root system of type `A₁`

Values of the root system notions of `Canon.RootSystem` on the Cartan datum
`QuantumGroup.CartanDatum.typeA 1` of `sl₂`: the Weyl group is `{1, -1}`, the roots are
`±α`, the highest root is `α` with square length `2`, the dual Coxeter number is `2`, and the
weights `x` with `⟨x + ρ, θ^∨⟩ < m` are the integers `0 ≤ x` with `x + 1 < m`.
-/

namespace Verlinde

namespace TypeA1

open QuantumGroup QuantumGroup.CartanDatum

/-- The Cartan matrix of type `A₁` is the `1 × 1` matrix `(2)`. -/
theorem cartan_apply (i j : Fin 1) : (typeA 1).cartan i j = 2 := by
  rw [Subsingleton.elim j i]
  exact (typeA 1).cartan_diag i

/-- The symmetrizer of type `A₁` is `1`. -/
theorem d_apply (i : Fin 1) : (typeA 1).d i = 1 := rfl

/-- The simple root of type `A₁` is `2` in fundamental-weight coordinates. -/
theorem simpleRoot_apply (i j : Fin 1) : (typeA 1).simpleRoot i j = 2 := cartan_apply j i

/-- The simple reflection of type `A₁` is `x ↦ -x`. -/
theorem simpleReflection_eq (i : Fin 1) (x : Fin 1 → ℤ) : (typeA 1).simpleReflection i x = -x := by
  funext j
  have hi : i = j := Subsingleton.elim i j
  subst hi
  simp only [simpleReflection, Pi.sub_apply, Pi.smul_apply, simpleRoot_apply, smul_eq_mul,
    Pi.neg_apply]
  ring

/-- The Weyl group of type `A₁` consists of the identity and of `x ↦ -x`. -/
theorem mem_weylGroup (w : (Fin 1 → ℤ) ≃ₗ[ℤ] (Fin 1 → ℤ)) :
    w ∈ (typeA 1).weylGroup ↔ w = 1 ∨ w = LinearEquiv.neg ℤ := by
  have hneg : LinearEquiv.neg ℤ ∈ (typeA 1).weylGroup :=
    Subgroup.subset_closure ⟨0, fun x => by rw [simpleReflection_eq]; rfl⟩
  have hsq : (LinearEquiv.neg ℤ : (Fin 1 → ℤ) ≃ₗ[ℤ] (Fin 1 → ℤ)) * LinearEquiv.neg ℤ = 1 := by
    ext x j
    simp
  constructor
  · intro hw
    refine Subgroup.closure_induction (p := fun w _ => w = 1 ∨ w = LinearEquiv.neg ℤ)
      ?_ (Or.inl rfl) ?_ ?_ hw
    · rintro s ⟨i, hs⟩
      right
      ext x j
      rw [hs, simpleReflection_eq]
      rfl
    · rintro a b _ _ (rfl | rfl) (rfl | rfl)
      · left; rfl
      · right; rfl
      · right; rfl
      · left; exact hsq
    · rintro a _ (rfl | rfl)
      · left; rfl
      · right
        exact inv_eq_of_mul_eq_one_left hsq
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact hneg

/-- In type `A₁` the weight of the root-lattice vector `β` is `2 β`. -/
theorem toWeight_apply (β : Fin 1 → ℤ) (j : Fin 1) : (typeA 1).toWeight β j = 2 * β 0 := by
  simp [toWeight, simpleRoot_apply, mul_comm]

/-- The roots of type `A₁` are `α` and `-α`. -/
theorem mem_roots (β : Fin 1 → ℤ) : β ∈ (typeA 1).roots ↔ β 0 = 1 ∨ β 0 = -1 := by
  rw [mem_roots_iff_toWeight (typeA 1)
    ((typeA 1).toWeight_injective_of_det_ne_zero (by decide))]
  constructor
  · rintro ⟨w, hw, i, h⟩
    have h0 := congrFun h 0
    rw [toWeight_apply] at h0
    rcases (mem_weylGroup w).1 hw with rfl | rfl
    · left
      have : (1 : (Fin 1 → ℤ) ≃ₗ[ℤ] (Fin 1 → ℤ)) ((typeA 1).simpleRoot i) 0 = 2 := simpleRoot_apply i 0
      omega
    · right
      have : (LinearEquiv.neg ℤ : (Fin 1 → ℤ) ≃ₗ[ℤ] (Fin 1 → ℤ)) ((typeA 1).simpleRoot i) 0 = -2 := by
        simp [simpleRoot_apply]
      omega
  · rintro (h | h)
    · refine ⟨1, Subgroup.one_mem _, 0, ?_⟩
      funext j
      rw [toWeight_apply, h]
      exact (simpleRoot_apply 0 j).symm
    · refine ⟨LinearEquiv.neg ℤ, (mem_weylGroup _).2 (Or.inr rfl), 0, ?_⟩
      funext j
      rw [toWeight_apply, h]
      simp [simpleRoot_apply]

/-- The only positive root of type `A₁` is the simple root. -/
theorem positiveRoots_eq : (typeA 1).positiveRoots = {fun _ => 1} := by
  ext β
  simp only [positiveRoots, Set.mem_ofPred_eq, mem_roots, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h | h, hpos⟩
    · funext j
      rw [Subsingleton.elim j 0, h]
    · have := hpos 0
      simp only [Pi.zero_apply] at this
      omega
  · rintro rfl
    exact ⟨Or.inl rfl, fun _ => by simp⟩

/-- The simple root is the greatest root of type `A₁`. -/
theorem isGreatest_roots : IsGreatest (typeA 1).roots (fun _ => 1) := by
  refine ⟨(mem_roots _).2 (Or.inl rfl), fun β hβ j => ?_⟩
  rw [Subsingleton.elim j 0]
  rcases (mem_roots β).1 hβ with h | h
  · exact h.le
  · rw [h]
    decide

/-- The highest root of type `A₁` is the simple root. -/
theorem highestRoot_eq : (typeA 1).highestRoot = fun _ => 1 := by
  have h : ∃ θ ∈ (typeA 1).roots, ∀ β ∈ (typeA 1).roots, β ≤ θ := ⟨_, isGreatest_roots⟩
  rw [highestRoot, greatestRoot, dif_pos h]
  exact IsGreatest.unique h.choose_spec isGreatest_roots

/-- The pairing of a root-lattice vector with a weight in type `A₁` is the product of the
coordinates. -/
theorem form_eq (β x : Fin 1 → ℤ) : (typeA 1).form β x = β 0 * x 0 := by
  simp [form, d_apply]

/-- The square length of `β α` in type `A₁` is `2 β²`. -/
theorem rootNorm_eq (β : Fin 1 → ℤ) : (typeA 1).rootNorm β = 2 * β 0 ^ 2 := by
  rw [rootNorm, form_eq, toWeight_apply]
  ring

/-- The highest root of type `A₁` has square length `2`. -/
theorem rootNorm_highestRoot : (typeA 1).rootNorm (typeA 1).highestRoot = 2 := by
  rw [highestRoot_eq, rootNorm_eq]
  norm_num

/-- Pairing a weight of type `A₁` with the coroot of the highest root returns its coordinate. -/
theorem corootPairing_highestRoot (x : Fin 1 → ℤ) :
    (typeA 1).corootPairing (typeA 1).highestRoot x = x 0 := by
  rw [corootPairing, rootNorm_highestRoot, highestRoot_eq, form_eq]
  simp

/-- The dual Coxeter number of type `A₁` is `2`. -/
theorem dualCoxeterNumber_eq : (typeA 1).dualCoxeterNumber = 2 := by
  rw [dualCoxeterNumber, corootPairing_highestRoot]
  rfl

/-- In type `A₁` the weights `x` with `⟨x + ρ, θ^∨⟩ < m` that are dominant are the integers `0 ≤
x` with `x + 1 < m`. -/
theorem mem_alcoveLong (m : ℕ) (x : Fin 1 → ℤ) :
    x ∈ (typeA 1).alcoveLong m ↔ 0 ≤ x 0 ∧ x 0 + 1 < m := by
  simp only [alcoveLong, alcoveOf, Set.mem_ofPred_eq, corootPairing_highestRoot, IsDominant,
    Pi.add_apply, rho]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨h1 0, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨typeA1_isFiniteType_and_isIndecomposable.1,
      typeA1_isFiniteType_and_isIndecomposable.2,
      fun i => by rw [Subsingleton.elim i 0]; exact h1, h2⟩

/-- The alcove sets of type `A₁` are finite. -/
theorem alcoveLong_finite (m : ℕ) : ((typeA 1).alcoveLong m).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) m).image fun n => fun _ : Fin 1 => n).subset ?_
  intro x hx
  obtain ⟨h1, h2⟩ := (mem_alcoveLong m x).1 hx
  refine ⟨x 0, ⟨h1, by omega⟩, ?_⟩
  funext j
  exact congrArg x (Subsingleton.elim 0 j)

/-- A product over the positive roots of type `A₁` is the factor of the simple root. -/
theorem finprod_mem_positiveRoots {M : Type*} [CommMonoid M] (F : (Fin 1 → ℤ) → M) :
    ∏ᶠ β ∈ (typeA 1).positiveRoots, F β = F fun _ => 1 := by
  rw [positiveRoots_eq, finprod_mem_singleton]

/-- The Cartan matrix of type `A₁` has determinant `2`. -/
theorem det_cartan : (typeA 1).cartan.det = 2 := by
  rw [Matrix.det_unique]
  exact cartan_apply _ _

/-- A finite set of weights of type `A₁` whose members are the weights `0, …, k` is the image of
`{0, …, k}`. -/
theorem eq_image_range_of_mem_iff (s : Finset (Fin 1 → ℤ)) (k : ℕ)
    (hs : ∀ x, x ∈ s ↔ 0 ≤ x 0 ∧ x 0 ≤ k) :
    s = (Finset.range (k + 1)).image fun n : ℕ => fun _ : Fin 1 => (n : ℤ) := by
  ext x
  rw [hs, Finset.mem_image]
  constructor
  · rintro ⟨h0, hk⟩
    refine ⟨(x 0).toNat, Finset.mem_range.2 (by omega), ?_⟩
    funext j
    rw [Subsingleton.elim j 0]
    exact Int.toNat_of_nonneg h0
  · rintro ⟨n, hn, rfl⟩
    have := Finset.mem_range.1 hn
    exact ⟨by positivity, by simp only [Nat.cast_le]; omega⟩

/-- A finite set of weights of type `A₁` whose members are the weights `0, …, k` has `k + 1`
elements. -/
theorem card_eq_of_mem_iff (s : Finset (Fin 1 → ℤ)) (k : ℕ)
    (hs : ∀ x, x ∈ s ↔ 0 ≤ x 0 ∧ x 0 ≤ k) : s.card = k + 1 := by
  rw [eq_image_range_of_mem_iff s k hs, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  have := congrFun h 0
  simp only [Nat.cast_inj] at this
  exact this

end TypeA1

end Verlinde
