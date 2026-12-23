import Canon.Lemmas.Quantum.NLTS.LocalCode.Expansion
import Canon.Lemmas.Quantum.NLTS.LocalCode.Generic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Product expansion from rigidity

If a pair of check matrices is rigid at all sets of `a` lines, for all sets of cells with at most
`D` cells in each line, then the pair of codes is product-expanding: a light tensor codeword is
supported on its heavy lines, and small sets of lines carry no codeword of either code.

## Main results

* `Quantum.NLTS.isProductExpanding_of_isRigid`: product expansion from rigidity.
-/

open Finset Matrix

namespace Quantum.NLTS

variable {K : Type*} [Field K] {ρ₁ ρ₂ ι : Type*} [Fintype ι]

/-- The pair `H`, `G` has independent columns on, and is rigid at, all sets `A`, `B` of `a` lines,
for every set of cells with at most `D` cells in each row and in each column. -/
def IsRigid (H : Matrix ρ₁ ι K) (G : Matrix ρ₂ ι K) (a D : ℕ) : Prop :=
  ∀ (A B : Finset ι) (S : Finset (ι × ι)), A.card = a → B.card = a →
    (∀ i, ∃ U : Finset ι, U.card ≤ D ∧ ∀ j, (i, j) ∈ S → j ∈ U) →
    (∀ j, ∃ U : Finset ι, U.card ≤ D ∧ ∀ i, (i, j) ∈ S → i ∈ U) →
      ColsIndep H A ∧ ColsIndep G B ∧ LinesRigid H G A B S

/-- Column independence descends along a homomorphism of fields. -/
theorem ColsIndep.of_map {L : Type*} [Field L] (f : K →+* L) {ρ : Type*} {H : Matrix ρ ι K}
    {X : Finset ι} (h : ColsIndep (H.map f) X) : ColsIndep H X :=
  fun c hc hzero => funext fun i => f.injective (by
    simpa using congrFun (h (fun j => f (c j)) (fun j hj => by simp [hc j hj])
      (funext fun q => by
        simpa [mulVec, dotProduct] using congrArg f (congrFun hzero q))) i)

/-- Rigidity descends along a homomorphism of fields. -/
theorem IsRigid.of_map {L : Type*} [Field L] (f : K →+* L) {H : Matrix ρ₁ ι K}
    {G : Matrix ρ₂ ι K} {a D : ℕ} (h : IsRigid (H.map f) (G.map f) a D) : IsRigid H G a D := by
  classical
  intro A B S hA hB hrow hcol
  obtain ⟨h₁, h₂, h₃⟩ := h A B S hA hB hrow hcol
  refine ⟨h₁.of_map f, h₂.of_map f, fun c hc hzero i hi j hj => f.injective ?_⟩
  simpa using h₃ (c.map f) (fun i j hij => hc i j fun h => hij (by simp [h]))
    (by rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hzero]; simp) i hi j hj

/-- A matrix that extends the vectors of a code from the complement of a set of coordinates on
which the code has no nonzero vector. -/
theorem exists_extension [Fintype ρ₂] [DecidableEq ι] {G : Matrix ρ₂ ι K} {B : Finset ι}
    (h : ColsIndep G B) :
    ∃ E : Matrix ι ι K, (∀ k ∈ B, ∀ j, E k j = 0) ∧ (∀ k, G *ᵥ E k = 0) ∧
      ∀ v, G *ᵥ v = 0 → v ᵥ* E = v := by
  let zeroB : (ι → K) →ₗ[K] (ι → K) :=
    { toFun := fun v i => if i ∈ B then 0 else v i
      map_add' := fun u v => by ext i; by_cases hi : i ∈ B <;> simp [hi]
      map_smul' := fun a v => by ext i; by_cases hi : i ∈ B <;> simp [hi] }
  let C : Submodule K (ι → K) := LinearMap.ker G.mulVecLin
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (zeroB ∘ₗ C.subtype)
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (h v (fun i hi => by
      simpa [zeroB, hi] using congrFun hv i) v.2))
  let T : (ι → K) →ₗ[K] (ι → K) := C.subtype ∘ₗ g ∘ₗ zeroB
  refine ⟨(LinearMap.toMatrix' T)ᵀ, fun k hk j => ?_, fun k => ?_, fun v hv => ?_⟩
  · have : zeroB (Pi.single k 1) = 0 := by
      ext i
      by_cases hi : i ∈ B
      · simp [zeroB, hi]
      · simp [zeroB, hi, show i ≠ k from fun h => hi (h ▸ hk)]
    simp [LinearMap.toMatrix'_apply, T, this]
  · have : (LinearMap.toMatrix' T)ᵀ k = T (Pi.single k 1) := funext fun j => by
      simp [LinearMap.toMatrix'_apply]
    rw [this]
    exact (g (zeroB (Pi.single k 1))).2
  · rw [vecMul_transpose, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨v, hv⟩)

/-- A pair that is rigid at `a` lines for cells at most `D` in each line is `κ`-product-expanding,
as soon as the first matrix has a right inverse and `2 κ n ^ 2 ≤ (D + 1) a` with `a < n`. -/
theorem isProductExpanding_of_isRigid [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
    {H : Matrix ρ₁ ι K} {G : Matrix ρ₂ ι K}
    {a D : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (ha : a < Fintype.card ι)
    (hκa : 2 * κ * (Fintype.card ι : ℝ) ^ 2 ≤ ((D + 1) * a : ℕ))
    {R : Matrix ι ρ₁ K} (hR : H * R = 1) (hHG : IsRigid H G a D) :
    IsProductExpanding κ H G := by
  classical
  intro c hc
  set n := Fintype.card ι with hn
  have hY₀ : R * (H * c) * Gᵀ = 0 := by rw [Matrix.mul_assoc, hc, Matrix.mul_zero]
  have hX₀ : H * (c - R * (H * c)) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc H R, hR, Matrix.one_mul, sub_self]
  set w := ({s | c s.1 s.2 ≠ 0} : Set (ι × ι)).ncard with hw
  rcases le_or_gt (2 * κ * (n : ℝ) ^ 2) (w : ℝ) with hbig | hsmall
  · refine ⟨c - R * (H * c), R * (H * c), (sub_add_cancel c _).symm, hX₀, hY₀,
      le_trans ?_ hbig⟩
    have hle : ∀ s : Set ι, s.ncard ≤ n := fun s => (Set.ncard_le_card s).trans
      (le_of_eq (by simp [hn, Nat.card_eq_fintype_card]))
    rw [Nat.cast_add]
    calc κ * n * ((_ : ℕ) + (_ : ℕ) : ℝ) ≤ κ * n * ((n : ℝ) + n) := by
          gcongr <;> exact hle _
      _ = 2 * κ * (n : ℝ) ^ 2 := by ring
  let A₀ : Finset ι := {i | D < #{j | c i j ≠ 0}}
  let B₀ : Finset ι := {j | D < #{i | c i j ≠ 0}}
  have hwA : A₀.card * (D + 1) ≤ w := by
    calc A₀.card * (D + 1) ≤ ∑ i ∈ A₀, #{j | c i j ≠ 0} := by
          simpa using card_nsmul_le_sum A₀ (fun i => #{j | c i j ≠ 0}) (D + 1)
            fun i hi => (mem_filter.1 hi).2
      _ ≤ ∑ i, #{j | c i j ≠ 0} := sum_le_sum_of_subset (subset_univ _)
      _ = w := by
          rw [hw, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter,
            Fintype.sum_prod_type]
          simp_rw [card_filter]
  have hwB : B₀.card * (D + 1) ≤ w := by
    calc B₀.card * (D + 1) ≤ ∑ j ∈ B₀, #{i | c i j ≠ 0} := by
          simpa using card_nsmul_le_sum B₀ (fun j => #{i | c i j ≠ 0}) (D + 1)
            fun j hj => (mem_filter.1 hj).2
      _ ≤ ∑ j, #{i | c i j ≠ 0} := sum_le_sum_of_subset (subset_univ _)
      _ = w := by
          rw [hw, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter,
            Fintype.sum_prod_type, sum_comm]
          simp_rw [card_filter]
  have hle : ∀ {k : ℕ}, k * (D + 1) ≤ w → k ≤ a := by
    intro k hk
    by_contra hak
    have h1 : ((D + 1) * a : ℕ) ≤ (w : ℝ) := by
      exact_mod_cast le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)) hk
    linarith
  obtain ⟨A', hAA', -, hA'⟩ := exists_subsuperset_card_eq (subset_univ A₀) (hle hwA)
    (by rw [card_univ]; omega)
  obtain ⟨B', hBB', -, hB'⟩ := exists_subsuperset_card_eq (subset_univ B₀) (hle hwB)
    (by rw [card_univ]; omega)
  let S : Finset (ι × ι) := {s | c s.1 s.2 ≠ 0 ∧ s.1 ∉ A₀ ∧ s.2 ∉ B₀}
  have hrow : ∀ i, ∃ U : Finset ι, U.card ≤ D ∧ ∀ j, (i, j) ∈ S → j ∈ U := fun i => by
    by_cases hi : i ∈ A₀
    · exact ⟨∅, by simp, fun j hj => absurd hi (mem_filter.1 hj).2.2.1⟩
    · exact ⟨({j | c i j ≠ 0} : Finset ι), by simpa [A₀] using hi,
        fun j hj => by simpa using (mem_filter.1 hj).2.1⟩
  have hcol : ∀ j, ∃ U : Finset ι, U.card ≤ D ∧ ∀ i, (i, j) ∈ S → i ∈ U := fun j => by
    by_cases hj : j ∈ B₀
    · exact ⟨∅, by simp, fun i hi => absurd hj (mem_filter.1 hi).2.2.2⟩
    · exact ⟨({i | c i j ≠ 0} : Finset ι), by simpa [B₀] using hj,
        fun i hi => by simpa using (mem_filter.1 hi).2.1⟩
  have hoff : ∀ i, i ∉ A₀ → ∀ j, j ∉ B₀ → c i j = 0 := by
    intro i hi j hj
    obtain ⟨A, hA₁, hA₂, hA⟩ := exists_subsuperset_card_eq
      (subset_erase.2 ⟨subset_univ A₀, hi⟩) (hle hwA) (by
        rw [card_erase_of_mem (mem_univ i), card_univ]; omega)
    obtain ⟨B, hB₁, hB₂, hB⟩ := exists_subsuperset_card_eq
      (subset_erase.2 ⟨subset_univ B₀, hj⟩) (hle hwB) (by
        rw [card_erase_of_mem (mem_univ j), card_univ]; omega)
    refine (hHG A B S hA hB hrow hcol).2.2 c (fun i' j' h => ?_) hc i
      (fun h => notMem_erase i univ (hA₂ h)) j (fun h => notMem_erase j univ (hB₂ h))
    by_cases hi' : i' ∈ A₀
    · exact .inr (.inl (hA₁ hi'))
    by_cases hj' : j' ∈ B₀
    · exact .inr (.inr (hB₁ hj'))
    exact .inl (by simp [S, h, hi', hj'])
  obtain ⟨hHA, hGB, -⟩ := hHG A' B' S hA' hB' hrow hcol
  replace hHA := hHA.mono hAA'
  replace hGB := hGB.mono hBB'
  obtain ⟨E, hE₁, hE₂, hE₃⟩ := exists_extension hGB
  set X₀ := c - R * (H * c) with hX₀def
  set Y₀ := R * (H * c) with hY₀def
  let s : Matrix ι ι K := Matrix.of fun i j => ∑ k, X₀ i k * E k j
  have hs : s = X₀ * E := by ext i j; simp [s, Matrix.mul_apply]
  have hHs : H * s = 0 := by rw [hs, ← Matrix.mul_assoc, hX₀, Matrix.zero_mul]
  have hsG : s * Gᵀ = 0 := by
    rw [hs, Matrix.mul_assoc]
    have hEG : E * Gᵀ = 0 := by
      ext k q
      simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using congrFun (hE₂ k) q
    rw [hEG, Matrix.mul_zero]
  have hrowY : ∀ i, i ∉ A₀ → ∀ j, s i j = -Y₀ i j := by
    intro i hi j
    have hGY : G *ᵥ (fun k => Y₀ i k) = 0 := by
      ext q
      simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using congrFun (congrFun hY₀ i) q
    rw [← congrFun (hE₃ _ hGY) j]
    simp only [s, of_apply, vecMul, dotProduct, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ B₀
    · simp [hE₁ k hk]
    · have := hoff i hi k hk
      simp [hX₀def, this, hY₀def]
  have hcolX : ∀ j, j ∉ B₀ → ∀ i, s i j = X₀ i j := by
    intro j hj i
    refine sub_eq_zero.1 (congrFun (hHA (fun i => s i j - X₀ i j) (fun i hi => ?_) ?_) i)
    · have := hoff i hi j hj
      simp [hrowY i hi j, hX₀def, this, hY₀def]
    · ext p
      have e1 : ∑ k, H p k * s k j = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hHs p) j
      have e2 : ∑ k, H p k * X₀ k j = 0 := congrFun (congrFun hX₀ p) j
      simp [mulVec, dotProduct, mul_sub, sum_sub_distrib, e1, e2]
  refine ⟨X₀ - s, Y₀ + s, ?_, ?_, ?_, ?_⟩
  · rw [hX₀def, hY₀def]; abel
  · rw [Matrix.mul_sub, hX₀, hHs, sub_zero]
  · rw [Matrix.add_mul, hY₀, hsG, add_zero]
  have h1 : ({j | ∃ i, (X₀ - s) i j ≠ 0} : Set ι).ncard ≤ B₀.card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard fun j hj => ?_
    obtain ⟨i, hij⟩ := hj
    by_contra hjB
    exact hij (by simp [hcolX j hjB i])
  have h2 : ({i | ∃ j, (Y₀ + s) i j ≠ 0} : Set ι).ncard ≤ A₀.card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard fun i hi => ?_
    obtain ⟨j, hij⟩ := hi
    by_contra hiA
    exact hij (by simp [hrowY i hiA j])
  calc κ * n * ((_ + _ : ℕ) : ℝ) ≤ κ * n * ((B₀.card + A₀.card : ℕ) : ℝ) := by gcongr
    _ ≤ (w : ℝ) := by
      have hB : ((B₀.card : ℝ) + A₀.card) * (D + 1) ≤ 2 * w := by
        have : (B₀.card + A₀.card) * (D + 1) ≤ 2 * w := by rw [Nat.add_mul]; omega
        exact_mod_cast this
      have h2κ : 2 * κ * n * n ≤ ((D : ℝ) + 1) * n := by
        have han : (a : ℝ) ≤ n := by exact_mod_cast ha.le
        push_cast at hκa
        nlinarith
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h2κ' : 2 * κ * n ≤ (D : ℝ) + 1 := le_of_mul_le_mul_right h2κ hn0
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h2κ' (add_nonneg (Nat.cast_nonneg (α := ℝ) B₀.card)
        (Nat.cast_nonneg (α := ℝ) A₀.card))]

end Quantum.NLTS
