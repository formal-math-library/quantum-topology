import Canon.Other.Proofs.Lemmas.LinearAlgebra.Hadamard
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Signed maximal minors and the rays of integral cones

A `k × (k + 1)` integer matrix of rank `k` kills the vector of its signed maximal minors. When a
non-negative integral vector spans the solutions of a system of integral linear equations within
its own support, this gives a non-zero integral point on its line whose entries are bounded by
Hadamard's inequality.
-/

open Finset

namespace Matrix

variable {R : Type*} [CommRing R] {k : ℕ}

/-- The vector of signed maximal minors of a `k × (k + 1)` matrix. -/
def signedMinors (N : Matrix (Fin k) (Fin (k + 1)) R) (j : Fin (k + 1)) : R :=
  (-1) ^ (j : ℕ) * (N.submatrix id j.succAbove).det

/-- Laplace expansion along an adjoined first row, in terms of the signed maximal minors. -/
theorem det_vecCons_eq_sum_signedMinors (N : Matrix (Fin k) (Fin (k + 1)) R)
    (u : Fin (k + 1) → R) :
    (of (vecCons u N)).det = ∑ j, u j * N.signedMinors j := by
  rw [det_succ_row_zero]
  refine sum_congr rfl fun j _ ↦ ?_
  change (-1) ^ (j : ℕ) * u j * (N.submatrix id j.succAbove).det = _
  rw [signedMinors]
  ring

/-- The signed maximal minors are orthogonal to every row. -/
theorem sum_mul_signedMinors (N : Matrix (Fin k) (Fin (k + 1)) R) (i : Fin k) :
    ∑ j, N i j * N.signedMinors j = 0 := by
  rw [← det_vecCons_eq_sum_signedMinors]
  exact det_zero_of_row_eq (Fin.succ_ne_zero i).symm rfl

/-- The rows of a real `k × (k + 1)` matrix are orthogonal to a non-zero vector; if they are
independent, some signed maximal minor does not vanish. -/
theorem exists_signedMinors_ne_zero (N : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (hN : LinearIndependent ℝ fun i ↦ N i) {u : Fin (k + 1) → ℝ} (hu : u ≠ 0)
    (hNu : ∀ i, ∑ j, N i j * u j = 0) : ∃ j, N.signedMinors j ≠ 0 := by
  have hspan : u ∉ Submodule.span ℝ (Set.range fun i ↦ N i) := by
    intro h
    have hall : ∀ y ∈ Submodule.span ℝ (Set.range fun i ↦ N i), ∑ j, y j * u j = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hNu i
      | zero => simp
      | add y z _ _ ha hb => simp [add_mul, sum_add_distrib, ha, hb]
      | smul c y _ ha => simp [mul_assoc, ← mul_sum, ha]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
    exact hj (mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).1
      (hall u h) j (mem_univ j)))
  have hdet : (of (vecCons u N)).det ≠ 0 := by
    have : LinearIndependent ℝ (of (vecCons u N)).row :=
      linearIndependent_finCons.2 ⟨hN, hspan⟩
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
    exact linearIndependent_rows_iff_isUnit.1 this
  rw [det_vecCons_eq_sum_signedMinors] at hdet
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hdet
  exact ⟨j, right_ne_zero_of_mul hj⟩

end Matrix

namespace Canon

variable {ι κ : Type*} [Fintype κ]

/-- Let `u` be the only solution, up to scalars, of a system of equations in `k + 1` unknowns with
integral coefficients whose rows have squared norm at most `B²`. If `u ≠ 0`, then its line holds a
non-zero integral vector with entries at most `B ^ k` in absolute value. -/
theorem exists_int_solution_abs_le {k : ℕ} (A : ι → Fin (k + 1) → ℤ) {u : Fin (k + 1) → ℝ}
    (hu : u ≠ 0) (hAu : ∀ i, ∑ j, (A i j : ℝ) * u j = 0)
    (huniq : ∀ x : Fin (k + 1) → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j = 0) → ∃ c : ℝ, x = c • u)
    {B : ℕ} (hB : ∀ i, ∑ j, A i j ^ 2 ≤ (B : ℤ) ^ 2) :
    ∃ w : Fin (k + 1) → ℤ, w ≠ 0 ∧ (∃ c : ℝ, (fun j ↦ (w j : ℝ)) = c • u) ∧
      ∀ j, |w j| ≤ (B : ℤ) ^ k := by
  classical
  set r : ι → Fin (k + 1) → ℝ := fun i j ↦ A i j with hr
  obtain ⟨b, hbr, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range r)
  have : Fintype b := hbli.setFinite.fintype
  have horth : ∀ x : Fin (k + 1) → ℝ,
      (∀ y ∈ Submodule.span ℝ b, ∑ j, y j * x j = 0) ↔ ∀ i, ∑ j, (A i j : ℝ) * x j = 0 := by
    intro x
    rw [hbspan]
    refine ⟨fun h i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩), fun h y hy ↦ ?_⟩
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
    | zero => simp
    | add y z _ _ ha hb => simp [add_mul, sum_add_distrib, ha, hb]
    | smul c y _ ha => simp [mul_assoc, ← mul_sum, ha]
  have hcard : Fintype.card b = k := by
    let M : Matrix b (Fin (k + 1)) ℝ := fun i ↦ i.1
    have hrank : M.rank = Fintype.card b := LinearIndependent.rank_matrix hbli
    have hker : LinearMap.ker M.mulVecLin = Submodule.span ℝ {u} := by
      refine le_antisymm (fun x hx ↦ ?_) ?_
      · obtain ⟨c, rfl⟩ := huniq x ((horth x).1 fun y hy ↦ by
          induction hy using Submodule.span_induction with
          | mem y hy => exact congrFun (LinearMap.mem_ker.1 hx) ⟨y, hy⟩
          | zero => simp
          | add y z _ _ ha hb => simp [add_mul, sum_add_distrib, ha, hb]
          | smul c y _ ha => simp [mul_assoc, ← mul_sum, ha])
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u)
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact funext fun i ↦ (horth u).2 hAu i.1 (Submodule.subset_span i.2)
    have := M.mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_span_singleton hu, Module.finrank_fin_fun] at this
    rw [Matrix.rank] at hrank
    omega
  let e : Fin k ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose f hf using fun i ↦ hbr (e i).2
  let N : Matrix (Fin k) (Fin (k + 1)) ℤ := fun i ↦ A (f i)
  have hNr : ∀ i, (N.map fun a ↦ (a : ℝ)) i = (e i).1 := fun i ↦ hf i
  have hcast : ∀ j, (N.signedMinors j : ℝ) = (N.map fun a ↦ (a : ℝ)).signedMinors j := by
    intro j
    simp only [Matrix.signedMinors, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 1
    exact (Int.castRingHom ℝ).map_det _
  have hli : LinearIndependent ℝ fun i ↦ (N.map fun a ↦ (a : ℝ)) i := by
    rw [funext hNr]
    exact hbli.comp e e.injective
  obtain ⟨j₀, hj₀⟩ := (N.map fun a ↦ (a : ℝ)).exists_signedMinors_ne_zero hli hu fun i ↦ hAu (f i)
  refine ⟨N.signedMinors, fun h ↦ hj₀ (by rw [← hcast, h]; simp), huniq _ ((horth _).1 ?_),
    fun j ↦ ?_⟩
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
      have hy' : y = (N.map fun a ↦ (a : ℝ)) i := by rw [hNr, hi]
      simp only [hy', hcast]
      exact (N.map fun a ↦ (a : ℝ)).sum_mul_signedMinors i
    | zero => simp
    | add y z _ _ ha hb => simp [add_mul, sum_add_distrib, ha, hb]
    | smul c y _ ha => simp [mul_assoc, ← mul_sum, ha]
  · rw [Matrix.signedMinors, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hdet : |(((N.submatrix id j.succAbove).det : ℤ) : ℝ)| ≤ (B : ℝ) ^ k := by
      rw [show (((N.submatrix id j.succAbove).det : ℤ) : ℝ) =
        ((N.submatrix id j.succAbove).map fun a ↦ (a : ℝ)).det from (Int.castRingHom ℝ).map_det _]
      refine Matrix.abs_det_le_pow_of_sum_sq_le _ (Nat.cast_nonneg B) fun i ↦ ?_
      have h2 : (∑ l, A (f i) l ^ 2 : ℤ) ≤ (B : ℤ) ^ 2 := hB (f i)
      have h3 : ((∑ l, A (f i) l ^ 2 : ℤ) : ℝ) ≤ ((B : ℤ) ^ 2 : ℤ) := Int.cast_le.2 h2
      push_cast at h3
      refine le_trans ?_ h3
      rw [Fin.sum_univ_succAbove (fun l ↦ (A (f i) l : ℝ) ^ 2) j]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact_mod_cast hdet

/-- A non-negative integral vector which spans, within its support, the solutions of a system of
integral equations with rows of squared norm at most `B²` has a non-zero natural multiple with
entries at most `B ^ (n - 1)`, for `n` the number of unknowns. -/
theorem exists_nat_multiple_le [Nonempty κ] (A : ι → κ → ℤ) {v : κ → ℕ} (hv : v ≠ 0)
    (hAv : ∀ i, ∑ d, A i d * (v d : ℤ) = 0)
    (huniq : ∀ x : κ → ℝ, (∀ d, v d = 0 → x d = 0) → (∀ i, ∑ d, (A i d : ℝ) * x d = 0) →
      ∃ c : ℝ, x = c • fun d ↦ (v d : ℝ))
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ i, ∑ d, A i d ^ 2 ≤ (B : ℤ) ^ 2) :
    ∃ w : κ → ℕ, w ≠ 0 ∧ (∃ c : ℝ, (fun d ↦ (w d : ℝ)) = c • fun d ↦ (v d : ℝ)) ∧
      ∀ d, w d ≤ B ^ (Fintype.card κ - 1) := by
  classical
  obtain ⟨d₀, hd₀⟩ := Function.ne_iff.1 hv
  let S : Finset κ := {d | v d ≠ 0}
  have hd₀S : d₀ ∈ S := by simpa [S] using hd₀
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by
    have := card_pos.2 ⟨d₀, hd₀S⟩; omega⟩
  let e : Fin (k + 1) ≃ S := (S.equivFinOfCardEq hk).symm
  have hsum : ∀ g : κ → ℝ, (∀ d, v d = 0 → g d = 0) → ∑ d, g d = ∑ j, g (e j).1 := by
    intro g hg
    rw [← sum_subset (subset_univ S) fun d _ hd ↦ hg d (by simpa [S] using hd),
      ← sum_coe_sort S g]
    exact (e.sum_comp fun d : S ↦ g d.1).symm
  have he : ∀ j, v (e j).1 ≠ 0 := fun j ↦ (mem_filter.1 (e j).2).2
  obtain ⟨w, hw0, ⟨c, hwc⟩, hwle⟩ := exists_int_solution_abs_le (fun i j ↦ A i (e j).1)
    (u := fun j ↦ (v (e j).1 : ℝ)) (fun h ↦ he 0 (by simpa using congrFun h 0))
    (fun i ↦ by
      rw [← hsum (fun d ↦ (A i d : ℝ) * (v d : ℝ)) fun d hd ↦ by simp [hd]]
      exact_mod_cast hAv i)
    (fun x hx ↦ by
      let X : κ → ℝ := fun d ↦ if h : d ∈ S then x (e.symm ⟨d, h⟩) else 0
      have hX0 : ∀ d, v d = 0 → X d = 0 := fun d hd ↦ dif_neg (by simp [S, hd])
      have hXe : ∀ j, X (e j).1 = x j := fun j ↦ by simp [X, (e j).2]
      obtain ⟨c, hc⟩ := huniq X hX0 fun i ↦ by
        rw [hsum (fun d ↦ (A i d : ℝ) * X d) fun d hd ↦ by simp [hX0 d hd]]
        simpa [hXe] using hx i
      exact ⟨c, funext fun j ↦ by simpa [hXe] using congrFun hc (e j).1⟩)
    (B := B) (fun i ↦ (le_of_eq_of_le (by
        rw [← sum_coe_sort S fun d ↦ A i d ^ 2]
        exact e.sum_comp fun d : S ↦ A i d.1 ^ 2)
      ((sum_le_univ_sum_of_nonneg fun d ↦ sq_nonneg (A i d)).trans (hB i))))
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.1 hw0
  refine ⟨fun d ↦ if h : d ∈ S then (w (e.symm ⟨d, h⟩)).natAbs else 0,
    fun h ↦ hj₁ (by simpa [(e j₁).2] using congrFun h (e j₁).1),
    ⟨|c|, funext fun d ↦ ?_⟩, fun d ↦ ?_⟩
  · by_cases hd : d ∈ S
    · have h := congrFun hwc (e.symm ⟨d, hd⟩)
      simp only [Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at h ⊢
      rw [dif_pos hd, Nat.cast_natAbs, Int.cast_abs, h, abs_mul, Nat.abs_cast]
    · have : v d = 0 := by simpa [S] using hd
      simp [hd, this]
  · dsimp only
    split_ifs with hd
    · have h := hwle (e.symm ⟨d, hd⟩)
      rw [Int.abs_eq_natAbs] at h
      refine le_trans (by exact_mod_cast h) (Nat.pow_le_pow_right hB1 ?_)
      have := card_le_univ S
      omega
    · exact Nat.zero_le _

end Canon
