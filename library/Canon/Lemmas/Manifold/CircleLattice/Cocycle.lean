/-
Real cocycles: integral generators and the smallness criterion.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Localization.Integer

/-!
# Real and integral cocycles

A real solution of linear equations with integral coefficients is a real combination of integral
solutions: split its coordinates along a basis of the rational space that they span and clear
denominators. A small coboundary modulo the integers is a coboundary, since only finitely many
integral vectors lie near the coboundaries of vectors with coordinates in the unit interval.

## Main results

* `CircleLattice.exists_int_solutions`: integral solutions span the real ones.
* `CircleLattice.exists_pos_forall_coboundary`: small coboundaries modulo the integers are
  coboundaries.
-/

open Filter Topology

namespace CircleLattice

/-- A real vector is a real combination of integral vectors which satisfy every linear relation
with integral coefficients that the vector satisfies. -/
theorem exists_int_solutions {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    ∃ (n : ℕ) (r : Fin n → ℝ) (q : Fin n → κ → ℤ), (∀ k, c k = ∑ m, r m * q m k) ∧
      ∀ a : κ → ℤ, ∑ k, (a k : ℝ) * c k = 0 → ∀ m, ∑ k, a k * q m k = 0 := by
  classical
  let S : Submodule ℚ ℝ := Submodule.span ℚ (Set.range c)
  have : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range c)
  let b := Module.finBasis ℚ S
  let p : κ → S := fun k => ⟨c k, Submodule.subset_span ⟨k, rfl⟩⟩
  -- one denominator for all coordinates
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun mk : Fin (Module.finrank ℚ S) × κ => b.repr (p mk.2) mk.1)
  choose q hq using fun m k => hN (m, k)
  have hN0 : ((N : ℤ) : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero N
  have hqQ : ∀ m k, (q m k : ℚ) = ((N : ℤ) : ℚ) * b.repr (p k) m := fun m k => by
    simpa [zsmul_eq_mul] using hq m k
  refine ⟨Module.finrank ℚ S, fun m => (b m : ℝ) / (N : ℤ), q, fun k => ?_, fun a ha m => ?_⟩
  · have h := congrArg (fun s : S => (s : ℝ)) (b.sum_repr (p k))
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Rat.smul_def, p] at h
    refine h.symm.trans (Finset.sum_congr rfl fun m _ => ?_)
    have := congrArg (fun x : ℚ => (x : ℝ)) (hqQ m k)
    push_cast at this
    rw [this]
    field_simp
    ring
  · have hs : ∑ k, ((a k : ℤ) : ℚ) • p k = 0 := by
      ext
      simpa [AddSubmonoidClass.coe_finsetSum, Rat.smul_def, p] using ha
    have h := congrArg (fun s : S => b.repr s m) hs
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    have hz : ((∑ k, a k * q m k : ℤ) : ℚ) = 0 := by
      push_cast
      simp only [hqQ]
      calc ∑ k, (a k : ℚ) * (((N : ℤ) : ℚ) * b.repr (p k) m)
          = ((N : ℤ) : ℚ) * ∑ k, (a k : ℚ) * b.repr (p k) m := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [h, mul_zero]
    exact_mod_cast hz

/-- There is a positive `ε` such that numbers on the pairs in `P` of absolute value below `ε`
which differ from differences `a j - a i` by integers are differences `b i - b j`. -/
theorem exists_pos_forall_coboundary {ι : Type*} [Fintype ι] (P : ι → ι → Prop) :
    ∃ ε > (0 : ℝ), ∀ c : ι × ι → ℝ, (∀ i j, |c (i, j)| < ε) →
      (∃ a : ι → ℝ, ∀ i j, P i j → ∃ n : ℤ, c (i, j) + (a i - a j) = n) →
      ∃ b : ι → ℝ, ∀ i j, P i j → c (i, j) = b i - b j := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (ι × ι → ℝ) :=
    { toFun := fun a k => if P k.1 k.2 then a k.1 - a k.2 else 0
      map_add' := fun a b => funext fun k => by
        simp only [Pi.add_apply]
        split <;> ring
      map_smul' := fun r a => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split <;> ring }
  have hclosed : IsClosed (LinearMap.range L : Set (ι × ι → ℝ)) :=
    (LinearMap.range L).closed_of_finiteDimensional
  let T : Set (ι × ι → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-2 : ℤ) 2
  have hT : T.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  let C : Set (ι × ι → ℝ) := ⋂ n ∈ T,
    {x | (fun k => (n k : ℝ)) ∈ LinearMap.range L ∨ x + (fun k => (n k : ℝ)) ∉ LinearMap.range L}
  have hC : C ∈ 𝓝 (0 : ι × ι → ℝ) := by
    refine (Filter.biInter_mem hT).2 fun n _ => ?_
    by_cases hn : (fun k => (n k : ℝ)) ∈ LinearMap.range L
    · simp [hn]
    · refine Filter.mem_of_superset ((hclosed.isOpen_compl.preimage
        (continuous_add_const fun k => (n k : ℝ))).mem_nhds (x := 0) (by simpa using hn))
        fun x hx => Or.inr hx
  obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhds_iff.1 hC
  refine ⟨min ε 1, lt_min hε one_pos, fun c hc ⟨a, ha⟩ => ?_⟩
  -- the pairs with integral parts of `a` removed
  choose! n hn using ha
  let f : ι → ℝ := fun i => Int.fract (a i)
  let m : ι × ι → ℤ := fun k => if P k.1 k.2 then n k.1 k.2 - ⌊a k.1⌋ + ⌊a k.2⌋ else 0
  let c' : ι × ι → ℝ := fun k => if P k.1 k.2 then c k else 0
  have hm : c' + L f = fun k => (m k : ℝ) := by
    funext ⟨i, j⟩
    show (if P i j then c (i, j) else 0) + (if P i j then f i - f j else 0) =
      ((if P i j then n i j - ⌊a i⌋ + ⌊a j⌋ else 0 : ℤ) : ℝ)
    by_cases h : P i j
    · simp only [if_pos h, f, Int.fract, Int.cast_sub, Int.cast_add]
      linarith [hn i j h]
    · simp [if_neg h]
  have hc' : ∀ k, |c' k| < min ε 1 := fun k => by
    by_cases h : P k.1 k.2
    · simpa [c', h] using hc k.1 k.2
    · simp [c', h, hε]
  have hmT : m ∈ T := fun k _ => by
    have hk := congrFun hm k
    simp only [Pi.add_apply] at hk
    have h1 : |L f k| < 1 := by
      show |if P k.1 k.2 then f k.1 - f k.2 else 0| < 1
      split
      · exact abs_sub_lt_iff.2 ⟨by linarith [Int.fract_lt_one (a k.1), Int.fract_nonneg (a k.2)],
          by linarith [Int.fract_lt_one (a k.2), Int.fract_nonneg (a k.1)]⟩
      · simp
    have h2 : |(m k : ℝ)| < 2 := by
      rw [← hk]
      exact (abs_add_le _ _).trans_lt (by linarith [(hc' k).trans_le (min_le_right ε 1)])
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    exact ⟨by exact_mod_cast h3.le, by exact_mod_cast h4.le⟩
  have hball : -c' ∈ Metric.ball (0 : ι × ι → ℝ) ε := by
    rw [mem_ball_zero_iff, norm_neg, pi_norm_lt_iff hε]
    exact fun k => by simpa [Real.norm_eq_abs] using (hc' k).trans_le (min_le_left ε 1)
  have hsum : -c' + (fun k => (m k : ℝ)) = L f := by
    rw [← hm]
    abel
  rcases Set.mem_iInter₂.1 (hεC hball) m hmT with h | h
  · obtain ⟨b, hb⟩ := h
    refine ⟨b - f, fun i j hij => ?_⟩
    have h1 := congrFun (hb.trans hm.symm) (i, j)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, c', if_pos hij] at h1
    simp only [Pi.sub_apply]
    linarith
  · exact absurd (hsum ▸ LinearMap.mem_range_self L f) h

end CircleLattice
