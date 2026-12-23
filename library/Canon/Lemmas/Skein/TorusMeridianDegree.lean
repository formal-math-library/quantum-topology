/-
The degree of the threaded elements and of the labelled links of the torus with respect to the
second coordinate of the label.
-/
import Canon.Lemmas.Skein.TorusMulticurve
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.ThreadedBasis

/-!
# Threaded elements and labelled links of the torus, by the second coordinate of the label

The product-to-sum formula `t v * t w = z ^ det v w • t (v + w) + z ^ (-det v w) • t (v - w)`
of a threaded family respects the size of the second coordinate of the label: the second
coordinates of `v + w` and of `v - w` are at most `|v.2| + |w.2|` in absolute value.  So the
spans of the unit and of the members `t v` with `|v.2| ≤ k` multiply into one another.  In the
skein algebra of the torus these spans contain the classes of the links labelled by the pairs
`v` with `|v.2| ≤ k`, and are spanned by them.

## Main results

* `Skein.TorusProductToSum.IsThreadedFamily.span_mul_span_le`: the span for `k` times the span
  for `l` lies in the span for `k + l`.
* `Skein.curveClass_torusMulticurve_mem_span_torusThreaded`: the class of the link labelled by
  `v` lies in the span of the unit and of the threaded elements `w_T` with `|w.2| ≤ |v.2|`.
* `Skein.torusThreaded_mem_span_curveClass_torusMulticurve`: the threaded element `v_T` lies in
  the span of the classes of the links labelled by the pairs `w` with `|w.2| ≤ |v.2|`.
-/

open scoped Manifold ContDiff Pointwise
open Set Polynomial

noncomputable section

namespace Skein

open TorusProductToSum

namespace TorusProductToSum

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K]

/-- For a family obeying the product-to-sum formula, the span of the unit and of the members
`t v` with `|v.2| ≤ k`, times the span of the unit and of the members with `|v.2| ≤ l`, lies in
the span of the unit and of the members with `|v.2| ≤ k + l`. -/
theorem IsThreadedFamily.span_mul_span_le {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t)
    (k l : ℕ) :
    Submodule.span R (insert 1 (t '' {v | v.2.natAbs ≤ k})) *
        Submodule.span R (insert 1 (t '' {v | v.2.natAbs ≤ l})) ≤
      Submodule.span R (insert 1 (t '' {v | v.2.natAbs ≤ k + l})) := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
  have hmem : ∀ v : ℤ × ℤ, v.2.natAbs ≤ k + l →
      t v ∈ Submodule.span R (insert 1 (t '' {v | v.2.natAbs ≤ k + l})) :=
    fun v hv => Submodule.subset_span (mem_insert_of_mem _ ⟨v, hv, rfl⟩)
  rcases ha with rfl | ⟨v, hv, rfl⟩
  · rcases hb with rfl | ⟨w, hw, rfl⟩
    · rw [one_mul]
      exact Submodule.subset_span (mem_insert _ _)
    · rw [one_mul]
      exact hmem w (le_trans hw (Nat.le_add_left l k))
  · rcases hb with rfl | ⟨w, hw, rfl⟩
    · rw [mul_one]
      exact hmem v (le_trans hv (Nat.le_add_right k l))
    · have hv' : v.2.natAbs ≤ k := hv
      have hw' : w.2.natAbs ≤ l := hw
      rw [SetLike.mem_coe, ht.2.2]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _ ?_))
        (Submodule.smul_mem _ _ (hmem _ ?_))
      · exact (Int.natAbs_add_le v.2 w.2).trans (add_le_add hv' hw')
      · exact (Int.natAbs_sub_le v.2 w.2).trans (add_le_add hv' hw')

/-- For a family obeying the product-to-sum formula, the `n`-th power of a member of the span of
the unit and of the members `t v` with `|v.2| ≤ m` lies in the span of the unit and of the
members with `|v.2| ≤ n * m`. -/
theorem IsThreadedFamily.pow_mem_span {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t)
    {x : K} {m : ℕ} (hx : x ∈ Submodule.span R (insert 1 (t '' {v | v.2.natAbs ≤ m}))) (n : ℕ) :
    x ^ n ∈ Submodule.span R (insert 1 (t '' {v | v.2.natAbs ≤ n * m})) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Submodule.subset_span (mem_insert _ _)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ht.span_mul_span_le (n * m) m (Submodule.mul_mem_mul ih hx)

end TorusProductToSum

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The link of the torus labelled by the multiple `j (a, b)` of a coprime pair is made of `j`
parallel curves of slope `(a, b)`: its class is the `j`-th power of the class of that curve. -/
theorem curveClass_torusMulticurve_nsmul {a b : ℤ} (h : IsCoprime a b) (j : ℕ) :
    curveClass Surface.torusOrientation R A (torusMulticurve ((j : ℤ) * a, (j : ℤ) * b)) =
      curveClass Surface.torusOrientation R A (torusCurve a b) ^ j := by
  have hg : Int.gcd ((j : ℤ) * a) ((j : ℤ) * b) = j := by
    rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 h, mul_one, Int.natAbs_natCast]
  rw [curveClass_torusMulticurve]
  simp only [hg]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hj' : (j : ℤ) ≠ 0 := by exact_mod_cast hj.ne'
    rw [Int.mul_ediv_cancel_left _ hj', Int.mul_ediv_cancel_left _ hj']

/-- The class of the link of the torus labelled by the pair `v` lies in the span of the unit and
of the threaded elements `w_T` with `|w.2| ≤ |v.2|`. -/
theorem curveClass_torusMulticurve_mem_span_torusThreaded (v : ℤ × ℤ) :
    curveClass Surface.torusOrientation R A (torusMulticurve v) ∈
      Submodule.span R
        (insert 1 (torusThreaded R A '' {w : ℤ × ℤ | w.2.natAbs ≤ v.2.natAbs})) := by
  by_cases hv : v = 0
  · subst hv
    have h := curveClass_torusMulticurve_nsmul R A (a := 1) (b := 0) isCoprime_one_left 0
    simp only [Nat.cast_zero, zero_mul, pow_zero] at h
    rw [show ((0 : ℤ × ℤ)) = ((0 : ℤ), (0 : ℤ)) from rfl, h]
    exact Submodule.subset_span (mem_insert _ _)
  · obtain ⟨-, hcop, h1, h2⟩ := gcd_pos_and_isCoprime_div_gcd hv
    have habs : v.2.natAbs =
        Int.gcd v.1 v.2 * (v.2 / (Int.gcd v.1 v.2 : ℤ)).natAbs := by
      conv_lhs => rw [← h2]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [curveClass_torusMulticurve, ← torusThreaded_of_isCoprime R A hcop, habs]
    refine (torusThreaded_isThreadedFamily R A).pow_mem_span ?_ _
    exact Submodule.subset_span (mem_insert_of_mem _ ⟨_, Nat.le_refl _, rfl⟩)

/-- The threaded element `v_T` of the skein algebra of the torus lies in the span of the classes
of the links labelled by the pairs `w` with `|w.2| ≤ |v.2|`. -/
theorem torusThreaded_mem_span_curveClass_torusMulticurve (v : ℤ × ℤ) :
    torusThreaded R A v ∈ Submodule.span R
      ((fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve w)) ''
        {w : ℤ × ℤ | w.2.natAbs ≤ v.2.natAbs}) := by
  by_cases hv : v = 0
  · subst hv
    have h := curveClass_torusMulticurve_nsmul R A (a := 1) (b := 0) isCoprime_one_left 0
    simp only [Nat.cast_zero, zero_mul, pow_zero] at h
    have h1 : (1 : SkeinAlgebra Surface.torusOrientation R A) ∈ Submodule.span R
        ((fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve w)) ''
          {w : ℤ × ℤ | w.2.natAbs ≤ (0 : ℤ × ℤ).2.natAbs}) :=
      Submodule.subset_span ⟨((0 : ℤ), (0 : ℤ)), Nat.le_refl _, h⟩
    have h2 : (2 : SkeinAlgebra Surface.torusOrientation R A) = 1 + 1 := one_add_one_eq_two.symm
    rw [(torusThreaded_isThreadedFamily R A).1, h2]
    exact Submodule.add_mem _ h1 h1
  · obtain ⟨-, hcop, h1, h2⟩ := gcd_pos_and_isCoprime_div_gcd hv
    have habs : v.2.natAbs =
        Int.gcd v.1 v.2 * (v.2 / (Int.gcd v.1 v.2 : ℤ)).natAbs := by
      conv_lhs => rw [← h2]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hdeg : (Chebyshev.C R ((Int.gcd v.1 v.2 : ℕ) : ℤ)).natDegree < Int.gcd v.1 v.2 + 1 :=
      Nat.lt_succ_of_le (natDegree_le_of_degree_le
        (mem_degreeLE.1 (Chebyshev.C_mem_degreeLE_and_sub_X_pow_mem_degreeLT R _).1))
    unfold torusThreaded
    rw [aeval_eq_sum_range' hdeg]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    rw [← curveClass_torusMulticurve_nsmul R A hcop j]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    show ((j : ℤ) * (v.2 / (Int.gcd v.1 v.2 : ℤ))).natAbs ≤ v.2.natAbs
    rw [habs, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

end Skein
