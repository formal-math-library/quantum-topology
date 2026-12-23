import Canon.Lemmas.MainEquivalence.CasselmanShalika.DepthCharacter
import Canon.Lemmas.MainEquivalence.CasselmanShalika.SimpleCoordinates

/-!
# Coordinates along the simple roots exist

A loop in the subgroup of the positive root points is close to `1` in the scaling by a large
multiple of the sum of the positive coroots. So the functions whose values on the simple root points
are the parameters are additive on this subgroup.

## Main results

* `HopfAlgebra.CellDatum.exists_isSimpleCoordinates`: this statement.
-/

universe u

noncomputable section

open AlgebraicGeometry (LoopGroup)
open LaurentSeries (degreeGE)
open PositiveGradedBialgebra SatakeTheory.Parabolic

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι X Y} {S δ : ℤ} {z : Y}

/-- A root point with a bounded pole is deep. -/
theorem isDeep_x_of_mem_degreeGE {i : ι} {n : ℤ} (hn : δ ≤ S * n + D.P.root' i z) (hδ : 0 ≤ δ)
    (hS : 0 ≤ S) {r : LaurentSeries k} (hr : r ∈ degreeGE (k := k) n) :
    D.IsDeep S δ z (D.x i r) := by
  intro x h hh m hm
  have h0 : (D.root i h).coeff 0 = Coalgebra.counit (R := k) h := by
    have := congrArg (fun g => pointHom g h) (D.x_zero (R := k) i)
    simpa [pointHom_x, pointHom_one, Polynomial.coeff_zero_eq_aeval_zero] using this
  have h1 : deviation (D.x i r) h = ∑ p ∈ Finset.range (D.root i h).natDegree,
      algebraMap k _ ((D.root i h).coeff (p + 1)) * r ^ (p + 1) := by
    rw [deviation_apply, pointHom_x, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', h0,
      pow_zero, Algebra.smul_def, mul_one, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun p _ => Algebra.smul_def _ _
  rw [h1, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h0 : (D.root i h).coeff (p + 1) = 0
  · rw [h0, map_zero, zero_mul, HahnSeries.coeff_zero]
  · refine LaurentSeries.algebraMap_mul_mem_degreeGE _
      (LaurentSeries.pow_mem_degreeGE hr (p + 1)) _ ?_
    have hx := D.nsmul_root_eq_of_coeff_ne_zero hh h0
    have h1 : D.P.toLinearMap x z = (p + 1) * D.P.root' i z := by
      rw [← hx, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
      push_cast
      rfl
    rw [h1] at hm
    push_cast
    by_contra! h2
    have : S * ((p + 1) * n) ≤ S * m := mul_le_mul_of_nonneg_left h2 hS
    nlinarith

variable (D) in
/-- **Coordinates along the simple roots exist**, and they are the parameters of the root points of
their root and zero on the others. -/
theorem exists_isSimpleCoordinates [D.P.IsReduced] [IsAddTorsionFree X] [Finite ι] (b : D.P.Base) :
    ∃ a : ι → LoopGroup k H k → LaurentSeries k, D.IsSimpleCoordinates b a ∧
      (∀ i r, a i (D.x i r) = r) ∧ ∀ i j r, i ≠ j → a j (D.x i r) = 0 := by
  choose u hu hu' hu'' using D.exists_rootFunction
  have hε (j : ι) : Coalgebra.counit (R := k) (u j) = 0 :=
    counit_eq_zero_of_mem _ (hu j) (D.P.ne_zero j)
  let w : Y := ∑ᶠ (l) (_ : b.IsPos l), D.P.coroot l
  have hw (i : ι) (c : ℤ) : D.P.root' i (c • w) = 2 * c * b.height i := by
    rw [map_smul, show D.P.root' i w = 2 * b.height i from b.toLinearMap_root_sum_posCoroot i,
      smul_eq_mul]
    ring
  have hx {i : ι} (hi : b.IsPos i) (r : LaurentSeries k) :
      ∃ M : ℤ, 0 ≤ M ∧ ∀ c ≥ M, D.IsDeep 1 (2 * c - M) (c • w) (D.x i r) := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, r ∈ degreeGE (k := k) n :=
      ⟨r.order, fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm⟩
    refine ⟨max 0 (-n), le_max_left _ _, fun c hc => ?_⟩
    have h0 : 0 ≤ max 0 (-n) := le_max_left _ _
    have h1 : 0 < b.height i := hi
    refine isDeep_x_of_mem_degreeGE (n := -max 0 (-n)) ?_ (by omega) zero_le_one
      (LaurentSeries.degreeGE_anti (by omega) hn)
    rw [hw]
    nlinarith
  have hdeep {g : LoopGroup k H k} (hg : g ∈ D.loopUnipotent b) :
      ∃ M : ℤ, 0 ≤ M ∧ ∀ c ≥ M, D.IsDeep 1 (2 * c - M) (c • w) g := by
    induction hg using Subgroup.closure_induction'' with
    | mem s hs =>
      obtain ⟨i, hi, r, rfl⟩ := hs
      exact hx hi r
    | inv_mem s hs =>
      obtain ⟨i, hi, r, rfl⟩ := hs
      rw [D.x_inv]
      exact hx hi _
    | one =>
      exact ⟨0, le_rfl, fun c _ x h _ n _ => by
        rw [deviation_apply, pointHom_one, sub_self, HahnSeries.coeff_zero]⟩
    | mul s s' _ _ h h' =>
      obtain ⟨M, hM, h⟩ := h
      obtain ⟨M', hM', h'⟩ := h'
      refine ⟨max M M', hM.trans (le_max_left _ _), fun c hc => ?_⟩
      have h1 : M ≤ max M M' := le_max_left _ _
      have h2 : M' ≤ max M M' := le_max_right _ _
      refine IsDeep.mul (by omega) (fun x a ha n hn => h c (h1.trans hc) x a ha n (by omega))
        fun x a ha n hn => h' c (h2.trans hc) x a ha n (by omega)
  refine ⟨fun j g => pointHom g (u j), ⟨fun j hj g hg h hh => HahnSeries.ext <| funext fun n => ?_,
    fun j hj i hi hij r => ?_, fun j hj => ⟨1, one_ne_zero, fun r => ?_⟩⟩, fun i r => ?_,
    fun i j r hij => ?_⟩
  · obtain ⟨M, hM, h₁⟩ := hdeep hg
    obtain ⟨M', hM', h₂⟩ := hdeep hh
    let c := |n| + M + M' + 1
    have hn := le_abs_self n
    have hn' := abs_nonneg n
    have key := IsDeep.coeff_deviation_mul (S := 1) (δ := 2 * c - (M + M')) (z := c • w)
      (fun x a ha n hn => h₁ c (by omega) x a ha n (by omega))
      (fun x a ha n hn => h₂ c (by omega) x a ha n (by omega)) (hu j) (n := n) (by
        change 1 * n + D.P.root' j (c • w) < _
        rw [hw, b.height_one_of_mem_support hj]
        omega)
    simpa only [deviation_apply, hε, map_zero, sub_zero, ← HahnSeries.coeff_add] using key
  · rw [pointHom_x, hu'' _ _ hij, map_zero]
  · rw [pointHom_x, hu', Polynomial.aeval_X, map_one, one_mul]
  · exact (pointHom_x _ _ _ _).trans (by rw [hu', Polynomial.aeval_X])
  · exact (pointHom_x _ _ _ _).trans (by rw [hu'' _ _ hij, map_zero])

end HopfAlgebra.CellDatum
