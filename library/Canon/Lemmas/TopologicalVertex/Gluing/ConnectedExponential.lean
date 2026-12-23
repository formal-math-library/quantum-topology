/-
The exponential of connected sums in the monoid of curve classes.
-/
import Canon.Lemmas.Combinatorics.GraphSum.SetPartition
import Canon.Lemmas.SkeinStructure.Deformation.ExpCoeff
import Canon.Lemmas.TopologicalVertex.Gluing.Logarithm
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The exponential of connected sums in a class

Connected graphs with `k` edges have classes of degree at least `k`.  So in a class of degree `E`
the exponential formula uses at most `E` edges, and the coefficient of the exponential is the sum
over the decompositions of the class.

## Main results

* `GromovWitten.ToricTriangulation.sum_coeff_completeOfPowerSum`: the exponential in a class.
-/

noncomputable section

open Finset AddMonoidAlgebra SymmetricFunction GraphSum SkeinStructure.Deformation

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The classes in a coefficient of a power of connected sums. -/
theorem coeff_pow_posSeries_ne_zero
    {C : ℕ → AddMonoidAlgebra (LaurentSeries EquivariantField) (ℤ × ℤ →₀ ℤ)}
    (hC : ∀ k γ, (C k).coeff γ ≠ 0 → γ ∈ X.invariantCurveMonoid ∧ (k : ℤ) ≤ X.curveDegree γ)
    (m e : ℕ) {γ : ℤ × ℤ →₀ ℤ}
    (h : (PowerSeries.coeff e (posSeries C ^ m)).coeff γ ≠ 0) :
    γ ∈ X.invariantCurveMonoid ∧ (e : ℤ) ≤ X.curveDegree γ := by
  classical
  induction m generalizing e γ with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one] at h
    split_ifs at h with he
    · rw [AddMonoidAlgebra.one_def, coeff_single, Finsupp.single_apply, ite_ne_right_iff] at h
      simp [← h.1, he, zero_mem]
    · simp at h
  | succ m ih =>
    rw [pow_succ', PowerSeries.coeff_mul, coeff_sum, Finsupp.finsetSum_apply] at h
    obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    have hs := support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hne)
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hs
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hb1, hb2⟩ := ih _ (Finsupp.mem_support_iff.1 hb)
    have ha' : (C p.1).coeff a ≠ 0 := by
      have := Finsupp.mem_support_iff.1 ha
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · simp [posSeries, h0] at this
      · simpa [posSeries, h0.ne'] using this
    obtain ⟨ha1, ha2⟩ := hC _ _ ha'
    exact ⟨add_mem ha1 hb1, by rw [map_add, ← hp]; push_cast; omega⟩

/-- Sums over classes of series over the field of the weights. -/
abbrev ClassAlgebra : Type :=
  AddMonoidAlgebra (LaurentSeries EquivariantField) (ℤ × ℤ →₀ ℤ)

/-- **The exponential in a class**: sums over connected graphs with `k ≤ E` edges have the sum over
decompositions as their exponential in a class of degree `E`, when they give the connected
series. -/
theorem sum_coeff_completeOfPowerSum
    {C : ℕ → AddMonoidAlgebra (LaurentSeries EquivariantField) (ℤ × ℤ →₀ ℤ)} (h0 : C 0 = 0)
    (hC : ∀ k γ, (C k).coeff γ ≠ 0 → γ ∈ X.invariantCurveMonoid ∧ (k : ℤ) ≤ X.curveDegree γ)
    (β : ℤ × ℤ →₀ ℤ) {E : ℕ} (hE : X.curveDegree β ≤ E)
    (hconn : ∀ γ ∈ X.invariantCurveMonoid, γ ≠ 0 → X.curveDegree γ ≤ E →
      ∑ k ∈ range (E + 1), (C k).coeff γ = X.connectedSeries γ) :
    ∑ e ∈ range (E + 1), (completeOfPowerSum (fun k => (k : AddMonoidAlgebra
      (LaurentSeries EquivariantField) (ℤ × ℤ →₀ ℤ)) * C k) e).coeff β =
      decompositionSum (X := X) β := by
  classical
  set c : ClassAlgebra := ∑ k ∈ range (E + 1), C k with hc
  have hpow : ∀ m : ℕ, ∑ e ∈ range (E + 1), (PowerSeries.coeff e (posSeries C ^ m)).coeff β =
      (c ^ m).coeff β := by
    intro m
    set P : Polynomial ClassAlgebra := PowerSeries.trunc (E + 1) (posSeries C) with hP
    have hPc : P.eval 1 = c := by
      rw [hP, Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range, hc]
      refine sum_congr rfl fun k _ => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [posSeries, h0]
      · simp [posSeries, hk.ne']
    have hlt : ∀ e < E + 1, (P ^ m).coeff e = PowerSeries.coeff e (posSeries C ^ m) := fun e he => by
      have h := congrArg (fun q : Polynomial ClassAlgebra => q.coeff e)
        (PowerSeries.trunc_trunc_pow (posSeries C) (E + 1) m)
      simp only [PowerSeries.coeff_trunc, he, if_true, ← Polynomial.coe_pow,
        Polynomial.coeff_coe, ← hP] at h
      exact h
    refine Eq.trans ?_ (congrArg (fun x : ClassAlgebra => x.coeff β)
      ((Polynomial.eval_pow (p := P) (x := 1) m).trans (congrArg (· ^ m) hPc)))
    rw [Polynomial.eval_eq_sum_range' (n := (P ^ m).natDegree + E + 1) (by omega)]
    simp only [one_pow, mul_one, coeff_sum, Finsupp.finsetSum_apply]
    refine (sum_congr rfl fun e he => by rw [hlt e (mem_range.1 he)]).trans
      (sum_subset (range_subset_range.2 (by omega)) fun e _ he => ?_)
    by_contra hne
    have hdeg : ∀ n, ∀ γ, ((P ^ n).coeff e).coeff γ ≠ 0 → (e : ℤ) ≤ X.curveDegree γ := by
      intro n γ hγ
      have : (P ^ n).coeff e = PowerSeries.coeff e
          (posSeries (fun k => if k ≤ E then C k else 0) ^ n) := by
        rw [← Polynomial.coeff_coe, Polynomial.coe_pow]
        congr 2
        ext k
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [hP, posSeries, PowerSeries.coeff_trunc]
        · by_cases hkE : k ≤ E <;>
            simp [hP, posSeries, PowerSeries.coeff_trunc, hk.ne', hkE]
      rw [this] at hγ
      refine (coeff_pow_posSeries_ne_zero (fun k δ h => ?_) n e hγ).2
      split_ifs at h
      · exact hC k δ h
      · simp at h
    have := hdeg m β hne
    rw [mem_range] at he
    omega
  have hh : ∀ e ∈ range (E + 1), completeOfPowerSum (fun k => (k : ClassAlgebra) * C k) e =
      ∑ m ∈ range (E + 1),
        algebraMap ℚ ClassAlgebra (m.factorial : ℚ)⁻¹ * PowerSeries.coeff e (posSeries C ^ m) := by
    intro e he
    rw [← coeff_completeSeries, ← expPosSeries_eq_completeSeries,
      ← coeff_expPosSeries C (mem_range.1 he), map_sum]
    simp only [PowerSeries.coeff_C_mul]
  set a : ℕ → LaurentSeries EquivariantField :=
    fun m => HahnSeries.C ((m.factorial : EquivariantField)⁻¹) with ha
  have hscal : ∀ (m : ℕ) (x : ClassAlgebra),
      (algebraMap ℚ ClassAlgebra (m.factorial : ℚ)⁻¹ * x).coeff β = a m * x.coeff β := fun m x => by
    have h : algebraMap ℚ ClassAlgebra (m.factorial : ℚ)⁻¹ = single 0 (a m) := by
      rw [← RingHom.congr_fun (Subsingleton.elim (singleZeroRingHom.comp
        (HahnSeries.C.comp (algebraMap ℚ EquivariantField))) (algebraMap ℚ ClassAlgebra)) _]
      simp [ha, map_inv₀]
    rw [h, coeff_single_zero_mul]
  rw [sum_congr rfl fun e he => by rw [hh e he, coeff_sum, Finsupp.finsetSum_apply]]
  rw [sum_comm]
  simp only [hscal, ← mul_sum, hpow]
  set s : Finset (ℤ × ℤ →₀ ℤ) :=
    ((X.finite_setOf_degree_le E).toFinset.erase 0) ∪ c.coeff.support with hs
  have hcoeff : ∀ γ, c.coeff γ ≠ 0 → γ ∈ X.invariantCurveMonoid ∧ γ ≠ 0 := fun γ h => by
    rw [hc, coeff_sum, Finsupp.finsetSum_apply] at h
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := hC k γ hk
    refine ⟨h1, ?_⟩
    rintro rfl
    rw [map_zero] at h2
    exact hk (by rw [show k = 0 by omega, h0]; rfl)
  have hsmem : ∀ γ ∈ s, γ ∈ X.invariantCurveMonoid ∧ γ ≠ 0 := fun γ hγ => by
    rcases mem_union.1 hγ with h | h
    · exact ⟨((Set.Finite.mem_toFinset _).1 (mem_erase.1 h).2).1, (mem_erase.1 h).1⟩
    · exact hcoeff γ (Finsupp.mem_support_iff.1 h)
  have hsum : c = ∑ γ ∈ s, single γ (c.coeff γ) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun δ => ?_)
    simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
    rw [sum_ite_eq' s δ fun γ => c.coeff γ]
    split_ifs with h
    · rfl
    · exact Finsupp.notMem_support_iff.1 fun h' => h (mem_union_right _ h')
  have hexp : ∀ m, (c ^ m).coeff β =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin m => s) with ∑ i, p i = β, ∏ i, c.coeff (p i) := by
    intro m
    refine (congrArg (fun x : ClassAlgebra => x.coeff β)
      ((congrArg (· ^ m) hsum).trans (Finset.sum_pow' s (fun γ => single γ (c.coeff γ)) m))).trans ?_
    simp only [AddMonoidAlgebra.prod_single, coeff_sum, Finsupp.finsetSum_apply, coeff_single,
      Finsupp.single_apply, ← sum_filter]
  simp only [hexp, mul_sum]
  rw [sum_sigma', decompositionSum]
  refine sum_bij' (fun x _ => List.ofFn x.2) (fun l _ => ⟨l.length, l.get⟩) (fun x hx => ?_)
    (fun l hl => ?_) (fun x _ => ?_) (fun l _ => List.ofFn_get l) fun x hx => ?_
  · obtain ⟨-, hx⟩ := mem_sigma.1 hx
    obtain ⟨hp, hβ⟩ := mem_filter.1 hx
    have hp' := fun i => hsmem _ (Fintype.mem_piFinset.1 hp i)
    rw [mem_decompositions, List.sum_ofFn]
    refine ⟨fun γ hγ => ?_, fun hγ => ?_, hβ⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hγ
      exact (hp' i).1
    · obtain ⟨i, hi⟩ := List.mem_ofFn.1 hγ
      exact (hp' i).2 hi
  · obtain ⟨heff, hz, rfl⟩ := X.mem_decompositions.1 hl
    refine mem_sigma.2 ⟨mem_range.2 ?_, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩⟩
    · have := X.length_le_curveDegree heff hz
      change l.length < E + 1
      omega
    · exact mem_union_left _ (mem_erase.2 ⟨fun h => hz (h ▸ List.get_mem l i),
        (Set.Finite.mem_toFinset _).2 ⟨heff _ (List.get_mem l i),
          (X.curveDegree_le_of_mem heff (List.get_mem l i)).trans hE⟩⟩)
    · rw [← List.sum_ofFn, List.ofFn_get]
  · exact (List.equivSigmaTuple.apply_symm_apply x)
  · obtain ⟨hm, hx⟩ := mem_sigma.1 hx
    obtain ⟨hp, hβ⟩ := mem_filter.1 hx
    rw [List.length_ofFn, List.map_ofFn, List.prod_ofFn]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    have hmem := fun j => (hsmem _ (Fintype.mem_piFinset.1 hp j))
    obtain ⟨h1, h2⟩ := hmem i
    rw [hc, coeff_sum, Finsupp.finsetSum_apply]
    refine hconn _ h1 h2 (le_trans ?_ hE)
    rw [← hβ, map_sum]
    exact single_le_sum (fun j _ => (X.curveDegree_pos_of_mem (hmem j).1 (hmem j).2).le)
      (mem_univ i)

end GromovWitten.ToricTriangulation
