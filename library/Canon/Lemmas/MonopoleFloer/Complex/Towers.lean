/-
Graded complexes without towers have finitely generated homology.
-/
import Canon.Lemmas.MonopoleFloer.Complex.AllDegrees

/-!
# Towers

Let the action on a graded complex be bijective on the chains of high degree, and let a chain of
high degree be a boundary as soon as a given multiple of it is one.  Then a class of high degree is
the image of classes of higher degrees under the powers of the action.  So if the multiple of some
power of the action kills the homology, all classes come from low degrees.

## Main result

* `MonopoleFloer.IsGradedComplex.finite_polynomialHomology`: then the homology is finitely
  generated.
-/

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial
open Polynomial (C X)

namespace MonopoleFloer

/-- Let the differential to the chains of one degree have one nonzero entry at most, and let this be
a unit.  Then a chain of this degree is a boundary if a multiple of it is one. -/
theorem HasDegree.mem_range_of_smul_mem {G : Type*} {deg : G → ℤ} {δ : Module.End ℤ (G →₀ ℤ)}
    (hδ : HasDegree deg deg (-1) δ) {n r : ℤ} (hr : r ≠ 0)
    (h : ∀ x y, deg x = n + 1 → δ (single x 1) y ≠ 0 → IsUnit (δ (single x 1) y) ∧
      ∀ x' y', deg x' = n + 1 → δ (single x' 1) y' ≠ 0 → x' = x ∧ y' = y)
    {v : G →₀ ℤ} (hv : v ∈ supported ℤ ℤ {x | deg x = n}) (h0 : r • v ∈ LinearMap.range δ) :
    v ∈ LinearMap.range δ := by
  obtain ⟨w₀, hw₀⟩ := h0
  obtain ⟨w, hw, hwv⟩ := hδ.exists_apply_eq (s := {n}) (x := w₀) (hw₀ ▸ Submodule.smul_mem _ r hv)
  rw [hw₀] at hwv
  have hsum : δ w = w.sum fun x c => c • δ (single x 1) := by
    conv_lhs => rw [← w.sum_single, map_finsuppSum]
    exact sum_congr fun x _ => by rw [← map_smul, smul_single_one]
  have hdeg {x} (hx : x ∈ w.support) : deg x = n + 1 := by
    have : deg x + -1 = n := hw hx
    omega
  by_cases hne : ∃ x y, deg x = n + 1 ∧ δ (single x 1) y ≠ 0
  · obtain ⟨x, y, hx, hxy⟩ := hne
    obtain ⟨hu, huniq⟩ := h x y hx hxy
    obtain ⟨c, hc⟩ := hu.exists_left_inv
    have h1 (z : G) (hz : z ≠ y) : δ (single x 1) z = 0 :=
      not_not.1 fun h2 => hz (huniq x z hx h2).2
    have h2 : δ w = w x • δ (single x 1) := by
      rw [hsum]
      refine Finset.sum_eq_single x (fun z hz hzx => ?_) fun hz =>
        smul_eq_zero_of_left (notMem_support_iff.1 hz) _
      refine smul_eq_zero_of_right _ (Finsupp.ext fun t => not_not.1 fun h3 => hzx ?_)
      exact (huniq z t (hdeg hz) h3).1
    refine ⟨(v y * c) • single x 1, Finsupp.ext fun z => ?_⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    obtain rfl | hz := eq_or_ne z y
    · rw [mul_assoc, hc, mul_one]
    · have h3 := DFunLike.congr_fun (hwv.symm.trans h2) z
      rw [Finsupp.smul_apply, Finsupp.smul_apply, h1 z hz, smul_zero, smul_eq_mul] at h3
      rw [h1 z hz, mul_zero, (mul_eq_zero.1 h3).resolve_left hr]
  · push Not at hne
    have h1 : δ w = 0 := hsum.trans (Finset.sum_eq_zero fun x hx =>
      smul_eq_zero_of_right _ (Finsupp.ext (hne x · (hdeg hx))))
    rw [(smul_eq_zero.1 (hwv.symm.trans h1)).resolve_left hr]
    exact zero_mem _

/-- **The homology is finitely generated** if a Noetherian module of chains contains a cycle of each
class. -/
theorem finite_polynomialHomology {M : Type*} [AddCommGroup M] {U δ : Module.End ℤ M}
    (K : Submodule ℤ M) [IsNoetherian ℤ K]
    (h : ∀ v, Module.AEval'.of U v ∈ stableCycles U δ → ∃ w ∈ K,
      Module.AEval'.of U w ∈ stableCycles U δ ∧ w - v ∈ LinearMap.range δ) :
    Module.Finite ℤ (polynomialHomology U δ) := by
  let N : Submodule ℤ M := ((stableCycles U δ).toAddSubgroup.comap
    (Module.AEval'.of U).toLinearMap.toAddMonoidHom).toIntSubmodule
  have : IsNoetherian ℤ ↥(K ⊓ N) := isNoetherian_of_le inf_le_left
  let f : ↥(K ⊓ N) →+ polynomialHomology U δ :=
    .mk' (fun v => Submodule.Quotient.mk ⟨Module.AEval'.of U v, v.2.2⟩) fun v w => rfl
  refine Module.Finite.of_surjective f.toIntLinearMap fun c => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
  obtain ⟨w, hw, hw', hwv⟩ := h v ha
  exact ⟨⟨w, hw, hw'⟩, (Submodule.Quotient.eq _).2
    (Submodule.subset_span ⟨w - v, hwv, map_sub (Module.AEval'.of U) w v⟩)⟩

/-- **A complex without towers** has finitely generated homology. -/
theorem IsGradedComplex.finite_polynomialHomology {G : Type*} {deg : G → ℤ}
    {δ V : Module.End ℤ (G →₀ ℤ)} (h : IsGradedComplex deg δ V) {M r : ℤ} {m : ℕ}
    (hV : ∀ n ≥ M, Set.BijOn V (supported ℤ ℤ {x | deg x = n + 2}) (supported ℤ ℤ {x | deg x = n}))
    (hr : ∀ n ≥ M, ∀ v ∈ supported ℤ ℤ {x | deg x = n}, r • v ∈ LinearMap.range δ →
      v ∈ LinearMap.range δ)
    (h0 : ∀ c : polynomialHomology V δ, (C r * X ^ m : ℤ[X]) • c = 0) :
    Module.Finite ℤ (polynomialHomology V δ) := by
  replace h0 (v) (hv : δ v = 0) : r • (V ^ m) v ∈ LinearMap.range δ := by
    have h1 := h0 (cycleClass h.commute v hv)
    rw [mul_smul, pow_smul_cycleClass] at h1
    refine (cycleClass_eq_zero h.commute (hv := by rw [map_smul, pow_apply_cycle h.commute hv,
      smul_zero])).1 (.trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_)) h1)
    exact (map_smul (Module.AEval'.of V) r _).trans (algebraMap_smul ℤ[X] r _).symm
  have hfin : Finite {x | deg x ≤ M} := (h.finite M).to_subtype
  have : IsNoetherian ℤ (supported ℤ ℤ {x | deg x ≤ M}) :=
    isNoetherian_of_linearEquiv (supportedEquivFinsupp {x | deg x ≤ M}).symm
  refine MonopoleFloer.finite_polynomialHomology (supported ℤ ℤ {x | deg x ≤ M}) fun v hv => ?_
  rw [mem_stableCycles h.commute] at hv
  have hcyc (d : ℤ) : δ (v.filter fun x => deg x = d) = 0 := by
    rw [h.hasDegree_differential.map_filter, hv, filter_zero]
  have hhigh (d : ℤ) (hd : M < d) : v.filter (fun x => deg x = d) ∈ LinearMap.range δ := by
    obtain ⟨u, hu, huv⟩ := (bijOn_pow hV m (n := d) (.inr hd.le)).surjOn (filter_mem_supported v d)
    refine hr d hd.le _ (filter_mem_supported v d) (huv ▸ h0 u ?_)
    have hδu : δ u ∈ supported ℤ ℤ {x | deg x = d - 1 + 2 * m} :=
      h.hasDegree_differential.apply_mem (fun x (hx : deg x = d + 2 * m) y hy =>
        show deg y = d - 1 + 2 * m by omega) hu
    refine (bijOn_pow hV m (n := d - 1) (.inr (by omega))).injOn hδu (zero_mem _) ?_
    rw [← Module.End.mul_apply, (h.commute.pow_left m).eq, Module.End.mul_apply, huv, hcyc,
      map_zero]
  refine ⟨∑ d ∈ v.support.image deg with d ≤ M, v.filter fun x => deg x = d,
    sum_mem fun d hd => supported_mono (fun x (hx : deg x = d) =>
      hx.trans_le (Finset.mem_filter.1 hd).2) (filter_mem_supported v d), ?_, ?_⟩
  · rw [mem_stableCycles h.commute, map_sum]
    exact Finset.sum_eq_zero fun d _ => hcyc d
  · rw [← neg_mem_iff, neg_sub]
    nth_rw 1 [← sum_filter deg v, ← Finset.sum_filter_add_sum_filter_not _ (· ≤ M)]
    rw [add_sub_cancel_left]
    exact sum_mem fun d hd => hhigh d (not_le.1 (Finset.mem_filter.1 hd).2)

end MonopoleFloer
