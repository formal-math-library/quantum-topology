/-
A reduced germ and its derivative in a direction transverse to its tangent cone.
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.MilnorFinite

/-!
# A reduced germ and a directional derivative

Let `f ∈ ℂ{x, y}` be squarefree with `f(0) = 0` and let `w` be a vector outside the tangent cone
of `f`.  A prime ideal free of `x` containing `f` and `D f = w₀ f_x + w₁ f_y` has gradient
orthogonal to `w` along its branch, so the branch is the line through `w`, on which `f` has
exactly the order of its lowest form.  Hence `f` and `D f` generate an ideal containing a power
of `(x, y)`.

## Main results

* `SkeinStructure.PlaneGerm.exists_origin_pow_le_span_directional`: the statement.
-/

open MvPowerSeries Finset PlaneCurve

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneGerm

/-- A series without terms of degree less than `n` in `y` is a multiple of `y^n`. -/
theorem exists_eq_pow_mul (n : ℕ) (g : convergentSeries)
    (h : ∀ d : Fin 2 →₀ ℕ, d 1 < n → coeff d g.1 = 0) :
    ∃ b : convergentSeries, g = PlaneCurve.X 1 ^ n * b := by
  classical
  obtain ⟨R, hR, C, hC⟩ := g.2
  refine ⟨⟨divY n g.1, R, hR, _, bound_divY n hR hC⟩, Subtype.ext (MvPowerSeries.ext fun d => ?_)⟩
  have hl := congrArg (coeff d) (lowY_add n g.1)
  rw [map_add, coeff_lowY] at hl
  rw [Subalgebra.coe_mul, coe_X_pow, ← hl, add_eq_right]
  split_ifs with h1
  · exact h d h1
  · rfl

/-- A series without terms of degree less than `N` lies in the `N`-th power of `(x, y)`. -/
theorem mem_origin_pow : ∀ (N : ℕ) (g : convergentSeries),
    (∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < N → coeff d g.1 = 0) → g ∈ origin ^ N
  | 0, g, _ => by simp
  | N + 1, g, h => by
    classical
    obtain ⟨R, hR, C, hC⟩ := g.2
    let g₀ : convergentSeries := ⟨fun d => if d 0 = 0 then coeff d g.1 else 0, R, hR, C, fun d => by
      show ‖if d 0 = 0 then coeff d g.1 else 0‖ * _ ≤ C
      split_ifs
      · exact hC d
      · simpa using (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)).trans (hC 0)⟩
    have hg₀ : ∀ d, coeff d g₀.1 = if d 0 = 0 then coeff d g.1 else 0 := fun d => rfl
    have h₀ : g₀ ∈ origin ^ (N + 1) := by
      obtain ⟨b, hb⟩ := exists_eq_pow_mul (N + 1) g₀ fun d hd => by
        rw [hg₀]
        split_ifs
        · exact h d (by omega)
        · rfl
      have hy : (PlaneCurve.X 1 : convergentSeries) ∈ origin :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      rw [hb]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hy (N + 1))
    have h1 : ∀ d, d 0 < 1 → coeff d (g - g₀).1 = 0 := fun d hd => by
      rw [Subalgebra.coe_sub, map_sub, hg₀, if_pos (by omega), sub_self]
    have h2 := eq_pow_mul_shift 1 (g - g₀) h1
    have hx : (PlaneCurve.X 0 : convergentSeries) ∈ origin :=
      Ideal.subset_span (Set.mem_insert _ _)
    suffices hh : g - g₀ ∈ origin ^ (N + 1) by simpa using Ideal.add_mem _ hh h₀
    rw [h2, pow_one, pow_succ' origin]
    refine Ideal.mul_mem_mul hx (mem_origin_pow N _ fun d hd => ?_)
    show coeff (d + Finsupp.single 0 1) (g - g₀).1 = 0
    rw [Subalgebra.coe_sub, map_sub, hg₀, h _ (by simp; omega), if_neg (by simp), sub_zero]

/-- A prime ideal which contains a squarefree series and its derivative in a direction outside
its tangent cone contains `(x, y)`. -/
theorem origin_le_of_directional_mem {f : convergentSeries} (hf0 : constantCoeff f.1 = 0)
    (hf : Squarefree f) (w : Fin 2 → ℂ) {m : ℕ}
    (hlow : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < m → coeff d f.1 = 0)
    (hform : ∑ i ∈ range (m + 1), coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) f.1 *
      w 0 ^ i * w 1 ^ (m - i) ≠ 0)
    {P : Ideal convergentSeries} (hP : P.IsPrime) (hfP : f ∈ P)
    (hD : w 0 • partialDeriv 0 f + w 1 • partialDeriv 1 f ∈ P) : origin ≤ P := by
  classical
  obtain ⟨k, n, g, hg, hfg⟩ := exists_pow_mul_isYRegular hf.ne_zero
  have hgsq : Squarefree g := hf.squarefree_of_dvd (hfg ▸ dvd_mul_left _ _)
  have hk : k ≤ 1 := by
    by_contra hk
    have hu := hf (PlaneCurve.X 0) (hfg ▸ dvd_mul_of_dvd_left (by
      rw [← sq]; exact pow_dvd_pow _ (by omega)) _)
    exact (hu.map (constantCoeff.comp convergentSeries.val.toRingHom)).ne_zero
      (by simp [PlaneCurve.X])
  have hw0k : w 0 = 0 → k = 0 := fun h0 => by
    have hsum : coeff (Finsupp.single 1 m) f.1 * w 1 ^ m ≠ 0 := by
      rw [sum_eq_single 0 (fun i _ hi => by rw [h0, zero_pow hi]; ring) (by simp)] at hform
      simpa using hform
    by_contra hk0
    refine left_ne_zero_of_mul hsum ?_
    rw [hfg, Subalgebra.coe_mul, coe_X_pow, coeff_monomial_mul, if_neg]
    exact fun hle => hk0 (by simpa using hle 0)
  by_cases hx : PlaneCurve.X 0 ∈ P
  · interval_cases k
    · exact origin_le_of_X_zero_mem hP hg (by rwa [hfg, pow_zero, one_mul] at hfP) hx
    · refine origin_le_of_X_zero_mem hP hg ?_ hx
      rw [hfg, pow_one, partialDeriv_mul, partialDeriv_mul,
        show partialDeriv 0 (PlaneCurve.X 0) = 1 from Subtype.ext MvPowerSeries.pderiv_X_self,
        show partialDeriv 1 (PlaneCurve.X 0) = 0 from
          Subtype.ext (MvPowerSeries.pderiv_X_of_ne (by decide)), mul_one, mul_zero, add_zero,
        smul_add] at hD
      have hxm : ∀ z, PlaneCurve.X 0 * z ∈ P := fun z => P.mul_mem_right z hx
      rw [← mul_smul_comm, ← mul_smul_comm, add_right_comm] at hD
      have h0 : w 0 • g ∈ P := (P.add_mem_iff_right (P.add_mem (hxm _) (hxm _))).1 hD
      have hw0 : w 0 ≠ 0 := fun h0 => one_ne_zero (hw0k h0)
      rw [Algebra.smul_def] at h0
      exact (hP.mem_or_mem h0).resolve_left fun hc => hP.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hc ((IsUnit.mk0 _ hw0).map (algebraMap ℂ convergentSeries)))
  refine absurd ?_ hx
  have hxk : PlaneCurve.X 0 ^ k ∉ P := fun h => hx (hP.mem_of_pow_mem k h)
  have hgP : g ∈ P := (hP.mem_or_mem (hfg ▸ hfP)).resolve_left hxk
  have hgy : partialDeriv 1 g ∉ P := fun hgy => by
    obtain ⟨e, he, hemem⟩ := exists_ne_zero_mem_span_partialDeriv hg hgsq
    obtain ⟨j, v, rfl⟩ := exists_pow_mul_unit he
    have hmem : (xVar ^ j * (v : xSeries) : xSeries).1 ∈ P :=
      (Ideal.span_le.2 (Set.insert_subset hgP (Set.singleton_subset_iff.2 hgy))) hemem
    exact hx (hP.mem_of_pow_mem j ((hP.mem_or_mem hmem).resolve_right fun hv =>
      hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hv (v.isUnit.map xSeries.val))))
  have hDg : w 0 • partialDeriv 0 g + w 1 • partialDeriv 1 g ∈ P := by
    rw [hfg, partialDeriv_mul, partialDeriv_mul, smul_add, smul_add, add_add_add_comm,
      ← mul_smul_comm, ← mul_smul_comm, ← mul_smul_comm, ← mul_smul_comm, ← mul_add,
      ← mul_add] at hD
    exact (hP.mem_or_mem ((P.add_mem_iff_left (P.mul_mem_right _ hgP)).1 hD)).resolve_left hxk
  obtain ⟨v, -, hv, hspan⟩ := exists_gradient_generator hP hx hg hgP
  obtain ⟨a, ha⟩ := hspan g hgP
  have haP : a ∉ P := fun haP => hgy ((P.sub_mem_iff_left (P.mul_mem_right _ haP)).1 (ha 1))
  have hDv : w 0 • partialDeriv 0 v + w 1 • partialDeriv 1 v ∈ P := by
    refine (hP.mem_or_mem ?_).resolve_left haP
    have h' := P.sub_mem hDg (P.add_mem (P.smul_of_tower_mem (w 0) (ha 0))
      (P.smul_of_tower_mem (w 1) (ha 1)))
    have he : w 0 • partialDeriv 0 g + w 1 • partialDeriv 1 g -
        (w 0 • (partialDeriv 0 g - a * partialDeriv 0 v) +
          w 1 • (partialDeriv 1 g - a * partialDeriv 1 v)) =
        a * (w 0 • partialDeriv 0 v + w 1 • partialDeriv 1 v) := by
      rw [smul_sub, smul_sub, mul_add, mul_smul_comm, mul_smul_comm]; abel
    rwa [he] at h'
  set l : convergentSeries := w 1 • PlaneCurve.X 0 - w 0 • PlaneCurve.X 1 with hl
  have hlx : partialDeriv 0 l = algebraMap ℂ convergentSeries (w 1) := Subtype.ext (by
    show MvPowerSeries.pderiv ℂ 0 (w 1 • MvPowerSeries.X 0 - w 0 • MvPowerSeries.X 1) = _
    rw [map_sub, Derivation.map_smul, Derivation.map_smul, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide), smul_zero, sub_zero, Subalgebra.coe_algebraMap,
      Algebra.algebraMap_eq_smul_one])
  have hly : partialDeriv 1 l = algebraMap ℂ convergentSeries (-w 0) := Subtype.ext (by
    show MvPowerSeries.pderiv ℂ 1 (w 1 • MvPowerSeries.X 0 - w 0 • MvPowerSeries.X 1) = _
    rw [map_sub, Derivation.map_smul, Derivation.map_smul, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide), smul_zero, zero_sub, Subalgebra.coe_algebraMap,
      Algebra.algebraMap_eq_smul_one, neg_smul])
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem hP hx hg hgP (f := l) hv hspan (by
    convert hDv using 1
    rw [hlx, hly, map_neg, Algebra.smul_def, Algebra.smul_def]
    ring)
  have hPorigin : P ≤ origin := fun z hz => mem_origin_of_constantCoeff_eq_zero (by
    by_contra h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hz (isUnit_of_constantCoeff_ne_zero h)))
  have hlP : l ∈ P := by
    have hc0 : c = 0 := by
      have h := constantCoeff_eq_zero_of_mem_origin (hPorigin hc)
      simpa [hl, PlaneCurve.X, MvPowerSeries.algebraMap_apply] using h
    rwa [hc0, map_zero, sub_zero] at hc
  by_contra hne
  have hw0 : w 0 ≠ 0 := fun h0 => by
    have hw1 : w 1 ≠ 0 := fun h1 => by
      refine hform (sum_eq_zero fun i hi => ?_)
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [coeff_zero_eq_constantCoeff_apply, hf0]
        · rw [h1, Nat.sub_zero, zero_pow hm.ne', mul_zero]
      · rw [h0, zero_pow hipos.ne', mul_zero, zero_mul]
    rw [hl, h0, zero_smul, sub_zero, Algebra.smul_def] at hlP
    exact hne ((hP.mem_or_mem hlP).resolve_left fun hc => hP.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hc ((IsUnit.mk0 _ hw1).map (algebraMap ℂ convergentSeries))))
  let σ : ℂ →+* convergentSeries := algebraMap ℂ convergentSeries
  let π := Ideal.Quotient.mk P
  have hy : π (PlaneCurve.X 1) = π (σ (w 1 / w 0)) * π (PlaneCurve.X 0) := by
    rw [← map_mul, Ideal.Quotient.eq]
    have h := P.mul_mem_left (σ (-(w 0)⁻¹)) hlP
    convert h using 1
    rw [hl, Algebra.smul_def, Algebra.smul_def, mul_sub, ← mul_assoc, ← mul_assoc,
      show algebraMap ℂ convergentSeries = σ from rfl, ← map_mul, ← map_mul,
      show -(w 0)⁻¹ * w 1 = -(w 1 / w 0) by ring, show -(w 0)⁻¹ * w 0 = -1 by field_simp,
      map_neg, map_neg, map_one]
    ring
  have hpow : ∀ N, ∀ z ∈ origin ^ N, ∃ b, π z = π (PlaneCurve.X 0) ^ N * π b := by
    intro N z hz
    induction N generalizing z with
    | zero => exact ⟨z, by simp⟩
    | succ N ih =>
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) fun a b ⟨p, hp⟩ ⟨q, hq⟩ => ?_
      · obtain ⟨p, hp⟩ := ih a ha
        obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.1 hb
        refine ⟨p * (r + s * σ (w 1 / w 0)), ?_⟩
        simp only [map_mul, map_add, hp, hy]
        ring
      · exact ⟨p + q, by rw [map_add, map_add, hp, hq]; ring⟩
  let F : convergentSeries := ∑ i ∈ range (m + 1),
    σ (coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) f.1) *
      (PlaneCurve.X 0 ^ i * PlaneCurve.X 1 ^ (m - i))
  have hcoeF : ∀ d, coeff d F.1 = ∑ i ∈ range (m + 1),
      if d = Finsupp.single 0 i + Finsupp.single 1 (m - i) then coeff d f.1 else 0 := fun d => by
    rw [show F.1 = convergentSeries.val F from rfl, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    show coeff d (σ _ * (PlaneCurve.X 0 ^ i * PlaneCurve.X 1 ^ (m - i)) : convergentSeries).1 = _
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_X_pow, coe_X_pow,
      MvPowerSeries.monomial_mul_monomial, one_mul, Subalgebra.coe_algebraMap,
      MvPowerSeries.algebraMap_apply, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [mul_one, h]; rfl
    · rw [mul_zero]
  have hrest : f - F ∈ origin ^ (m + 1) := mem_origin_pow _ _ fun d hd => by
    rw [Subalgebra.coe_sub, map_sub, hcoeF, sub_eq_zero]
    by_cases hdm : d 0 + d 1 = m
    · rw [sum_eq_single (d 0)]
      · rw [if_pos (Finsupp.ext fun i => by fin_cases i <;> (simp; try omega))]
      · intro i _ hi
        rw [if_neg (fun h => hi (by simp [h]))]
      · intro h
        exact absurd (mem_range.2 (by omega)) h
    · rw [hlow d (by omega), sum_eq_zero fun i hi => if_neg fun h => hdm (by
        rw [mem_range] at hi; simp [h]; omega)]
  obtain ⟨b, hb⟩ := hpow (m + 1) _ hrest
  set S : ℂ := ∑ i ∈ range (m + 1), coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) f.1 *
    (w 1 / w 0) ^ (m - i)
  have hS : S ≠ 0 := fun hS => hform (by
    have he : ∀ i ∈ range (m + 1), coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) f.1 *
        w 0 ^ i * w 1 ^ (m - i) = w 0 ^ m *
          (coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) f.1 *
            (w 1 / w 0) ^ (m - i)) := fun i hi => by
      rw [mem_range] at hi
      conv_rhs => rw [show w 0 ^ m = w 0 ^ i * w 0 ^ (m - i) by rw [← pow_add]; congr 1; omega]
      rw [div_pow]
      field_simp
    rw [sum_congr rfl he, ← mul_sum, show ∑ i ∈ range (m + 1), _ = S from rfl, hS, mul_zero])
  have hF : π F = π (PlaneCurve.X 0) ^ m * π (σ S) := by
    simp only [F, S, map_sum, map_mul, map_pow, hy, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_pow, show m = i + (m - i) by rw [mem_range] at hi; omega, pow_add,
      Nat.add_sub_cancel_left]
    ring
  have hz : π (PlaneCurve.X 0 ^ m * (σ S + PlaneCurve.X 0 * b)) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem.2 hfP, ← sub_add_cancel f F, map_add, hb, hF]
    simp only [map_mul, map_add, map_pow]
    ring
  rcases hP.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 hz) with h | h
  · exact hne (hP.mem_of_pow_mem m h)
  · have := constantCoeff_eq_zero_of_mem_origin (hPorigin h)
    simp [σ, PlaneCurve.X, MvPowerSeries.algebraMap_apply, hS] at this

/-- **A reduced germ and a transverse derivative.**  A power of `(x, y)` lies in the ideal of a
squarefree series through the origin and its derivative in a direction outside its tangent
cone. -/
theorem exists_origin_pow_le_span_directional {f : convergentSeries}
    (hf0 : constantCoeff f.1 = 0) (hf : Squarefree f) (w : Fin 2 → ℂ) {m : ℕ}
    (hlow : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < m → coeff d f.1 = 0)
    (hform : ∑ i ∈ range (m + 1), coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) f.1 *
      w 0 ^ i * w 1 ^ (m - i) ≠ 0) :
    ∃ N, origin ^ N ≤ Ideal.span {f, w 0 • partialDeriv 0 f + w 1 • partialDeriv 1 f} := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_
    (Submodule.fg_span ((Set.finite_singleton _).insert _))
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P ⟨hJ, hP⟩ => origin_le_of_directional_mem hf0 hf w hlow hform hP
    (hJ (Ideal.subset_span (Set.mem_insert _ _)))
    (hJ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

end SkeinStructure.PlaneGerm
