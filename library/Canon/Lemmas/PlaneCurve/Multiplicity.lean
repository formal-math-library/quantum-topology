/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.Directional
import Canon.PlaneCurve.NestedHilbert
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Nested pairs and the multiplicity of a germ

A germ `f` of order `n` meets a line `ℓ = 0` outside its tangent cone with multiplicity at most
`n`: the monomials `1, y, …, y^(n-1)` span `ℂ{x, y}/(f, ℓ)`.  Hence a pair `(I, J)` of ideals of
the local ring with `𝔪 I ≤ J` and colengths `l`, `l + m` has `m ≤ n`.

## Main results

* `PlaneCurve.exists_mem_origin_span_sup_pow`: the transverse line.
* `PlaneCurve.nestedPairs_le_order`: the bound on `m`.
* `PlaneCurve.nestedPairs_eq_empty_of_order_lt`: the nested pairs are empty beyond the order.
-/

open MvPowerSeries Finset
open SkeinStructure.PlaneGerm (mem_origin_pow coe_X_pow)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace PlaneCurve

/-- The ideal `(x, y)` of `ℂ{x, y}` lies in the Jacobson radical. -/
theorem origin_le_jacobson : origin ≤ Ideal.jacobson ⊥ := fun x hx => by
  rw [Ideal.mem_jacobson_bot]
  intro y
  refine isUnit_of_constantCoeff_ne_zero ?_
  simp [constantCoeff_eq_zero_of_mem_origin hx]

/-- A series of order `n` is a form of degree `n` modulo `(x, y)^(n+1)`, and the form has a
non-zero coefficient. -/
theorem exists_form_sub_mem {f : convergentSeries} {n : ℕ}
    (hn : (f : MvPowerSeries (Fin 2) ℂ).order = n) :
    ∃ c : ℕ → ℂ, (∃ i ≤ n, c i ≠ 0) ∧
      f - ∑ i ∈ range (n + 1), algebraMap ℂ convergentSeries (c i) * (X 0 ^ i * X 1 ^ (n - i)) ∈
        origin ^ (n + 1) := by
  classical
  rw [MvPowerSeries.order_eq_nat] at hn
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hn
  obtain ⟨⟨e, he, hen⟩, hlow⟩ := hn
  let c : ℕ → ℂ := fun i => coeff (Finsupp.single 0 i + Finsupp.single 1 (n - i)) f.1
  refine ⟨c, ⟨e 0, by omega, ?_⟩, mem_origin_pow _ _ fun d hd => ?_⟩
  · show coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (n - e 0)) f.1 ≠ 0
    rwa [show Finsupp.single 0 (e 0) + Finsupp.single 1 (n - e 0) = e from
      Finsupp.ext fun i => by fin_cases i <;> simp; omega]
  · rw [Subalgebra.coe_sub, map_sub, sub_eq_zero, AddSubmonoidClass.coe_finsetSum, map_sum]
    have hterm : ∀ i, coeff d (algebraMap ℂ convergentSeries (c i) *
        (X 0 ^ i * X 1 ^ (n - i)) : convergentSeries).1 =
          if d = Finsupp.single 0 i + Finsupp.single 1 (n - i) then coeff d f.1 else 0 := fun i => by
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_X_pow, coe_X_pow,
        MvPowerSeries.monomial_mul_monomial, one_mul, Subalgebra.coe_algebraMap,
        MvPowerSeries.algebraMap_apply, coeff_C_mul, coeff_monomial]
      split_ifs with h
      · rw [mul_one, h]; rfl
      · rw [mul_zero]
    simp only [hterm]
    by_cases hdm : d 0 + d 1 = n
    · rw [sum_eq_single (d 0)]
      · rw [if_pos (Finsupp.ext fun i => by fin_cases i <;> (simp; try omega))]
      · intro i _ hi
        rw [if_neg (fun h => hi (by simp [h]))]
      · intro h
        exact absurd (mem_range.2 (by omega)) h
    · rw [hlow d (by omega), sum_eq_zero fun i hi => if_neg fun h => hdm (by
        rw [mem_range] at hi; simp [h]; omega)]

/-- For a series of order `n` there is a line `ℓ = 0` through the origin such that `1, y, …,
y^(n-1)` span `ℂ{x, y}` modulo `(f, ℓ)`. -/
theorem exists_mem_origin_span_sup_pow {f : convergentSeries} {n : ℕ}
    (hn : (f : MvPowerSeries (Fin 2) ℂ).order = n) :
    ∃ ℓ ∈ origin, ⊤ ≤ Submodule.span ℂ (Set.range fun j : Fin n => X 1 ^ (j : ℕ)) ⊔
      (Ideal.span {f, ℓ}).restrictScalars ℂ := by
  obtain ⟨c, ⟨i₀, hi₀, hc⟩, hf⟩ := exists_form_sub_mem hn
  set p : Polynomial ℂ := ∑ i ∈ range (n + 1), Polynomial.monomial i (c i) with hp
  obtain ⟨s, hs⟩ : ∃ s, p.eval s ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : p = 0 := Polynomial.funext fun s => by simp [h s]
    have := congrArg (fun q => q.coeff i₀) h0
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Polynomial.coeff_zero, mem_range, Nat.lt_succ_iff, if_pos hi₀] at this
    exact hc this
  set σ := algebraMap ℂ convergentSeries with hσ
  have hx : (X 0 : convergentSeries) ∈ origin := Ideal.subset_span (by simp)
  have hy : (X 1 : convergentSeries) ∈ origin := Ideal.subset_span (by simp)
  set ℓ := X 0 - σ s * X 1 with hℓ
  have hℓm : ℓ ∈ origin := sub_mem hx (Ideal.mul_mem_left _ _ hy)
  refine ⟨ℓ, hℓm, ?_⟩
  set K := Ideal.span {f, ℓ} with hK
  have hℓK : ℓ ∈ K := Ideal.subset_span (by simp)
  have hfK : f ∈ K := Ideal.subset_span (by simp)
  set π := Ideal.Quotient.mk K with hπ
  have hπx : π (X 0) = π (σ s) * π (X 1) := by
    rw [← map_mul]
    exact Ideal.Quotient.eq.2 hℓK
  -- powers of `(x, y)` are powers of `y` modulo `ℓ`
  have horig : ∀ k : ℕ, origin ^ k ≤ K ⊔ Ideal.span {X 1 ^ k} := fun k => by
    have h : (origin ^ k).map π ≤ (Ideal.span {X 1 ^ k}).map π := by
      rw [Ideal.map_pow, Ideal.map_span, Ideal.map_span, Set.image_singleton, map_pow,
        ← Ideal.span_singleton_pow]
      refine Ideal.pow_right_mono (Ideal.span_le.2 ?_) _
      rw [Set.image_pair]
      rintro z (rfl | rfl)
      · exact Ideal.mem_span_singleton.2 ⟨π (σ s), by rw [hπx, mul_comm]⟩
      · exact Ideal.subset_span rfl
    have h' := Ideal.map_le_iff_le_comap.1 h
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm] at h'
  -- `f` is a unit multiple of `y^n` modulo `ℓ` and the higher terms
  have hyn : X 1 ^ n ∈ K ⊔ origin ^ (n + 1) := by
    have e : (∑ i ∈ range (n + 1), σ (c i) * (X 0 ^ i * X 1 ^ (n - i))) - σ (p.eval s) * X 1 ^ n
        ∈ K := by
      rw [← Ideal.Quotient.eq]
      show π _ = π _
      rw [hp, Polynomial.eval_finsetSum, map_sum, map_sum, sum_mul, map_sum]
      refine sum_congr rfl fun i hi => ?_
      simp only [Polynomial.eval_monomial, map_mul, map_pow, hπx]
      rw [mul_pow, mul_assoc (π (σ s) ^ i), ← pow_add,
        Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))]
      ring
    have h1 : σ (p.eval s) * X 1 ^ n ∈ K ⊔ origin ^ (n + 1) := by
      have : σ (p.eval s) * X 1 ^ n =
          (f - ((∑ i ∈ range (n + 1), σ (c i) * (X 0 ^ i * X 1 ^ (n - i))) -
            σ (p.eval s) * X 1 ^ n)) -
          (f - ∑ i ∈ range (n + 1), σ (c i) * (X 0 ^ i * X 1 ^ (n - i))) := by ring
      rw [this]
      exact sub_mem (Ideal.mem_sup_left (sub_mem hfK e)) (Ideal.mem_sup_right hf)
    exact (Ideal.unit_mul_mem_iff_mem _ ((IsUnit.mk0 _ hs).map σ)).1 h1
  have hnak : origin ^ n ≤ K := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (Ideal.FG.pow (Submodule.fg_span (Set.toFinite _) : origin.FG)) origin_le_jacobson ?_
    rw [smul_eq_mul, ← pow_succ']
    exact (horig n).trans (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 hyn))
  set V := Submodule.span ℂ (Set.range fun j : Fin n => (X 1 : convergentSeries) ^ (j : ℕ)) with hV
  have step : ∀ k ≤ n, ∀ g : convergentSeries, ∃ v ∈ V, g - v ∈ K ⊔ origin ^ k := by
    intro k
    induction k with
    | zero => exact fun _ g => ⟨0, zero_mem _, by simp [Ideal.one_eq_top]⟩
    | succ k ih =>
      intro hk g
      obtain ⟨v, hv, hg⟩ := ih (by omega) g
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (sup_le le_sup_left (horig k) hg)
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hw
      obtain ⟨b₀, b₁, hb⟩ := exists_eq_algebraMap_add b
      refine ⟨v + constantCoeff b.1 • X 1 ^ k, V.add_mem hv
        (V.smul_mem _ (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)), ?_⟩
      have : g - (v + constantCoeff b.1 • X 1 ^ k) = u + (X 0 * b₀ + X 1 * b₁) * X 1 ^ k := by
        rw [sub_add_eq_sub_sub, ← huw, Algebra.smul_def]
        have hb' : b - algebraMap ℂ convergentSeries (constantCoeff b.1) = X 0 * b₀ + X 1 * b₁ :=
          sub_eq_of_eq_add' hb
        rw [← hb']
        ring
      rw [this]
      refine Submodule.add_mem_sup hu ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_pair.2 ⟨b₀, b₁, by ring⟩) (Ideal.pow_mem_pow hy k)
  intro g _
  obtain ⟨v, hv, hg⟩ := step n le_rfl g
  exact Submodule.mem_sup.2 ⟨v, hv, g - v, sup_le le_rfl hnak hg, add_sub_cancel v g⟩

/-- In a nested pair of colengths `l` and `l + m` on a germ of order `n`, `m ≤ n`. -/
theorem nestedPairs_le_order {f : convergentSeries} {l m n : ℕ}
    (hn : (f : MvPowerSeries (Fin 2) ℂ).order = n)
    {p : Ideal (LocalRing f) × Ideal (LocalRing f)} (hp : p ∈ nestedPairs f l m) : m ≤ n := by
  obtain ⟨ℓ, hℓ, hspan⟩ := exists_mem_origin_span_sup_pow hn
  obtain ⟨-, hmul, hI, hJ⟩ := hp
  set q := Ideal.Quotient.mk (Ideal.span {f}) with hq
  have : Module.Finite ℂ (LocalRing f ⧸ p.1) :=
    Module.rank_lt_aleph0_iff.1 (hI ▸ Cardinal.natCast_lt_aleph0)
  set A : LocalRing f →ₗ[ℂ] LocalRing f ⧸ p.2 := (Ideal.Quotient.mkₐ ℂ p.2).toLinearMap with hA
  set T : LocalRing f →ₗ[ℂ] LocalRing f ⧸ p.2 := A.comp (LinearMap.mulLeft ℂ (q ℓ)) with hT
  have hker : p.1.restrictScalars ℂ ≤ LinearMap.ker T := fun r hr => by
    show Ideal.Quotient.mk p.2 (q ℓ * r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hmul (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hℓ) hr))
  set Q : convergentSeries →ₗ[ℂ] LocalRing f ⧸ p.2 :=
    A.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})).toLinearMap with hQ
  set W := Fintype.linearCombination ℂ fun j : Fin n => Q (X 1 ^ (j : ℕ))
  have hsurj : Function.Surjective ((((p.1.restrictScalars ℂ).liftQ T hker).comp
      (Submodule.Quotient.restrictScalarsEquiv ℂ p.1).symm.toLinearMap).coprod W) := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨v, hv, k, hk, hvk⟩ := Submodule.mem_sup.1 (hspan (Submodule.mem_top (x := g)))
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hk
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    refine ⟨(Ideal.Quotient.mk p.1 (q b), c), ?_⟩
    have hW : W c = Q v := by
      rw [← hc, map_sum, Fintype.linearCombination_apply]
      exact sum_congr rfl fun j _ => (map_smul Q _ _).symm
    rw [LinearMap.coprod_apply, hW]
    show Ideal.Quotient.mk p.2 (q ℓ * q b) + Ideal.Quotient.mk p.2 (q v) = _
    rw [← map_add, ← hvk]
    refine congrArg _ ?_
    have hf : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    show _ = q (v + (a * f + b * ℓ))
    rw [map_add, map_add, map_mul, map_mul, hf]
    ring
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_eq_of_rank_eq hI, Module.finrank_eq_of_rank_eq hJ] at h
  omega

/-- The nested pairs are empty when `m` exceeds the order of the germ. -/
theorem nestedPairs_eq_empty_of_order_lt {f : convergentSeries} {l m : ℕ}
    (h : (f : MvPowerSeries (Fin 2) ℂ).order < m) : nestedPairs f l m = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne_top
  rw [← hn] at h
  exact absurd (nestedPairs_le_order hn.symm hp) (not_le.2 (by exact_mod_cast h))

end PlaneCurve

end
