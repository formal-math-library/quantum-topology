/-
Where a lattice is free, its determinants have no base point.
-/
import Canon.Lemmas.Algebra.MvPolynomialFactors
import Canon.Lemmas.StatementNotions.GenusOne.BaseLocus
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Canon.Lemmas.StatementNotions.GenusOne.LinearForms
import Mathlib.LinearAlgebra.Determinant

/-!
# Points where a lattice is free

* `StatementNotions.GenusOne.exists_form_of_mem_pow`: the value of a form at a point of the special
  fibre.
* `StatementNotions.GenusOne.notMem_baseLocus_of_free`: the determinants of a lattice have no common
  zero at a point of the special fibre where the lattice is free.
-/

open Module

namespace StatementNotions.GenusOne

variable {R K W ι κ : Type*} [CommRing R] [Field K] [Algebra R K] {x : ι → K} {i : ι}

section Forms

variable [IsLocalRing R] {k : Type*} [Field k] [Algebra k R] [Algebra k K] [IsScalarTower k R K]

/-- **Values of forms.** A form of degree `n` over the local ring is a form over the residue field
up to forms with coefficients in the maximal ideal, and both have the same value at a point of the
special fibre. -/
theorem exists_form_of_mem_pow
    (hk : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ IsLocalRing.maximalIdeal R)
    (hx : x i ≠ 0) (φ : chartRing R x i →ₐ[k] k)
    (hφ : ∀ r ∈ IsLocalRing.maximalIdeal R, φ (algebraMap R _ r) = 0) {v : ι → k} (hi : v i ≠ 0)
    (hv : ∀ (j : ι) (h : x j / x i ∈ chartRing R x i), φ ⟨_, h⟩ = v j / v i) {n : ℕ} {F : K}
    (hF : F ∈ Submodule.span R (Set.range x) ^ n) :
    ∃ f : MvPolynomial ι k, f.IsHomogeneous n ∧
      F - MvPolynomial.aeval x f ∈
        IsLocalRing.maximalIdeal R • Submodule.span R (Set.range x) ^ n ∧
      ∃ a : chartRing R x i, F = x i ^ n * a ∧ MvPolynomial.eval v f = v i ^ n * φ a := by
  -- the form as a value of a homogeneous polynomial
  have hspan : Submodule.span R (Set.range x) ^ n =
      (MvPolynomial.homogeneousSubmodule ι R n).map (MvPolynomial.aeval x).toLinearMap := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
    congr 3
    funext j
    simp
  obtain ⟨p, hp, rfl⟩ := hspan ▸ hF
  have hp' : p.IsHomogeneous n := hp
  -- the residue map
  let σ : R →+* k := φ.toRingHom.comp (algebraMap R (chartRing R x i))
  have hσ : ∀ r, r - algebraMap k R (σ r) ∈ IsLocalRing.maximalIdeal R := by
    intro r
    obtain ⟨c, hc⟩ := hk r
    have h1 := hφ _ hc
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply k R (chartRing R x i)] at h1
    have h2 : φ (algebraMap k (chartRing R x i) c) = c := φ.commutes c
    rw [h2] at h1
    have h3 : σ r = c := sub_eq_zero.mp h1
    rwa [h3]
  have hmem : ∀ j, x j / x i ∈ chartRing R x i := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  let y : ι → chartRing R x i := fun j => ⟨x j / x i, hmem j⟩
  refine ⟨MvPolynomial.map σ p, hp'.map σ, ?_, MvPolynomial.aeval y p, ?_, ?_⟩
  · let r := p - MvPolynomial.map (algebraMap k R) (MvPolynomial.map σ p)
    have hr : r.IsHomogeneous n := hp'.sub ((hp'.map _).map _)
    have h1 : MvPolynomial.aeval x p - MvPolynomial.aeval x (MvPolynomial.map σ p) =
        MvPolynomial.aeval x r := by
      simp [r, MvPolynomial.aeval_map_algebraMap]
    have h2 : MvPolynomial.aeval x r ∈
        IsLocalRing.maximalIdeal R • Submodule.span R (Set.range x) ^ n := by
      rw [r.as_sum, map_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have h3 : MvPolynomial.aeval x (MvPolynomial.monomial d (r.coeff d)) =
          r.coeff d • MvPolynomial.aeval x (MvPolynomial.monomial d (1 : R)) := by
        rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h3]
      refine Submodule.smul_mem_smul ?_ (hspan ▸ ⟨MvPolynomial.monomial d 1,
        MvPolynomial.isHomogeneous_monomial _ ?_, rfl⟩)
      · simpa [r, MvPolynomial.coeff_map] using hσ (p.coeff d)
      · rw [Finsupp.degree_eq_weight_one]
        exact hr (MvPolynomial.mem_support_iff.1 hd)
    exact h1 ▸ h2
  · have h1 : x = x i • fun j => (y j : K) := by
      funext j
      change x j = x i * (x j / x i)
      field_simp
    have h2 := MvPolynomial.eval_smul_of_isHomogeneous (hp'.map (algebraMap R K)) (x i)
      (fun j => (y j : K))
    rw [← h1, MvPolynomial.eval_map, MvPolynomial.eval_map] at h2
    refine h2.trans (congrArg _ ?_)
    exact (MvPolynomial.comp_aeval_apply (φ := (chartRing R x i).val) y p).symm
  · have h1 : v = v i • fun j => φ (y j) := by
      funext j
      change v j = v i * φ ⟨x j / x i, hmem j⟩
      rw [hv]
      field_simp
    have h2 := MvPolynomial.eval_smul_of_isHomogeneous (hp'.map σ) (v i) (fun j => φ (y j))
    rw [← h1, MvPolynomial.eval_map σ (fun j => φ (y j))] at h2
    refine h2.trans (congrArg _ ?_)
    exact (MvPolynomial.eval₂_comp_left φ.toRingHom (algebraMap R _) y p).symm

end Forms

section Lattices

variable [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W] [Fintype κ]
  [DecidableEq κ] (b : Basis κ K W) {N : Submodule R W}

/-- **Determinants where a lattice is free.** If a multiple by `a` of a finite lattice lies in the
span of `e` over a chart, then for some `n` the form `x i ^ n * a ^ card κ` is the product of the
determinant of `e` and a multiplier of all determinants into the forms. -/
theorem exists_mul_det_mem_pow (hN : N.FG) (hx : x i ≠ 0) {e : κ → W} {a : chartRing R x i}
    (h : ∀ w ∈ N, a • w ∈ Submodule.span (chartRing R x i) (Set.range e)) :
    ∃ n : ℕ, ∀ v : κ → W, (∀ j, v j ∈ N) → ∃ F ∈ Submodule.span R (Set.range x) ^ n,
      x i ^ n * (a : K) ^ Fintype.card κ * b.det v = F * b.det e := by
  -- one degree for all coefficients
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ w ∈ N, ∃ C : κ → K,
      (∀ l, x i ^ n * C l ∈ Submodule.span R (Set.range x) ^ n) ∧
        (a : K) • w = ∑ l, C l • e l := by
    obtain ⟨S, rfl⟩ := hN
    have h1 : ∀ s : S, ∃ n : ℕ, ∀ m ≥ n, ∃ C : κ → K,
        (∀ l, x i ^ m * C l ∈ Submodule.span R (Set.range x) ^ m) ∧
          (a : K) • (s : W) = ∑ l, C l • e l := by
      intro s
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (h s (Submodule.subset_span s.2))
      choose n hn using fun l => exists_pow_mul_mem_pow hx (c l).2
      refine ⟨∑ l, n l, fun m hm => ⟨fun l => c l, fun l => ?_, hc.symm⟩⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le'
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hm)
      rw [pow_add, pow_add, mul_assoc]
      exact Submodule.mul_mem_mul
        (Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self i)) j) (hn l)
    choose n hn using h1
    refine ⟨∑ s, n s, fun w hw => ?_⟩
    induction hw using Submodule.span_induction with
    | mem w hw =>
      exact hn ⟨w, hw⟩ _ (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _))
    | zero => exact ⟨0, by simp, by simp⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨C, hC, hC'⟩ := hw
      obtain ⟨D, hD, hD'⟩ := hw'
      refine ⟨C + D, fun l => ?_, ?_⟩
      · rw [Pi.add_apply, mul_add]
        exact Submodule.add_mem _ (hC l) (hD l)
      · simp only [smul_add, hC', hD', Pi.add_apply, add_smul, Finset.sum_add_distrib]
    | smul r w _ hw =>
      obtain ⟨C, hC, hC'⟩ := hw
      refine ⟨r • C, fun l => ?_, ?_⟩
      · rw [Pi.smul_apply, mul_smul_comm]
        exact Submodule.smul_mem _ _ (hC l)
      · rw [smul_comm, hC', Finset.smul_sum]
        simp
  refine ⟨n * Fintype.card κ, fun v hv => ?_⟩
  choose C hC hC' using fun j => hn _ (hv j)
  refine ⟨x i ^ (n * Fintype.card κ) * (Matrix.of C).det, ?_, ?_⟩
  · rw [pow_mul (x i), ← Matrix.det_smul, Matrix.det_apply, pow_mul]
    refine Submodule.sum_mem _ fun σ _ => ?_
    have h1 : ∀ s : Finset κ, ∏ j ∈ s, (x i ^ n • Matrix.of C) (σ j) j ∈
        (Submodule.span R (Set.range x) ^ n) ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact Submodule.one_le.1 le_rfl
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
        exact Submodule.mul_mem_mul (hC (σ j) j) ih
    rw [Units.smul_def]
    exact zsmul_mem (h1 Finset.univ) _
  · have h1 : b.det (fun j => (a : K) • v j) = (a : K) ^ Fintype.card κ * b.det v := by
      rw [AlternatingMap.map_smul_univ]
      simp
    have h2 : b.det (fun j => (a : K) • v j) = (Matrix.of C).det * b.det e := by
      rw [Basis.det_apply, Basis.det_apply]
      have h3 : b.toMatrix (fun j => (a : K) • v j) = b.toMatrix e * (Matrix.of C).transpose := by
        ext l j
        rw [Basis.toMatrix_apply, hC', Matrix.mul_apply]
        simp [Basis.toMatrix_apply, mul_comm]
      rw [h3, Matrix.det_mul, Matrix.det_transpose, mul_comm]
    rw [mul_assoc, ← h1, h2, mul_assoc]

variable [IsLocalRing R] {k : Type*} [Field k] [Algebra k R] [Algebra k K] [IsScalarTower k R K]

/-- **The determinants of a lattice have no base point where the lattice is free.** The point `v`
of the special fibre is the value of `φ`, and every member of the finite lattice `N` has a multiple
in the span of the members `e` over the chart, by a function that is not zero there. -/
theorem notMem_baseLocus_of_free
    (hk : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ IsLocalRing.maximalIdeal R) (hN : N.FG)
    (hx : x i ≠ 0) (φ : chartRing R x i →ₐ[k] k)
    (hφ : ∀ r ∈ IsLocalRing.maximalIdeal R, φ (algebraMap R _ r) = 0) {v : ι → k} (hi : v i ≠ 0)
    (hv : ∀ (j : ι) (h : x j / x i ∈ chartRing R x i), φ ⟨_, h⟩ = v j / v i) (e : κ → W)
    (he : ∀ j, e j ∈ N) (h : ∀ w ∈ N, ∃ a : chartRing R x i, φ a ≠ 0 ∧
      a • w ∈ Submodule.span (chartRing R x i) (Set.range e)) (he' : b.det e ≠ 0) :
    v ∉ baseLocus R k x
      (Submodule.span R {d | ∃ v : κ → W, (∀ j, v j ∈ N) ∧ b.det v = d}) := by
  classical
  intro hmem
  -- one function for the whole lattice
  obtain ⟨a, ha, haN⟩ : ∃ a : chartRing R x i, φ a ≠ 0 ∧
      ∀ w ∈ N, a • w ∈ Submodule.span (chartRing R x i) (Set.range e) := by
    obtain ⟨S, hS⟩ := hN
    have h1 : ∀ s : S, ∃ a : chartRing R x i, φ a ≠ 0 ∧
        a • (s : W) ∈ Submodule.span (chartRing R x i) (Set.range e) := fun s =>
      h s (hS ▸ Submodule.subset_span s.2)
    choose a ha hae using h1
    refine ⟨∏ s, a s, ?_, fun w hw => ?_⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun s _ => ha s
    · rw [← hS] at hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨w, hw⟩ : S)), mul_smul]
        exact Submodule.smul_mem _ _ (hae ⟨w, hw⟩)
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add w w' _ _ hw hw' => rw [smul_add]; exact Submodule.add_mem _ hw hw'
      | smul r w _ hw =>
        rw [smul_comm]
        exact Submodule.smul_of_tower_mem _ r hw
  obtain ⟨n, hn⟩ := exists_mul_det_mem_pow b hN hx haN
  -- the form that does not vanish at the point
  set D := Submodule.span R {d | ∃ v : κ → W, (∀ j, v j ∈ N) ∧ b.det v = d} with hD
  have heD : b.det e ∈ D := Submodule.subset_span ⟨e, he, rfl⟩
  set F : K := x i ^ n * (a : K) ^ Fintype.card κ with hF
  have hmul : ∀ d ∈ D, F / b.det e * d ∈ Submodule.span R (Set.range x) ^ n := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨w, hw, rfl⟩ := hd
      obtain ⟨G, hG, hGw⟩ := hn w hw
      rw [div_mul_eq_mul_div, hF, hGw, mul_div_assoc, div_self he', mul_one]
      exact hG
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add d d' _ _ hd hd' => rw [mul_add]; exact Submodule.add_mem _ hd hd'
    | smul r d _ hd => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hd
  have hFe : F = F / b.det e * b.det e := (div_mul_cancel₀ _ he').symm
  have hFt : F ∈ traceForms R x D n := by
    rw [hFe]
    exact Submodule.mul_mem_mul (Submodule.mem_div_iff_forall_mul_mem.2 hmul) heD
  have hFn : F ∈ Submodule.span R (Set.range x) ^ n := by
    rw [hFe]
    exact hmul _ heD
  obtain ⟨f, hf, hfF, a', ha', hfv⟩ := exists_form_of_mem_pow hk hx φ hφ hi hv hFn
  have h1 : MvPolynomial.eval v f = 0 := by
    refine hmem n f hf ?_
    have h2 : MvPolynomial.aeval x f = F - (F - MvPolynomial.aeval x f) := by ring
    rw [h2]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hFt) (Submodule.mem_sup_right hfF)
  have h2 : a' = a ^ Fintype.card κ := by
    refine Subtype.ext (mul_left_cancel₀ (pow_ne_zero n hx) ?_)
    rw [← ha', hF, SubmonoidClass.coe_pow]
  rw [h1, h2, map_pow] at hfv
  exact mul_ne_zero (pow_ne_zero n hi) (pow_ne_zero _ ha) hfv.symm

end Lattices

end StatementNotions.GenusOne
