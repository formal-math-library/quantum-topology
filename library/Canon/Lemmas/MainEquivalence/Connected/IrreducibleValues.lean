/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian

/-!
# Irreducible members of a family of polynomials

Let `G` be a monic irreducible polynomial in `y` over `k[v][t]` whose value at `t = 0` does not
depend on the parameters `v` and has simple roots. Over the power series in `t` it is a product of
linear factors. A factor of a member of the family is a product of some of them, and its
coefficients are polynomials of bounded degree. These are closed conditions on `v`, so some member
of the family is irreducible. It follows that a polynomial over an affine space stays irreducible on
a curve through two given points.

## Main results

* `MainEquivalence.exists_irreducible_map_eval`: irreducible members of a family;
* `MainEquivalence.exists_irreducible_curve`: **a curve through two points.**
-/

open Polynomial
open scoped PowerSeries

namespace MainEquivalence

/-- Exchanging the variables exchanges the coefficients. -/
theorem coeff_coeff_swap {R : Type*} [CommRing R] (p : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add, coeff_add]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, coeff_add, coeff_add, hf, hg, coeff_add, coeff_add]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

/-- The degree in the inner variable. -/
theorem natDegree_swap_le_iff {R : Type*} [CommRing R] {p : R[X][X]} {d : ℕ} :
    (Bivariate.swap p).natDegree ≤ d ↔ ∀ i, (p.coeff i).natDegree ≤ d := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  refine ⟨fun h i j hj => by rw [← coeff_coeff_swap, h j hj, coeff_zero], fun h j hj => ?_⟩
  ext i
  rw [coeff_coeff_swap, h i j hj, coeff_zero]

/-- The coefficients of a divisor have bounded degree. -/
theorem natDegree_coeff_le_of_dvd {R : Type*} [CommRing R] [IsDomain R] {p q : R[X][X]} {d : ℕ}
    (hq : q ≠ 0) (h : p ∣ q) (hd : ∀ i, (q.coeff i).natDegree ≤ d) (i : ℕ) :
    (p.coeff i).natDegree ≤ d := by
  obtain ⟨r, rfl⟩ := h
  have hq' : Bivariate.swap p * Bivariate.swap r ≠ 0 := by
    rw [← map_mul]
    exact (EmbeddingLike.map_ne_zero_iff (f := Bivariate.swap (R := R))).2 hq
  have h₁ : (Bivariate.swap p).natDegree ≤ (Bivariate.swap p * Bivariate.swap r).natDegree := by
    rw [natDegree_mul (left_ne_zero_of_mul hq') (right_ne_zero_of_mul hq')]
    exact Nat.le_add_right _ _
  rw [← map_mul] at h₁
  exact natDegree_swap_le_iff.1 (h₁.trans (natDegree_swap_le_iff.2 hd)) i

/-- A polynomial is divisible by the linear factors of different roots. -/
theorem prod_X_sub_C_dvd {R ι : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : p ≠ 0)
    {s : Finset ι} {φ : ι → R} (hφ : Set.InjOn φ s) (h : ∀ a ∈ s, p.IsRoot (φ a)) :
    ∏ a ∈ s, (X - C (φ a)) ∣ p := by
  have h₁ : (s.val.map φ).Nodup := s.nodup.map_on fun a ha b hb => hφ ha hb
  have h₂ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp (s.val.map φ)).2
    ((Multiset.le_iff_subset h₁).2 fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      exact (mem_roots hp).2 (h a ha))
  rwa [Multiset.map_map] at h₂

/-- **Hensel's lemma for power series**: simple roots of the constant terms lift. -/
theorem exists_isRoot_of_constantCoeff {R : Type*} [CommRing R] {p : R⟦X⟧[X]} (hp : p.Monic) {a : R}
    (ha : (p.map PowerSeries.constantCoeff).IsRoot a)
    (ha' : IsUnit ((p.map PowerSeries.constantCoeff).derivative.eval a)) :
    ∃ φ, p.IsRoot φ ∧ PowerSeries.constantCoeff φ = a := by
  have h (q : R⟦X⟧[X]) : PowerSeries.constantCoeff (q.eval (PowerSeries.C a)) =
      (q.map PowerSeries.constantCoeff).eval a := by
    rw [← eval_map_apply, PowerSeries.constantCoeff_C]
  obtain ⟨φ, hφ, hφ'⟩ := HenselianRing.is_henselian (I := .span {PowerSeries.X}) p hp
    (PowerSeries.C a) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, h]
      exact ha) (by
      refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 ?_)
      rwa [h, ← derivative_map])
  refine ⟨φ, hφ, ?_⟩
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at hφ'
  simpa using hφ'

/-- A polynomial whose value at `0` has constant simple roots is a product of linear factors over
the power series. -/
theorem exists_map_eq_prod_X_sub_C {R k : Type*} [CommRing R] [IsDomain R] [Field k] [Algebra k R]
    {G : R[X][X]} (hG : G.Monic) {s : Finset k}
    (hs : G.map (evalRingHom 0) = ∏ a ∈ s, (X - C (algebraMap k R a))) :
    ∃ φ : k → R⟦X⟧, (∀ a ∈ s, PowerSeries.constantCoeff (φ a) = algebraMap k R a) ∧
      G.map coeToPowerSeries.ringHom = ∏ a ∈ s, (X - C (φ a)) := by
  have h₁ : (G.map coeToPowerSeries.ringHom).map PowerSeries.constantCoeff =
      ∏ a ∈ s, (X - C (algebraMap k R a)) := by
    rw [← hs, map_map]
    congr 1
    ext <;> simp
  have h₂ (a) (ha : a ∈ s) := exists_isRoot_of_constantCoeff
    (hG.map coeToPowerSeries.ringHom) (a := algebraMap k R a) (by
      rw [h₁, IsRoot, eval_prod]
      exact Finset.prod_eq_zero ha (by simp)) (by
      classical
      rw [h₁, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single_of_mem a ha]
      · rw [derivative_X_sub_C, mul_one, eval_prod]
        refine IsUnit.prod_iff.2 fun b hb => ?_
        rw [eval_sub, eval_X, eval_C, ← map_sub]
        exact (sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm).isUnit.map _
      · intro b hb hab
        rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hab.symm, ha⟩) (by simp),
          zero_mul])
  choose! φ hφ hφ' using h₂
  refine ⟨φ, hφ', (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (hG.map _)
    (prod_X_sub_C_dvd (hG.map _).ne_zero (fun a ha b hb hab => ?_) hφ) ?_)⟩
  · have := congrArg PowerSeries.constantCoeff hab
    rw [hφ' a ha, hφ' b hb] at this
    exact (algebraMap k R).injective this
  · rw [natDegree_finsetProd_X_sub_C_eq_card, hG.natDegree_map,
      ← hG.natDegree_map (evalRingHom 0), hs, natDegree_finsetProd_X_sub_C_eq_card]

/-- A factor over the power series that does not come from the polynomials has a coefficient of
large degree. -/
theorem exists_coeff_ne_zero {R ι : Type*} [CommRing R] [IsDomain R] {G : R[X][X]} (hG : G.Monic)
    (hG' : Irreducible G) {s O : Finset ι} {φ : ι → R⟦X⟧}
    (hφ : G.map coeToPowerSeries.ringHom = ∏ a ∈ s, (X - C (φ a))) (hO : O ⊆ s) (hO' : O.Nonempty)
    (hs : O ≠ s) (d : ℕ) :
    ∃ i r, d < r ∧ PowerSeries.coeff r ((∏ a ∈ O, (X - C (φ a))).coeff i) ≠ 0 := by
  by_contra! h
  have h₁ : ∏ a ∈ O, (X - C (φ a)) ∈ lifts (coeToPowerSeries.ringHom (R := R)) := by
    refine (lifts_iff_coeff_lifts _).2 fun i =>
      ⟨PowerSeries.trunc (d + 1) ((∏ a ∈ O, (X - C (φ a))).coeff i), ?_⟩
    ext r
    rw [coeToPowerSeries.ringHom_apply, coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hr
    · rfl
    · exact (h i r (by lia)).symm
  obtain ⟨Q, hQ, hQ', hQ₁⟩ := lifts_and_natDegree_eq_and_monic h₁ (monic_prod_X_sub_C _ _)
  rw [natDegree_finsetProd_X_sub_C_eq_card] at hQ'
  have hd : G.natDegree = s.card := by
    rw [← hG.natDegree_map coeToPowerSeries.ringHom, hφ, natDegree_finsetProd_X_sub_C_eq_card]
  obtain ⟨r, hr⟩ : Q ∣ G := by
    rw [← map_dvd_map coeToPowerSeries.ringHom (coe_injective R) hQ₁, hQ, hφ]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hO
  have hr' : r.Monic := hQ₁.of_mul_monic_left (hr ▸ hG)
  have h₂ := hQ₁.natDegree_mul hr'
  rw [← hr, hd, hQ'] at h₂
  rcases ((hG.irreducible_iff_natDegree).1 hG').2 Q r hQ₁ hr' hr.symm with h₃ | h₃
  · exact hO'.card_pos.ne' (hQ'.symm.trans h₃)
  · exact hs (Finset.eq_of_subset_of_card_le hO (by lia))

/-- **Irreducible members of a family.** The value at `t = 0` does not depend on the parameters. -/
theorem exists_irreducible_map_eval {σ k : Type*} [Field k] [Infinite k]
    {G : (MvPolynomial σ k)[X][X]} (hG : G.Monic) (hG' : Irreducible G) {s : Finset k}
    (hs : G.map (evalRingHom 0) = ∏ a ∈ s, (X - C (MvPolynomial.C a))) {c : MvPolynomial σ k}
    (hc : c ≠ 0) :
    ∃ v : σ → k, c.eval v ≠ 0 ∧ Irreducible (G.map (mapRingHom (MvPolynomial.eval v))) := by
  classical
  obtain ⟨φ, hφ, hφ'⟩ := exists_map_eq_prod_X_sub_C hG hs
  have hd : G.natDegree = s.card := by
    rw [← hG.natDegree_map coeToPowerSeries.ringHom, hφ', natDegree_finsetProd_X_sub_C_eq_card]
  obtain ⟨d, hd'⟩ : ∃ d, ∀ i, (G.coeff i).natDegree ≤ d :=
    ⟨_, natDegree_swap_le_iff.1 le_rfl⟩
  have h₁ (O : Finset k) : ∃ e : MvPolynomial σ k, e ≠ 0 ∧ (O ⊆ s → O.Nonempty → O ≠ s →
      ∃ i r, d < r ∧ PowerSeries.coeff r ((∏ a ∈ O, (X - C (φ a))).coeff i) = e) := by
    by_cases h : O ⊆ s ∧ O.Nonempty ∧ O ≠ s
    · obtain ⟨i, r, hr, hr'⟩ := exists_coeff_ne_zero hG hG' hφ' h.1 h.2.1 h.2.2 d
      exact ⟨_, hr', fun _ _ _ => ⟨i, r, hr, rfl⟩⟩
    · exact ⟨1, one_ne_zero, fun h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim⟩
  choose e he he' using h₁
  obtain ⟨v, hv⟩ : ∃ v, (c * ∏ O ∈ s.powerset, e O).eval v ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun O _ => he O)
      (MvPolynomial.funext fun v => (h v).trans (map_zero _).symm)
  rw [map_mul, map_prod] at hv
  refine ⟨v, left_ne_zero_of_mul hv, ?_⟩
  have hv' := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hv)
  set ψ : k → k⟦X⟧ := fun a => PowerSeries.map (MvPolynomial.eval v) (φ a) with hψ
  have hψ' (O : Finset k) : (∏ a ∈ O, (X - C (φ a))).map (PowerSeries.map (MvPolynomial.eval v)) =
      ∏ a ∈ O, (X - C (ψ a)) := by
    simp [Polynomial.map_prod, hψ]
  have h₂ : (G.map (mapRingHom (MvPolynomial.eval v))).map coeToPowerSeries.ringHom =
      ∏ a ∈ s, (X - C (ψ a)) := by
    rw [← hψ', ← hφ', map_map, map_map]
    congr 1
    ext <;> simp
  have h₃ : Set.InjOn ψ s := by
    have h (a) (ha : a ∈ s) : PowerSeries.constantCoeff (ψ a) = a := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ a ha]
      exact MvPolynomial.eval_C a
    exact fun a ha b hb hab => by rw [← h a ha, hab, h b hb]
  have h₄ {A : k[X][X]} (hA : A ∣ G.map (mapRingHom (MvPolynomial.eval v))) {O : Finset k}
      (hO : O ⊆ s) (h : A.map coeToPowerSeries.ringHom = ∏ a ∈ O, (X - C (ψ a)))
      (h' : O.Nonempty) : O = s := by
    by_contra h₄
    obtain ⟨i, r, hr, hr'⟩ := he' O hO h' h₄
    refine hv' O (Finset.mem_powerset.2 hO) ?_
    rw [← hr', ← PowerSeries.coeff_map, ← coeff_map, hψ', ← h, coeff_map,
      coeToPowerSeries.ringHom_apply, coeff_coe]
    refine coeff_eq_zero_of_natDegree_lt ((natDegree_coeff_le_of_dvd (hG.map _).ne_zero hA
      (fun j => ?_) i).trans_lt hr)
    rw [coeff_map]
    exact natDegree_map_le.trans (hd' j)
  set O : k[X][X] → Finset k := fun A =>
    s.filter fun a => (A.map coeToPowerSeries.ringHom).IsRoot (ψ a) with hO
  have h₅ {A : k[X][X]} (hA : A.Monic) :
      ∏ a ∈ O A, (X - C (ψ a)) ∣ A.map coeToPowerSeries.ringHom :=
    prod_X_sub_C_dvd (hA.map _).ne_zero (h₃.mono (Finset.filter_subset _ _)) fun a ha =>
      (Finset.mem_filter.1 ha).2
  have h₆ {A : k[X][X]} (hA : A.Monic) : (O A).card ≤ A.natDegree := by
    rw [← hA.natDegree_map coeToPowerSeries.ringHom,
      ← natDegree_finsetProd_X_sub_C_eq_card (O A) ψ]
    exact natDegree_le_of_dvd (h₅ hA) (hA.map _).ne_zero
  refine ((hG.map _).irreducible_iff_natDegree).2 ⟨fun h => ?_, fun A B hA hB hAB => ?_⟩
  · refine ((hG.irreducible_iff_natDegree).1 hG').1 ((Monic.natDegree_eq_zero hG).1 ?_)
    rw [← hG.natDegree_map (mapRingHom (MvPolynomial.eval v)), h, natDegree_one]
  have h₇ : s ⊆ O A ∪ O B := fun a ha => by
    have h : ((A * B).map coeToPowerSeries.ringHom).IsRoot (ψ a) := by
      rw [hAB, h₂, IsRoot, eval_prod]
      exact Finset.prod_eq_zero ha (by simp)
    rw [Polynomial.map_mul, root_mul] at h
    simpa [hO, ha] using h
  have h₇ := (Finset.card_le_card h₇).trans (Finset.card_union_le _ _)
  have h₈ : A.natDegree + B.natDegree = s.card := by
    rw [← hA.natDegree_mul hB, hAB, hG.natDegree_map, hd]
  have hA' := h₆ hA
  have hB' := h₆ hB
  have h₉ := eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C ψ (O A)) (hA.map _) (h₅ hA) (by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hA.natDegree_map]
    lia)
  rcases (O A).eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty] at h₇
    exact .inl (by lia)
  · have h' : O A = s := h₄ ⟨B, hAB.symm⟩ (Finset.filter_subset _ _) h₉ h
    rw [h'] at hA'
    exact .inr (by lia)

/-- **A polynomial over an affine space stays irreducible on a curve** through two given points, and
through a point at which it has simple roots. -/
theorem exists_irreducible_curve {σ k : Type*} [Field k] [CharZero k] {F : (MvPolynomial σ k)[X]}
    (hF : F.Monic) (hF' : Irreducible F) {q : σ → k} {s : Finset k}
    (hq : F.map (MvPolynomial.eval q) = ∏ a ∈ s, (X - C a)) (p₀ p₁ : σ → k) :
    ∃ ψ : MvPolynomial σ k →ₐ[k] k[X], Irreducible (F.map ψ.toRingHom) ∧
      (∀ x, (ψ x).eval 1 = MvPolynomial.eval p₀ x) ∧
      (∀ x, (ψ x).eval (-1) = MvPolynomial.eval p₁ x) ∧
      ∀ x, (ψ x).eval 0 = MvPolynomial.eval q x := by
  obtain ⟨l, hl₀, hl₁, hl⟩ : ∃ l : σ → k[X], (∀ j, (l j).eval 1 = p₀ j) ∧
      (∀ j, (l j).eval (-1) = p₁ j) ∧ ∀ j, (l j).eval 0 = q j := by
    refine ⟨fun j => C (q j) + C ((p₀ j - p₁ j) / 2) * X + C ((p₀ j + p₁ j) / 2 - q j) * X ^ 2,
      fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> simp <;> ring
  have hl' (a : k) (j : σ) : ((l j).map (MvPolynomial.C (σ := σ))).eval (MvPolynomial.C a) =
      MvPolynomial.C ((l j).eval a) := eval_map_apply _ _
  let c : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] := MvPolynomial.aeval fun j =>
    (l j).map MvPolynomial.C + C (MvPolynomial.X j) * (X ^ 3 - X)
  have hc (j : σ) : c (MvPolynomial.X j) = (l j).map MvPolynomial.C + C (MvPolynomial.X j) *
      (X ^ 3 - X) := MvPolynomial.aeval_X _ j
  -- the parameters can be recovered from the value at `2`
  let τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := MvPolynomial.aeval fun j =>
    MvPolynomial.C 6⁻¹ * (MvPolynomial.X j - MvPolynomial.C ((l j).eval 2))
  let θ : (MvPolynomial σ k)[X] →+* MvPolynomial σ k :=
    (evalRingHom (MvPolynomial.C 2)).comp (mapRingHom τ.toRingHom)
  have hθ : θ.comp c.toRingHom = .id _ := by
    have h (x : MvPolynomial σ k) : θ (C x) = τ x :=
      (congrArg (eval _) (map_C _)).trans eval_C
    have h₁ (j : σ) : θ ((l j).map MvPolynomial.C) = MvPolynomial.C ((l j).eval 2) := by
      rw [← hl']
      refine congrArg (eval _) ((map_map _ _ _).trans ?_)
      exact congrArg (map · (l j)) (RingHom.ext fun a => τ.commutes a)
    have h₂ : θ X = MvPolynomial.C 2 := (congrArg (eval _) (map_X _)).trans eval_X
    have h₃ : (MvPolynomial.C 6⁻¹ : MvPolynomial σ k) *
        (MvPolynomial.C 2 ^ 3 - MvPolynomial.C 2) = 1 := by
      rw [← map_pow, ← map_sub, ← map_mul]
      norm_num
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
    · exact (congrArg θ (c.commutes a)).trans ((h _).trans (τ.commutes a))
    · change θ (c (MvPolynomial.X j)) = MvPolynomial.X j
      rw [hc, map_add, map_mul, map_sub, map_pow, h, h₁, h₂, MvPolynomial.aeval_X, mul_right_comm,
        h₃, one_mul, add_sub_cancel]
  have h₀ : (evalRingHom 0).comp c.toRingHom = MvPolynomial.C.comp (MvPolynomial.eval q) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
    · simp [c, MvPolynomial.algebraMap_eq]
    · have h : ((l j).map (MvPolynomial.C (σ := σ))).eval 0 = MvPolynomial.C (q j) := by
        rw [← hl, ← hl', map_zero]
      simp [hc, h]
  obtain ⟨v, -, hv⟩ := exists_irreducible_map_eval (G := F.map c.toRingHom) (hF.map _)
    (Monic.irreducible_of_irreducible_map θ _ (hF.map _) (by rwa [map_map, hθ, map_id])) (s := s)
    (by rw [map_map, h₀, ← map_map, hq, Polynomial.map_prod]; simp) one_ne_zero
  rw [map_map] at hv
  let ψ : MvPolynomial σ k →ₐ[k] k[X] := (mapAlgHom (MvPolynomial.aeval v)).comp c
  have h (a : k) (p : σ → k) (ha : a ^ 3 - a = 0) (hp : ∀ j, (l j).eval a = p j)
      (x : MvPolynomial σ k) : (ψ x).eval a = MvPolynomial.eval p x := by
    have h : (aeval a).comp ψ = MvPolynomial.aeval p := MvPolynomial.algHom_ext fun j => by
      have h : ((l j).map MvPolynomial.C).map (MvPolynomial.eval v) = l j := by
        rw [map_map, show (MvPolynomial.eval v).comp MvPolynomial.C = .id k from
          RingHom.ext MvPolynomial.eval_C, map_id]
      simp [ψ, hc, h, hp, ha]
    exact DFunLike.congr_fun h x
  exact ⟨ψ, hv, h 1 p₀ (by ring) hl₀, h (-1) p₁ (by ring) hl₁, h 0 q (by ring) hl⟩

end MainEquivalence
