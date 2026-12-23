/-
Finite dimension of the simple module of a weight given by monic polynomials.
-/
import Canon.Lemmas.YangianWord.LocalNilpotency
import Canon.Lemmas.YangianWord.Nilpotency
import Canon.Lemmas.YangianWord.WeightReflection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite dimension of the simple module

For a highest weight given by monic polynomials and a symmetrizable matrix, each length of words
spans a finite-dimensional part by the quadratic relation.  The zero lowering modes are locally
nilpotent, so the colours of a nonzero part can be reflected down to a dominant weight; hence their
quadratic norm is at most twice the pairing with the highest weight.

## Main declarations

* `YangianWord.colourNorm`: the quantity preserved by reflection.
* `YangianWord.finiteDimensional_irreducible`: the finite dimension, given that this quantity is
  nonpositive only for boundedly many letters.
-/

noncomputable section

open PowerSeries (coeff)

namespace YangianWord

section Recurrence

variable {K : Type*} [CommRing K] {ι : Type*} (δ : ι → ℕ → K) (i : ι) {P : Polynomial K} {d : K}

/-- The first coefficient of a weight given by a monic polynomial is `d` times its degree. -/
theorem weight_zero_eq (hP : P.Monic) (hδ : series δ i * (P.reverse : PowerSeries K)
      = ((P.comp (Polynomial.X + Polynomial.C d)).reverse : PowerSeries K)) :
    δ i 0 = P.natDegree * d := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Subsingleton.elim _ _
  have h := congrArg (coeff 1) hδ
  have hdeg : (P.comp (Polynomial.X + Polynomial.C d)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero] <;> simp [hP.leadingCoeff]
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
  simp only [Function.Embedding.coe_prodMap, Prod.map_apply, Function.Embedding.coeFn_mk,
    coeff_zero_series, coeff_succ_series, Polynomial.coeff_coe, Polynomial.coeff_zero_reverse,
    Polynomial.coeff_one_reverse, hP.leadingCoeff, one_mul, Function.Embedding.refl_apply,
    mul_one] at h
  rw [zero_add, Polynomial.coeff_one_reverse] at h
  rcases hN : P.natDegree with _ | m
  · rw [hP.natDegree_eq_zero.1 hN] at h
    simpa [Polynomial.nextCoeff] using h
  · rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hN, Nat.add_sub_cancel,
      Polynomial.nextCoeff_of_natDegree_pos (by omega), hdeg, hN, Nat.add_sub_cancel,
      ← Polynomial.taylor_apply, Polynomial.taylor_coeff,
      Polynomial.eval_eq_sum_range' (n := 2) ?_] at h
    · rw [Finset.sum_range_succ, Finset.sum_range_one, Polynomial.hasseDeriv_coeff,
        Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, add_comm 1 m,
        Nat.choose_succ_self_right, ← hN, hP.coeff_natDegree] at h
      rw [← hN]
      linear_combination h
    · refine lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le P m) ?_
      omega

variable [DecidableEq ι] (B : ι → ι → K)

/-- Single letters satisfy the recurrence of the polynomial. -/
theorem sum_single_mem_radical (hδ : series δ i * (P.reverse : PowerSeries K)
      = ((P.comp (Polynomial.X + Polynomial.C d)).reverse : PowerSeries K)) (k : ℕ) :
    ∑ a ∈ Finset.range (P.natDegree + 1), Finsupp.single [(i, a + k)] (P.coeff a)
      ∈ radical B δ := by
  refine mem_radical_of_raise B δ (by simp [Finsupp.finsetSum_apply]) fun j r => ?_
  have h1 : ∀ a, raise B δ j r (Finsupp.single [(i, a + k)] (P.coeff a))
      = (if j = i then P.coeff a * δ i (a + (r + k)) else 0) • Finsupp.single [] 1 := fun a => by
    rw [← Finsupp.smul_single_one, ← lower_single, map_smul, raise_lower, raise_single_nil,
      map_zero, zero_add]
    split_ifs with h
    · subst h
      rw [cartan_single, cartanWord, ← mul_one (coeff _ _), ← Finsupp.smul_single',
        smul_smul, show r + (a + k) + 1 = a + (r + k) + 1 by omega, coeff_succ_series]
    · simp
  rw [map_sum, Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_smul]
  split_ifs
  · have h := residueFunctional_mul_eq_zero (D := series δ i) hδ (Polynomial.monomial (r + k) 1)
    conv at h => lhs; rw [P.as_sum_range, Finset.sum_mul, map_sum]
    simp only [Polynomial.monomial_mul_monomial, mul_one, residueFunctional_monomial,
      coeff_succ_series] at h
    rw [h, zero_smul]
    exact zero_mem _
  · simp

end Recurrence

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (B : ι → ι → K) (δ : ι → ℕ → K)

/-- The span of the classes of the words of a given length. -/
def level : ℕ → Submodule K (Irreducible B δ)
  | 0 => Submodule.span K {highest B δ}
  | n + 1 => ⨆ a : ι × ℕ, (level n).map (qlower B δ a.1 a.2)

/-- Lowering raises the length. -/
theorem qlower_mem_level {n : ℕ} (j : ι) (s : ℕ) {v : Irreducible B δ} (hv : v ∈ level B δ n) :
    qlower B δ j s v ∈ level B δ (n + 1) :=
  le_iSup (fun a : ι × ℕ => (level B δ n).map (qlower B δ a.1 a.2)) (j, s)
    (Submodule.mem_map_of_mem hv)

/-- The class of a word lies in the span of its length. -/
theorem mk_single_mem_level (w : List (ι × ℕ)) (c : K) :
    mk B δ (Finsupp.single w c) ∈ level B δ w.length := by
  rw [← Finsupp.smul_single_one, map_smul]
  refine Submodule.smul_mem _ c ?_
  induction w with
  | nil => exact Submodule.subset_span rfl
  | cons a w ih => rw [← lower_single, ← qlower_mk]; exact qlower_mem_level B δ a.1 a.2 ih

variable [Finite ι] {B δ}

/-- **Each length spans a finite-dimensional space.** -/
theorem finiteDimensional_level (hB : ∀ i j, B i j = B j i) {P : ι → Polynomial K}
    (hP : ∀ i, (P i).Monic) (hδ : ∀ i, series δ i * ((P i).reverse : PowerSeries K)
      = (((P i).comp (Polynomial.X + Polynomial.C (B i i))).reverse : PowerSeries K)) (n : ℕ) :
    FiniteDimensional K (level B δ n) ∧ ∃ S, level B δ (n + 1)
      ≤ ⨆ a : ι × Fin S, (level B δ n).map (qlower B δ a.1 a.2) := by
  induction n with
  | zero =>
    refine ⟨(inferInstance : FiniteDimensional K (Submodule.span K {highest B δ})), ?_⟩
    obtain ⟨S, hS⟩ := (Set.finite_range fun i => (P i).natDegree).bddAbove
    refine ⟨S, iSup_le ?_⟩
    rintro ⟨i, r⟩
    set M := ⨆ a : ι × Fin S, (level B δ 0).map (qlower B δ a.1 a.2)
    suffices h : qlower B δ i r (highest B δ) ∈ M by
      rw [level, Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact h
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases lt_or_ge r S with hr | hr
      · exact le_iSup (fun a : ι × Fin S => (level B δ 0).map (qlower B δ a.1 a.2)) (i, ⟨r, hr⟩)
          (Submodule.mem_map_of_mem (Submodule.subset_span rfl))
      · have hN : (P i).natDegree ≤ r := (hS ⟨i, rfl⟩).trans hr
        have h := (mk_eq_zero B δ).2
          (sum_single_mem_radical δ i B (hδ i) (r - (P i).natDegree))
        rw [Finset.sum_range_succ, map_add, map_sum, Nat.add_sub_cancel' hN, (hP i).coeff_natDegree,
          add_eq_zero_iff_eq_neg'] at h
        rw [highest, qlower_mk, lower_single, h]
        refine neg_mem (sum_mem fun a ha => ?_)
        rw [Finset.mem_range] at ha
        rw [← Finsupp.smul_single_one, map_smul, ← lower_single, ← qlower_mk]
        exact Submodule.smul_mem _ _ (ih _ (by omega))
  | succ n ih =>
    obtain ⟨hfin, S, hS⟩ := ih
    have : FiniteDimensional K (level B δ n) := hfin
    refine ⟨Submodule.finiteDimensional_of_le hS, S + 1, iSup_le ?_⟩
    rintro ⟨i, r⟩
    set M := ⨆ a : ι × Fin (S + 1), (level B δ (n + 1)).map (qlower B δ a.1 a.2)
    have hM : ∀ (j : ι) (s : ℕ), s < S + 1 → ∀ v ∈ level B δ (n + 1), qlower B δ j s v ∈ M :=
      fun j s hs v hv => le_iSup
        (fun a : ι × Fin (S + 1) => (level B δ (n + 1)).map (qlower B δ a.1 a.2)) (j, ⟨s, hs⟩)
        (Submodule.mem_map_of_mem hv)
    rw [Submodule.map_le_iff_le_comap]
    induction r generalizing i with
    | zero => exact fun v hv => hM i 0 (Nat.succ_pos _) v hv
    | succ r ihr =>
      refine hS.trans (iSup_le ?_)
      rintro ⟨j, s, hs⟩
      rw [Submodule.map_le_iff_le_comap]
      intro u hu
      have h := LinearMap.congr_fun (qlower_quadratic B δ hB i j r s) u
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Module.End.mul_apply, sub_eq_iff_eq_add] at h
      simp only [Submodule.mem_comap]
      rw [h]
      have hl := fun k l => qlower_mem_level B δ k l hu
      have h1 : ∀ l, qlower B δ i r (qlower B δ j l u) ∈ M := fun l => ihr i (hl j l)
      exact add_mem (add_mem (Submodule.smul_mem _ _
        (add_mem (h1 s) (hM j s (by omega) _ (hl i r))))
        (sub_mem (h1 (s + 1)) (hM j (s + 1) (by omega) _ (hl i r))))
        (hM j s (by omega) _ (hl i (r + 1)))

variable {a : ι → ι → ℤ} {dn : ι → ℕ}

/-- The quantity preserved by reflection: twice the norm of the colours, less twice their pairing
with the highest weight. -/
def colourNorm (a : ι → ι → ℤ) (dn N : ι → ℕ) (μ : Multiset ι) : ℤ :=
  (μ.map fun j => (dn j : ℤ) * (μ.map (a j)).sum).sum - 2 * (μ.map fun j => (dn j : ℤ) * N j).sum

omit [DecidableEq ι] [Finite ι] in
/-- The quantity is preserved on adding `k` letters of colour `i` when `N i` says so. -/
theorem colourNorm_replicate_add (hdiag : ∀ i, a i i = 2)
    (hsym : ∀ i j, (dn i : ℤ) * a i j = dn j * a j i) (N : ι → ℕ) (i : ι) (k : ℕ) (μ : Multiset ι)
    (hN : (N i : ℤ) = k + (μ.map (a i)).sum) :
    colourNorm a dn N (Multiset.replicate k i + μ) = colourNorm a dn N μ := by
  have h : (μ.map fun j => (dn j : ℤ) * a j i).sum = dn i * (μ.map (a i)).sum := by
    rw [← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun j _ => hsym j i)
  simp only [colourNorm, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, hdiag, mul_add, Multiset.sum_map_add,
    mul_left_comm (_ : ℤ) (k : ℤ), Multiset.sum_map_mul_left, h]
  rw [hN]
  ring

variable [CharZero K]

/-- **Finite dimension.** -/
theorem finiteDimensional_irreducible (hdiag : ∀ i, a i i = 2)
    (hoff : ∀ i j, i ≠ j → a i j ≤ 0) (hdn : ∀ i, 0 < dn i)
    (hsym : ∀ i j, (dn i : ℤ) * a i j = dn j * a j i)
    (hBa : ∀ i j, 2 * B i j = (dn i : K) * a i j) {P : ι → Polynomial K} (hP : ∀ i, (P i).Monic)
    (hδ : ∀ i, series δ i * ((P i).reverse : PowerSeries K)
      = (((P i).comp (Polynomial.X + Polynomial.C (B i i))).reverse : PowerSeries K))
    (hbound : ∃ T, ∀ μ : Multiset ι, colourNorm a dn (fun i => (P i).natDegree) μ ≤ 0 →
      μ.card ≤ T) :
    FiniteDimensional K (Irreducible B δ) := by
  have hB : ∀ i j, B i j = B j i := fun i j => mul_left_cancel₀ (two_ne_zero (α := K)) <| by
    rw [hBa, hBa]; exact_mod_cast hsym i j
  have hBd : ∀ i, B i i = dn i := fun i => mul_left_cancel₀ (two_ne_zero (α := K)) <| by
    rw [hBa, hdiag]; push_cast; ring
  have hd : ∀ i, B i i ≠ 0 := fun i => by rw [hBd]; exact_mod_cast (hdn i).ne'
  have hnil : ∀ i, (qlower B δ i 0).maxGenEigenspace 0 = ⊤ := by
    intro i
    refine maxGenEigenspace_qlower_eq_top B δ hB i (hd i) (fun j => (1 - a i j).toNat)
      (fun j hj => ?_) ((mem_maxGenEigenspace_zero _).2 ⟨(P i).natDegree + 1, ?_⟩)
    · have h := hoff i j (Ne.symm hj)
      refine ⟨by omega, ?_⟩
      have hm : (((1 - a i j).toNat : ℕ) : K) = 1 - a i j := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; rfl
      rw [hm, hBa, hBd]; ring
    · have h : ∀ n, (qlower B δ i 0 ^ n) (highest B δ)
          = mk B δ (Finsupp.single (List.replicate n (i, 0)) 1) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Module.End.mul_apply, ih, qlower_mk, lower_single, List.replicate_succ]
      rw [h, mk_eq_zero]
      exact single_replicate_mem_radical B δ hB i (hd i) (hP i) (hδ i) (Nat.lt_succ_self _)
  set N := fun i => (P i).natDegree
  have hnorm : ∀ n, ∀ μ : Multiset ι, μ.card = n → weightSpace B δ μ ≠ ⊥ →
      colourNorm a dn N μ ≤ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro μ hμ hne
      by_cases hdom : ∀ i, (μ.map (a i)).sum ≤ N i
      · have h1 : (μ.map fun j => (dn j : ℤ) * (μ.map (a j)).sum).sum
            ≤ (μ.map fun j => (dn j : ℤ) * N j).sum :=
          Multiset.sum_map_le_sum_map _ _ fun j _ =>
            mul_le_mul_of_nonneg_left (hdom j) (Int.natCast_nonneg _)
        have h2 : 0 ≤ (μ.map fun j => (dn j : ℤ) * N j).sum := Multiset.sum_nonneg fun x hx => by
          obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx; positivity
        rw [colourNorm]; omega
      · push Not at hdom
        obtain ⟨i, hi⟩ := hdom
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi.le)
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hw : qcartan B δ i 0 v = (-(k : K) * B i i) • v := by
          rw [qcartan_zero_apply B δ i hv, weight_zero_eq δ i (hP i) (hδ i)]
          congr 1
          have hs : (μ.map fun j => 2 * B i j).sum = (dn i : K) * ((μ.map (a i)).sum : ℤ) := by
            clear hμ hne hv hi hk
            induction μ using Multiset.induction_on with
            | empty => simp
            | cons j μ ih =>
              rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih,
                hBa, Int.cast_add, mul_add]
          rw [hs, hBd, show ((k : ℕ) : K) = (((k : ℕ) : ℤ) : K) by push_cast; rfl, ← hk]
          push_cast
          ring
        have hT := isTriangular_irreducible B δ
        obtain ⟨p, hp⟩ := (mem_maxGenEigenspace_zero _).1 (hnil i ▸ Submodule.mem_top : v ∈ _)
        rcases pow_qraise_mem_weightSpace B δ i 0 k hv with h | ⟨μ', rfl, hmem⟩
        · exact absurd (eq_zero_of_pow_apply_eq_zero (hd i) (by simpa using hT.raise_lower i i 0 0)
            (hT.cartan_zero_mul_raise B i i 0) (hT.cartan_zero_mul_lower B i i 0) p hp hw le_rfl h)
            hv0
        · simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
            Multiset.sum_replicate, nsmul_eq_mul, hdiag, Multiset.card_add,
            Multiset.card_replicate] at hk hi hμ
          rw [colourNorm_replicate_add hdiag hsym N i k μ' (by omega)]
          refine ih μ'.card (by omega) μ' rfl ((Submodule.ne_bot_iff _).2 ⟨_, hmem, fun h => ?_⟩)
          exact hv0 (eq_zero_of_pow_apply_eq_zero (hd i) (by simpa using hT.raise_lower i i 0 0)
            (hT.cartan_zero_mul_raise B i i 0) (hT.cartan_zero_mul_lower B i i 0) p hp hw le_rfl h)
  obtain ⟨T, hT⟩ := hbound
  have hfin := fun n => (finiteDimensional_level hB hP hδ n).1
  suffices h : (⨆ n : Fin (T + 1), level B δ n) = ⊤ by
    have := Submodule.finite_iSup fun n : Fin (T + 1) => level B δ n
    rw [h] at this
    exact Module.Finite.equiv Submodule.topEquiv
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective B δ x
  rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
  refine sum_mem fun w _ => ?_
  by_cases h : mk B δ (Finsupp.single w (y w)) = 0
  · rw [h]; exact zero_mem _
  · have hlen := hT _ (hnorm _ (↑(w.map Prod.fst)) rfl ((Submodule.ne_bot_iff _).2
      ⟨_, Submodule.mem_map_of_mem (single_mem_graded w (y w)), h⟩))
    rw [Multiset.coe_card, List.length_map] at hlen
    exact le_iSup (fun n : Fin (T + 1) => level B δ n) ⟨w.length, by omega⟩
      (mk_single_mem_level B δ w _)

end YangianWord
