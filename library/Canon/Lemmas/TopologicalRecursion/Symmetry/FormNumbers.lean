/-
The forms of the topological recursion are sums of products of one-forms with the numbers of the
recursion as coefficients.
-/
import Canon.Lemmas.TopologicalRecursion.Symmetry.LocalExpansion

/-!
# The forms of the recursion and its numbers

A form `ω^h_n` with `2h - 2 + n > 0` is the sum of the products `e (i 1) (p 1) ⋯ e (i n) (p n)` of
the even Taylor coefficients `e` of the Bergman kernel at the ramification points, with the numbers
of the recursion as coefficients.

## Main definition

* `TopologicalRecursion.Symmetry.RecursionSeries`: the series of a form in two points that the
  residue of the recursion uses.

## Main result

* `TopologicalRecursion.Symmetry.exists_form_eq`: the forms are these sums.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open Filter HahnSeries EynardOrantin Supplements.RamifiedRoot
open scoped Topology Manifold

/-- Constants pass to the coefficients. -/
theorem coeff_mul_C_mul (L P : LaurentSeries ℂ) (r : ℂ) (k : ℤ) :
    (L * (C r * P)).coeff k = r * (L * P).coeff k := by
  rw [mul_left_comm, C_mul_eq_smul, coeff_smul, smul_eq_mul]

/-- The terms of a power series from some degree on. -/
theorem ofPowerSeries_sub_sum_mem_orderGE (I : PowerSeries ℂ) (N : ℕ) :
    ofPowerSeries ℤ ℂ I - ∑ m : Fin N, single (m : ℤ) (PowerSeries.coeff m I) ∈ orderGE N :=
  fun k hk => by
    rw [coeff_sub, coeff_sum, sub_eq_zero]
    rcases lt_or_ge k 0 with hk0 | hk0
    · rw [coeff_ofPowerSeries_of_neg _ hk0]
      exact (Finset.sum_eq_zero fun m _ => coeff_single_of_ne (by omega)).symm
    · lift k to ℕ using hk0
      rw [ofPowerSeries_apply_coeff, Finset.sum_eq_single ⟨k, by omega⟩]
      · exact (coeff_single_same _ _).symm
      · exact fun m _ hm => coeff_single_of_ne fun h => hm (Fin.ext (Nat.cast_injective h.symm))
      · simp

/-- The constant coefficient of a product with a power series, if there are few negative terms. -/
theorem coeff_zero_ofPowerSeries_mul {N : ℕ} {L : LaurentSeries ℂ}
    (hL : ∀ m : ℕ, N ≤ m → L.coeff (-m) = 0) (I : PowerSeries ℂ) :
    (ofPowerSeries ℤ ℂ I * L).coeff 0 =
      ∑ m : Fin N, PowerSeries.coeff m I * L.coeff (-(m : ℕ) : ℤ) := by
  have h1 : L ∈ orderGE (1 - N) := fun k hk => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -m := ⟨(-k).toNat, by omega⟩
    exact hL m (by omega)
  have h3 := mul_mem_orderGE (ofPowerSeries_sub_sum_mem_orderGE I N) h1 0 (by omega)
  rw [sub_mul, coeff_sub, sub_eq_zero] at h3
  rw [h3, Finset.sum_mul, coeff_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_single_mul, zero_sub]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {d : ℕ}
  {S : EynardOrantin.SpectralCurve x ℓ A B d} {a : S.ramification} {G G' : X → X → ℂ}
  {P P' : LaurentSeries ℂ}

/-- The residue of the recursion at `a` with the form `G` in two points is that with the series
`P`. -/
def RecursionSeries (a : S.ramification) (G : X → X → ℂ) (P : LaurentSeries ℂ) : Prop :=
  ∀ p ∉ S.ramification, HasCircleResidue (fun z => S.kernel a p z * deriv (S.conj a) z *
    chartCoeff₂ G a z (S.conj a z)) (extChartAt 𝓘(ℂ) a.1 a.1)
      ((ofPowerSeries ℤ ℂ (kernelSeries S a * integralSeries S a p) * P).coeff 0)

namespace RecursionSeries

theorem add (h : RecursionSeries a G P) (h' : RecursionSeries a G' P') :
    RecursionSeries a (fun q q' => G q q' + G' q q') (P + P') := fun p hp => by
  rw [mul_add, coeff_add]
  refine ((h p hp).add (h' p hp)).congr (.of_forall fun z => ?_)
  simp only [chartCoeff₂, chartCoeff]
  ring

theorem const_mul (r : ℂ) (h : RecursionSeries a G P) :
    RecursionSeries a (fun q q' => r * G q q') (C r * P) := fun p hp => by
  rw [coeff_mul_C_mul]
  refine ((h p hp).const_mul r).congr (.of_forall fun z => ?_)
  simp only [chartCoeff₂, chartCoeff]
  ring

theorem zero : RecursionSeries a (fun _ _ => 0) 0 := fun p _ => by
  simpa [chartCoeff₂, chartCoeff] using hasCircleResidue_analytic (f := fun _ => 0)
    (a := extChartAt 𝓘(ℂ) a.1 a.1) analyticAt_const

theorem sum {κ : Type*} (s : Finset κ) {G : κ → X → X → ℂ} {P : κ → LaurentSeries ℂ}
    (h : ∀ i ∈ s, RecursionSeries a (G i) (P i)) :
    RecursionSeries a (fun q q' => ∑ i ∈ s, G i q q') (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Only the values off the ramification points matter. -/
theorem congr (h : RecursionSeries a G P)
    (h' : ∀ q ∉ S.ramification, ∀ q' ∉ S.ramification, G' q q' = G q q') :
    RecursionSeries a G' P := fun p hp => by
  have hσ : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a.1 a.1) (S.conj a) :=
    S.isDeckInvolution_conj a a.2
  have hlim : Tendsto (S.conj a) (𝓝[≠] (extChartAt 𝓘(ℂ) a.1 a.1))
      (𝓝[≠] (extChartAt 𝓘(ℂ) a.1 a.1)) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have := hσ.2.1.continuousAt.tendsto
      rw [hσ.1] at this
      exact this.mono_left nhdsWithin_le_nhds, hσ.eventually_ne.mono fun z hz => hz.2⟩
  refine (h p hp).congr ?_
  filter_upwards [eventually_symm_notMem S.ramification a.1,
    hlim.eventually (eventually_symm_notMem S.ramification a.1)] with z hz hz'
  simp only [chartCoeff₂, chartCoeff, h' _ hz _ hz']

/-- Only finitely many terms of the series matter. -/
theorem congr_series (h : RecursionSeries a G P) (h' : P - P' ∈ orderGE 1) :
    RecursionSeries a G P' := fun p hp => by
  have h1 := mul_mem_orderGE (ofPowerSeries_mem_orderGE
    (kernelSeries S a * integralSeries S a p)) h' 0 (by norm_num)
  rw [mul_sub, coeff_sub, sub_eq_zero] at h1
  exact h1 ▸ h p hp

end RecursionSeries

/-- The series of a product of two one-forms, up to terms that do not matter. -/
theorem recursionSeries_mul {φ φ' : X → ℂ} {N : ℕ} {Q Q' : LaurentSeries ℂ} (hN : 0 < N)
    (h : FormParts S a φ P) (h' : FormParts S a φ' P') (hP : P - Q ∈ orderGE N)
    (hP' : P' - Q' ∈ orderGE N) (hQ : Q ∈ orderGE (1 - N)) (hQ' : Q' ∈ orderGE (1 - N)) :
    RecursionSeries a (fun q q' => φ q * φ' q') (Q * Q') := by
  have h1 : RecursionSeries a (fun q q' => φ q * φ' q') (P * P') := fun p hp =>
    (hasCircleResidue_kernel_mul hp h h').congr (.of_forall fun z => by rw [chartCoeff₂_mul])
  refine h1.congr_series ?_
  have h2 : P' ∈ orderGE (1 - N) := by
    rw [← sub_add_cancel P' Q']
    exact Submodule.add_mem _ (orderGE_antitone (by omega) hP') hQ'
  have h3 : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [h3]
  exact Submodule.add_mem _ (orderGE_antitone (by omega) (mul_mem_orderGE hP h2))
    (orderGE_antitone (by omega) (mul_mem_orderGE hQ hP'))

/-- An index with a bounded degree. -/
def index {ι : Type*} {N : ℕ} (j : ι × Fin N) : ι × ℕ :=
  (j.1, j.2)

/-- The index determines the bounded one. -/
theorem index_injective {ι : Type*} {N : ℕ} : Function.Injective (index : ι × Fin N → ι × ℕ) :=
  fun _ _ h => Prod.ext (congrArg Prod.fst h :) (Fin.ext (congrArg Prod.snd h :))

/-- The indices with a degree below `N`. -/
theorem exists_index_eq {ι : Type*} {N : ℕ} {j : ι × ℕ} (h : j.2 < N) :
    ∃ i : ι × Fin N, index i = j :=
  ⟨(j.1, ⟨j.2, h⟩), rfl⟩

/-- A sum whose terms vanish outside the range of an injective map from a finite type. -/
theorem finsum_eq_sum_comp {T U M : Type*} [Fintype T] [AddCommMonoid M] {e : T → U}
    (he : Function.Injective e) {f : U → M} (hf : ∀ j, f j ≠ 0 → ∃ i, e i = j) :
    ∑ᶠ j, f j = ∑ i, f (e i) := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨e, he⟩), Finset.sum_map]
  · rfl
  · exact fun j hj => by simpa using hf j hj

/-- A sum over the indices of several points. -/
theorem sum_cons {T M : Type*} [Fintype T] [AddCommMonoid M] {n : ℕ} (f : (Fin (n + 1) → T) → M) :
    ∑ i, f i = ∑ i : Fin n → T, ∑ j, f (Fin.cons j i) := by
  rw [← (Fin.consEquiv fun _ => T).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- Sums over the indices of a set and of its complement. -/
theorem sum_subtuple_mul {T M : Type*} [Fintype T] [CommSemiring M] {n : ℕ} (J : Finset (Fin n))
    (F : (Fin J.card → T) → M) (F' : (Fin Jᶜ.card → T) → M) :
    (∑ i, F i) * ∑ i, F' i = ∑ i : Fin n → T, F (J.subtuple i) * F' (Jᶜ.subtuple i) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (((finSumEquivOfFinset rfl rfl).arrowCongr (Equiv.refl T)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun i => rfl).symm

/-- Products over the indices of a set and of its complement. -/
theorem prod_subtuple_mul {M : Type*} [CommMonoid M] {n : ℕ} (J : Finset (Fin n))
    (f : Fin n → M) :
    (∏ l, J.subtuple f l) * ∏ l, Jᶜ.subtuple f l = ∏ l, f l := by
  rw [← Fintype.prod_equiv (finSumEquivOfFinset rfl rfl) (Sum.elim (J.subtuple f) (Jᶜ.subtuple f)) f
    fun i => by rcases i with i | i <;> rfl, Fintype.prod_sum_type]
  rfl

variable (S) in
/-- The sum of the products of one-forms with the numbers as coefficients. -/
def numberSum (N h n : ℕ) (p : Fin n → X) : ℂ :=
  ∑ i : Fin n → S.ramification × Fin N, number (kernelSeries S) (regularCoeff S) h n (index ∘ i) *
    ∏ l, evenForm S (index (i l)) (p l)

/-- **The even part of a form** in its first point. -/
theorem exists_formParts_form {k m N : ℕ} (hkm : ¬(k = 0 ∧ m = 0)) (hN : 3 * k + (m + 1) ≤ N)
    (ih : 2 < 2 * k + (m + 1) → ∀ p, (∀ l, p l ∉ S.ramification) →
      S.form k (m + 1) p = numberSum S N k (m + 1) p) {p : Fin m → X}
    (hp : ∀ l, p l ∉ S.ramification) (a : S.ramification) :
    ∃ P, FormParts S a (fun q => S.form k (m + 1) (Fin.cons q p)) P ∧
      P - ∑ i : Fin m → S.ramification × Fin N, C (∏ l, evenForm S (index (i l)) (p l)) *
        factor (kernelSeries S) (regularCoeff S) k (index ∘ i) a ∈ orderGE N := by
  classical
  by_cases hm : k = 0 ∧ m = 1
  · obtain ⟨rfl, rfl⟩ := hm
    refine ⟨_, (formParts_bergman a (hp 0)).congr fun q _ => ?_, ?_⟩
    · rw [SpectralCurve.form_zero_two_cons rfl _ fun j => by rw [Subsingleton.elim j 0],
        S.isNormalised.symm]
    · have h1 (b : S.ramification) (m : Fin N) : factor (kernelSeries S) (regularCoeff S) 0
          (index ∘ (Equiv.funUnique (Fin 1) (S.ramification × Fin N)).symm (b, m)) a =
            if b = a then single (m : ℤ) 1 else 0 := by
        rw [factor, dif_pos ⟨rfl, rfl⟩]
        split_ifs with hb
        exacts [if_pos hb, if_neg hb]
      convert ofPowerSeries_sub_sum_mem_orderGE (PowerSeries.mk fun m => evenForm S (a, m) (p 0)) N
        using 2
      rw [← (Equiv.funUnique (Fin 1) _).symm.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [h1, if_pos rfl, Fin.prod_univ_one, C_apply, single_mul_single, zero_add, mul_one,
          PowerSeries.coeff_mk]
        rfl
      · intro b _ hb
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [h1, if_neg hb, mul_zero]
      · simp
  · refine ⟨_, (FormParts.sum Finset.univ fun (i : Fin (m + 1) → S.ramification × Fin N) _ =>
      (formParts_evenForm (index (i 0)) a).const_mul
      (number (kernelSeries S) (regularCoeff S) k (m + 1) (index ∘ i) *
        ∏ l : Fin m, evenForm S (index (i l.succ)) (p l))).congr fun q hq => ?_, ?_⟩
    · rw [ih (by omega) _ (Fin.cases hq hp), numberSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · rw [sub_eq_zero.2]
      · exact Submodule.zero_mem _
      rw [sum_cons]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [factor, dif_neg hm, finsum_eq_sum_comp (index_injective (N := N)), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Fin.comp_cons, map_mul, mul_comm (C (number _ _ _ _ _)), mul_assoc]
        rfl
      · refine fun j hj => exists_index_eq (not_le.1 fun hj' => hj ?_)
        rw [number_eq_zero (by omega), map_zero, zero_mul]
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        omega

/-- The order of the even part of a form. -/
theorem sum_factor_mem_orderGE {k m N : ℕ} (hkm : ¬(k = 0 ∧ m = 0)) (hN : 3 * k + m ≤ N)
    (r : (Fin m → S.ramification × Fin N) → ℂ) (a : S.ramification) :
    ∑ i, C (r i) * factor (kernelSeries S) (regularCoeff S) k (index ∘ i) a ∈ orderGE (1 - N) :=
  Submodule.sum_mem _ fun i _ => C_mul_mem_orderGE _ (orderGE_antitone (by omega)
    (factor_mem_orderGE hkm (fun h5 i' hi' => number_eq_zero h5 hi') (index ∘ i) a trivial))

variable {h n N : ℕ} {p : Fin n → X}

/-- The terms of the recursion with a product of two forms. -/
theorem recursionSeries_form_mul (hN : 3 * h + (n + 1) ≤ N)
    (ih : ∀ h' n', 2 * h' + n' < 2 * h + (n + 1) → 2 < 2 * h' + n' → 3 * h' + n' ≤ N →
      ∀ p, (∀ l, p l ∉ S.ramification) → S.form h' n' p = numberSum S N h' n' p)
    (hp : ∀ l, p l ∉ S.ramification) (a : S.ramification) (k : Fin (h + 1)) (J : Finset (Fin n))
    (hJ : ¬((k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n))) :
    RecursionSeries a (fun q q' => S.form k (J.card + 1) (Fin.cons q (J.subtuple p)) *
        S.form (h - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple p)))
      (∑ i : Fin n → S.ramification × Fin N, C (∏ l, evenForm S (index (i l)) (p l)) *
        (factor (kernelSeries S) (regularCoeff S) k (J.subtuple (index ∘ i)) a *
          factor (kernelSeries S) (regularCoeff S) (h - k) (Jᶜ.subtuple (index ∘ i)) a)) := by
  have h1 := k.isLt
  have h2 : J.card + Jᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  obtain ⟨P, hP, hP'⟩ := exists_formParts_form (k := k) (m := J.card) (N := N) (by omega)
    (by omega) (fun h3 => ih _ _ (by omega) h3 (by omega)) (p := J.subtuple p) (fun l => hp _) a
  obtain ⟨Q, hQ, hQ'⟩ := exists_formParts_form (k := h - k) (m := Jᶜ.card) (N := N) (by omega)
    (by omega) (fun h3 => ih _ _ (by omega) h3 (by omega)) (p := Jᶜ.subtuple p) (fun l => hp _) a
  convert recursionSeries_mul (by omega) hP hQ hP' hQ'
    (sum_factor_mem_orderGE (by omega) (by omega) _ a)
    (sum_factor_mem_orderGE (by omega) (by omega) _ a) using 1
  rw [sum_subtuple_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← prod_subtuple_mul J, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The term of the recursion with a form at two conjugate points. -/
theorem recursionSeries_form (hh : h ≠ 0) (hN : 3 * h + (n + 1) ≤ N)
    (ih : ∀ h' n', 2 * h' + n' < 2 * h + (n + 1) → 2 < 2 * h' + n' → 3 * h' + n' ≤ N →
      ∀ p, (∀ l, p l ∉ S.ramification) → S.form h' n' p = numberSum S N h' n' p)
    (hp : ∀ l, p l ∉ S.ramification) (a : S.ramification) :
    RecursionSeries a (fun q q' => S.form (h - 1) (n + 2) (Fin.cons q (Fin.cons q' p)))
      (∑ i : Fin n → S.ramification × Fin N, C (∏ l, evenForm S (index (i l)) (p l)) *
        double (kernelSeries S) (regularCoeff S) h (index ∘ i) a) := by
  by_cases hm : h = 1 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := hm
    rw [Fintype.sum_unique, double, if_neg one_ne_zero, if_pos ⟨rfl, rfl⟩, Fin.prod_univ_zero,
      RingHom.map_one, one_mul]
    refine RecursionSeries.congr (G := S.bergman) (fun p hp => hasCircleResidue_kernel_bergman hp)
      fun q _ q' _ => ?_
    exact SpectralCurve.form_zero_two_cons rfl _ fun j => by rw [Subsingleton.elim j 0]; rfl
  · have h1 := RecursionSeries.sum Finset.univ fun (i : Fin (n + 2) → S.ramification × Fin N) _ =>
      (show RecursionSeries a _ _ from fun p hp => (hasCircleResidue_kernel_mul hp
        (formParts_evenForm (index (i 0)) a) (formParts_evenForm (index (i 1)) a)).congr
          (.of_forall fun z => by rw [chartCoeff₂_mul])).const_mul
            (number (kernelSeries S) (regularCoeff S) (h - 1) (n + 2) (index ∘ i) *
              ∏ l : Fin n, evenForm S (index (i l.succ.succ)) (p l))
    convert h1.congr (G' := fun q q' => S.form (h - 1) (n + 2) (Fin.cons q (Fin.cons q' p)))
      fun q hq q' hq' => ?_ using 1
    · rw [sum_cons, sum_cons]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [double, if_neg hh, if_neg hm,
        finsum_eq_sum_comp ((index_injective (N := N)).prodMap (index_injective (N := N))),
        Fintype.sum_prod_type_right, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Fin.comp_cons, Fin.comp_cons, map_mul, mul_left_comm, mul_assoc]
        rfl
      · refine fun j hj => ?_
        have h2 := not_lt.1 fun h3 => hj (by
          rw [number_eq_zero (by omega) h3, map_zero, zero_mul])
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h2
        simp only [Fin.cons_zero, Fin.cons_succ] at h2
        obtain ⟨i₁, h3⟩ := exists_index_eq (N := N) (j := j.1) (by omega)
        obtain ⟨i₂, h4⟩ := exists_index_eq (N := N) (j := j.2) (by omega)
        exact ⟨(i₁, i₂), Prod.ext h3 h4⟩
    · rw [ih (h - 1) (n + 2) (by omega) (by omega) (by omega) _ (Fin.cases hq (Fin.cases hq' hp)),
        numberSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.succ_zero_eq_one]
      ring

/-- The series at `a` of the terms of the recursion for the numbers. -/
def bracketSeries {ι : Type*} (c : ι → PowerSeries ℂ) (β : ι × ℕ → ι × ℕ → ℂ) (h : ℕ) {n : ℕ}
    (i : Fin n → ι × ℕ) (a : ι) : LaurentSeries ℂ :=
  double c β h i a + ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
    if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
      factor c β k (J.subtuple i) a * factor c β (h - k) (Jᶜ.subtuple i) a

/-- The terms of the recursion. -/
theorem recursionSeries_bracket (hN : 3 * h + (n + 1) ≤ N)
    (ih : ∀ h' n', 2 * h' + n' < 2 * h + (n + 1) → 2 < 2 * h' + n' → 3 * h' + n' ≤ N →
      ∀ p, (∀ l, p l ∉ S.ramification) → S.form h' n' p = numberSum S N h' n' p)
    (hp : ∀ l, p l ∉ S.ramification) (a : S.ramification) :
    RecursionSeries a (Supplements.RamifiedRoot.bracket S h p)
      (∑ i : Fin n → S.ramification × Fin N, C (∏ l, evenForm S (index (i l)) (p l)) *
        bracketSeries (kernelSeries S) (regularCoeff S) h (index ∘ i) a) := by
  have h1 : RecursionSeries a (fun q q' => if h = 0 then 0 else
      S.form (h - 1) (n + 2) (Fin.cons q (Fin.cons q' p)))
      (∑ i : Fin n → S.ramification × Fin N, C (∏ l, evenForm S (index (i l)) (p l)) *
        double (kernelSeries S) (regularCoeff S) h (index ∘ i) a) := by
    by_cases hh : h = 0
    · simpa [hh, double] using RecursionSeries.zero
    · simpa only [if_neg hh] using recursionSeries_form hh hN ih hp a
  have h2 (k : Fin (h + 1)) (J : Finset (Fin n)) : RecursionSeries a (fun q q' =>
        if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
          S.form k (J.card + 1) (Fin.cons q (J.subtuple p)) *
            S.form (h - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple p)))
      (∑ i : Fin n → S.ramification × Fin N, C (∏ l, evenForm S (index (i l)) (p l)) *
        if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
          factor (kernelSeries S) (regularCoeff S) k (J.subtuple (index ∘ i)) a *
            factor (kernelSeries S) (regularCoeff S) (h - k) (Jᶜ.subtuple (index ∘ i)) a) := by
    by_cases hJ : (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n)
    · simpa only [if_pos hJ, mul_zero, Finset.sum_const_zero] using RecursionSeries.zero
    · simpa only [if_neg hJ] using recursionSeries_form_mul hN ih hp a k J hJ
  convert h1.add (.sum Finset.univ fun k _ => .sum Finset.univ fun J _ => h2 k J) using 1
  · rfl
  · simp only [bracketSeries, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin n → S.ramification × Fin N))]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_comm)

/-- The constant coefficient in the residue of the recursion. -/
theorem coeff_zero_kernelSeries_mul (hn : 2 < 2 * h + (n + 1)) (hN : 3 * h + (n + 1) ≤ N) (q : X)
    (i : Fin n → S.ramification × ℕ) (a : S.ramification) :
    (ofPowerSeries ℤ ℂ (kernelSeries S a * integralSeries S a q) *
      bracketSeries (kernelSeries S) (regularCoeff S) h i a).coeff 0 =
        ∑ m : Fin N, evenForm S (a, m) q *
          number (kernelSeries S) (regularCoeff S) h (n + 1) (Fin.cons (a, (m : ℕ)) i) := by
  have h1 (m : ℕ) : number (kernelSeries S) (regularCoeff S) h (n + 1) (Fin.cons (a, m) i) =
      (2 * (m : ℂ) + 1)⁻¹ * (ofPowerSeries ℤ ℂ (kernelSeries S a) *
        bracketSeries (kernelSeries S) (regularCoeff S) h i a).coeff (-m) :=
    number_succ _ _ hn _
  have h2 (m : ℕ) : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * m).succ_ne_zero
  rw [mul_comm (kernelSeries S a), map_mul, mul_assoc, coeff_zero_ofPowerSeries_mul (N := N)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [h1, integralSeries, PowerSeries.coeff_mk]
    ring
  · intro m hm
    refine (mul_eq_zero.1 ((h1 m).symm.trans (number_eq_zero hn ?_))).resolve_left
      (inv_ne_zero (h2 m))
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    omega

variable (S) in
/-- **The forms of the recursion** are the sums of the products of the one-forms with the numbers of
the recursion as coefficients. -/
theorem form_eq_numberSum {h n N : ℕ} (hn : 2 < 2 * h + n) (hN : 3 * h + n ≤ N) (p : Fin n → X)
    (hp : ∀ l, p l ∉ S.ramification) : S.form h n p = numberSum S N h n p := by
  induction hM : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | h M ih =>
    subst hM
    obtain - | n := n
    · rw [SpectralCurve.form.eq_1, numberSum]
      simp [number.eq_1]
    rw [SpectralCurve.form.eq_4 _ _ _ _ (fun h => by omega) (fun _ h => by omega),
      ← Finset.sum_coe_sort]
    have h1 (a : S.ramification) := (recursionSeries_bracket hN (fun h' n' h1 h2 h3 p hp =>
      ih _ h1 h2 h3 p hp rfl) (p := Fin.tail p) (fun l => hp _) a (p 0) (hp 0)).residue_eq
    refine (Finset.sum_congr rfl fun a _ => h1 a).trans ?_
    simp only [Finset.mul_sum, coeff_sum, coeff_mul_C_mul, coeff_zero_kernelSeries_mul hn hN]
    rw [Finset.sum_comm, numberSum, sum_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_succ, Fin.comp_cons, mul_comm, mul_comm (evenForm S (a, (m : ℕ)) _),
      mul_assoc]
    rfl

/-- **The numbers of the forms.**  A form `ω^h_n` with `2h - 2 + n > 0` is a sum of products of
one-forms `e i` with the indices of the ramification points and the degrees.  The coefficients are
the numbers of the recursion for a symmetric array. -/
theorem exists_form_eq (S : EynardOrantin.SpectralCurve x ℓ A B d) :
    ∃ (c : S.ramification → PowerSeries ℂ) (β : S.ramification × ℕ → S.ramification × ℕ → ℂ)
      (e : S.ramification × ℕ → X → ℂ), (∀ i j, β i j = β j i) ∧
        ∀ h n, 2 < 2 * h + n → ∀ p : Fin n → X, (∀ l, p l ∉ S.ramification) →
          S.form h n p = ∑ᶠ i, number c β h n i * ∏ l, e (i l) (p l) := by
  refine ⟨kernelSeries S, regularCoeff S, evenForm S, regularCoeff_comm, fun h n hn p hp => ?_⟩
  rw [form_eq_numberSum S hn le_rfl p hp, numberSum,
    finsum_eq_sum_comp (index_injective (N := 3 * h + n)).comp_left]
  · rfl
  · intro i hi
    have h1 := not_lt.1 fun h1 => hi (by rw [number_eq_zero hn h1, zero_mul])
    choose j hj using fun l => exists_index_eq (N := 3 * h + n) (j := i l) (by
      have := Finset.single_le_sum (f := fun l => (i l).2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
      omega)
    exact ⟨j, funext hj⟩

end TopologicalRecursion.Symmetry
