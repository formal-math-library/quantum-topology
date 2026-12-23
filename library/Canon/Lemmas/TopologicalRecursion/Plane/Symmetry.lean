/-
The invariants of a spectral curve of genus zero are symmetric.
-/
import Canon.Lemmas.TopologicalRecursion.Plane.LocalExpansion
import Canon.Lemmas.TopologicalRecursion.Symmetry.FormNumbers
import Canon.Lemmas.TopologicalRecursion.Symmetry.Potential

/-!
# The symmetry of the invariants of a curve of genus zero

The recursion singles out the first point, but the invariants `ω g n` with `2g - 2 + n > 0` are
symmetric in all points: they are differentials on the symmetric products of the curve.  They are
sums of products of one-forms, and the coefficients are the numbers of the recursion, which are
symmetric.

## Main definition

* `TopologicalRecursion.Plane.RootCoordinates.RecursionSeries`: the series of a form in two points
  that the residue of the recursion uses.

## Main results

* `TopologicalRecursion.Plane.RootCoordinates.apply_eq_numberSum`: the invariants are these sums.
* `TopologicalRecursion.IsGenusZeroInvariants.apply_comp_perm`: the symmetry.
-/

noncomputable section

namespace TopologicalRecursion

namespace Plane.RootCoordinates

open Filter HahnSeries Symmetry
open scoped Topology

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
  (C : RootCoordinates dx R σ) {a : R} {G G' : ℂ → ℂ → ℂ} {P P' : LaurentSeries ℂ}

variable (dy) in
/-- The residue of the recursion at `a` with the form `G` in two points is that with the series
`P`. -/
def RecursionSeries (a : R) (G : ℂ → ℂ → ℂ) (P : LaurentSeries ℂ) : Prop :=
  ∀ p ∉ R, HasCircleResidue (fun z => kernel dx dy p z (σ a z) * deriv (σ a) z * G z (σ a z)) a
    ((ofPowerSeries ℤ ℂ (C.kernelSeries dy a * C.integralSeries a p) * P).coeff 0)

variable {C}

namespace RecursionSeries

theorem add (h : C.RecursionSeries dy a G P) (h' : C.RecursionSeries dy a G' P') :
    C.RecursionSeries dy a (fun q q' => G q q' + G' q q') (P + P') := fun p hp => by
  rw [mul_add, coeff_add]
  exact ((h p hp).add (h' p hp)).congr (.of_forall fun z => mul_add _ _ _)

theorem const_mul (r : ℂ) (h : C.RecursionSeries dy a G P) :
    C.RecursionSeries dy a (fun q q' => r * G q q') (HahnSeries.C r * P) := fun p hp => by
  rw [coeff_mul_C_mul]
  exact ((h p hp).const_mul r).congr (.of_forall fun z => mul_left_comm _ _ _)

theorem zero : C.RecursionSeries dy a (fun _ _ => 0) 0 := fun p _ => by
  simpa using hasCircleResidue_analytic (f := fun _ => 0) (a := a.1) analyticAt_const

theorem sum {κ : Type*} (s : Finset κ) {G : κ → ℂ → ℂ → ℂ} {P : κ → LaurentSeries ℂ}
    (h : ∀ i ∈ s, C.RecursionSeries dy a (G i) (P i)) :
    C.RecursionSeries dy a (fun q q' => ∑ i ∈ s, G i q q') (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Only the values at conjugate points near the ramification point, but not there, matter. -/
theorem congr (h : C.RecursionSeries dy a G P)
    (h' : ∀ᶠ z in 𝓝[≠] a.1, G' z (σ a z) = G z (σ a z)) : C.RecursionSeries dy a G' P :=
  fun p hp => (h p hp).congr (h'.mono fun _ hz => congrArg _ hz)

/-- Only finitely many terms of the series matter. -/
theorem congr_series (h : C.RecursionSeries dy a G P) (h' : P - P' ∈ orderGE 1) :
    C.RecursionSeries dy a G P' := fun p hp => by
  have h1 := mul_mem_orderGE (ofPowerSeries_mem_orderGE
    (C.kernelSeries dy a * C.integralSeries a p)) h' 0 (by norm_num)
  rw [mul_sub, coeff_sub, sub_eq_zero] at h1
  exact h1 ▸ h p hp

end RecursionSeries

variable (hω : IsGenusZeroInvariants dx dy R σ ω)

include hω in
/-- The series of a product of two one-forms. -/
theorem recursionSeries_mul {φ φ' : ℂ → ℂ} (h : C.FormParts a φ P) (h' : C.FormParts a φ' P') :
    C.RecursionSeries dy a (fun q q' => φ q * φ' q') (P * P') := fun _ hp =>
  C.hasCircleResidue_kernel_mul (hω.2.1 a a.2).2.1 (hω.1.2.1 a a.2).1 (hω.1.2.1 a a.2).2 hp h h'

include hω in
/-- The series of a product of two one-forms, up to terms that do not matter. -/
theorem recursionSeries_mul_of_sub_mem {φ φ' : ℂ → ℂ} {N : ℕ} {Q Q' : LaurentSeries ℂ} (hN : 0 < N)
    (h : C.FormParts a φ P) (h' : C.FormParts a φ' P') (hP : P - Q ∈ orderGE N)
    (hP' : P' - Q' ∈ orderGE N) (hQ : Q ∈ orderGE (1 - N)) (hQ' : Q' ∈ orderGE (1 - N)) :
    C.RecursionSeries dy a (fun q q' => φ q * φ' q') (Q * Q') := by
  refine (C.recursionSeries_mul hω h h').congr_series ?_
  have h2 : P' ∈ orderGE (1 - N) := by
    rw [← sub_add_cancel P' Q']
    exact Submodule.add_mem _ (orderGE_antitone (by omega) hP') hQ'
  have h3 : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [h3]
  exact Submodule.add_mem _ (orderGE_antitone (by omega) (mul_mem_orderGE hP h2))
    (orderGE_antitone (by omega) (mul_mem_orderGE hQ hP'))

variable (C dy) in
/-- The sum of the products of one-forms with the numbers as coefficients. -/
def numberSum (N g n : ℕ) (p : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n → R × Fin N, number (C.kernelSeries dy) C.regularCoeff g n (index ∘ i) *
    ∏ l, C.evenForm (index (i l)) (p l)

include hω in
/-- **The even part of an invariant** in its first point. -/
theorem exists_formParts {k m N : ℕ} (hkm : ¬(k = 0 ∧ m = 0)) (hN : 3 * k + (m + 1) ≤ N)
    (ih : 2 ≤ 2 * k + m → ∀ p, (∀ l, p l ∉ R) → ω k (m + 1) p = C.numberSum dy N k (m + 1) p)
    {p : Fin m → ℂ} (hp : ∀ l, p l ∉ R) (a : R) :
    ∃ P, C.FormParts a (fun q => ω k (m + 1) (Fin.cons q p)) P ∧
      P - ∑ i : Fin m → R × Fin N, HahnSeries.C (∏ l, C.evenForm (index (i l)) (p l)) *
        factor (C.kernelSeries dy) C.regularCoeff k (index ∘ i) a ∈ orderGE N := by
  classical
  by_cases hm : k = 0 ∧ m = 1
  · obtain ⟨rfl, rfl⟩ := hm
    refine ⟨_, (C.formParts_bergman a (hp 0)).congr ?_, ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (isOpen_ne.mem_nhds (ne_of_mem_of_not_mem a.2 (hp 0)))] with q (hq : q ≠ p 0)
      rw [hω.2.2.1 _ hq, deriv_pointTest, one_div, ← neg_sub, neg_sq]
      rfl
    · have h1 (b : R) (m : Fin N) : factor (C.kernelSeries dy) C.regularCoeff 0
          (index ∘ (Equiv.funUnique (Fin 1) (R × Fin N)).symm (b, m)) a =
            if b = a then single (m : ℤ) 1 else 0 := by
        rw [factor, dif_pos ⟨rfl, rfl⟩]
        split_ifs with hb
        exacts [if_pos hb, if_neg hb]
      convert ofPowerSeries_sub_sum_mem_orderGE (PowerSeries.mk fun m => C.evenForm (a, m) (p 0)) N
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
  · refine ⟨_, (FormParts.sum Finset.univ fun (i : Fin (m + 1) → R × Fin N) _ =>
      (C.formParts_evenForm (index (i 0)) a).const_mul
      (number (C.kernelSeries dy) C.regularCoeff k (m + 1) (index ∘ i) *
        ∏ l : Fin m, C.evenForm (index (i l.succ)) (p l))).congr ?_, ?_⟩
    · filter_upwards [eventually_notMem R a] with q hq
      rw [ih (by omega) _ (Fin.cases hq hp), numberSum]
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
        rw [← Fin.comp_cons, map_mul, mul_comm (HahnSeries.C (number _ _ _ _ _)), mul_assoc]
        rfl
      · refine fun j hj => exists_index_eq (not_le.1 fun hj' => hj ?_)
        rw [number_eq_zero (by omega), map_zero, zero_mul]
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        omega

/-- The order of the even part of a form. -/
theorem sum_factor_mem_orderGE {k m N : ℕ} (hkm : ¬(k = 0 ∧ m = 0)) (hN : 3 * k + m ≤ N)
    (r : (Fin m → R × Fin N) → ℂ) (a : R) :
    ∑ i, HahnSeries.C (r i) * factor (C.kernelSeries dy) C.regularCoeff k (index ∘ i) a ∈
      orderGE (1 - N) :=
  Submodule.sum_mem _ fun i _ => C_mul_mem_orderGE _ (orderGE_antitone (by omega)
    (factor_mem_orderGE hkm (fun h5 i' hi' => number_eq_zero h5 hi') (index ∘ i) a trivial))

variable {g n N : ℕ} {p : Fin n → ℂ}

include hω in
/-- The terms of the recursion with a product of two invariants. -/
theorem recursionSeries_apply_mul (hN : 3 * g + (n + 1) ≤ N)
    (ih : ∀ h' n', 2 * h' + n' < 2 * g + n → 2 ≤ 2 * h' + n' → 3 * h' + (n' + 1) ≤ N →
      ∀ p, (∀ l, p l ∉ R) → ω h' (n' + 1) p = C.numberSum dy N h' (n' + 1) p)
    (hp : ∀ l, p l ∉ R) (a : R) (k : Fin (g + 1)) (J : Finset (Fin n))
    (hJ : ¬((k.1 = 0 ∧ J.card = 0) ∨ (k.1 = g ∧ J.card = n))) :
    C.RecursionSeries dy a (fun q q' => ω k (J.card + 1) (Fin.cons q (J.subtuple p)) *
        ω (g - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple p)))
      (∑ i : Fin n → R × Fin N, HahnSeries.C (∏ l, C.evenForm (index (i l)) (p l)) *
        (factor (C.kernelSeries dy) C.regularCoeff k (J.subtuple (index ∘ i)) a *
          factor (C.kernelSeries dy) C.regularCoeff (g - k) (Jᶜ.subtuple (index ∘ i)) a)) := by
  have h1 := k.isLt
  have h2 : J.card + Jᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  obtain ⟨P, hP, hP'⟩ := C.exists_formParts hω (k := k) (m := J.card) (N := N) (by omega)
    (by omega) (fun h3 => ih _ _ (by omega) h3 (by omega)) (p := J.subtuple p) (fun l => hp _) a
  obtain ⟨Q, hQ, hQ'⟩ := C.exists_formParts hω (k := g - k) (m := Jᶜ.card) (N := N) (by omega)
    (by omega) (fun h3 => ih _ _ (by omega) h3 (by omega)) (p := Jᶜ.subtuple p) (fun l => hp _) a
  convert C.recursionSeries_mul_of_sub_mem hω (by omega) hP hQ hP' hQ'
    (C.sum_factor_mem_orderGE (by omega) (by omega) _ a)
    (C.sum_factor_mem_orderGE (by omega) (by omega) _ a) using 1
  rw [sum_subtuple_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← prod_subtuple_mul J, map_mul]
  exact mul_mul_mul_comm _ _ _ _

include hω in
/-- The term of the recursion with an invariant at two conjugate points. -/
theorem recursionSeries_apply (hg : g ≠ 0) (hN : 3 * g + (n + 1) ≤ N)
    (ih : ∀ h' n', 2 * h' + n' < 2 * g + n → 2 ≤ 2 * h' + n' → 3 * h' + (n' + 1) ≤ N →
      ∀ p, (∀ l, p l ∉ R) → ω h' (n' + 1) p = C.numberSum dy N h' (n' + 1) p)
    (hp : ∀ l, p l ∉ R) (a : R) :
    C.RecursionSeries dy a (fun q q' => ω (g - 1) (n + 2) (Fin.cons q (Fin.cons q' p)))
      (∑ i : Fin n → R × Fin N, HahnSeries.C (∏ l, C.evenForm (index (i l)) (p l)) *
        double (C.kernelSeries dy) C.regularCoeff g (index ∘ i) a) := by
  have hσ := hω.2.1 a a.2
  by_cases hm : g = 1 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := hm
    rw [Fintype.sum_unique, double, if_neg one_ne_zero, if_pos ⟨rfl, rfl⟩, Fin.prod_univ_zero,
      RingHom.map_one, one_mul]
    refine RecursionSeries.congr (G := fun q q' => 1 / (q - q') ^ 2) (fun p hp =>
      C.hasCircleResidue_kernel_bergman hσ.2.1 (hω.1.2.1 a a.2).1 (hω.1.2.1 a a.2).2 hp) ?_
    filter_upwards [hσ.eventually_ne] with z hz
    exact hω.2.2.1 _ hz.1.symm
  · have h1 := RecursionSeries.sum Finset.univ fun (i : Fin (n + 2) → R × Fin N) _ =>
      (C.recursionSeries_mul hω (C.formParts_evenForm (index (i 0)) a)
        (C.formParts_evenForm (index (i 1)) a)).const_mul
          (number (C.kernelSeries dy) C.regularCoeff (g - 1) (n + 2) (index ∘ i) *
            ∏ l : Fin n, C.evenForm (index (i l.succ.succ)) (p l))
    convert h1.congr (G' := fun q q' => ω (g - 1) (n + 2) (Fin.cons q (Fin.cons q' p))) ?_ using 1
    · rw [sum_cons, sum_cons]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [double, if_neg hg, if_neg hm,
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
    · filter_upwards [hσ.eventually_notMem R] with z hz
      rw [ih (g - 1) (n + 1) (by omega) (by omega) (by omega) _
        (Fin.cases hz.1 (Fin.cases hz.2 hp)), numberSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.succ_zero_eq_one]
      ring

/-- The bracket of the recursion, the splittings being given by their numbers of points. -/
theorem bracket_eq_sum (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) (g : ℕ) {n : ℕ} (p : Fin n → ℂ)
    (z w : ℂ) : bracket ω g p z w =
      (if g = 0 then 0 else ω (g - 1) (n + 2) (Fin.cons z (Fin.cons w p))) +
        ∑ k : Fin (g + 1), ∑ J : Finset (Fin n),
          if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = g ∧ J.card = n) then 0 else
            ω k (J.card + 1) (Fin.cons z (J.subtuple p)) *
              ω (g - k) (Jᶜ.card + 1) (Fin.cons w (Jᶜ.subtuple p)) := by
  classical
  have h (J : Finset (Fin n)) : J = Finset.univ ↔ J.card = n := by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  rw [bracket, Finset.sum_range]
  simp only [h, ← Finset.card_eq_zero]
  rfl

include hω in
/-- The terms of the recursion. -/
theorem recursionSeries_bracket (hN : 3 * g + (n + 1) ≤ N)
    (ih : ∀ h' n', 2 * h' + n' < 2 * g + n → 2 ≤ 2 * h' + n' → 3 * h' + (n' + 1) ≤ N →
      ∀ p, (∀ l, p l ∉ R) → ω h' (n' + 1) p = C.numberSum dy N h' (n' + 1) p)
    (hp : ∀ l, p l ∉ R) (a : R) :
    C.RecursionSeries dy a (bracket ω g p)
      (∑ i : Fin n → R × Fin N, HahnSeries.C (∏ l, C.evenForm (index (i l)) (p l)) *
        bracketSeries (C.kernelSeries dy) C.regularCoeff g (index ∘ i) a) := by
  have h1 : C.RecursionSeries dy a (fun q q' => if g = 0 then 0 else
      ω (g - 1) (n + 2) (Fin.cons q (Fin.cons q' p)))
      (∑ i : Fin n → R × Fin N, HahnSeries.C (∏ l, C.evenForm (index (i l)) (p l)) *
        double (C.kernelSeries dy) C.regularCoeff g (index ∘ i) a) := by
    by_cases hg : g = 0
    · simpa [hg, double] using RecursionSeries.zero
    · simpa only [if_neg hg] using C.recursionSeries_apply hω hg hN ih hp a
  have h2 (k : Fin (g + 1)) (J : Finset (Fin n)) : C.RecursionSeries dy a (fun q q' =>
        if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = g ∧ J.card = n) then 0 else
          ω k (J.card + 1) (Fin.cons q (J.subtuple p)) *
            ω (g - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple p)))
      (∑ i : Fin n → R × Fin N, HahnSeries.C (∏ l, C.evenForm (index (i l)) (p l)) *
        if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = g ∧ J.card = n) then 0 else
          factor (C.kernelSeries dy) C.regularCoeff k (J.subtuple (index ∘ i)) a *
            factor (C.kernelSeries dy) C.regularCoeff (g - k) (Jᶜ.subtuple (index ∘ i)) a) := by
    by_cases hJ : (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = g ∧ J.card = n)
    · simpa only [if_pos hJ, mul_zero, Finset.sum_const_zero] using RecursionSeries.zero
    · simpa only [if_neg hJ] using C.recursionSeries_apply_mul hω hN ih hp a k J hJ
  convert h1.add (.sum Finset.univ fun k _ => .sum Finset.univ fun J _ => h2 k J) using 1
  · funext q q'
    exact bracket_eq_sum ω g p q q'
  · simp only [bracketSeries, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin n → R × Fin N))]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_comm)

variable (C dy) in
/-- The constant coefficient in the residue of the recursion. -/
theorem coeff_zero_kernelSeries_mul (hn : 2 < 2 * g + (n + 1)) (hN : 3 * g + (n + 1) ≤ N) (q : ℂ)
    (i : Fin n → R × ℕ) (a : R) :
    (ofPowerSeries ℤ ℂ (C.kernelSeries dy a * C.integralSeries a q) *
      bracketSeries (C.kernelSeries dy) C.regularCoeff g i a).coeff 0 =
        ∑ m : Fin N, C.evenForm (a, m) q *
          number (C.kernelSeries dy) C.regularCoeff g (n + 1) (Fin.cons (a, (m : ℕ)) i) := by
  have h1 (m : ℕ) : number (C.kernelSeries dy) C.regularCoeff g (n + 1) (Fin.cons (a, m) i) =
      (2 * (m : ℂ) + 1)⁻¹ * (ofPowerSeries ℤ ℂ (C.kernelSeries dy a) *
        bracketSeries (C.kernelSeries dy) C.regularCoeff g i a).coeff (-m) :=
    number_succ _ _ hn _
  have h2 (m : ℕ) : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * m).succ_ne_zero
  rw [mul_comm (C.kernelSeries dy a), map_mul, mul_assoc, coeff_zero_ofPowerSeries_mul (N := N)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [h1, integralSeries, PowerSeries.coeff_mk]
    ring
  · intro m hm
    refine (mul_eq_zero.1 ((h1 m).symm.trans (number_eq_zero hn ?_))).resolve_left
      (inv_ne_zero (h2 m))
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    omega

variable (C) in
include hω in
/-- **The invariants** are the sums of the products of the one-forms with the numbers of the
recursion as coefficients. -/
theorem apply_eq_numberSum {g n N : ℕ} (hn : 2 ≤ 2 * g + n) (hN : 3 * g + (n + 1) ≤ N)
    (p : Fin (n + 1) → ℂ) (hp : ∀ l, p l ∉ R) : ω g (n + 1) p = C.numberSum dy N g (n + 1) p := by
  induction hM : 2 * g + n using Nat.strong_induction_on generalizing g n with
  | h M ih =>
    subst hM
    obtain ⟨v, hv, h0⟩ := hω.2.2.2 g n hn p hp
    have h1 (a : R) := (hv a a.2).unique ((C.recursionSeries_bracket hω hN
      (fun h' n' h1 h2 h3 p hp => ih _ h1 h2 h3 p hp rfl) (p := Fin.tail p) (fun l => hp _) a
        (p 0) (hp 0)).hasResidue)
    rw [h0, ← Finset.sum_coe_sort]
    refine (Finset.sum_congr rfl fun a _ => h1 a).trans ?_
    simp only [Finset.mul_sum, coeff_sum, coeff_mul_C_mul,
      C.coeff_zero_kernelSeries_mul dy (show 2 < 2 * g + (n + 1) by omega) hN]
    rw [Finset.sum_comm, numberSum, sum_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_succ, Fin.comp_cons, mul_comm, mul_comm (C.evenForm (a, (m : ℕ)) _),
      mul_assoc]
    rfl

end Plane.RootCoordinates

/-- **The invariants of a curve of genus zero are symmetric** in their `n` points, if
`2g - 2 + n > 0`. -/
theorem IsGenusZeroInvariants.apply_comp_perm {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (hω : IsGenusZeroInvariants dx dy R σ ω) {g n : ℕ}
    (hn : 2 < 2 * g + n) (π : Equiv.Perm (Fin n)) {p : Fin n → ℂ} (hp : ∀ i, p i ∉ R) :
    ω g n (p ∘ π) = ω g n p := by
  obtain - | n := n
  · exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨C⟩ := Plane.nonempty_rootCoordinates hω.2.1
  rw [C.apply_eq_numberSum hω (by omega) le_rfl (p ∘ π) fun i => hp (π i),
    C.apply_eq_numberSum hω (by omega) le_rfl p hp, Plane.RootCoordinates.numberSum,
    Plane.RootCoordinates.numberSum]
  refine Fintype.sum_equiv (π.arrowCongr (Equiv.refl _)) _ _ fun i => ?_
  have h2 : π.arrowCongr (Equiv.refl _) i = i ∘ π.symm := rfl
  rw [h2, ← Function.comp_assoc, Symmetry.number_comp_perm C.regularCoeff_comm]
  refine congrArg _ (Fintype.prod_equiv π _ _ fun k => ?_)
  simp

end TopologicalRecursion
