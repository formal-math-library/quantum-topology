/-
The points of a countable zero set of integer polynomials are bounded.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.RootBound.Shear
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Elimination

After a shear one polynomial of a system is monic up to a constant in the first variable. A point
of the other coordinates is below a zero of the system if and only if its resultants with the sums
`∑ t ^ j * f j` vanish at it, for enough natural numbers `t`: a root that is no common zero kills
few of them. So a countable zero set projects onto one, and induction bounds all its points.

## Main results

* `LowDimensionalTopology.RootBound.exists_eliminated`
* `LowDimensionalTopology.RootBound.norm_le_of_countable`
-/

open MvPolynomial Finset Set

noncomputable section

namespace LowDimensionalTopology.RootBound

variable {n : ℕ}

/-- A root of a polynomial whose leading coefficient is at least one in absolute value. -/
theorem norm_root_le {P : Polynomial ℂ} {e : ℕ} {A : ℝ} (he : P.natDegree ≤ e)
    (hlead : 1 ≤ ‖P.coeff e‖) (hA : 0 ≤ A) (hc : ∀ i < e, ‖P.coeff i‖ ≤ A) {r : ℂ}
    (hr : P.IsRoot r) : ‖r‖ ≤ 1 + e * A := by
  rcases le_or_gt ‖r‖ 1 with h | h
  · have : (0 : ℝ) ≤ e * A := by positivity
    linarith
  have hsum : P.coeff e * r ^ e = -∑ i ∈ Finset.range e, P.coeff i * r ^ i := by
    have h0 := hr.eq_zero
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le he), sum_range_succ] at h0
    linear_combination h0
  cases e with
  | zero =>
    exfalso
    rw [sum_range_zero, neg_zero, pow_zero, mul_one] at hsum
    rw [hsum, norm_zero] at hlead
    norm_num at hlead
  | succ e =>
    have h1 : ‖r‖ ^ (e + 1) ≤ ((e + 1 : ℕ) : ℝ) * A * ‖r‖ ^ e := by
      calc ‖r‖ ^ (e + 1) ≤ ‖P.coeff (e + 1)‖ * ‖r‖ ^ (e + 1) :=
            le_mul_of_one_le_left (by positivity) hlead
        _ = ‖∑ i ∈ Finset.range (e + 1), P.coeff i * r ^ i‖ := by
            rw [← norm_pow, ← norm_mul, hsum, norm_neg]
        _ ≤ ∑ i ∈ Finset.range (e + 1), A * ‖r‖ ^ e := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
            rw [norm_mul, norm_pow]
            exact mul_le_mul (hc i (Finset.mem_range.1 hi))
              (pow_le_pow_right₀ h.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (by positivity)
              hA
        _ = _ := by simp [sum_const, mul_assoc]
    rw [pow_succ, mul_comm] at h1
    have := le_of_mul_le_mul_right h1 (by positivity)
    linarith

/-- A root that is no common zero kills few of the sums `∑ t ^ j * f j`. -/
theorem exists_common_root {J e : ℕ} {P : Polynomial ℂ} (he : P.natDegree ≤ e) (hP : P ≠ 0)
    (f : Fin J → Polynomial ℂ) (h : ∀ t : Fin (e * J + 1), ∃ r, P.IsRoot r ∧
      (∑ j : Fin J, ((t : ℕ) : ℂ) ^ (j : ℕ) * (f j).eval r) = 0) :
    ∃ r, P.IsRoot r ∧ ∀ j, (f j).eval r = 0 := by
  classical
  by_contra hno
  push Not at hno
  choose r hr hsum using h
  have hkill : ∀ x ∈ P.roots.toFinset,
      #({t : Fin (e * J + 1) | r t = x} : Finset _) ≤ J := fun x hx => by
    obtain ⟨j₀, hj₀⟩ := hno x (Polynomial.mem_roots'.1 (Multiset.mem_toFinset.1 hx)).2
    set Q : Polynomial ℂ := ∑ j : Fin J, Polynomial.C ((f j).eval x) * Polynomial.X ^ (j : ℕ)
    have hQ : Q ≠ 0 := fun h0 => hj₀ <| by
      have := congrArg (Polynomial.coeff · (j₀ : ℕ)) h0
      simpa [Q, Polynomial.finsetSum_coeff, Fin.val_inj, eq_comm] using this
    have hdeg : Q.natDegree ≤ J := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le
    refine le_trans (card_le_card_of_injOn (t := Q.roots.toFinset) (fun t => ((t : ℕ) : ℂ)) ?_ ?_)
      ((Q.roots.toFinset_card_le).trans ((Q.card_roots').trans hdeg))
    · intro t ht
      simp only [coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def,
        Polynomial.eval_finsetSum]
      refine (sum_congr rfl fun j _ => ?_).trans (hsum t)
      rw [Polynomial.eval_C_mul, Polynomial.eval_pow, Polynomial.eval_X, ht, mul_comm]
    · intro a _ b _ hab
      exact Fin.ext (Nat.cast_injective hab)
  have := card_le_mul_card_image_of_maps_to (s := (univ : Finset (Fin (e * J + 1))))
    (t := P.roots.toFinset) (f := r)
    (fun t _ => Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2 ⟨hP, hr t⟩)) J hkill
  rw [card_univ, Fintype.card_fin] at this
  have h2 := Nat.mul_le_mul_left J ((P.roots.toFinset_card_le).trans (P.card_roots'.trans he))
  rw [mul_comm e J] at this
  omega

/-- A power of the complex numbers is uncountable. -/
theorem uncountable_pi (n : ℕ) : ¬(univ : Set (Fin (n + 1) → ℂ)).Countable := fun h =>
  not_countable_complex (by
    have := h.image fun x => x 0
    rwa [image_univ, (Function.surjective_eval (β := fun _ => ℂ) 0).range_eq] at this)

/-- The arithmetic of one elimination. -/
private theorem arith {K : ℕ} (hK : 2 ≤ K) :
    (K + K) * K ≤ K ^ 7 ∧ K * K + 1 ≤ K ^ 7 ∧
      (K + K) ^ (K + K) * ((K * K) ^ K * K * (2 ^ K * (K + 1) ^ K)) ^ (K + K) ≤ 2 ^ K ^ 7 ∧
      (K + 1) * (2 + K * (2 ^ K * (K + 1) ^ K)) ≤ 2 ^ (4 * K ^ 2) := by
  have h1 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
  have h2 : K + K ≤ 2 ^ (2 * K) := by
    refine le_trans ?_ (Nat.lt_two_pow_self (n := 2 * K)).le
    omega
  have h3 : K * K ≤ 2 ^ (2 * K) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h4 : 2 ^ K * (K + 1) ^ K ≤ 2 ^ (K + K * K) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 K)
  have h5 : (K * K) ^ K * K * (2 ^ K * (K + 1) ^ K) ≤ 2 ^ (2 * K * K + K + (K + K * K)) := by
    rw [pow_add, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h3 K) (by omega)) h4
  have h16 : 16 ≤ K ^ 4 := by simpa using Nat.pow_le_pow_left hK 4
  have h17 : 16 * K ^ 3 ≤ K ^ 7 := by
    rw [show K ^ 7 = K ^ 4 * K ^ 3 by ring]
    exact Nat.mul_le_mul_right _ h16
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · calc (K + K) ^ (K + K) * ((K * K) ^ K * K * (2 ^ K * (K + 1) ^ K)) ^ (K + K)
        ≤ (2 ^ (2 * K)) ^ (K + K) * (2 ^ (2 * K * K + K + (K + K * K))) ^ (K + K) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_left h5 _)
      _ = 2 ^ (2 * K * (K + K) + (2 * K * K + K + (K + K * K)) * (K + K)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ 2 ^ K ^ 7 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · calc (K + 1) * (2 + K * (2 ^ K * (K + 1) ^ K)) ≤ 2 ^ K * 2 ^ (2 * K + K * K + 1) := by
          refine Nat.mul_le_mul h1 ?_
          calc 2 + K * (2 ^ K * (K + 1) ^ K) ≤ 2 + 2 ^ K * 2 ^ (K + K * K) :=
                Nat.add_le_add_left (Nat.mul_le_mul (by omega) h4) _
            _ = 2 + 2 ^ (2 * K + K * K) := by rw [← pow_add]; ring_nf
            _ ≤ 2 ^ (2 * K + K * K) + 2 ^ (2 * K + K * K) := by
                refine Nat.add_le_add_right ?_ _
                exact Nat.le_self_pow (by omega) 2
            _ = 2 ^ (2 * K + K * K + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (4 * K ^ 2) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **One variable less.** -/
theorem exists_eliminated {J K : ℕ} (hK : 2 ≤ K) (hJ : J ≤ K)
    (f : Fin J → MvPolynomial (Fin (n + 1)) ℤ) (hf : ∀ j, IsSized (f j) K (2 ^ K))
    (hV : {x : Fin (n + 1) → ℂ | ∀ j, MvPolynomial.aeval x (f j) = 0}.Countable) :
    ∃ (J' : ℕ) (g : Fin J' → MvPolynomial (Fin n) ℤ), J' ≤ K ^ 7 ∧
      (∀ t, IsSized (g t) (K ^ 7) (2 ^ K ^ 7)) ∧
      {y : Fin n → ℂ | ∀ t, MvPolynomial.aeval y (g t) = 0}.Countable ∧
      ∀ R : ℝ, 1 ≤ R → (∀ y : Fin n → ℂ, (∀ t, MvPolynomial.aeval y (g t) = 0) → ∀ i, ‖y i‖ ≤ R) →
        ∀ x : Fin (n + 1) → ℂ, (∀ j, MvPolynomial.aeval x (f j) = 0) →
          ∀ i, ‖x i‖ ≤ 2 ^ (4 * K ^ 2) * R ^ K := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, f j ≠ 0 := by
    by_contra h
    push Not at h
    refine uncountable_pi n (hV.mono fun x _ => ?_)
    simp [h]
  obtain ⟨c, a, hc, ha, hPdeg, hPlead⟩ := exists_shear hj₀
  set e := (f j₀).totalDegree
  have heK : e ≤ K := (hf j₀).degree_le
  set P : Fin J → Polynomial (MvPolynomial (Fin n) ℤ) := fun j =>
    finSuccEquiv ℤ n (shear c (f j))
  have hPsize : ∀ j i, IsSized ((P j).coeff i) K (2 ^ K * (K + 1) ^ K) := fun j i =>
    ((hf j).shear fun l => (hc l).trans heK).coeff_finSuccEquiv i
  have hPnat : ∀ j, (P j).natDegree ≤ K := fun j =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      by_contra h
      have := (totalDegree_coeff_finSuccEquiv_add_le _ i h).trans
        ((hf j).shear (T := K) fun l => (hc l).trans heK).degree_le
      omega
  set G : Fin (e * J + 1) → Polynomial (MvPolynomial (Fin n) ℤ) := fun t =>
    ∑ j : Fin J, Polynomial.C (C ((t : ℤ) ^ (j : ℕ))) * P j
  set g : Fin (e * J + 1) → MvPolynomial (Fin n) ℤ := fun t => (P j₀).resultant (G t) e K
  obtain ⟨harith₁, harith₂, harith₃, harith₄⟩ := arith hK
  -- a point is below a zero of the system if and only if the resultants vanish at it
  have hbelow : ∀ y : Fin n → ℂ, (∀ t, MvPolynomial.aeval y (g t) = 0) ↔
      ∃ r : ℂ, ∀ j, MvPolynomial.aeval (shearPoint c (Fin.cons r y)) (f j) = 0 := by
    intro y
    set φ : MvPolynomial (Fin n) ℤ →+* ℂ := (MvPolynomial.aeval y).toRingHom
    have hev : ∀ j r, ((P j).map φ).eval r =
        MvPolynomial.aeval (shearPoint c (Fin.cons r y)) (f j) := by
      intro j r
      rw [← aeval_shear]
      have : (Polynomial.evalRingHom r).comp ((Polynomial.mapRingHom φ).comp
          (finSuccEquiv ℤ n).toRingEquiv.toRingHom) =
          (MvPolynomial.aeval (Fin.cons r y : Fin (n + 1) → ℂ)).toRingHom := by
        refine ringHom_ext (fun z => ?_) fun i => ?_
        · simp [φ]
        · refine Fin.cases ?_ (fun l => ?_) i <;> simp [φ, finSuccEquiv_apply]
      exact RingHom.congr_fun this _
    have hlead : ((P j₀).map φ).coeff e = a := by
      simp [P, φ, Polynomial.coeff_map, hPlead]
    have hdeg : ((P j₀).map φ).natDegree = e :=
      le_antisymm (Polynomial.natDegree_map_le.trans hPdeg)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact_mod_cast ha))
    have hzero : ∀ t, MvPolynomial.aeval y (g t) = 0 ↔ ∃ r, ((P j₀).map φ).IsRoot r ∧
        ∑ j : Fin J, ((t : ℕ) : ℂ) ^ (j : ℕ) * ((P j).map φ).eval r = 0 := by
      intro t
      have hG : ∀ r, ((G t).map φ).eval r =
          ∑ j : Fin J, ((t : ℕ) : ℂ) ^ (j : ℕ) * ((P j).map φ).eval r := fun r => by
        simp [G, φ, Polynomial.map_sum, Polynomial.eval_finsetSum]
      have hGdeg : ((G t).map φ).natDegree ≤ K := Polynomial.natDegree_map_le.trans
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (hPnat j))
      have hres : φ (g t) = (a : ℂ) ^ K *
          (((P j₀).map φ).roots.map ((G t).map φ).eval).prod := by
        rw [show φ (g t) = _ from (Polynomial.resultant_map_map (P j₀) (G t) e K φ).symm]
        have := Polynomial.resultant_eq_prod_eval ((P j₀).map φ) ((G t).map φ) K hGdeg
          (IsAlgClosed.splits _)
        rwa [Polynomial.leadingCoeff, hdeg, hlead] at this
      change φ (g t) = 0 ↔ _
      rw [hres, mul_eq_zero, or_iff_right (pow_ne_zero K (Int.cast_ne_zero.2 ha)),
        Multiset.prod_eq_zero_iff, Multiset.mem_map]
      refine exists_congr fun r => and_congr ?_ (by rw [hG])
      rw [Polynomial.mem_roots']
      exact and_iff_right fun h => ha (by rw [h] at hlead; simpa using hlead.symm)
    refine ⟨fun h => ?_, fun ⟨r, hr⟩ t => (hzero t).2 ⟨r, (hev j₀ r).trans (hr j₀), ?_⟩⟩
    · obtain ⟨r, -, hr⟩ := exists_common_root hdeg.le
        (fun h0 => ha (by rw [h0] at hlead; simpa using hlead.symm))
        (fun j => (P j).map φ) fun t => (hzero t).1 (h t)
      exact ⟨r, fun j => (hev j r).symm.trans (hr j)⟩
    · exact sum_eq_zero fun j _ => by rw [hev, hr, mul_zero]
  refine ⟨e * J + 1, g, (Nat.add_le_add_right (Nat.mul_le_mul heK hJ) 1).trans harith₂,
    fun t => ?_, ?_, fun R hR hbound x hx i => ?_⟩
  · -- the size of a resultant
    have hT : 1 ≤ (K * K) ^ K * K := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hGsize : ∀ i, IsSized ((G t).coeff i) K
        ((K * K) ^ K * K * (2 ^ K * (K + 1) ^ K)) := fun i => by
      rw [Polynomial.finsetSum_coeff]
      refine (IsSized.sum (d := K) (S := (K * K) ^ K * (2 ^ K * (K + 1) ^ K)) fun j _ => ?_).mono
        le_rfl ?_
      · rw [Polynomial.coeff_C_mul]
        refine ((IsSized.const _).mul (hPsize j i)).mono (by simp) (Nat.mul_le_mul_right _ ?_)
        rw [Int.natAbs_pow, Int.natAbs_natCast]
        refine (Nat.pow_le_pow_left ((Nat.lt_succ_iff.1 t.2).trans (Nat.mul_le_mul heK hJ)) _).trans
          (Nat.pow_le_pow_right (by positivity) (j.2.le.trans hJ))
      · rw [card_univ, Fintype.card_fin, mul_comm ((K * K) ^ K) K, mul_assoc K]
        exact Nat.mul_le_mul_right _ hJ
    have hentry : ∀ i j, IsSized (Polynomial.sylvester (P j₀) (G t) e K i j) K
        ((K * K) ^ K * K * (2 ^ K * (K + 1) ^ K)) := fun i j => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
        split_ifs
      exacts [hGsize _, IsSized.zero _ _,
        (hPsize j₀ _).mono le_rfl (le_mul_of_one_le_left (Nat.zero_le _) hT), IsSized.zero _ _]
    refine (IsSized.det hentry).mono ?_ ?_
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right heK _)).trans harith₁
    · rw [Fintype.card_fin]
      refine le_trans ?_ harith₃
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.add_le_add_right heK _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right heK _)))
        (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity))
          (Nat.add_le_add_right heK _))
  · refine (hV.image fun x j => x j.succ - c j * x 0).mono fun y hy => ?_
    obtain ⟨r, hr⟩ := (hbelow y).1 hy
    exact ⟨_, hr, funext fun j => by simp [shearPoint]⟩
  · set y : Fin n → ℂ := fun j => x j.succ - c j * x 0
    have hxy : shearPoint c (Fin.cons (x 0) y) = x := funext fun i =>
      Fin.cases (by simp [shearPoint]) (fun j => by simp [shearPoint, y]) i
    have hy := hbound y ((hbelow y).2 ⟨x 0, fun j => by rw [hxy]; exact hx j⟩)
    -- the first coordinate is a root
    set φ : MvPolynomial (Fin n) ℤ →+* ℂ := (MvPolynomial.aeval y).toRingHom
    have hroot : ((P j₀).map φ).IsRoot (x 0) := by
      have : (Polynomial.evalRingHom (x 0)).comp ((Polynomial.mapRingHom φ).comp
          (finSuccEquiv ℤ n).toRingEquiv.toRingHom) =
          (MvPolynomial.aeval (Fin.cons (x 0) y : Fin (n + 1) → ℂ)).toRingHom := by
        refine ringHom_ext (fun z => ?_) fun i => ?_
        · simp [φ]
        · refine Fin.cases ?_ (fun l => ?_) i <;> simp [φ, finSuccEquiv_apply]
      refine (RingHom.congr_fun this _).trans ?_
      show MvPolynomial.aeval _ _ = 0
      rw [aeval_shear, hxy]
      exact hx j₀
    have hRK : (1 : ℝ) ≤ R ^ K := one_le_pow₀ hR
    have hlead1 : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs ha
    have h0 : ‖x 0‖ ≤ 1 + e * ((2 ^ K * (K + 1) ^ K : ℕ) * R ^ K) :=
      norm_root_le (Polynomial.natDegree_map_le.trans hPdeg)
        (by simpa [P, φ, Polynomial.coeff_map, hPlead] using hlead1) (by positivity)
        (fun i _ => by
          rw [Polynomial.coeff_map]
          exact (hPsize j₀ i).norm_aeval_le hR hy) hroot
    have hb : ‖x i‖ ≤ ((K + 1) * (2 + K * (2 ^ K * (K + 1) ^ K)) : ℕ) * R ^ K := by
      push_cast at h0 ⊢
      set S : ℝ := 2 ^ K * (K + 1) ^ K
      have hS : 0 ≤ S := by positivity
      have heR : (e : ℝ) ≤ K := Nat.cast_le.2 heK
      have h0' : ‖x 0‖ ≤ (1 + K * S) * R ^ K := by nlinarith [mul_nonneg hS (zero_le_one.trans hRK)]
      refine Fin.cases ?_ (fun l => ?_) i
      · refine h0'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        nlinarith [mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) hS]
      · have hl : x l.succ = y l + c l * x 0 := by simp [y]
        have hcl : ((c l : ℕ) : ℝ) ≤ K := Nat.cast_le.2 ((hc l).trans heK)
        rw [hl]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_natCast]
        have hyl : ‖y l‖ ≤ R ^ K := (hy l).trans (le_self_pow₀ hR (by omega))
        nlinarith [mul_le_mul hcl h0' (norm_nonneg _) (Nat.cast_nonneg K),
          mul_nonneg hS (zero_le_one.trans hRK)]
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast harith₄

/-- **The points of a countable zero set are bounded.** -/
theorem norm_le_of_countable : ∀ {n J K : ℕ}, 2 ≤ K → J ≤ K →
    ∀ f : Fin J → MvPolynomial (Fin n) ℤ, (∀ j, IsSized (f j) K (2 ^ K)) →
    {x : Fin n → ℂ | ∀ j, MvPolynomial.aeval x (f j) = 0}.Countable →
    ∀ x : Fin n → ℂ, (∀ j, MvPolynomial.aeval x (f j) = 0) →
      ∀ i, ‖x i‖ ≤ 2 ^ K ^ 11 ^ n := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ i => i.elim0
  | succ n ih =>
    intro J K hK hJ f hf hV x hx i
    obtain ⟨J', g, hJ', hg, hW, hstep⟩ := exists_eliminated hK hJ f hf hV
    have hK7 : 2 ≤ K ^ 7 := hK.trans (Nat.le_self_pow (by norm_num) K)
    refine (hstep _ (one_le_pow₀ one_le_two) (fun y hy => ih hK7 hJ' g hg hW y hy) x hx i).trans ?_
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ one_le_two ?_
    have hK1 : 1 ≤ K := by omega
    have hm : 1 ≤ 11 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have e1 : 4 * K ^ 2 ≤ K ^ (7 * 11 ^ n + 1) := by
      calc 4 * K ^ 2 ≤ K ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ K ^ (7 * 11 ^ n + 1) := by
            rw [← pow_add]
            exact Nat.pow_le_pow_right hK1 (by omega)
    calc 4 * K ^ 2 + (K ^ 7) ^ 11 ^ n * K
        ≤ K ^ (7 * 11 ^ n + 1) + K ^ (7 * 11 ^ n + 1) := by
          refine Nat.add_le_add e1 (le_of_eq ?_)
          rw [← pow_mul, ← pow_succ]
      _ ≤ K ^ (7 * 11 ^ n + 2) := by
          rw [pow_succ _ (7 * 11 ^ n + 1), ← mul_two]
          exact Nat.mul_le_mul_left _ hK
      _ ≤ K ^ 11 ^ (n + 1) := Nat.pow_le_pow_right hK1 (by rw [pow_succ]; omega)

end LowDimensionalTopology.RootBound

end
