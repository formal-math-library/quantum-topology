import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.DoubleSeries
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Entry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.MacMahon

/-!
# The cut state sum in all colours at once

The state sums of a diagram with one cycle of edges, cut on an edge with label zero, are the
specialisations at `x = N h` of one series in `x` and `h`. At `h = 0` this series is a unit times
the inverse of `det (1 - M)`, `M` the matrix of the crossings with a zero column at the cut.
-/

noncomputable section

open Finset PowerSeries

namespace Canon.MelvinMorton

open Canon.FiniteType.WKnot (masterTerm)
open KnotPolynomial (expUnit constantCoeff_expUnit expUnit_zpow)

variable (D : LinkDiagram) {R S : Type*} [CommRing R] [CommRing S] (A Z : Rˣ)
  (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool)

/-- The weight of a labelling in a variable colour, the cut edge unweighted. -/
def colourStateWeight (l : Fin D.numCrossings × Bool → ℕ) : R :=
  D.stateWeight (colourWeight A Z) (Function.update (fun v => edgeWeight A Z (s v)) v₀ 1) l

/-- The labellings with all labels below `K` and label `a` on the cut edge. -/
def labelBox (a K : ℕ) : Finset (Fin D.numCrossings × Bool → ℕ) :=
  (Fintype.piFinset fun _ => range K).filter fun l => l v₀ = a

/-- The labellings with all labels below `K` and label zero on the cut edge. -/
def cutBox (K : ℕ) : Finset (Fin D.numCrossings × Bool → ℕ) := labelBox D v₀ 0 K

/-- The labels are conserved at every crossing and the lower strand does not rise. -/
def IsFlow (l : Fin D.numCrossings × Bool → ℕ) : Prop :=
  ∀ c, l (D.nextVisit (c, false)) ≤ l (c, false) ∧
    l (D.nextVisit (c, false)) + l (D.nextVisit (c, true)) = l (c, false) + l (c, true)

variable {D v₀}

/-- The labellings of a box have all labels below the bound and the given one on the cut edge. -/
theorem mem_labelBox {a K : ℕ} {l : Fin D.numCrossings × Bool → ℕ} :
    l ∈ labelBox D v₀ a K ↔ (∀ v, l v < K) ∧ l v₀ = a := by simp [labelBox]

/-- The labellings of a cut box have all labels below the bound and zero on the cut edge. -/
theorem mem_cutBox {K : ℕ} {l : Fin D.numCrossings × Bool → ℕ} :
    l ∈ cutBox D v₀ K ↔ (∀ v, l v < K) ∧ l v₀ = 0 := mem_labelBox

/-- A ring map takes the weight at two units to the weight at their images. -/
theorem map_colourStateWeight (φ : R →+* S) (l : Fin D.numCrossings × Bool → ℕ) :
    φ (colourStateWeight D A Z s v₀ l) =
      colourStateWeight D (Units.map φ.toMonoidHom A) (Units.map φ.toMonoidHom Z) s v₀ l := by
  rw [colourStateWeight, colourStateWeight, LinkDiagram.stateWeight, LinkDiagram.stateWeight,
    map_mul, map_prod, map_prod]
  refine congrArg₂ _ (prod_congr rfl fun c _ => map_colourWeight _ _ φ _ _ _ _ _)
    (prod_congr rfl fun v _ => ?_)
  rcases eq_or_ne v v₀ with rfl | h
  · simp
  · simp [h, map_edgeWeight]

/-- A labelling that is no flow has weight zero. -/
theorem colourStateWeight_eq_zero {l : Fin D.numCrossings × Bool → ℕ} (h : ¬ IsFlow D l) :
    colourStateWeight D A Z s v₀ l = 0 := by
  obtain ⟨c, hc⟩ := not_forall.1 h
  rw [colourStateWeight, LinkDiagram.stateWeight, prod_eq_zero (mem_univ c), zero_mul]
  exact if_neg hc

variable (hcyc : ∀ v, ∃ k, (⇑D.nextVisit)^[k] v₀ = v)
include hcyc

/-- Above the label of the cut edge some edge steps down through every threshold. -/
theorem exists_step_down {l : Fin D.numCrossings × Bool → ℕ} {t : ℕ} (h₀ : l v₀ < t)
    {v : Fin D.numCrossings × Bool} (hv : t ≤ l v) :
    ∃ w, t ≤ l w ∧ l (D.nextVisit w) < t := by
  obtain ⟨k, hk⟩ : ∃ k, (⇑D.nextVisit)^[k] v = v₀ := by
    obtain ⟨j, rfl⟩ := hcyc v
    obtain ⟨p, hp, hper⟩ : ∃ p, 0 < p ∧ (⇑D.nextVisit)^[p] v₀ = v₀ :=
      ⟨orderOf D.nextVisit, orderOf_pos _, by
        rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
    refine ⟨p * (j + 1) - j, ?_⟩
    rw [← Function.iterate_add_apply,
      Nat.sub_add_cancel ((Nat.le_succ j).trans (Nat.le_mul_of_pos_left _ hp))]
    exact (Function.IsPeriodicPt.mul_const hper (j + 1))
  induction k generalizing v with
  | zero => obtain rfl : v = v₀ := hk; omega
  | succ k ih =>
    by_cases h : l (D.nextVisit v) < t
    · exact ⟨v, hv, h⟩
    · exact ih (not_lt.1 h) hk

omit hcyc in
/-- In a flow only lower strands step down. -/
theorem IsFlow.eq_lower_of_step_down {l : Fin D.numCrossings × Bool → ℕ} (hl : IsFlow D l)
    {w : Fin D.numCrossings × Bool} (h : l (D.nextVisit w) < l w) : w.2 = false := by
  obtain ⟨c, b⟩ := w
  cases b
  · rfl
  · have := hl c
    omega

/-- No label exceeds that of the cut edge by more than the total of the steps down. -/
theorem IsFlow.le_add_sum {l : Fin D.numCrossings × Bool → ℕ} (hl : IsFlow D l)
    (v : Fin D.numCrossings × Bool) :
    l v ≤ l v₀ + ∑ c, (l (c, false) - l (D.nextVisit (c, false))) := by
  refine Nat.sub_le_iff_le_add'.1 ?_
  calc l v - l v₀ = (Icc (l v₀ + 1) (l v)).card := by rw [Nat.card_Icc]; omega
    _ ≤ (univ.biUnion fun c => Ioc (l (D.nextVisit (c, false))) (l (c, false))).card := by
      refine card_le_card fun t ht => ?_
      obtain ⟨h1, ht⟩ := mem_Icc.1 ht
      obtain ⟨⟨c, b⟩, hw, hw'⟩ := exists_step_down hcyc (show l v₀ < t by omega) ht
      obtain rfl : b = false := hl.eq_lower_of_step_down (hw'.trans_le hw)
      exact mem_biUnion.2 ⟨c, mem_univ c, mem_Ioc.2 ⟨hw', hw⟩⟩
    _ ≤ _ := card_biUnion_le.trans (by simp)

/-- No label exceeds the total of the steps down. -/
theorem IsFlow.le_sum {l : Fin D.numCrossings × Bool → ℕ} (hl : IsFlow D l) (h₀ : l v₀ = 0)
    (v : Fin D.numCrossings × Bool) :
    l v ≤ ∑ c, (l (c, false) - l (D.nextVisit (c, false))) := by
  simpa [h₀] using hl.le_add_sum hcyc v

/-- A label at or above the colour kills the weight. -/
theorem colourStateWeight_eq_zero_of_le {n : ℕ} (hn : 1 ≤ n)
    {l : Fin D.numCrossings × Bool → ℕ} (h₀ : l v₀ = 0) {v : Fin D.numCrossings × Bool}
    (hv : n ≤ l v) : colourStateWeight D A (A ^ (n : ℤ)) s v₀ l = 0 := by
  by_cases hl : IsFlow D l
  · obtain ⟨⟨c, b⟩, hw, hw'⟩ := exists_step_down hcyc (h₀.trans_lt hn) hv
    obtain rfl : b = false := hl.eq_lower_of_step_down (hw'.trans_le hw)
    rw [colourStateWeight, LinkDiagram.stateWeight, prod_eq_zero (mem_univ c), zero_mul]
    exact colourWeight_eq_zero A hw hw' _ _ _
  · exact colourStateWeight_eq_zero A _ s hl

section Series

variable (D v₀)

omit hcyc in
/-- The order of a weight is at least the total of the steps down. -/
theorem hasOrder_colourStateWeight (l : Fin D.numCrossings × Bool → ℕ) :
    HasOrder (∑ c, (l (c, false) - l (D.nextVisit (c, false))))
      (colourStateWeight D bracketUnit colourUnit s v₀ l) := by
  refine HasOrder.mul_right (hasOrder_prod _ fun c _ => ?_) _
  unfold colourWeight
  split_ifs
  · have h1 : ∀ pos a i, HasOrder 1 (loweringFactor bracketUnit colourUnit pos a i) :=
      fun pos a i => hasOrder_one_of_constantCoeff_top <| by
      show (PowerSeries.constantCoeff.comp top)
        (loweringFactor bracketUnit colourUnit pos a i) = 0
      have hA : Units.map ((PowerSeries.constantCoeff).comp top).toMonoidHom bracketUnit = 1 :=
        Units.ext <| (congrArg (fun u : ℚ⟦X⟧ˣ => PowerSeries.constantCoeff (u : ℚ⟦X⟧))
          map_top_bracketUnit).trans (map_one _)
      have hZ : Units.map ((PowerSeries.constantCoeff).comp top).toMonoidHom colourUnit = 1 :=
        Units.ext <| (congrArg (fun u : ℚ⟦X⟧ˣ => PowerSeries.constantCoeff (u : ℚ⟦X⟧))
          map_top_colourUnit).trans (constantCoeff_expUnit _)
      rw [map_loweringFactor, hA, hZ]
      simp [loweringFactor]
    exact ((hasOrder_prod _ fun i _ => h1 _ _ i).mono (by simp)).mul_left _
  · exact fun i j _ => by simp

/-- Labels above the total degree do not contribute to a coefficient. -/
theorem coeff_colourStateWeight_eq_zero {l : Fin D.numCrossings × Bool → ℕ} (h₀ : l v₀ = 0)
    {v : Fin D.numCrossings × Bool} {i j : ℕ} (hv : i + j < l v) :
    coeff i (coeff j (colourStateWeight D bracketUnit colourUnit s v₀ l)) = 0 := by
  by_cases hl : IsFlow D l
  · exact hasOrder_colourStateWeight D s v₀ l i j (hv.trans_le (hl.le_sum hcyc h₀ v))
  · simp [colourStateWeight_eq_zero _ _ s hl]

omit hcyc in
/-- The cut state sum as a series in `x` and `h`. -/
def cutSeries : DoubleSeries :=
  PowerSeries.mk fun j => PowerSeries.mk fun i => ∑ l ∈ cutBox D v₀ (i + j + 1),
    coeff i (coeff j (colourStateWeight D bracketUnit colourUnit s v₀ l))

/-- A coefficient of the cut series is the sum over any large enough box. -/
theorem coeff_cutSeries {i j K : ℕ} (h : i + j < K) :
    coeff i (coeff j (cutSeries D s v₀)) = ∑ l ∈ cutBox D v₀ K,
      coeff i (coeff j (colourStateWeight D bracketUnit colourUnit s v₀ l)) := by
  simp only [cutSeries, coeff_mk]
  refine sum_subset (fun l hl => ?_) fun l hl hl' => ?_
  · simp only [mem_cutBox] at hl ⊢
    exact ⟨fun v => (hl.1 v).trans_le h, hl.2⟩
  · simp only [mem_cutBox] at hl hl'
    obtain ⟨v, hv⟩ : ∃ v, i + j < l v := by
      by_contra hne
      exact hl' ⟨fun v => Nat.lt_succ_iff.2 (not_lt.1 fun hv => hne ⟨v, hv⟩), hl.2⟩
    exact coeff_colourStateWeight_eq_zero D s v₀ hcyc hl.2 hv

/-- In colour `n` the series is the cut state sum over the labels below `n`. -/
theorem spec_cutSeries {n : ℕ} (hn : 1 ≤ n) :
    spec n (cutSeries D s v₀) = ∑ l ∈ cutBox D v₀ n,
      colourStateWeight D (expUnit (1 / 4)) (expUnit (1 / 4) ^ (n : ℤ)) s v₀ l := by
  have hspec : ∀ l, spec n (colourStateWeight D bracketUnit colourUnit s v₀ l) =
      colourStateWeight D (expUnit (1 / 4)) (expUnit (1 / 4) ^ (n : ℤ)) s v₀ l := fun l => by
    rw [map_colourStateWeight, map_spec_bracketUnit, map_spec_colourUnit]
  ext m
  rw [sum_subset (s₂ := cutBox D v₀ (max n (m + 1))) (fun l hl => ?_) fun l hl hl' => ?_]
  · rw [map_sum, coeff_spec, ← sum_congr rfl fun l _ => congrArg (coeff m) (hspec l)]
    simp only [coeff_spec]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [coeff_cutSeries D s v₀ hcyc (K := max n (m + 1))
      (by rw [HasAntidiagonal.mem_antidiagonal] at hp; omega), sum_mul]
  · simp only [mem_cutBox] at hl ⊢
    exact ⟨fun v => (hl.1 v).trans_le (le_max_left _ _), hl.2⟩
  · simp only [mem_cutBox] at hl hl'
    obtain ⟨v, hv⟩ : ∃ v, n ≤ l v := by
      by_contra hne
      exact hl' ⟨fun v => not_le.1 fun hv => hne ⟨v, hv⟩, hl.2⟩
    exact colourStateWeight_eq_zero_of_le _ s hcyc hn hl.2 hv

omit hcyc in
/-- The unit in front of the series at `h = 0`. -/
def cutFactor (Z : Rˣ) : Rˣ :=
  (∏ c, leadingUnit Z (D.isPositive c)) * Z ^ (-(2 * ∑ v ∈ univ.erase v₀, s v))

omit hcyc in
/-- The matrix of the crossings at `A = 1`: the upper strand passes the leading unit `g` on, the
lower one `g` to its successor and `1 - g ^ 2` to that of the upper one. -/
def leadingMatrix (Z : Rˣ) :
    Matrix (Fin D.numCrossings × Bool) (Fin D.numCrossings × Bool) R :=
  crossingMatrix D.nextVisit (fun c => (leadingUnit Z (D.isPositive c) : R))
    (fun c => (leadingUnit Z (D.isPositive c) : R))
    fun c => 1 - (leadingUnit Z (D.isPositive c) : R) ^ 2

omit hcyc in
/-- At `A = 1` a weight is a master term of the crossing matrix. -/
theorem colourStateWeight_one (l : Fin D.numCrossings × Bool → ℕ) :
    colourStateWeight D (1 : Rˣ) Z s v₀ l =
      (cutFactor D s v₀ Z : R) * masterTerm (leadingMatrix D Z) l := by
  rw [leadingMatrix, masterTerm_crossingMatrix, cutFactor, Units.val_mul, Units.coe_prod,
    colourStateWeight, LinkDiagram.stateWeight, mul_right_comm, ← prod_mul_distrib]
  congr 1
  · refine prod_congr rfl fun c _ => ?_
    set g := leadingUnit Z (D.isPositive c)
    rw [colourWeight]
    by_cases h : l (D.nextVisit (c, false)) ≤ l (c, false) ∧
        l (D.nextVisit (c, false)) + l (D.nextVisit (c, true)) = l (c, false) + l (c, true)
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩, colourEntry_one]
      obtain ⟨k, hk⟩ : ∃ k, l (c, false) = l (D.nextVisit (c, false)) + k :=
        ⟨_, (Nat.add_sub_cancel' h.1).symm⟩
      have hg : ((g⁻¹ : Rˣ) : R) * g = 1 := g.inv_mul
      have hr : (1 - (g : R) ^ 2) = g * (((g⁻¹ : Rˣ) : R) - g) := by linear_combination -hg
      rw [show l (D.nextVisit (c, true)) = l (c, true) + k by omega, hk, Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left, Nat.choose_symm_add, hr, mul_pow]
      ring
    · rw [if_neg h, if_neg fun h' => h ⟨by omega, by omega⟩, mul_zero]
  · rw [← mul_prod_erase univ _ (mem_univ v₀), Function.update_self, Pi.one_apply, one_mul]
    rw [prod_congr rfl fun v hv => show Function.update (fun v => edgeWeight (1 : Rˣ) Z (s v)) v₀ 1
        v (l v) = ((Z ^ (-(2 * s v)) : Rˣ) : R) by
      simp [ne_of_mem_erase hv, edgeWeight_one]]
    rw [← Units.coe_prod, mul_sum, ← sum_neg_distrib]
    congr 1
    induction univ.erase v₀ using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [prod_cons, sum_cons, zpow_add, ih]

/-- At `h = 0` the series is a unit times the inverse of the determinant. -/
theorem top_cutSeries {F : ℚ⟦X⟧}
    (hF : (1 - (leadingMatrix D (expUnit (1 / 4))).updateCol v₀ 0).det * F = 1) :
    top (cutSeries D s v₀) = (cutFactor D s v₀ (expUnit (1 / 4)) : ℚ⟦X⟧) * F := by
  set M := leadingMatrix D (expUnit (1 / 4))
  have hr : ∀ c, PowerSeries.constantCoeff
      (1 - (leadingUnit (expUnit (1 / 4)) (D.isPositive c) : ℚ⟦X⟧) ^ 2) = 0 := fun c => by
    have h : PowerSeries.constantCoeff (leadingUnit (expUnit (1 / 4)) (D.isPositive c) : ℚ⟦X⟧) =
        1 := by
      rw [leadingUnit, expUnit_zpow, constantCoeff_expUnit]
    rw [map_sub, map_one, map_pow, h, one_pow, sub_self]
  obtain ⟨rank, hrank, hM⟩ := exists_rank_crossingMatrix (σ := D.nextVisit)
    (p := fun c => (leadingUnit (expUnit (1 / 4)) (D.isPositive c) : ℚ⟦X⟧))
    (q := fun c => (leadingUnit (expUnit (1 / 4)) (D.isPositive c) : ℚ⟦X⟧))
    (v₀ := v₀) hcyc hr
  set V := Fintype.card (Fin D.numCrossings × Bool)
  ext i
  set K := (V + 1) * i + i + 1 with hK
  rw [coeff_top, coeff_cutSeries D s v₀ hcyc (K := K) (by omega), coeff_mul]
  calc ∑ l ∈ cutBox D v₀ K, coeff i (coeff 0 (colourStateWeight D bracketUnit colourUnit s v₀ l))
      = ∑ l ∈ cutBox D v₀ K, ∑ p ∈ antidiagonal i,
          coeff p.1 (cutFactor D s v₀ (expUnit (1 / 4)) : ℚ⟦X⟧) *
            coeff p.2 (masterTerm M l) := sum_congr rfl fun l _ => by
        rw [← coeff_top, map_colourStateWeight, map_top_bracketUnit, map_top_colourUnit,
          colourStateWeight_one, coeff_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [← mul_sum, ← sum_coeff_masterTerm hrank hM (d := p.2) (K := K) ?_ hF, cutBox, labelBox,
        sum_filter]
      · exact congrArg _ (sum_congr rfl fun l _ => by
          rw [masterTerm_updateCol_zero]
          split_ifs
          · rfl
          · rw [map_zero])
      · have := Nat.mul_le_mul_left (V + 1) (show p.2 ≤ i by
          rw [HasAntidiagonal.mem_antidiagonal] at hp; omega)
        omega

end Series

omit hcyc in
/-- The sum over the box is the cut state sum over labels in `Fin n`. -/
theorem sum_labelBox_eq_cutWeightSum {n : ℕ} (a : Fin n) :
    ∑ l ∈ labelBox D v₀ a n, colourStateWeight D A Z s v₀ l =
      D.cutWeightSum (fun pos (u l u' l' : Fin n) => colourWeight A Z pos u l u' l')
        (fun v a => edgeWeight A Z (s v) a) v₀ a := by
  refine sum_bij' (fun l hl v => ⟨l v, (mem_labelBox.1 hl).1 v⟩) (fun f _ v => (f v : ℕ))
    (fun l hl => mem_filter.2 ⟨mem_univ _, Fin.ext (mem_labelBox.1 hl).2⟩)
    (fun f hf => mem_labelBox.2 ⟨fun v => (f v).isLt, by simp [(mem_filter.1 hf).2]⟩)
    (fun l _ => rfl) (fun f _ => rfl) fun l hl => ?_
  refine congrArg₂ _ rfl (prod_congr rfl fun v _ => ?_)
  rcases eq_or_ne v v₀ with rfl | h
  · simp
  · simp [h]

end Canon.MelvinMorton

end
