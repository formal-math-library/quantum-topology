/-
The evaluations at q^(ν+ρ) as limits of evaluations in finitely many variables.
-/
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.TopologicalVertex.InterlacingPaths
import Canon.SymmetricFunction.TopologicalVertex

/-!
# Evaluation at `q^(ν+ρ)` as a limit

The evaluation of a symmetric function in `ℚ((t))` at `q^(ν+ρ)` is the coefficientwise limit of
its values at the first `N` terms of the sequence, so skew Schur functions become limits of skew
Jacobi–Trudi determinants in finitely many monomials.

## Main results

* `TopologicalVertex.isLimit_listSkew`: the skew Schur functions.
* `TopologicalVertex.shiftedEvalSeries_schur_ne_zero`: the values of Schur functions are not zero.
-/

noncomputable section

open Filter HahnSeries SymmetricFunction JacobiTrudi

namespace TopologicalVertex

attribute [local instance] fintypeInterlaces fintypeLe

/-- The first `N` exponents of `q^(ν+ρ)`. -/
def exponentList (ν : YoungDiagram) (N : ℕ) : List ℤ :=
  List.ofFn fun a : Fin N => shiftedExponent ν a

/-- The exponents increase strictly. -/
theorem shiftedExponent_lt (ν : YoungDiagram) {i j : ℕ} (h : i < j) :
    shiftedExponent ν i < shiftedExponent ν j := by
  have := ν.rowLen_anti i j h.le
  simp only [shiftedExponent]
  omega

/-- The multiples of the exponents are admissible weights. -/
theorem admissible_shiftedExponent (ν : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    Admissible fun i => (k : ℤ) * shiftedExponent ν i := fun n => by
  refine (Finset.range (n.toNat + ν.rowLen 0 + 1)).finite_toSet.subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  have h0 := ν.rowLen_anti 0 i i.zero_le
  by_contra hge
  have he : 0 < shiftedExponent ν i := by
    simp only [shiftedExponent]
    omega
  have : shiftedExponent ν i ≤ k * shiftedExponent ν i := le_mul_of_one_le_left he.le (by omega)
  simp only [shiftedExponent] at this he hi
  omega

/-- The power sums are the series of the multiples of the exponents. -/
theorem shiftedPowerSumSeries_eq_series (ν : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    shiftedPowerSumSeries ν k = series fun i => (k : ℤ) * shiftedExponent ν i := by
  ext n
  rw [coeff_series (admissible_shiftedExponent ν hk)]
  rfl

/-- The power sum of the first `N` terms. -/
def partialPowerSum (ν : YoungDiagram) (N k : ℕ) : LaurentSeries ℚ :=
  ∑ a : Fin N, (single (shiftedExponent ν a) (1 : ℚ)) ^ k

/-- The partial power sums converge and are bounded below. -/
theorem isLimit_partialPowerSum (ν : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    IsLimit (fun N => partialPowerSum ν N k) (shiftedPowerSumSeries ν k) ∧
      BoundedBelow fun N => partialPowerSum ν N k := by
  have he : ∀ N, partialPowerSum ν N k =
      series fun a : {i : ℕ // i < N} => (k : ℤ) * shiftedExponent ν a := fun N => by
    rw [partialPowerSum, (series_congr (u := fun a : Fin N => (k : ℤ) * shiftedExponent ν a)
      Fin.equivSubtype (fun _ => rfl) (admissible_of_finite _)).2, series_eq_sum]
    exact Fintype.sum_congr _ _ fun a => by rw [single_pow, one_pow, nsmul_eq_mul]
  rw [funext he, shiftedPowerSumSeries_eq_series ν hk]
  exact ⟨isLimit_series_subtype (admissible_shiftedExponent ν hk) _ fun a =>
    eventually_gt_atTop a, boundedBelow_series_subtype (admissible_shiftedExponent ν hk) _⟩

/-- Newton's recursion from values of the power sums, without denominators. -/
theorem natCast_mul_completeOfPowerSum {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ → K)
    (k : ℕ) : ((k + 1 : ℕ) : K) * completeOfPowerSum p (k + 1) =
      ∑ i ∈ Finset.range (k + 1), p (i + 1) * completeOfPowerSum p (k - i) := by
  rw [completeOfPowerSum, Fin.sum_univ_eq_sum_range (fun i => p (i + 1) *
    completeOfPowerSum p (k - i)), Algebra.smul_def, ← mul_assoc,
    ← map_natCast (algebraMap ℚ K) (k + 1), ← map_mul,
    show ((k + 1 : ℕ) : ℚ) * ((k : ℚ) + 1)⁻¹ = 1 by
      push_cast; exact mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k), map_one, one_mul]

/-- The complete functions of the first `N` terms by Newton's recursion. -/
theorem completeOfPowerSum_partial (ν : YoungDiagram) (N : ℕ) :
    completeOfPowerSum (partialPowerSum ν N) = hList (exponentList ν N) := by
  have hc : hList (exponentList ν N) =
      completeHom fun a : Fin N => single (shiftedExponent ν a) (1 : ℚ) := by
    funext k
    rw [hList, exponentList, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [hc]
  have hnewton := natCast_mul_completeOfPowerSum (partialPowerSum ν N)
  have hzero : completeOfPowerSum (partialPowerSum ν N) 0 = 1 := by rw [completeOfPowerSum]
  have : CharZero (LaurentSeries ℚ) :=
    charZero_of_injective_ringHom (algebraMap ℚ (LaurentSeries ℚ)).injective
  exact eq_completeHom_of_newton _ hzero hnewton

/-- The complete functions of the first `N` terms converge and are bounded below. -/
theorem isLimit_hList (ν : YoungDiagram) (k : ℕ) :
    IsLimit (fun N => hList (exponentList ν N) k)
        (completeOfPowerSum (shiftedPowerSumSeries ν) k) ∧
      BoundedBelow fun N => hList (exponentList ν N) k := by
  simp only [← completeOfPowerSum_partial]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp only [completeOfPowerSum]; exact ⟨isLimit_const 1, boundedBelow_const 1⟩
    | succ k =>
      simp only [completeOfPowerSum]
      simp only [Algebra.smul_def]
      have hl := IsLimit.sum Finset.univ fun (i : Fin (k + 1)) _ =>
        (isLimit_partialPowerSum ν (Nat.succ_pos i)).1.mul (ih (k - i) (by omega)).1
          (isLimit_partialPowerSum ν (Nat.succ_pos i)).2 (ih (k - i) (by omega)).2
      have hb := BoundedBelow.sum Finset.univ fun (i : Fin (k + 1)) _ =>
        (isLimit_partialPowerSum ν (Nat.succ_pos i)).2.mul (ih (k - i) (by omega)).2
      exact ⟨(isLimit_const _).mul hl (boundedBelow_const _) hb, (boundedBelow_const _).mul hb⟩

/-- The limit of the entries of a skew determinant. -/
theorem isLimit_extend (ν : YoungDiagram) (p : ℤ) :
    IsLimit (fun N => extend (hList (exponentList ν N)) p)
        (extend (completeOfPowerSum (shiftedPowerSumSeries ν)) p) ∧
      BoundedBelow fun N => extend (hList (exponentList ν N)) p := by
  unfold extend
  split_ifs
  · exact isLimit_hList ν _
  · exact ⟨isLimit_const 0, boundedBelow_const 0⟩

/-- Finite products of convergent sequences bounded below. -/
theorem isLimit_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → LaurentSeries ℚ}
    {g : ι → LaurentSeries ℚ} (h : ∀ i ∈ s, IsLimit (f i) (g i) ∧ BoundedBelow (f i)) :
    IsLimit (fun N => ∏ i ∈ s, f i N) (∏ i ∈ s, g i) ∧
      BoundedBelow fun N => ∏ i ∈ s, f i N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨isLimit_const 1, boundedBelow_const 1⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    obtain ⟨h1, h2⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨h3, h4⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨h1.mul h3 h2 h4, h2.mul h4⟩

/-- The skew determinants of the first `N` terms converge and are bounded below. -/
theorem isLimit_skewDet (ν : YoungDiagram) (L : ℕ) (μ η : YoungDiagram) :
    IsLimit (fun N => skewDet (hList (exponentList ν N)) L μ η)
        (skewDet (completeOfPowerSum (shiftedPowerSumSeries ν)) L μ η) ∧
      BoundedBelow fun N => skewDet (hList (exponentList ν N)) L μ η := by
  simp only [skewDet, Matrix.det_apply', Matrix.of_apply]
  refine ⟨IsLimit.sum _ fun σ _ => ?_, BoundedBelow.sum _ fun σ _ => ?_⟩
  · exact (isLimit_const _).mul (isLimit_prod _ fun i _ => isLimit_extend ν _).1
      (boundedBelow_const _) (isLimit_prod _ fun i _ => isLimit_extend ν _).2
  · exact (boundedBelow_const _).mul (isLimit_prod _ fun i _ => isLimit_extend ν _).2

/-- The value of a skew Schur function as a skew determinant. -/
theorem shiftedEvalSeries_skewSchur (ν : YoungDiagram) {μ η : YoungDiagram} (h : η ≤ μ) :
    shiftedEvalSeries ν (skewSchur ℚ μ η) =
      skewDet (completeOfPowerSum (shiftedPowerSumSeries ν)) (μ.colLen 0) μ η := by
  rw [skewSchur, if_pos h, AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, complete, extend]
  generalize (μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ) = p
  rcases lt_trichotomy p 0 with hp | hp | hp
  · rw [if_pos hp, if_neg (not_le.2 hp), map_zero]
  · subst hp
    simp [completeOfPowerSum]
  · rw [if_neg (not_lt.2 hp.le), if_neg hp.ne', if_pos hp.le, shiftedEvalSeries, specializePowerSum,
      MvPolynomial.aeval_X]
    congr 1
    omega

/-- **The skew Schur functions at `q^(ν+ρ)` are limits of those in finitely many monomials.** -/
theorem isLimit_listSkew (ν μ η : YoungDiagram) :
    IsLimit (fun N => listSkew (exponentList ν N) μ η)
        (shiftedEvalSeries ν (skewSchur ℚ μ η)) ∧
      BoundedBelow fun N => listSkew (exponentList ν N) μ η := by
  by_cases h : η ≤ μ
  · rw [shiftedEvalSeries_skewSchur ν h]
    simp only [listSkew_eq _ le_rfl (colLen_zero_mono h)]
    exact isLimit_skewDet ν _ μ η
  · simp only [skewSchur, if_neg h, map_zero, listSkew_eq_zero _ h]
    exact ⟨isLimit_const 0, boundedBelow_const 0⟩

/-- A Schur function is the skew function over the empty diagram. -/
theorem skewSchur_bot (R : Type*) [CommRing R] (μ : YoungDiagram) :
    skewSchur R μ ⊥ = schur R μ := by
  simp [skewSchur, schur]

/-- The coefficients of skew functions of monomials are not negative and increase with the list. -/
theorem coeff_listSkew_mono (e : ℤ) : ∀ (l : List ℤ) (μ η : YoungDiagram) (n : ℤ),
    0 ≤ (listSkew l μ η).coeff n ∧ (listSkew l μ η).coeff n ≤ (listSkew (e :: l) μ η).coeff n := by
  classical
  have H : ∀ (l : List ℤ) (μ η : YoungDiagram) (n : ℤ), 0 ≤ (listSkew l μ η).coeff n := by
    intro l
    induction l with
    | nil =>
      intro μ η n
      rw [listSkew_nil]
      split_ifs <;> simp [HahnSeries.coeff_one]
      split_ifs <;> norm_num
    | cons d l ih =>
      intro μ η n
      rw [listSkew_cons, HahnSeries.coeff_sum]
      refine Finset.sum_nonneg fun κ _ => ?_
      rw [HahnSeries.coeff_single_mul, one_mul]
      exact ih _ _ _
  refine fun l μ η n => ⟨H l μ η n, ?_⟩
  rw [listSkew_cons, HahnSeries.coeff_sum]
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun κ _ => ?_)
    (Finset.mem_univ (⟨μ, interlaces_self μ⟩ : {κ : YoungDiagram // Interlaces κ μ})))
  · simp
  · rw [HahnSeries.coeff_single_mul, one_mul]
    exact H _ _ _ _

/-- A Schur function of enough monomials has a positive coefficient. -/
theorem exists_coeff_listSkew_pos : ∀ (l : List ℤ) (μ : YoungDiagram), μ.colLen 0 ≤ l.length →
    ∃ n, 0 < (listSkew l μ ⊥).coeff n := by
  classical
  intro l
  induction l with
  | nil =>
    intro μ hμ
    have he : μ = ⊥ := diagram_ext fun i => by
      rw [rowLen_eq_zero (μ := μ) (by simp at hμ; omega), rowLen_bot]
    exact ⟨0, by rw [listSkew_nil, if_pos he]; simp⟩
  | cons e l ih =>
    intro μ hμ
    let κ := ofRowFun (fun i => μ.rowLen (i + 1)) (μ.colLen 0)
      fun i => μ.rowLen_anti _ _ (Nat.le_succ _)
    have hκ : ∀ i, κ.rowLen i = μ.rowLen (i + 1) :=
      rowLen_ofRowFun _ _ _ fun i hi => rowLen_eq_zero (by omega)
    have hint : Interlaces κ μ := fun i => by
      have := μ.rowLen_anti i (i + 1) i.le_succ
      rw [hκ]
      omega
    have hlen : κ.colLen 0 ≤ l.length := by
      by_contra hlt
      have h1 := YoungDiagram.mem_iff_lt_rowLen.1
        (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt) : (l.length, 0) ∈ κ)
      rw [hκ, rowLen_eq_zero (by simpa using hμ)] at h1
      omega
    obtain ⟨n, hn⟩ := ih κ hlen
    refine ⟨n + e * ((μ.cells.card : ℤ) - κ.cells.card), ?_⟩
    rw [listSkew_cons, HahnSeries.coeff_sum]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun ξ _ => ?_)
      (Finset.mem_univ (⟨κ, hint⟩ : {κ : YoungDiagram // Interlaces κ μ})))
    · rw [HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right]
      exact hn
    · rw [HahnSeries.coeff_single_mul, one_mul]
      exact (coeff_listSkew_mono 0 _ _ _ _).1

/-- **The values of Schur functions at `q^(ν+ρ)` are not zero.** -/
theorem shiftedEvalSeries_schur_ne_zero (ν μ : YoungDiagram) :
    shiftedEvalSeries ν (schur ℚ μ) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_coeff_listSkew_pos (exponentList ν (μ.colLen 0)) μ
    (by simp [exponentList])
  have hmono : ∀ N, μ.colLen 0 ≤ N → 0 < (listSkew (exponentList ν N) μ ⊥).coeff n := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact hn
    | succ N _ ih =>
      have hp : (shiftedExponent ν N :: exponentList ν N).Perm (exponentList ν (N + 1)) := by
        rw [exponentList, exponentList, List.ofFn_succ_last]
        exact (List.perm_append_singleton _ _).symm
      rw [← listSkew_perm hp]
      exact ih.trans_le (coeff_listSkew_mono _ _ _ _ _).2
  intro h0
  rw [← skewSchur_bot] at h0
  obtain ⟨N, hN, hN'⟩ := (((isLimit_listSkew ν μ ⊥).1 n).and
    (eventually_ge_atTop (μ.colLen 0))).exists
  have := hmono N hN'
  rw [hN, h0] at this
  simp at this

end TopologicalVertex
