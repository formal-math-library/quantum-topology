/-
The coordinates of the shifted weights of a level from the vertices of the alcove.
-/
import Canon.Lemmas.RootSystem.Comark
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.Verlinde.Numbers
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Vertices

/-!
# The shifted weights of a level seen from the vertices

A weight `σ` of level `k` gives positive numbers `σ i + 1` and `k + 1 - ⟨σ, θ^∨⟩`; with the
comarks as weights they sum to `k + h^∨`.  The vertices of the alcove are indexed by `Option I`,
the origin by `none`, and the free coordinates from the vertex `some j` drop the one at `j`.

## Main results

* `WittenVolume.sum_vertexWeight`: the weighted coordinates sum to `k + h^∨`.
* `WittenVolume.rootValue_vertexPoint_freeCoord`: the functional at a special vertex is the
  translate of the shifted weight.
* `WittenVolume.exists_chosenVertex`: a vertex with the greatest weighted coordinate.
* `WittenVolume.exists_chosenVertex_eq_some`, `WittenVolume.exists_chosenVertex_eq_none`: small
  free coordinates occur at every special vertex.
-/

open QuantumGroup Finset

namespace WittenVolume

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The coordinates of a dominant weight as natural numbers. -/
def natCoord (σ : I → ℤ) : I → ℕ :=
  fun i => (σ i).toNat

/-- The last coordinate `k - ⟨σ, θ^∨⟩` of a weight of level `k`. -/
noncomputable def slack (k : ℕ) (σ : I → ℤ) : ℕ :=
  ((k : ℤ) - C.corootPairing C.highestRoot σ).toNat

/-- The free coordinates of a weight of level `k` from a vertex of the alcove. -/
noncomputable def freeCoord (k : ℕ) : Option I → (I → ℤ) → I → ℕ
  | none, σ => natCoord σ
  | some j, σ => Function.update (natCoord σ) j (slack C k σ)

/-- The weighted coordinate of a shifted weight at a vertex. -/
noncomputable def vertexWeight (k : ℕ) (σ : I → ℤ) : Option I → ℝ
  | none => (slack C k σ : ℝ) + 1
  | some i => (C.comark i : ℝ) * ((natCoord σ i : ℝ) + 1)

/-- A vertex with the greatest weighted coordinate. -/
noncomputable def chosenVertex (k : ℕ) (σ : I → ℤ) : Option I :=
  (exists_max_image univ (vertexWeight C k σ) univ_nonempty).choose

/-- The weighted coordinate at the chosen vertex is the greatest. -/
theorem exists_chosenVertex (k : ℕ) (σ : I → ℤ) (o : Option I) :
    vertexWeight C k σ o ≤ vertexWeight C k σ (chosenVertex C k σ) :=
  (exists_max_image univ (vertexWeight C k σ) univ_nonempty).choose_spec.2 o (mem_univ o)

variable {C} (hC : C.IsFiniteType) (hI : C.IsIndecomposable)

/-- The weights of level `k` are the dominant weights whose pairing with `θ^∨` is at most
`k`. -/
theorem mem_levelWeights_iff_sum {k : ℕ} {σ : I → ℤ} :
    σ ∈ Verlinde.levelWeights C k ↔ C.IsFiniteType ∧ C.IsIndecomposable ∧ C.IsDominant σ ∧
      ∑ i, (C.comark i : ℤ) * σ i ≤ k := by
  rw [← Finset.mem_coe, Verlinde.LevelWeights.coe_eq, CartanDatum.mem_levelWeights_iff,
    C.corootPairing_highestRoot_eq_sum_comark]

include hC hI in
/-- The comarks are at least `1`. -/
theorem one_le_comark (i : I) : (1 : ℝ) ≤ C.comark i :=
  Nat.one_le_cast.2 (C.comark_pos (hC.exists_isGreatest_roots hI) i)

include hC hI in
/-- The comark is the coefficient of the highest root times the ratio of lengths. -/
theorem comark_eq_mul_rootScale (i : I) :
    (C.comark i : ℝ) = (C.highestRoot i : ℝ) * rootScale C i := by
  rw [rootScale, mul_div_assoc', eq_div_iff (Int.cast_ne_zero.2
    (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1).ne')]
  exact_mod_cast C.comark_mul_rootNorm i

include hC hI in
/-- The ratio of lengths is at most the comark. -/
theorem rootScale_le_comark (i : I) : rootScale C i ≤ C.comark i := by
  rw [comark_eq_mul_rootScale hC hI]
  exact le_mul_of_one_le_left (rootScale_pos hC hI i).le
    (mod_cast one_le_highestRoot hC hI i)

include hC hI in
/-- At an index with `θ j = 1` the comark and the ratio of lengths are `1`. -/
theorem comark_eq_one {j : I} (hj : C.highestRoot j = 1) :
    C.comark j = 1 ∧ rootScale C j = 1 := by
  have hnorm := C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1
  have hle := hC.rootNorm_le_rootNorm_highestRoot C hI (C.single_mem_roots j)
  rw [C.rootNorm_single] at hle
  have hpos : (0 : ℤ) < C.comark j := mod_cast C.comark_pos (hC.exists_isGreatest_roots hI) j
  have h := C.comark_mul_rootNorm j
  rw [hj, one_mul] at h
  have hone : (C.comark j : ℤ) = 1 := by nlinarith
  refine ⟨mod_cast hone, ?_⟩
  have h' := comark_eq_mul_rootScale hC hI j
  rw [hj, Int.cast_one, one_mul] at h'
  rw [← h', show C.comark j = 1 from mod_cast hone, Nat.cast_one]

omit [DecidableEq I] in
/-- The value of the shifted weight at a root, as a pairing. -/
theorem rootValue_shiftedPoint_natCoord {σ : I → ℤ} (hσ : C.IsDominant σ) (β : I → ℤ) :
    rootValue (shiftedPoint C (natCoord σ)) β =
      2 * (C.form β (σ + C.rho) : ℝ) / (C.rootNorm C.highestRoot : ℝ) := by
  simp only [rootValue, shiftedPoint, rootScale, natCoord, CartanDatum.form,
    Int.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have : ((σ i).toNat : ℝ) = (σ i : ℝ) := mod_cast Int.toNat_of_nonneg (hσ i)
  have hr : (C.rho i : ℝ) = 1 := by simp [CartanDatum.rho]
  rw [this]
  push_cast [Pi.add_apply, hr]
  ring

include hC hI in
/-- The value of the highest root is the sum of the weighted coordinates off the origin. -/
theorem rootValue_highestRoot (n : I → ℕ) :
    rootValue (shiftedPoint C n) C.highestRoot =
      ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) := by
  refine sum_congr rfl fun i _ => ?_
  rw [shiftedPoint, comark_eq_mul_rootScale hC hI]
  ring

/-- **The weighted coordinates of a shifted weight of level `k` sum to `k + h^∨`.** -/
theorem sum_vertexWeight {k : ℕ} {σ : I → ℤ} (hσ : σ ∈ Verlinde.levelWeights C k) :
    ∑ o, vertexWeight C k σ o = (k : ℝ) + C.dualCoxeterNumber := by
  obtain ⟨-, -, hdom, hle⟩ := mem_levelWeights_iff_sum.1 hσ
  rw [← C.corootPairing_highestRoot_eq_sum_comark] at hle
  have hs : (slack C k σ : ℤ) = k - ∑ i, (C.comark i : ℤ) * σ i := by
    rw [slack, Int.toNat_of_nonneg (sub_nonneg.2 hle), C.corootPairing_highestRoot_eq_sum_comark]
  have hs' : (slack C k σ : ℝ) = k - ∑ i, (C.comark i : ℝ) * (natCoord σ i : ℝ) := by
    have h1 : ∀ i, (natCoord σ i : ℝ) = (σ i : ℝ) := fun i =>
      mod_cast Int.toNat_of_nonneg (hdom i)
    simp only [h1]
    exact_mod_cast hs
  have hh : (C.dualCoxeterNumber : ℝ) = 1 + ∑ i, (C.comark i : ℝ) := by
    rw [← C.dualCoxeterNumberOfComarks_eq_dualCoxeterNumber]
    simp [CartanDatum.dualCoxeterNumberOfComarks]
  simp only [Fintype.sum_option, vertexWeight, hs', hh, mul_add, mul_one, sum_add_distrib]
  ring

include hC hI in
/-- The weighted coordinates are at least `1`. -/
theorem one_le_vertexWeight (k : ℕ) (σ : I → ℤ) : ∀ o, 1 ≤ vertexWeight C k σ o
  | none => le_add_of_nonneg_left (Nat.cast_nonneg _)
  | some i => one_le_mul_of_one_le_of_one_le (one_le_comark hC hI i)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- The level is at most `r + 1` times the greatest weighted coordinate. -/
theorem le_mul_vertexWeight_chosen {k : ℕ} {σ : I → ℤ} (hσ : σ ∈ Verlinde.levelWeights C k) :
    (k : ℝ) + C.dualCoxeterNumber ≤
      (Fintype.card I + 1) * vertexWeight C k σ (chosenVertex C k σ) := by
  rw [← sum_vertexWeight hσ]
  refine (sum_le_sum fun o _ => exists_chosenVertex C k σ o).trans_eq ?_
  simp [Fintype.card_option]

include hC hI in
/-- Every free coordinate is at most `k + h^∨`. -/
theorem freeCoord_add_one_le {k : ℕ} {σ : I → ℤ} (hσ : σ ∈ Verlinde.levelWeights C k)
    (o : Option I) (l : I) :
    (freeCoord C k o σ l : ℝ) + 1 ≤ (k : ℝ) + C.dualCoxeterNumber := by
  rw [← sum_vertexWeight hσ]
  have key : ∀ o', vertexWeight C k σ o' ≤ ∑ o, vertexWeight C k σ o := fun o' =>
    single_le_sum (fun o _ => zero_le_one.trans (one_le_vertexWeight hC hI k σ o)) (mem_univ o')
  have hn : (natCoord σ l : ℝ) + 1 ≤ ∑ o, vertexWeight C k σ o :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_comark hC hI l)) (key (some l))
  cases o with
  | none => exact hn
  | some j =>
    by_cases h : l = j
    · subst h
      simpa [freeCoord, vertexWeight] using key none
    · simpa [freeCoord, h] using hn

include hC hI in
/-- The free coordinates from a vertex determine the weight. -/
theorem freeCoord_injOn (k : ℕ) (o : Option I) :
    Set.InjOn (freeCoord C k o) (Verlinde.levelWeights C k : Set (I → ℤ)) := by
  intro σ hσ τ hτ h
  have hnat : natCoord σ = natCoord τ := by
    cases o with
    | none => exact h
    | some j =>
      have hne : ∀ i, i ≠ j → natCoord σ i = natCoord τ i := fun i hi => by
        simpa [freeCoord, hi] using congrFun h i
      have hslack : slack C k σ = slack C k τ := by simpa [freeCoord] using congrFun h j
      have h1 := sum_vertexWeight hσ
      rw [← sum_vertexWeight hτ, Fintype.sum_option, Fintype.sum_option,
        ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i => vertexWeight C k τ (some i))
          (mem_univ j), show vertexWeight C k σ none = vertexWeight C k τ none by
          simp [vertexWeight, hslack],
        sum_congr rfl (g := fun i => vertexWeight C k τ (some i)) fun i hi => by
          simp [vertexWeight, hne i (ne_of_mem_erase hi)]] at h1
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [vertexWeight, add_right_inj, add_left_inj] at h1
        have h2 := mul_left_cancel₀ (zero_lt_one.trans_le (one_le_comark hC hI i)).ne' h1
        exact_mod_cast (add_left_inj (1 : ℝ)).1 h2
      · exact hne i hi
  funext i
  have hi := congrFun hnat i
  have h1 := (mem_levelWeights_iff_sum.1 hσ).2.2.1 i
  have h2 := (mem_levelWeights_iff_sum.1 hτ).2.2.1 i
  simp only [natCoord] at hi
  omega

include hC hI in
/-- The value of the shifted weight at a positive root is at most that at the highest root,
omitting the coordinates where the root vanishes. -/
theorem rootValue_le_of_eq_zero (n : I → ℕ) {β : I → ℤ} (hβ : β ∈ C.positiveRoots) {j : I}
    (h : β j = 0) :
    rootValue (shiftedPoint C n) β + (C.comark j : ℝ) * ((n j : ℝ) + 1) ≤
      ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) := by
  rw [← rootValue_highestRoot hC hI, rootValue, rootValue, ← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ (fun i => (C.highestRoot i : ℝ) * shiftedPoint C n i) (mem_univ j), h,
    Int.cast_zero, zero_mul, zero_add, comark_eq_mul_rootScale hC hI, mul_assoc]
  rw [add_comm]
  refine add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mod_cast (hC.isGreatest_highestRoot hI).2 hβ.1 i) ?_)
  exact mul_nonneg (rootScale_pos hC hI i).le (by positivity)

include hC hI in
/-- The value of the shifted weight at a positive root is at most that at the highest root. -/
theorem rootValue_le_highest (n : I → ℕ) {β : I → ℤ} (hβ : β ∈ C.positiveRoots) :
    rootValue (shiftedPoint C n) β ≤ ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) := by
  rw [← rootValue_highestRoot hC hI]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mod_cast (hC.isGreatest_highestRoot hI).2 hβ.1 i)
    (mul_nonneg (rootScale_pos hC hI i).le (by positivity))

include hC hI in
/-- **The translate.** At a special vertex the functional of the free coordinates is the shifted
weight less `k + h^∨` times the coordinate of the root at the vertex. -/
theorem rootValue_vertexPoint_freeCoord {k : ℕ} {σ : I → ℤ}
    (hσ : σ ∈ Verlinde.levelWeights C k) {j : I} (hj : C.highestRoot j = 1) (β : I → ℤ) :
    rootValue (vertexPoint C j (freeCoord C k (some j) σ)) β =
      rootValue (shiftedPoint C (natCoord σ)) β -
        (β j : ℝ) * ((k : ℝ) + C.dualCoxeterNumber) := by
  obtain ⟨ha, he⟩ := comark_eq_one hC hI hj
  have hsum := sum_vertexWeight hσ
  rw [Fintype.sum_option, ← add_sum_erase _ _ (mem_univ j)] at hsum
  simp only [vertexWeight, ha, Nat.cast_one, one_mul] at hsum
  have hshift : ∀ i ∈ univ.erase j, shiftedPoint C (freeCoord C k (some j) σ) i =
      shiftedPoint C (natCoord σ) i := fun i hi => by
    simp [shiftedPoint, freeCoord, ne_of_mem_erase hi]
  have hrest : ∀ i ∈ univ.erase j, (C.highestRoot i : ℝ) *
      shiftedPoint C (freeCoord C k (some j) σ) i =
        (C.comark i : ℝ) * ((natCoord σ i : ℝ) + 1) := fun i hi => by
    rw [hshift i hi, comark_eq_mul_rootScale hC hI, shiftedPoint]
    ring
  rw [rootValue_vertexPoint hj, rootValue, ← add_sum_erase _ _ (mem_univ j)]
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, sum_congr rfl hrest]
  rw [sum_congr rfl fun i hi => congrArg ((β i : ℝ) * ·) (hshift i hi)]
  have hfj : (freeCoord C k (some j) σ j : ℝ) = slack C k σ := by simp [freeCoord]
  have hpj : shiftedPoint C (natCoord σ) j = (natCoord σ j : ℝ) + 1 := by
    simp [shiftedPoint, he]
  rw [hfj, hpj, ← hsum]
  ring

include hC hI in
/-- Free coordinates whose weighted sum is less than half of `k + h^∨` occur at the origin. -/
theorem exists_chosenVertex_eq_none {k : ℕ} {n : I → ℕ}
    (hn : 2 * ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) < (k : ℝ) + C.dualCoxeterNumber) :
    ∃ σ ∈ Verlinde.levelWeights C k, chosenVertex C k σ = none ∧ freeCoord C k none σ = n := by
  have hh : (C.dualCoxeterNumber : ℝ) = 1 + ∑ i, (C.comark i : ℝ) := by
    rw [← C.dualCoxeterNumberOfComarks_eq_dualCoxeterNumber]
    simp [CartanDatum.dualCoxeterNumberOfComarks]
  have hpos : 0 ≤ ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) :=
    sum_nonneg fun i _ => by positivity
  have hlt : ((∑ i, C.comark i * n i : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    push_cast
    simp only [mul_add, mul_one, sum_add_distrib] at hn hpos
    linarith
  have hmem : (fun i => (n i : ℤ)) ∈ Verlinde.levelWeights C k :=
    mem_levelWeights_iff_sum.2 ⟨hC, hI, fun i => Int.natCast_nonneg _,
      by exact_mod_cast Nat.lt_succ_iff.1 (Nat.cast_lt.1 hlt)⟩
  refine ⟨_, hmem, ?_, funext fun i => Int.toNat_natCast _⟩
  have hsum := sum_vertexWeight hmem
  rw [Fintype.sum_option] at hsum
  cases hch : chosenVertex C k fun i => (n i : ℤ) with
  | none => rfl
  | some i =>
    exfalso
    have hle := exists_chosenVertex C k (fun i => (n i : ℤ)) none
    rw [hch] at hle
    have hi : vertexWeight C k (fun i => (n i : ℤ)) (some i) ≤
        ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) :=
      single_le_sum (f := fun i => (C.comark i : ℝ) * ((n i : ℝ) + 1))
        (fun i _ => by positivity) (mem_univ i)
    have hrest : ∑ i, vertexWeight C k (fun i => (n i : ℤ)) (some i) =
        ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) := rfl
    linarith

include hC hI in
/-- Free coordinates whose weighted sum is less than half of `k + h^∨` occur at every special
vertex. -/
theorem exists_chosenVertex_eq_some {k : ℕ} {j : I} (hj : C.highestRoot j = 1) {n : I → ℕ}
    (hn : 2 * ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) < (k : ℝ) + C.dualCoxeterNumber) :
    ∃ σ ∈ Verlinde.levelWeights C k,
      chosenVertex C k σ = some j ∧ freeCoord C k (some j) σ = n := by
  obtain ⟨ha, -⟩ := comark_eq_one hC hI hj
  obtain ⟨τ, hτ, -, hτn⟩ := exists_chosenVertex_eq_none hC hI hn
  obtain ⟨-, -, hτdom, hτle⟩ := mem_levelWeights_iff_sum.1 hτ
  have hτi : ∀ i, τ i = n i := fun i => by
    rw [← congrFun hτn i]
    exact (Int.toNat_of_nonneg (hτdom i)).symm
  rw [← add_sum_erase _ _ (mem_univ j), ha, Nat.cast_one, one_mul] at hτle
  let σ : I → ℤ := Function.update τ j (k - n j - ∑ i ∈ univ.erase j, (C.comark i : ℤ) * τ i)
  have hσe : ∀ i ∈ univ.erase j, (C.comark i : ℤ) * σ i = C.comark i * τ i := fun i hi => by
    simp [σ, ne_of_mem_erase hi]
  have hσsum : ∑ i, (C.comark i : ℤ) * σ i = k - n j := by
    rw [← add_sum_erase _ _ (mem_univ j), sum_congr rfl hσe, ha]
    simp [σ]
  have hmem : σ ∈ Verlinde.levelWeights C k := by
    refine mem_levelWeights_iff_sum.2 ⟨hC, hI, fun i => ?_, by omega⟩
    by_cases hi : i = j
    · subst hi
      have := hτi i
      simp only [σ, Function.update_self]
      omega
    · simpa [σ, hi] using hτdom i
  have hfree : freeCoord C k (some j) σ = n := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [freeCoord, slack, C.corootPairing_highestRoot_eq_sum_comark, hσsum]
    · simp [freeCoord, natCoord, σ, hi, hτi i]
  refine ⟨σ, hmem, ?_, hfree⟩
  set S := ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1)
  have hother : ∀ o, o ≠ some j → vertexWeight C k σ o ≤ S := by
    intro o ho
    cases o with
    | none =>
      have h1 : vertexWeight C k σ none = (C.comark j : ℝ) * ((n j : ℝ) + 1) := by
        rw [← hfree]; simp [vertexWeight, freeCoord, ha]
      rw [h1]
      exact single_le_sum (f := fun i => (C.comark i : ℝ) * ((n i : ℝ) + 1))
        (fun i _ => by positivity) (mem_univ j)
    | some i =>
      have hij : i ≠ j := fun h => ho (h ▸ rfl)
      have h1 : vertexWeight C k σ (some i) = (C.comark i : ℝ) * ((n i : ℝ) + 1) := by
        rw [← hfree]; simp [vertexWeight, freeCoord, hij]
      rw [h1]
      exact single_le_sum (f := fun i => (C.comark i : ℝ) * ((n i : ℝ) + 1))
        (fun i _ => by positivity) (mem_univ i)
  have hsum := sum_vertexWeight hmem
  rw [← add_sum_erase _ _ (mem_univ (some j))] at hsum
  have hrest : ∑ o ∈ univ.erase (some j), vertexWeight C k σ o = S := by
    refine Eq.trans ?_ (rfl : ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) = S)
    refine sum_nbij' (fun o => o.getD j) (fun i => if i = j then none else some i)
      (fun _ _ => mem_univ _) (fun i _ => ?_) (fun o ho => ?_) (fun i _ => ?_) fun o ho => ?_
    · by_cases hi : i = j <;> simp [hi]
    · cases o with
      | none => simp
      | some i =>
        have hij : i ≠ j := fun h => (mem_erase.1 ho).1 (congrArg some h)
        simp [hij]
    · by_cases hi : i = j <;> simp [hi]
    · rw [← hfree]
      cases o with
      | none => simp [vertexWeight, freeCoord, ha]
      | some i =>
        have hij : i ≠ j := fun h => (mem_erase.1 ho).1 (congrArg some h)
        simp [vertexWeight, freeCoord, hij]
  by_contra hne
  have hle := exists_chosenVertex C k σ (some j)
  linarith [hother _ hne]

end WittenVolume
