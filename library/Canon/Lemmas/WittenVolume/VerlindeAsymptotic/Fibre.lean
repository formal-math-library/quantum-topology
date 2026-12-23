/-
The summands of the Verlinde number with one vertex chosen.
-/
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Terms

/-!
# The summands at one vertex

## Main results

* `WittenVolume.exists_abs_sum_fibre_sub_le`: at each special vertex the summands give
  `(K / 2π) ^ (2pN)` times the limit series, up to a factor `1 + O(1/K)`.
* `WittenVolume.exists_abs_sum_fibre_le`: at each other vertex they give `O(K ^ (2p(N-1)))`.
-/

open QuantumGroup Finset Real

namespace WittenVolume

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The functional of free coordinates at a vertex of the alcove. -/
noncomputable def chartPoint : Option I → (I → ℕ) → I → ℝ
  | none => shiftedPoint C
  | some j => vertexPoint C j

/-- A vertex of the alcove is special if it is the origin or has `θ j = 1`. -/
def IsSpecialVertex (o : Option I) : Prop :=
  ∀ j ∈ o, C.highestRoot j = 1

/-- The weights of level `k` with a given chosen vertex. -/
noncomputable def vertexFibre (k : ℕ) (o : Option I) : Finset (I → ℤ) :=
  (Verlinde.levelWeights C k).filter fun σ => chosenVertex C k σ = o

variable {C} (hC : C.IsFiniteType) (hI : C.IsIndecomposable)

include hC hI in
/-- The product over the positive roots at a special vertex is a permutation of that at the
origin, and no value vanishes. -/
theorem exists_perm_chartPoint {o : Option I} (ho : IsSpecialVertex C o) (p : ℕ) :
    ∃ e : Equiv.Perm I, ∀ n : I → ℕ,
      (∀ β ∈ C.positiveRoots, rootValue (chartPoint C o n) β ≠ 0) ∧
      ∏ β ∈ hC.finite_positiveRoots.toFinset,
        (|rootValue (chartPoint C o n) β| ^ (2 * p))⁻¹ = limitTerm C p (n ∘ e) := by
  cases o with
  | none =>
    refine ⟨1, fun n => ⟨fun β hβ => (rootValue_shiftedPoint_pos hC hI n hβ).ne', ?_⟩⟩
    rw [limitTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots]
    exact prod_congr rfl fun β _ => by rw [(even_two_mul p).pow_abs]; rfl
  | some j =>
    obtain ⟨e, he⟩ := exists_perm_prod_abs_rootValue hC hI (ho j rfl)
    refine ⟨e, fun n => ⟨fun β hβ => ?_, ?_⟩⟩
    · rcases rootValue_vertexPoint_sign hC hI (ho j rfl) n hβ with h | h
      exacts [h.2.ne', h.2.ne]
    · rw [limitTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots, prod_inv_distrib,
        prod_inv_distrib, prod_pow, prod_pow]
      rw [show ∏ β ∈ hC.finite_positiveRoots.toFinset, |rootValue (chartPoint C (some j) n) β| =
        _ from he n]

include hC hI in
/-- At a special vertex the absolute values stay below `(1 - 1/(r+1)) K`, grow at most linearly
in the free coordinates, and have the sines of the values of the shifted weight. -/
theorem chartPoint_estimates {o : Option I} (ho : IsSpecialVertex C o) (p : ℕ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ k : ℕ, ∀ σ ∈ vertexFibre C k o, ∀ β ∈ C.positiveRoots,
      |rootValue (chartPoint C o (freeCoord C k o σ)) β| ≤
          (1 - 1 / (Fintype.card I + 1)) * ((k : ℝ) + C.dualCoxeterNumber) ∧
        |rootValue (chartPoint C o (freeCoord C k o σ)) β| ≤
          Λ * ∑ l, ((freeCoord C k o σ l : ℝ) + 1) ∧
        (2 * sin (π * rootValue (shiftedPoint C (natCoord σ)) β /
            ((k : ℝ) + C.dualCoxeterNumber))) ^ (2 * p) =
          (2 * sin (π * |rootValue (chartPoint C o (freeCoord C k o σ)) β| /
            ((k : ℝ) + C.dualCoxeterNumber))) ^ (2 * p) := by
  set Λ := 1 + ∑ i, (C.comark i : ℝ)
  refine ⟨Λ, by positivity, fun k σ hσ β hβ => ?_⟩
  obtain ⟨hlev, hch⟩ := mem_filter.1 hσ
  set K := (k : ℝ) + C.dualCoxeterNumber
  set n := natCoord σ
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (Nat.cast_pos.2 (Nat.succ_pos _))
  have hwo := le_mul_vertexWeight_chosen hlev
  rw [hch] at hwo
  have hbig : K / (Fintype.card I + 1) ≤ vertexWeight C k σ o := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum := sum_vertexWeight hlev
  rw [Fintype.sum_option] at hsum
  simp only [vertexWeight] at hsum
  have hx := rootValue_shiftedPoint_pos hC hI n hβ
  have hxle := rootValue_le_highest hC hI n hβ
  have hlin : ∀ m : I → ℕ, ∑ i, (C.comark i : ℝ) * ((m i : ℝ) + 1) ≤
      (∑ i, (C.comark i : ℝ)) * ∑ l, ((m l : ℝ) + 1) := fun m => by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun l => (m l : ℝ) + 1) (fun l _ => by positivity) (mem_univ i))
      (Nat.cast_nonneg _)
  have hmone : ∀ m : I → ℕ, 0 ≤ ∑ l, ((m l : ℝ) + 1) := fun m =>
    sum_nonneg fun l _ => by positivity
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  cases o with
  | none =>
    simp only [vertexWeight] at hbig
    rw [show freeCoord C k none σ = n from rfl]
    simp only [chartPoint, abs_of_pos hx]
    refine ⟨by linarith, ?_, trivial⟩
    nlinarith [hlin n, hmone n]
  | some j =>
    have hj := ho j rfl
    obtain ⟨ha, he⟩ := comark_eq_one hC hI hj
    simp only [vertexWeight, ha, Nat.cast_one, one_mul] at hbig
    have hv := rootValue_vertexPoint_freeCoord hC hI hlev hj β
    have hrest : ∑ i, (C.comark i : ℝ) * ((freeCoord C k (some j) σ i : ℝ) + 1) =
        K - ((n j : ℝ) + 1) := by
      have h1 : ∀ i ∈ univ.erase j, (C.comark i : ℝ) * ((freeCoord C k (some j) σ i : ℝ) + 1) =
          (C.comark i : ℝ) * ((n i : ℝ) + 1) := fun i hi => by
        simp [freeCoord, n, ne_of_mem_erase hi]
      rw [← add_sum_erase _ _ (mem_univ j)] at hsum
      rw [← add_sum_erase _ _ (mem_univ j), sum_congr rfl h1]
      simp only [freeCoord, Function.update_self, ha, Nat.cast_one, one_mul] at hsum ⊢
      linarith
    have hl := hlin (freeCoord C k (some j) σ)
    have hm := hmone (freeCoord C k (some j) σ)
    rcases rootValue_vertexPoint_sign hC hI hj (freeCoord C k (some j) σ) hβ with h | h
    · have h0 := rootValue_le_of_eq_zero hC hI n hβ h.1
      rw [ha, Nat.cast_one, one_mul] at h0
      simp only [chartPoint, abs_of_pos h.2]
      rw [hv, h.1, Int.cast_zero, zero_mul, sub_zero]
      refine ⟨by linarith [(slack C k σ).cast_nonneg (α := ℝ)], ?_, rfl⟩
      nlinarith [(slack C k σ).cast_nonneg (α := ℝ)]
    · have hxj : (n j : ℝ) + 1 ≤ rootValue (shiftedPoint C n) β := by
        have hpos : ∀ i ∈ univ, 0 ≤ (β i : ℝ) * shiftedPoint C n i := fun i _ =>
          mul_nonneg (mod_cast hβ.2 i) (mul_nonneg (rootScale_pos hC hI i).le (by positivity))
        refine le_trans ?_ (single_le_sum hpos (mem_univ j))
        simp [h.1, shiftedPoint, he]
      simp only [chartPoint, abs_of_neg h.2]
      rw [hv, h.1, Int.cast_one, one_mul, neg_sub]
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith
      · rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hK.ne', sin_pi_sub]

include hC hI in
/-- **A special vertex.**  The summands with this chosen vertex give `(K / 2π) ^ (2pN)` times the
limit series, up to a factor `1 + O(1/K)`. -/
theorem exists_abs_sum_fibre_sub_le {o : Option I} (ho : IsSpecialVertex C o) {p : ℕ}
    (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ,
      |∑ σ ∈ vertexFibre C k o, sineTerm C k p σ -
          ((((k : ℝ) + C.dualCoxeterNumber) / (2 * π)) ^ (2 * p)) ^
            hC.finite_positiveRoots.toFinset.card * ∑' n, limitTerm C p n| ≤
        c * ((((k : ℝ) + C.dualCoxeterNumber) / (2 * π)) ^ (2 * p)) ^
            hC.finite_positiveRoots.toFinset.card / ((k : ℝ) + C.dualCoxeterNumber) := by
  set S := hC.finite_positiveRoots.toFinset
  obtain ⟨e, hπ⟩ := exists_perm_chartPoint hC hI ho p
  obtain ⟨Λ, hΛ, hest⟩ := chartPoint_estimates hC hI ho p
  obtain ⟨c₁, hc₁, hlim⟩ := limitTerm_le hC hI hp
  obtain ⟨c₂, hc₂, hnear⟩ := abs_prod_inv_two_mul_sin_sub_le
    (ε := 1 / ((Fintype.card I : ℝ) + 1)) (by positivity) p S.card
  set G : (I → ℕ) → ℝ := fun n => limitTerm C p (n ∘ e) with hG
  have hGsum : Summable G :=
    (summable_limitTerm hC hI hp).comp_injective fun a b hab => funext fun i => by
      simpa using congrFun hab (e.symm i)
  have hGle : ∀ n, 0 ≤ G n ∧ G n ≤ c₁ * invSqProd n := fun n => by
    refine ⟨(hlim _).1, (hlim _).2.trans_eq ?_⟩
    rw [invSqProd, invSqProd, ← Equiv.prod_comp e fun i => (((n i : ℝ) + 1) ^ 2)⁻¹]
    rfl
  have hGtsum : ∑' n, G n = ∑' n, limitTerm C p n :=
    ((e.arrowCongr (Equiv.refl ℕ)).symm.tsum_eq (limitTerm C p))
  set r := (Fintype.card I : ℝ)
  set P := (2 : ℝ) ^ Fintype.card I
  set A := 1 + ∑ i, (C.comark i : ℝ)
  refine ⟨c₁ * r * P * (2 * A) + c₂ * (S.card * (Λ ^ 2 * r)) * c₁ * (r * P), by positivity,
    fun k => ?_⟩
  set K := (k : ℝ) + C.dualCoxeterNumber
  set Q := ((K / (2 * π)) ^ (2 * p)) ^ S.card
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (Nat.cast_pos.2 (Nat.succ_pos _))
  have hQ : 0 ≤ Q := by positivity
  set F := (vertexFibre C k o).image (freeCoord C k o)
  have hinj : Set.InjOn (freeCoord C k o) (vertexFibre C k o : Set (I → ℤ)) :=
    (freeCoord_injOn hC hI k o).mono (coe_subset.2 (filter_subset _ _))
  have hterm : ∀ σ ∈ vertexFibre C k o,
      |sineTerm C k p σ - Q * G (freeCoord C k o σ)| ≤ c₂ * Q *
        ((S.card * (Λ ^ 2 * r) * ∑ l, ((freeCoord C k o σ l : ℝ) + 1) ^ 2) / K ^ 2 *
          (c₁ * invSqProd (freeCoord C k o σ))) := by
    intro σ hσ
    set m := freeCoord C k o σ
    have hy : ∀ β ∈ S, 0 < |rootValue (chartPoint C o m) β| ∧
        |rootValue (chartPoint C o m) β| ≤ (1 - 1 / (r + 1)) * K := fun β hβ =>
      have h := hC.finite_positiveRoots.mem_toFinset.1 hβ
      ⟨abs_pos.2 ((hπ m).1 β h), (hest k σ hσ β h).1⟩
    have h1 := hnear S (fun β => |rootValue (chartPoint C o m) β|) K rfl hK hy
    rw [show ∏ β ∈ S, (|rootValue (chartPoint C o m) β| ^ (2 * p))⁻¹ = G m from (hπ m).2] at h1
    rw [sineTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots,
      prod_congr rfl fun β hβ => congrArg (·⁻¹)
        (hest k σ hσ β (hC.finite_positiveRoots.mem_toFinset.1 hβ)).2.2]
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hGle m).2 (hGle m).1 (by positivity))
      (by positivity)
    simp only [div_pow, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ β ∈ S, |rootValue (chartPoint C o m) β| ^ 2
        ≤ ∑ _β ∈ S, Λ ^ 2 * (r * ∑ l, ((m l : ℝ) + 1) ^ 2) := by
          refine sum_le_sum fun β hβ => ?_
          refine (pow_le_pow_left₀ (abs_nonneg _)
            (hest k σ hσ β (hC.finite_positiveRoots.mem_toFinset.1 hβ)).2.1 2).trans ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact sq_sum_le_card_mul_sum_sq
      _ = S.card * (Λ ^ 2 * r) * ∑ l, ((m l : ℝ) + 1) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hA : |∑ σ ∈ vertexFibre C k o, sineTerm C k p σ - Q * ∑ n ∈ F, G n| ≤
      c₂ * (S.card * (Λ ^ 2 * r)) * c₁ * (r * P) * Q / K := by
    rw [sum_image hinj, mul_sum, ← sum_sub_distrib]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)).trans ?_
    rw [← sum_image (g := freeCoord C k o) (f := fun m => c₂ * Q *
      ((S.card * (Λ ^ 2 * r) * ∑ l, ((m l : ℝ) + 1) ^ 2) / K ^ 2 * (c₁ * invSqProd m))) hinj]
    calc ∑ m ∈ F, c₂ * Q *
          ((S.card * (Λ ^ 2 * r) * ∑ l, ((m l : ℝ) + 1) ^ 2) / K ^ 2 * (c₁ * invSqProd m))
        = c₂ * (S.card * (Λ ^ 2 * r)) * c₁ * Q / K ^ 2 *
            ∑ l, ∑ m ∈ F, ((m l : ℝ) + 1) ^ 2 * invSqProd m := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [← sum_mul]
          ring
      _ ≤ c₂ * (S.card * (Λ ^ 2 * r)) * c₁ * Q / K ^ 2 * ∑ _l : I, P * K := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) (by positivity)
          refine sum_sq_mul_invSqProd_le l hK.le F fun m hm => ?_
          obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hm
          exact freeCoord_add_one_le hC hI (mem_filter.1 hσ).1 o l
      _ = c₂ * (S.card * (Λ ^ 2 * r)) * c₁ * (r * P) * Q / K := by
          rw [sum_const, nsmul_eq_mul, card_univ]
          field_simp
          ring
  have hsmall : ∀ n, n ∉ F → ∃ l, K / (2 * A) ≤ (n l : ℝ) + 1 := by
    intro n hn
    by_contra hno
    push Not at hno
    refine hn ?_
    have hhalf : 2 * ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) < K := by
      have hpos : 0 < A := by positivity
      calc 2 * ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1)
          ≤ 2 * ∑ i, (C.comark i : ℝ) * (K / (2 * A)) := by
            gcongr with i
            exact (hno i).le
        _ = K * ((A - 1) / A) := by
            rw [← sum_mul, show A - 1 = ∑ i, (C.comark i : ℝ) from add_sub_cancel_left _ _]
            field_simp
        _ < K := mul_lt_of_lt_one_right hK ((div_lt_one hpos).2 (sub_one_lt A))
    cases o with
    | none =>
      obtain ⟨σ, hσ, hch, hfree⟩ := exists_chosenVertex_eq_none hC hI hhalf
      exact mem_image.2 ⟨σ, mem_filter.2 ⟨hσ, hch⟩, hfree⟩
    | some j =>
      obtain ⟨σ, hσ, hch, hfree⟩ := exists_chosenVertex_eq_some hC hI (ho j rfl) hhalf
      exact mem_image.2 ⟨σ, mem_filter.2 ⟨hσ, hch⟩, hfree⟩
  have hlow : ∑ n ∈ F, G n ≤ ∑' n, G n := hGsum.sum_le_tsum F fun n _ => (hGle n).1
  have hup : ∑' n, G n ≤ ∑ n ∈ F, G n + c₁ * r * P * (2 * A) / K := by
    refine Real.tsum_le_of_sum_le (fun n => (hGle n).1) fun T => ?_
    rw [← sum_inter_add_sum_sdiff T F G]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun n _ _ => (hGle n).1) ?_
    calc ∑ n ∈ T \ F, G n
        ≤ ∑ n ∈ T \ F, ∑ l, if K / (2 * A) ≤ (n l : ℝ) + 1 then c₁ * invSqProd n else 0 := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨l, hl⟩ := hsmall n (mem_sdiff.1 hn).2
          refine (hGle n).2.trans (le_trans (by rw [if_pos hl]) (single_le_sum
            (f := fun l => if K / (2 * A) ≤ (n l : ℝ) + 1 then c₁ * invSqProd n else 0)
            (fun l _ => ?_) (mem_univ l)))
          split_ifs
          exacts [mul_nonneg hc₁ (invSqProd_pos n).le, le_rfl]
      _ ≤ ∑ _l : I, c₁ * (P / max 1 (K / (2 * A))) := by
          rw [sum_comm]
          refine sum_le_sum fun l _ => ?_
          rw [← sum_filter, ← mul_sum]
          refine mul_le_mul_of_nonneg_left (sum_invSqProd_le_of_le l (le_max_left _ _) _
            fun n hn => max_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) (mem_filter.1 hn).2) hc₁
      _ ≤ ∑ _l : I, c₁ * (P / (K / (2 * A))) := by
          gcongr
          exact le_max_right _ _
      _ = c₁ * r * P * (2 * A) / K := by
          rw [sum_const, nsmul_eq_mul, card_univ]
          field_simp
          ring
  rw [← hGtsum]
  calc |∑ σ ∈ vertexFibre C k o, sineTerm C k p σ - Q * ∑' n, G n|
      ≤ |∑ σ ∈ vertexFibre C k o, sineTerm C k p σ - Q * ∑ n ∈ F, G n| +
          |Q * ∑ n ∈ F, G n - Q * ∑' n, G n| := abs_sub_le _ _ _
    _ ≤ c₂ * (S.card * (Λ ^ 2 * r)) * c₁ * (r * P) * Q / K +
          Q * (c₁ * r * P * (2 * A) / K) := by
        refine add_le_add hA ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg hQ]
        refine mul_le_mul_of_nonneg_left ?_ hQ
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlow)]
        linarith
    _ = _ := by ring

include hC hI in
/-- **The other vertices.**  Their summands give `O(K ^ (2p(N-1)))`. -/
theorem exists_abs_sum_fibre_le {o : Option I} (ho : ¬IsSpecialVertex C o) {p : ℕ}
    (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, |∑ σ ∈ vertexFibre C k o, sineTerm C k p σ| ≤
      c * (((k : ℝ) + C.dualCoxeterNumber) ^ (2 * p)) ^
        (hC.finite_positiveRoots.toFinset.card - 1) := by
  obtain ⟨j, rfl, hj⟩ : ∃ j, o = some j ∧ C.highestRoot j ≠ 1 := by
    simp only [IsSpecialVertex, Option.mem_def, not_forall] at ho
    obtain ⟨j, hj, h⟩ := ho
    exact ⟨j, hj, h⟩
  obtain ⟨c, hc, h⟩ := sineTerm_le_of_not_special hC hI hp hj
  refine ⟨c * 2 ^ Fintype.card I, by positivity, fun k => ?_⟩
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ hσ =>
    h k σ (mem_filter.1 hσ).1 (mem_filter.1 hσ).2)).trans ?_
  rw [← mul_sum, mul_right_comm c (2 ^ Fintype.card I : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg hc (pow_nonneg ((even_two_mul p).pow_nonneg _) _))
  rw [← sum_image (g := freeCoord C k (some j)) (f := invSqProd)
    ((freeCoord_injOn hC hI k (some j)).mono (coe_subset.2 (filter_subset _ _)))]
  exact sum_invSqProd_le _

end WittenVolume
