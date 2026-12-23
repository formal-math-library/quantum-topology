import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.Projections

/-!
# The ideal of the Jones projection

The ideal of the last Jones projection is two-sided and passes to the next level.  Multiplying by
the Jones projection carries the minimal projections of `P (+, m)` to minimal projections of
`P (+, m + 2)` in this ideal, and every minimal projection in the ideal is equivalent to one of
these.

## Main definitions

* `Level.ideal`: the ideal, in the star algebra of the level.
* `Level.lift`: the level `m` as the corner of the Jones projection in the level `m + 2`.

## Main results

* `Level.exists_mvNEquiv_lift`: the minimal projections in the ideal.
-/

noncomputable section

namespace SharedLemmas.Subfactor

open ShadedPlanar Module

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

namespace Level

variable {h : IsSubfactor O δ} {n m : ℕ} {p q : Level h n}

variable (h n) in
/-- The ideal of the last Jones projection, in the star algebra of the level. -/
def ideal : Submodule ℂ (Level h n) := O.basicIdeal n

/-- The ideal is spanned by the sandwiches of the Jones projection. -/
theorem ideal_add_two : ideal h (m + 2) =
    Submodule.span ℂ {z | ∃ x y : Level h (m + 1), incl x * jones h m * incl y = z} :=
  rfl

/-- Below the level two the ideal is zero. -/
theorem eq_zero_or_of_mem_ideal :
    ∀ {n : ℕ} {x : Level h n}, x ∈ ideal h n → x = 0 ∨ ∃ m, n = m + 2
  | 0, _, hx => Or.inl ((Submodule.mem_bot ℂ).1 hx)
  | 1, _, hx => Or.inl ((Submodule.mem_bot ℂ).1 hx)
  | m + 2, _, _ => Or.inr ⟨m, rfl⟩

/-- A sandwich of the Jones projection is in the ideal. -/
theorem incl_mul_jones_mul_incl_mem (x y : Level h (m + 1)) :
    incl x * jones h m * incl y ∈ ideal h (m + 2) := by
  rw [ideal_add_two]
  exact Submodule.subset_span ⟨x, y, rfl⟩

/-- Multiplying by any element on the right preserves the ideal. -/
theorem mul_mem_ideal_right {x y : Level h n} (hx : x ∈ ideal h n) : x * y ∈ ideal h n := by
  obtain rfl | ⟨m, rfl⟩ := eq_zero_or_of_mem_ideal hx
  · rwa [zero_mul]
  rw [ideal_add_two] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, hc⟩ := exists_jones_mul_eq (incl b * y)
    exact Submodule.subset_span ⟨a, c, by simp only [mul_assoc, hc]⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- The ideal is closed under adjoints. -/
theorem star_mem_ideal {x : Level h n} (hx : x ∈ ideal h n) : star x ∈ ideal h n := by
  obtain rfl | ⟨m, rfl⟩ := eq_zero_or_of_mem_ideal hx
  · rwa [star_zero]
  rw [ideal_add_two] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    exact Submodule.subset_span ⟨star b, star a, by
      simp only [star_mul, map_star, star_jones, mul_assoc]⟩
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => rw [star_add]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- Multiplying by any element on the left preserves the ideal. -/
theorem mul_mem_ideal_left {x y : Level h n} (hy : y ∈ ideal h n) : x * y ∈ ideal h n := by
  have := star_mem_ideal (mul_mem_ideal_right (y := star x) (star_mem_ideal hy))
  rwa [star_mul, star_star, star_star] at this

/-- The inclusion carries the ideal to the ideal of the next level. -/
theorem incl_mem_ideal {x : Level h n} (hx : x ∈ ideal h n) : incl x ∈ ideal h (n + 1) := by
  obtain rfl | ⟨m, rfl⟩ := eq_zero_or_of_mem_ideal hx
  · rw [map_zero]
    exact Submodule.zero_mem _
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h.pos_delta.ne'
  have hj : incl (jones h m) ∈ ideal h (m + 1 + 2) := by
    have := Submodule.smul_mem _ ((δ : ℂ) * δ)
      (incl_mul_jones_mul_incl_mem (jones h m) (jones h m))
    rwa [mul_assoc, incl_jones_mul_jones_mul_incl_jones, smul_smul,
      show (δ : ℂ) * δ * ((δ : ℂ)⁻¹ * (δ : ℂ)⁻¹) = 1 by field_simp, one_smul] at this
  rw [ideal_add_two] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    rw [map_mul, map_mul]
    exact mul_mem_ideal_right (mul_mem_ideal_left hj)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- A minimal projection outside the ideal is killed by the ideal. -/
theorem mul_eq_zero_of_mem_ideal (hp : O.IsMinimalProjection p) (hpI : p ∉ ideal h n)
    {x : Level h n} (hx : x ∈ ideal h n) : x * p = 0 := by
  obtain ⟨⟨-, hps⟩, -, -⟩ := isMinimalProjection_iff.1 hp
  obtain ⟨c, hc⟩ := exists_eq_smul hp (star x * x)
  have hc0 : c = 0 := by
    by_contra h0
    have hmem : c • p ∈ ideal h n :=
      hc ▸ mul_mem_ideal_right (mul_mem_ideal_left (mul_mem_ideal_left hx))
    exact hpI ((Submodule.smul_mem_iff _ h0).1 hmem)
  refine eq_zero_of_star_mul_self ?_
  rw [star_mul, hps.star_eq, mul_assoc, ← mul_assoc (star x), ← mul_assoc, hc, hc0, zero_smul]

/-- The ideal contains every projection that is equivalent to one of its members. -/
theorem mem_ideal_of_mvNEquiv (hp : IsStarProjection p) (hq : IsStarProjection q)
    (H : O.MvNEquiv p q) (hqI : q ∈ ideal h n) : p ∈ ideal h n := by
  obtain ⟨v, hv, -, hvp, -⟩ := exists_isometry hp hq H
  rw [← hvp, ← hv]
  exact mul_mem_ideal_left (mul_mem_ideal_right hqI)

/-! ### Projections from two levels below -/

variable (h m) in
/-- The level `m` as the corner of the Jones projection in the level `m + 2`. -/
def lift : Level h m →⋆ₙₐ[ℂ] Level h (m + 2) where
  toFun x := incl (incl x) * jones h m
  map_smul' c x := by simp only [map_smul, smul_mul_assoc, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero, zero_mul]
  map_add' x y := by simp only [map_add, add_mul]
  map_mul' x y := by
    rw [mul_assoc, ← mul_assoc (jones h m), jones_mul_incl_incl, mul_assoc, jones_mul_jones,
      map_mul, map_mul, mul_assoc]
  map_star' x := by rw [star_mul, star_jones, ← map_star, ← map_star, jones_mul_incl_incl]

/-- The value of the embedding. -/
theorem lift_apply (x : Level h m) : lift h m x = incl (incl x) * jones h m := rfl

/-- The embedding in the corner preserves the trace. -/
theorem tr_lift (x : Level h m) : tr h (m + 2) (lift h m x) = tr h m x := by
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h.pos_delta.ne'
  rw [lift_apply, tr_mul_comm, tr_jones_mul_incl, tr_incl, inv_mul_cancel_left₀ hδ]

/-- The embedding in the corner is injective. -/
theorem eq_zero_of_lift_eq_zero {x : Level h m} (hx : lift h m x = 0) : x = 0 := by
  by_contra h0
  obtain ⟨r, hr, he⟩ := exists_tr_star_mul_self h0
  rw [← tr_lift, map_mul, hx, mul_zero, map_zero] at he
  exact hr.ne' (Complex.ofReal_eq_zero.1 he.symm)

/-- An element between two elements of the corner is in the corner. -/
theorem exists_lift_eq (a b : Level h m) (x : Level h (m + 2)) :
    ∃ z, lift h m a * x * lift h m b = lift h m (a * z * b) := by
  obtain ⟨y, hy⟩ := exists_jones_mul_eq x
  obtain ⟨z, hz⟩ := exists_jones_mul_incl_mul_jones y
  refine ⟨z, ?_⟩
  calc lift h m a * x * lift h m b
      = incl (incl a) * (jones h m * x * jones h m) * incl (incl b) := by
        rw [lift_apply, lift_apply, ← jones_mul_incl_incl b]
        simp only [mul_assoc]
    _ = lift h m (a * z * b) := by
        rw [hy, hz, lift_apply, mul_assoc, mul_assoc, jones_mul_incl_incl]
        simp only [map_mul, mul_assoc]

/-- The embedding in the corner preserves minimal projections. -/
theorem isMinimalProjection_lift {r : Level h m} (hr : O.IsMinimalProjection r) :
    O.IsMinimalProjection (lift h m r) := by
  obtain ⟨⟨hrr, hrs⟩, hr0, -⟩ := isMinimalProjection_iff.1 hr
  have hproj : IsStarProjection (lift h m r) :=
    ⟨by rw [IsIdempotentElem, ← map_mul, hrr.eq], by rw [IsSelfAdjoint, ← map_star, hrs.star_eq]⟩
  refine isMinimalProjection_iff.2 ⟨hproj, fun e => hr0 (eq_zero_of_lift_eq_zero e),
    fun q hq hrq => ?_⟩
  have hqr : q * lift h m r = q := by
    have := congrArg star hrq
    rwa [star_mul, hq.isSelfAdjoint.star_eq, hproj.isSelfAdjoint.star_eq] at this
  obtain ⟨z, hz⟩ := exists_lift_eq r r q
  obtain ⟨c, hc⟩ := exists_eq_smul hr z
  rw [hrq, hqr, hc, map_smul] at hz
  have hcc := hq.isIdempotentElem.eq
  rw [hz, smul_mul_smul_comm, hproj.isIdempotentElem.eq] at hcc
  rcases IsIdempotentElem.iff_eq_zero_or_one.1
    (smul_left_injective ℂ (fun e => hr0 (eq_zero_of_lift_eq_zero e)) hcc) with rfl | rfl
  · exact Or.inl (by rw [hz, zero_smul])
  · exact Or.inr (by rw [hz, one_smul])

/-- The embedding in the corner reflects equivalence of minimal projections. -/
theorem mvNEquiv_of_lift {r r' : Level h m} (hr : O.IsMinimalProjection r)
    (hr' : O.IsMinimalProjection r') (H : O.MvNEquiv (lift h m r) (lift h m r')) :
    O.MvNEquiv r r' := by
  obtain ⟨hl, hl0, -⟩ := isMinimalProjection_iff.1 (isMinimalProjection_lift hr)
  obtain ⟨v, hv, hv', hvr, -⟩ := exists_isometry hl
    (isMinimalProjection_iff.1 (isMinimalProjection_lift hr')).1 H
  obtain ⟨z, hz⟩ := exists_lift_eq r' r v
  refine mvNEquiv_of_mul_mul_ne_zero hr hr' (y := z) fun e => hl0 ?_
  rw [hv, hv', e, map_zero] at hz
  rw [← hvr, hz, mul_zero]

/-- The embedding in the corner preserves equivalence. -/
theorem mvNEquiv_lift {r r' : Level h m} (H : O.MvNEquiv r r') :
    O.MvNEquiv (lift h m r) (lift h m r') := by
  obtain ⟨u, hu, hu'⟩ := mvNEquiv_iff.1 H
  exact mvNEquiv_iff.2 ⟨lift h m u, by rw [← map_star, ← map_mul, hu],
    by rw [← map_star, ← map_mul, hu']⟩

/-- The corner of the Jones projection is in the ideal. -/
theorem lift_mem_ideal (x : Level h m) : lift h m x ∈ ideal h (m + 2) := by
  have := incl_mul_jones_mul_incl_mem (h := h) (incl x) 1
  rwa [map_one, mul_one] at this

/-- Every minimal projection in the ideal is equivalent to one from two levels below. -/
theorem exists_mvNEquiv_lift {e : Level h (m + 2)} (he : O.IsMinimalProjection e)
    (heI : e ∈ ideal h (m + 2)) :
    ∃ r : Level h m, O.IsMinimalProjection r ∧ O.MvNEquiv (lift h m r) e := by
  obtain ⟨hep, he0, -⟩ := isMinimalProjection_iff.1 he
  obtain ⟨z, hz⟩ : ∃ z, e * z * jones h m ≠ 0 := by
    by_contra! H
    have key : ∀ x ∈ ideal h (m + 2), e * x = 0 := by
      intro x hx
      rw [ideal_add_two] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, b, rfl⟩ := hx
        rw [← mul_assoc, ← mul_assoc, H, zero_mul]
      | zero => exact mul_zero _
      | add x x' _ _ hx hx' => rw [mul_add, hx, hx', add_zero]
      | smul c x _ hx => rw [mul_smul_comm, hx, smul_zero]
    exact he0 (hep.isIdempotentElem.eq.symm.trans (key e heI))
  obtain ⟨ι, _, r, hr, -, hsum⟩ := exists_decomposition (IsStarProjection.one (Level h m))
  have hj : jones h m = ∑ i, lift h m (r i) := by
    rw [← map_sum, hsum, lift_apply, map_one, map_one, one_mul]
  obtain ⟨i, hi⟩ : ∃ i, e * z * lift h m (r i) ≠ 0 := by
    by_contra! H
    exact hz (by rw [hj, Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => H i)
  exact ⟨r i, hr i, mvNEquiv_of_mul_mul_ne_zero (isMinimalProjection_lift (hr i)) he hi⟩

end Level

end SharedLemmas.Subfactor

end
