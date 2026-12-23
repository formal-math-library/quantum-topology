import Canon.Lemmas.Subfactor.JonesProjection

/-!
# Alternating products of Jones projections

In a Jones tower the product `F a r = e (a + 1) e (a + 3) ⋯ e (a + 2 r - 1)` is a projection that
cuts the level `T (a + 2 r)` down to `T a`: the left ideal `T (a + 2 r) F a r` is a copy of the
level `T (a + r)`, embedded by right multiplication with a fixed element `W a r`. This is the
multi-step basic construction in the form that bimodules need.

## Main definitions

* `SmallIndexSubfactors.altProj e a r`: the projection `F a r`.
* `SmallIndexSubfactors.altWord e a r`: the element `W a r`.

## Main results

* `SmallIndexSubfactors.eq_zero_of_mul_altWord`, `SmallIndexSubfactors.exists_mul_altProj_eq`:
  right multiplication by `W a r` maps `T (a + r)` bijectively onto `T (a + 2 r) F a r`.
* `SmallIndexSubfactors.exists_altProj_mul_mul_altProj`: `F T (a + 2 r) F = T a F`.
* `SmallIndexSubfactors.one_mem_span_altProj`: `F` generates `T (a + 2 r)` as an ideal.
-/

namespace SmallIndexSubfactors

open Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The product `e (a + 1) * e (a + 3) * ⋯` of `r` Jones projections of alternate indices. -/
def altProj (e : ℕ → B) (a : ℕ) : ℕ → B
  | 0 => 1
  | r + 1 => altProj e a r * e (a + 2 * r + 1)

/-- The element by which the level `T (a + r)` is carried onto `T (a + 2 r) * altProj e a r`. -/
def altWord (e : ℕ → B) : ℕ → ℕ → B
  | _, 0 => 1
  | a, r + 1 => altWord e (a + 1) r * altProj e a (r + 1)

/-- The alternating product lies in the level above its last index. -/
theorem altProj_mem (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    altProj e a r ∈ T (a + 2 * r) := by
  induction r with
  | zero => exact one_mem _
  | succ r ih =>
    exact mul_mem (h.mono_le (by omega) ih) (h.e_mem_of_le (k := a + 2 * r) (by omega))

/-- The alternating product commutes with the levels up to `T a`. -/
theorem altProj_commute (h : IsAlgebraicJonesTower T e tr) {a : ℕ} (r : ℕ) {i : ℕ} (hi : i ≤ a)
    {x : B} (hx : x ∈ T i) : Commute (altProj e a r) x := by
  induction r with
  | zero => exact Commute.one_left x
  | succ r ih =>
    exact ih.mul_left (h.e_commute_of_le (k := a + 2 * r) (by omega) hx)

/-- A Jones projection of higher index commutes with the alternating product. -/
theorem e_commute_altProj (h : IsAlgebraicJonesTower T e tr) {a r j : ℕ} (hj : a + 2 * r ≤ j) :
    Commute (e (j + 1)) (altProj e a r) :=
  h.e_commute_of_le hj (altProj_mem h a r)

/-- The alternating product is a projection. -/
theorem isStarProjection_altProj (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    IsStarProjection (altProj e a r) := by
  induction r with
  | zero => exact IsStarProjection.one B
  | succ r ih =>
    exact ih.mul (h.e_isStarProjection _) (e_commute_altProj h le_rfl).symm

/-- The alternating product is idempotent. -/
theorem altProj_mul_self (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    altProj e a r * altProj e a r = altProj e a r :=
  (isStarProjection_altProj h a r).isIdempotentElem.eq

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The first factor of an alternating product may be split off on the left. -/
theorem altProj_succ_left (a r : ℕ) :
    altProj e a (r + 1) = e (a + 1) * altProj e (a + 2) r := by
  induction r with
  | zero => simp [altProj]
  | succ r ih =>
    change altProj e a (r + 1) * e (a + 2 * (r + 1) + 1) = _
    rw [ih, mul_assoc, show a + 2 * (r + 1) + 1 = a + 2 + 2 * r + 1 by omega]
    rfl

/-- `F a r * F (a + 1) r * F a r = τ ^ r • F a r`. -/
theorem altProj_zigzag (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    altProj e a r * altProj e (a + 1) r * altProj e a r = tr (e 1) ^ r • altProj e a r := by
  induction r generalizing a with
  | zero => simp [altProj]
  | succ r ih =>
    have hG : Commute (altProj e (a + 2) r) (e (a + 1)) :=
      altProj_commute h r le_rfl (h.e_mem a)
    have hH : Commute (altProj e (a + 3) r) (e (a + 1)) :=
      altProj_commute h r (Nat.le_succ _) (h.e_mem a)
    rw [altProj_succ_left, altProj_succ_left]
    calc e (a + 1) * altProj e (a + 2) r * (e (a + 1 + 1) * altProj e (a + 3) r) *
          (e (a + 1) * altProj e (a + 2) r)
        = altProj e (a + 2) r * (e (a + 1) * e (a + 2) * e (a + 1)) *
            altProj e (a + 3) r * altProj e (a + 2) r := by
          rw [show e (a + 1) * altProj e (a + 2) r * (e (a + 1 + 1) * altProj e (a + 3) r) *
              (e (a + 1) * altProj e (a + 2) r) = e (a + 1) * altProj e (a + 2) r * e (a + 2) *
              (altProj e (a + 3) r * e (a + 1)) * altProj e (a + 2) r by simp only [mul_assoc],
            ← hG.eq, hH.eq]
          simp only [mul_assoc]
      _ = tr (e 1) • (e (a + 1) * (altProj e (a + 2) r * altProj e (a + 2 + 1) r *
            altProj e (a + 2) r)) := by
          rw [h.e_mul_e_succ_mul_e, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hG.eq]
          simp only [mul_assoc]
      _ = tr (e 1) ^ (r + 1) • (e (a + 1) * altProj e (a + 2) r) := by
          rw [ih, mul_smul_comm, smul_smul, pow_succ']

/-- `F (a + 1) r * F a r * F (a + 1) r = τ ^ r • F (a + 1) r`. -/
theorem altProj_zigzag' (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    altProj e (a + 1) r * altProj e a r * altProj e (a + 1) r =
      tr (e 1) ^ r • altProj e (a + 1) r := by
  induction r with
  | zero => simp [altProj]
  | succ r ih =>
    set x := a + 2 * r with hx
    have hG : Commute (e (x + 2)) (altProj e a r) := e_commute_altProj h (by omega)
    have hH : Commute (e (x + 2)) (altProj e (a + 1) r) := e_commute_altProj h (by omega)
    have e1 : altProj e (a + 1) (r + 1) = altProj e (a + 1) r * e (x + 2) := by
      change altProj e (a + 1) r * e (a + 1 + 2 * r + 1) = _
      rw [show a + 1 + 2 * r + 1 = x + 2 by omega]
    have e2 : altProj e a (r + 1) = altProj e a r * e (x + 1) := rfl
    rw [e1, e2]
    calc altProj e (a + 1) r * e (x + 2) * (altProj e a r * e (x + 1)) *
          (altProj e (a + 1) r * e (x + 2))
        = altProj e (a + 1) r * altProj e a r * (e (x + 2) * e (x + 1) * e (x + 2)) *
            altProj e (a + 1) r := by
          rw [show altProj e (a + 1) r * e (x + 2) * (altProj e a r * e (x + 1)) *
              (altProj e (a + 1) r * e (x + 2)) = altProj e (a + 1) r *
              (e (x + 2) * altProj e a r) * e (x + 1) * (altProj e (a + 1) r * e (x + 2)) by
                simp only [mul_assoc],
            hG.eq, ← hH.eq]
          simp only [mul_assoc]
      _ = tr (e 1) ^ (r + 1) • (altProj e (a + 1) r * e (x + 2)) := by
          rw [h.e_succ_mul_e_mul_e_succ, mul_smul_comm, smul_mul_assoc, mul_assoc, hH.eq,
            ← mul_assoc, ih, smul_mul_assoc, smul_smul, pow_succ']

/-- The ideal generated by the alternating product in its level contains the unit. -/
theorem one_mem_span_altProj (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    (1 : B) ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (a + 2 * r), ∃ y ∈ T (a + 2 * r), z = x * altProj e a r * y} := by
  induction r with
  | zero => exact Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by simp [altProj]⟩
  | succ r ih =>
    set m := a + 2 * r with hm
    set S := Submodule.span ℂ
      {z : B | ∃ x ∈ T (m + 2), ∃ y ∈ T (m + 2), z = x * altProj e a (r + 1) * y}
    have hup : T (m + 1) ≤ T (m + 2) := h.mono _
    have key : ∀ u ∈ Submodule.span ℂ
        {z : B | ∃ x ∈ T m, ∃ y ∈ T m, z = x * altProj e a r * y},
        ∀ x ∈ T (m + 1), ∀ y ∈ T (m + 1), x * u * e (m + 1) * y ∈ S := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨c, hc, d, hd, rfl⟩ := hu
        intro x hx y hy
        refine Submodule.subset_span ⟨x * c, hup (mul_mem hx (h.mono _ hc)), d * y,
          hup (mul_mem (h.mono _ hd) hy), ?_⟩
        change x * (c * altProj e a r * d) * e (m + 1) * y =
          x * c * (altProj e a r * e (a + 2 * r + 1)) * (d * y)
        rw [← hm]
        simp only [mul_assoc]
        rw [← mul_assoc d (e (m + 1)), ← h.e_commute m hd, mul_assoc]
      | zero => intro x _ y _; simp
      | add u v _ _ hu hv =>
        intro x hx y hy
        rw [mul_add, add_mul, add_mul]
        exact S.add_mem (hu x hx y hy) (hv x hx y hy)
      | smul c u _ hu =>
        intro x hx y hy
        rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
        exact S.smul_mem c (hu x hx y hy)
    have hone : (1 : B) ∈ (T (m + 2)).toSubalgebra.toSubmodule := one_mem (T (m + 2))
    rw [← h.span_eq m] at hone
    have hle : Submodule.span ℂ
        {z : B | ∃ x ∈ T (m + 1), ∃ y ∈ T (m + 1), z = x * e (m + 1) * y} ≤ S := by
      refine Submodule.span_le.2 ?_
      rintro z ⟨x, hx, y, hy, rfl⟩
      simpa using key 1 ih x hx y hy
    exact hle hone

/-- The alternating product cuts its level down to `T a`. -/
theorem exists_altProj_mul_mul_altProj (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) {z : B}
    (hz : z ∈ T (a + 2 * r)) :
    ∃ q ∈ T a, altProj e a r * z * altProj e a r = q * altProj e a r := by
  induction r generalizing z with
  | zero => exact ⟨z, hz, by simp [altProj]⟩
  | succ r ih =>
    set m := a + 2 * r with hm
    obtain ⟨y, hy, hye⟩ := h.exists_mul_mul_e_eq m hz (one_mem _)
    obtain ⟨w, hw, -, hwe⟩ := h.e_mul_mul_e m y hy
    obtain ⟨q, hq, hqF⟩ := ih hw
    have hc : Commute (e (m + 1)) (altProj e a r) := e_commute_altProj h le_rfl
    have hyz : e (m + 1) * z * e (m + 1) = w * e (m + 1) := by
      rw [mul_one] at hye
      rw [mul_assoc, hye, ← mul_assoc, hwe]
    refine ⟨q, hq, ?_⟩
    change altProj e a r * e (m + 1) * z * (altProj e a r * e (m + 1)) =
      q * (altProj e a r * e (m + 1))
    calc altProj e a r * e (m + 1) * z * (altProj e a r * e (m + 1))
        = altProj e a r * (e (m + 1) * z * e (m + 1)) * altProj e a r := by
          rw [congrArg (altProj e a r * e (m + 1) * z * ·) hc.eq.symm]
          simp only [mul_assoc]
      _ = q * (altProj e a r * e (m + 1)) := by
          rw [hyz, ← mul_assoc, mul_assoc _ (e (m + 1)), hc.eq, ← mul_assoc, hqF, mul_assoc]

/-- The ideal generated by the alternating product lies in its level. -/
theorem span_altProj_le (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    Submodule.span ℂ {z : B | ∃ x ∈ T (a + 2 * r), ∃ y ∈ T (a + 2 * r), z = x * altProj e a r * y} ≤
      (T (a + 2 * r)).toSubalgebra.toSubmodule := by
  refine Submodule.span_le.2 ?_
  rintro z ⟨x, hx, y, hy, rfl⟩
  change x * altProj e a r * y ∈ T (a + 2 * r)
  exact mul_mem (mul_mem hx (altProj_mem h a r)) hy

/-- The carrying element ends in its alternating product. -/
theorem altWord_mul_altProj (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    altWord e a r * altProj e a r = altWord e a r := by
  cases r with
  | zero => simp [altWord, altProj]
  | succ r =>
    change altWord e (a + 1) r * altProj e a (r + 1) * altProj e a (r + 1) = _
    rw [mul_assoc, altProj_mul_self h]
    rfl

/-- The carrying element lies in the level `T (a + 2 r)`. -/
theorem altWord_mem (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    altWord e a r ∈ T (a + 2 * r) := by
  induction r generalizing a with
  | zero => exact one_mem _
  | succ r ih => exact mul_mem (h.mono_le (by omega) (ih (a + 1))) (altProj_mem h a (r + 1))

/-- The carrying element commutes with the levels up to `T a`. -/
theorem altWord_commute (h : IsAlgebraicJonesTower T e tr) (r : ℕ) {a i : ℕ} (hi : i ≤ a)
    {x : B} (hx : x ∈ T i) : Commute (altWord e a r) x := by
  induction r generalizing a with
  | zero => exact Commute.one_left x
  | succ r ih => exact (ih (by omega)).mul_left (altProj_commute h (r + 1) hi hx)

/-- Right multiplication by the carrying element is injective on `T (a + r)`. -/
theorem eq_zero_of_mul_altWord (h : IsAlgebraicJonesTower T e tr) (r : ℕ) {a : ℕ} {x : B}
    (hx : x ∈ T (a + r)) (h0 : x * altWord e a r = 0) : x = 0 := by
  induction r generalizing a with
  | zero => simpa [altWord] using h0
  | succ r ih =>
    have hx' : x ∈ T (a + 1 + r) := by rwa [show a + 1 + r = a + (r + 1) by omega]
    refine ih hx' ?_
    have hmem : x * altWord e (a + 1) r * altProj e a r ∈ T (a + 2 * r + 1) :=
      mul_mem (mul_mem (h.mono_le (by omega) hx') (h.mono_le (by omega) (altWord_mem h (a + 1) r)))
        (h.mono_le (by omega) (altProj_mem h a r))
    have h1 : x * altWord e (a + 1) r * altProj e a r = 0 :=
      h.eq_zero_of_mul_e _ hmem (by simpa [altWord, altProj, mul_assoc] using h0)
    have h2 : x * altWord e (a + 1) r * altProj e a r * altProj e (a + 1) r =
        tr (e 1) ^ r • (x * altWord e (a + 1) r) := by
      calc x * altWord e (a + 1) r * altProj e a r * altProj e (a + 1) r
          = x * (altWord e (a + 1) r *
              (altProj e (a + 1) r * altProj e a r * altProj e (a + 1) r)) := by
            conv_lhs => rw [← altWord_mul_altProj h (a + 1) r]
            simp only [mul_assoc]
        _ = tr (e 1) ^ r • (x * altWord e (a + 1) r) := by
            rw [altProj_zigzag' h, mul_smul_comm, mul_smul_comm, altWord_mul_altProj h]
    rw [h1, zero_mul] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ h.tau_ne_zero)

/-- The left ideal `T (a + 2 r) * F a r` consists of the `x * W a r` with `x` in `T (a + r)`. -/
theorem exists_mul_altProj_eq (h : IsAlgebraicJonesTower T e tr) (r : ℕ) {a : ℕ} {y : B}
    (hy : y ∈ T (a + 2 * r)) : ∃ x ∈ T (a + r), y * altProj e a r = x * altWord e a r := by
  induction r generalizing a y with
  | zero => exact ⟨y, hy, by simp [altWord, altProj]⟩
  | succ r ih =>
    set m := a + 2 * r with hm
    obtain ⟨y', hy', hye⟩ := h.exists_mul_mul_e_eq m hy (one_mem _)
    rw [mul_one] at hye
    have hmem : y' * altProj e a r ∈ T (a + 1 + 2 * r) := by
      rw [show a + 1 + 2 * r = m + 1 by omega]
      exact mul_mem hy' (h.mono _ (altProj_mem h a r))
    obtain ⟨x, hx, hxW⟩ := ih hmem
    refine ⟨(tr (e 1) ^ r)⁻¹ • x, (T _).smul_mem
      (by rwa [show a + (r + 1) = a + 1 + r by omega]) _, ?_⟩
    have hc : Commute (e (m + 1)) (altProj e a r) := e_commute_altProj h le_rfl
    have h1 : y' * altProj e a r =
        (tr (e 1) ^ r)⁻¹ • (x * altWord e (a + 1) r * altProj e a r) := by
      rw [← hxW, mul_assoc y', mul_assoc y', altProj_zigzag h, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero _ h.tau_ne_zero), one_smul]
    calc y * altProj e a (r + 1) = y * e (m + 1) * altProj e a r := by
          change y * (altProj e a r * e (m + 1)) = _
          rw [← hc.eq, mul_assoc]
      _ = y' * altProj e a r * e (m + 1) := by rw [hye, mul_assoc, hc.eq, ← mul_assoc]
      _ = _ := by
          rw [h1]
          simp only [altWord, altProj, smul_mul_assoc, mul_assoc]
          rw [← hm]

end SmallIndexSubfactors
