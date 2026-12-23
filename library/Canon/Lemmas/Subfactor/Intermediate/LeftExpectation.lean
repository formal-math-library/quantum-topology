/-
The expectation onto the commutant of the first level on the projection of an intermediate
algebra.
-/
import Canon.Lemmas.Subfactor.Intermediate.Sequence
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Subfactor.TraceExpectation

/-!
# The left expectation of an intermediate projection

A trace-preserving expectation is linear and a map of bimodules over the smaller algebra
(`Subfactor.IsTraceExpectation.apply_add`, `apply_smul`, `apply_mul_left`, `apply_mul_right`).
Let `f 1` be the first projection of an intermediate sequence. On `(T 1)' ∩ T 2` the trace gives
`tr (f 1 * z) = ρ 0 * tr z` as soon as it gives `tr (e 1 * z) = τ * tr z`, so the expectation of
`(T 0)' ∩ T 2` onto that algebra takes `f 1` to the scalar `ρ 0`.

* `Subfactor.Intermediate.IsSequence.exists_mem_f_mul_eq`;
* `Subfactor.Intermediate.IsSequence.leftExpectation_f_one`.
-/

namespace Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

namespace IsTraceExpectation

variable {S R : StarSubalgebra ℂ B} {E : B → B}

/-- The value of the expectation is the only element with the traces of the argument. -/
theorem apply_eq (hE : IsTraceExpectation tr S R E) {x y : B} (hx : x ∈ R) (hy : y ∈ S)
    (hyx : ∀ z ∈ S, tr (z * y) = tr (z * x)) : E x = y := by
  obtain ⟨hmem, htr⟩ := hE.apply_mem x hx
  by_contra hne
  obtain ⟨r, hr, hr'⟩ := hE.tr_star_mul_self_pos (E x - y)
    (sub_mem (hE.le hmem) (hE.le hy)) (sub_ne_zero.2 hne)
  rw [mul_sub, map_sub, htr _ (star_mem (sub_mem hmem hy)),
    hyx _ (star_mem (sub_mem hmem hy)), sub_self, eq_comm, Complex.ofReal_eq_zero] at hr'
  exact hr.ne' hr'

/-- The expectation is additive. -/
theorem apply_add (hE : IsTraceExpectation tr S R E) {x y : B} (hx : x ∈ R) (hy : y ∈ R) :
    E (x + y) = E x + E y :=
  hE.apply_eq (add_mem hx hy) (add_mem (hE.apply_mem x hx).1 (hE.apply_mem y hy).1) fun z hz => by
    rw [mul_add, mul_add, map_add, map_add, (hE.apply_mem x hx).2 z hz,
      (hE.apply_mem y hy).2 z hz]

/-- The expectation is homogeneous. -/
theorem apply_smul (hE : IsTraceExpectation tr S R E) (c : ℂ) {x : B} (hx : x ∈ R) :
    E (c • x) = c • E x :=
  hE.apply_eq (R.smul_mem hx c) (S.smul_mem (hE.apply_mem x hx).1 c) fun z hz => by
    rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, (hE.apply_mem x hx).2 z hz]

/-- The expectation is a map of left modules over the smaller algebra. -/
theorem apply_mul_left (hE : IsTraceExpectation tr S R E) {u x : B} (hu : u ∈ S) (hx : x ∈ R) :
    E (u * x) = u * E x :=
  hE.apply_eq (mul_mem (hE.le hu) hx) (mul_mem hu (hE.apply_mem x hx).1) fun z hz => by
    rw [← mul_assoc, ← mul_assoc, (hE.apply_mem x hx).2 _ (mul_mem hz hu)]

/-- The expectation is a map of right modules over the smaller algebra. -/
theorem apply_mul_right (hE : IsTraceExpectation tr S R E) {u x : B} (hu : u ∈ S) (hx : x ∈ R) :
    E (x * u) = E x * u :=
  hE.apply_eq (mul_mem hx (hE.le hu)) (mul_mem (hE.apply_mem x hx).1 hu) fun z hz => by
    have hEx := (hE.apply_mem x hx).1
    rw [← mul_assoc, hE.tr_mul_comm _ (mul_mem (hE.le hz) (hE.le hEx)) _ (hE.le hu), ← mul_assoc,
      (hE.apply_mem x hx).2 _ (mul_mem hu hz), ← mul_assoc z x u,
      hE.tr_mul_comm _ (mul_mem (hE.le hz) hx) _ (hE.le hu), ← mul_assoc]

/-- The expectation fixes the unit. -/
theorem apply_one (hE : IsTraceExpectation tr S R E) : E 1 = 1 :=
  hE.apply_eq (one_mem R) (one_mem S) fun _ _ => rfl

end IsTraceExpectation

namespace Intermediate

open Tower

namespace IsSequence

variable {Q : ℕ → StarSubalgebra ℂ B} {f : ℕ → B} {ρ : ℕ → ℂ}

/-- Below its projection an element of the next intermediate algebra is one of the level. -/
theorem exists_mem_f_mul_eq (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
    {k : ℕ} {z : B} (hz : z ∈ Q (k + 1)) :
    ∃ v ∈ T (k + 1), f (k + 1) * z = f (k + 1) * v := by
  obtain ⟨n, a, b, hb, -⟩ := (hs.intermediate k).exists_basis
  rw [hs.alg_succ k] at hz
  have hspan : z ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * f (k + 1) * y} := by
    rw [(hs.intermediate k).span_eq_next h (hs.projection k)]
    exact hz
  clear hz
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    refine ⟨expect tr (Q k) x * y, mul_mem (hb.le_right (expect_mem tr _ x)) hy, ?_⟩
    rw [← mul_assoc, ← mul_assoc, (hs.projection k).mul_mul_eq h hb hx,
      ← (hs.projection k).commute h hb (expect_mem tr _ x), mul_assoc]
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, hxv⟩ := hx
    obtain ⟨w, hw, hyw⟩ := hy
    exact ⟨v + w, add_mem hv hw, by rw [mul_add, mul_add, hxv, hyw]⟩
  | smul c x _ hx =>
    obtain ⟨v, hv, hxv⟩ := hx
    exact ⟨c • v, (T (k + 1)).smul_mem hv c, by rw [mul_smul_comm, mul_smul_comm, hxv]⟩

/-- The trace against the first projection, on `(T 1)' ∩ T 2`. -/
theorem tr_f_one_mul (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
    (he : ∀ z ∈ relativeCommutant (T 1) (T 2), tr (e 1 * z) = tr (e 1) * tr z) {z : B}
    (hz : z ∈ relativeCommutant (T 1) (T 2)) : tr (f 1 * z) = ρ 0 * tr z := by
  obtain ⟨hz2, hzc⟩ := mem_relativeCommutant_iff.1 hz
  obtain ⟨n, a, b, hb, -⟩ := (hs.intermediate 1).exists_basis
  obtain ⟨m, a', b', hb', -⟩ := (hs.intermediate 0).exists_basis
  have hfQ : f 1 ∈ Q 1 := by
    rw [show Q 1 = nextAlg T 0 (f 1) from hs.alg_succ 0]
    exact mem_nextAlg T 0 _
  have hEQ : expect tr (Q 1) z ∈ Q 1 := expect_mem tr (Q 1) z
  have hE2 : expect tr (Q 1) z ∈ T 2 := hb.le_right hEQ
  have hEz : expect tr (Q 1) z ∈ relativeCommutant (T 1) (T 2) :=
    mem_relativeCommutant_iff.2 ⟨hE2, fun s hs' => by
      rw [← hb.expect_mul_left h (hb.le_left hs') hz2,
        ← hb.expect_mul_right h (hb.le_left hs') hz2, hzc s hs']⟩
  have htr : tr (expect tr (Q 1) z) = tr z := by
    simpa using hb.tr_expect_mul h hz2 (one_mem (Q 1))
  have hf : tr (f 1 * expect tr (Q 1) z) = tr (f 1 * z) := by
    rw [h.tr_mul_comm 2 _ (hb.le_right hfQ) _ hE2, hb.tr_expect_mul h hz2 hfQ,
      h.tr_mul_comm 2 _ hz2 _ (hb.le_right hfQ)]
  obtain ⟨v, hv, hfv⟩ := hs.exists_mem_f_mul_eq h (k := 0) hEQ
  have hv2 : v ∈ T 2 := h.mono 1 hv
  have h1 : tr (e 1) * tr (expect tr (Q 1) z) = tr (e 1) * tr v := by
    have hev : e 1 * expect tr (Q 1) z = e 1 * v := by
      rw [← (hs.projection 0).e_mul h hb', mul_assoc, hfv, ← mul_assoc]
    rw [← he _ hEz, hev, h.tr_mul_comm 2 _ (h.e_mem 0) _ hv2, h.markov 0 v hv]
  have h2 := mul_left_cancel₀ h.tau_ne_zero h1
  rw [← hf, hfv, h.tr_mul_comm 2 _ (hb.le_right hfQ) _ hv2, hs.tr_mul h 0 hv, ← h2, htr]

/-- The expectation of `(T 0)' ∩ T 2` onto `(T 1)' ∩ T 2` takes the first projection to its
constant, when it takes `e 1` to `τ`. -/
theorem leftExpectation_f_one (h : IsAlgebraicJonesTower T e tr)
    (hs : IsSequence T e tr Q f ρ) {E' : B → B}
    (hE' : IsTraceExpectation tr (relativeCommutant (T 1) (T 2)) (relativeCommutant (T 0) (T 2))
      E')
    (hf : f 1 ∈ relativeCommutant (T 0) (T 2)) (he : e 1 ∈ relativeCommutant (T 0) (T 2))
    (hEe : E' (e 1) = tr (e 1) • (1 : B)) : E' (f 1) = ρ 0 • (1 : B) := by
  have he' : ∀ z ∈ relativeCommutant (T 1) (T 2), tr (e 1 * z) = tr (e 1) * tr z := fun z hz => by
    rw [hE'.tr_mul_comm _ he _ (hE'.le hz), ← (hE'.apply_mem _ he).2 z hz, hEe, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul]
  refine hE'.apply_eq hf ((relativeCommutant (T 1) (T 2)).smul_mem (one_mem _) _) fun z hz => ?_
  rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, ← hs.tr_f_one_mul h he' hz,
    hE'.tr_mul_comm _ hf _ (hE'.le hz)]

end IsSequence

end Intermediate

end Subfactor
