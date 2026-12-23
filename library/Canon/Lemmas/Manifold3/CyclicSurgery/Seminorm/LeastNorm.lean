/-
Two lattice vectors whose trace discriminants vanish to least order are at distance at most one.
-/
import Canon.Lemmas.AlgebraicSet.PlaceDegree
import Canon.Lemmas.Manifold3.CyclicSurgery.Lattice
import Canon.Lemmas.Manifold3.CyclicSurgery.Seminorm.TraceForm

/-!
# The seminorm of a trace function of `ℤ²`

Let `K` be a function field in one variable over an algebraically closed field `k` of
characteristic zero and `t : ℤ × ℤ → K` a trace function all of whose values off the origin are
transcendental.  The number of poles of `t v` is a sum of absolute values of linear forms, one
for each pole of one of the `t v`, and half the number of zeros of `t v ^ 2 - 4`.

## Main results

* `AlgebraicSet.Place.exists_forms_sum_abs_eq_finrank`: the forms.
* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_dvd`: two primitive vectors, whose traces have
  a pole wherever some trace has one and whose discriminants divide all others at the remaining
  places, are at distance at most one.
-/

namespace AlgebraicSet.Place

open IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CharZero k]
  [Algebra.EssFiniteType k K]

/-- **The pole count of a trace function.**  For a trace function of `ℤ²` with transcendental
values off the origin there are finitely many places and a linear form at each, whose absolute
value is the pole order, with the degree of each value as the sum of these. -/
theorem exists_forms_sum_abs_eq_finrank (hK : Algebra.trdeg k K ≤ 1) {t : ℤ × ℤ → K}
    (h0 : t 0 = 2) (hmul : ∀ a b, t a * t b = t (a + b) + t (a - b))
    (htr : ∀ v ≠ 0, Transcendental k (t v)) :
    ∃ (s : Finset (Place k K)) (φ : Place k K → ℤ × ℤ →+ ℤ),
      (∀ x v, x.poleOrder (t v) = |φ x v|) ∧
        ∀ v ≠ 0, ∑ x ∈ s, |φ x v| = Module.finrank k⟮t v⟯ K := by
  classical
  choose φ hφ using fun x : Place k K => x.exists_addMonoidHom_abs_eq_poleOrder h0 hmul
  obtain ⟨s₁, hs₁, -⟩ := exists_sum_poleOrder_eq_finrank hK (htr (1, 0) (by decide))
  obtain ⟨s₂, hs₂, -⟩ := exists_sum_poleOrder_eq_finrank hK (htr (0, 1) (by decide))
  refine ⟨s₁ ∪ s₂, φ, hφ, fun v hv => ?_⟩
  obtain ⟨sv, hsv, hsum⟩ := exists_sum_poleOrder_eq_finrank hK (htr v hv)
  have hmem : ∀ (w : ℤ × ℤ) (x : Place k K), t w ∈ x.ring ↔ φ x w = 0 := fun w x => by
    rw [← poleOrder_eq_zero_iff, hφ, abs_eq_zero]
  have hsub : sv ⊆ s₁ ∪ s₂ := fun x hx => by
    rw [hsv, hmem] at hx
    by_contra h
    rw [Finset.mem_union, hs₁, hs₂, hmem, hmem] at h
    push Not at h
    apply hx
    rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by simp, map_add, map_zsmul, map_zsmul, h.1, h.2]
    simp
  have hzero : ∀ x ∈ s₁ ∪ s₂, x ∉ sv → |φ x v| = 0 := fun x _ hx => by
    rw [abs_eq_zero, ← hmem]
    exact by_contra fun h => hx ((hsv x).2 h)
  rw [← Finset.sum_subset hsub hzero, ← hsum]
  exact Finset.sum_congr rfl fun x _ => (hφ x v).symm

omit [IsAlgClosed k] [CharZero k] [Algebra.EssFiniteType k K] in
/-- The order of the pole of a trace discriminant is twice that of the trace. -/
theorem poleOrder_sq_sub_four (x : Place k K) (z : K) :
    x.poleOrder (z ^ 2 - 4) = 2 * x.poleOrder z := by
  have h4 : (4 : K) ∈ x.ring := map_ofNat (algebraMap k K) 4 ▸ x.algebraMap_mem 4
  by_cases hz : z ∈ x.ring
  · rw [x.poleOrder_eq_zero_iff.2 hz, mul_zero, poleOrder_eq_zero_iff]
    exact sub_mem (pow_mem hz 2) h4
  obtain ⟨hP, hneg⟩ := x.poleOrder_of_notMem hz
  have hz0 : z ≠ 0 := fun h => hz (h ▸ x.ring.zero_mem)
  have h : x.ord (z ^ 2 - 4) = 2 * x.ord z := by
    rw [sub_eq_add_neg, (x.ord_add_eq_of_lt (pow_ne_zero 2 hz0) (Or.inr ?_)).2, ord_pow]
    · norm_num
    · rw [ord_pow, ord_neg]
      push_cast
      linarith [x.ord_nonneg_iff.2 h4]
  rw [hP, poleOrder, h, max_eq_right (by omega)]
  ring

omit [IsAlgClosed k] [CharZero k] [Algebra.EssFiniteType k K] in
/-- The discriminant of a transcendental element is transcendental. -/
theorem transcendental_sq_sub_four {z : K} (hz : Transcendental k z) :
    Transcendental k (z ^ 2 - 4) := fun h => hz <| by
  have h' := h.add (isAlgebraic_algebraMap (R := k) (A := K) 4)
  rw [map_ofNat, sub_add_cancel] at h'
  exact h'.of_pow two_pos

/-- Twice the number of poles of `z` is the number of zeros of `z ^ 2 - 4`. -/
theorem exists_sum_ord_sq_sub_four_eq (hK : Algebra.trdeg k K ≤ 1) {z : K}
    (hz : Transcendental k z) :
    ∃ s : Finset (Place k K), (∀ x, x ∈ s ↔ 0 < x.ord (z ^ 2 - 4)) ∧
      ∑ x ∈ s, x.ord (z ^ 2 - 4) = 2 * Module.finrank k⟮z⟯ K := by
  obtain ⟨s, hs, hsum⟩ := exists_sum_ord_eq_finrank hK (transcendental_sq_sub_four hz)
  obtain ⟨p, hp, hpsum⟩ := exists_sum_poleOrder_eq_finrank hK (transcendental_sq_sub_four hz)
  obtain ⟨q, hq, hqsum⟩ := exists_sum_poleOrder_eq_finrank hK hz
  refine ⟨s, hs, ?_⟩
  have hpq : p = q := by
    ext x
    rw [hp, hq, ← poleOrder_eq_zero_iff, ← poleOrder_eq_zero_iff, poleOrder_sq_sub_four]
    simp
  rw [hsum, ← hpsum, ← hqsum, hpq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => x.poleOrder_sq_sub_four z

end AlgebraicSet.Place

namespace Manifold3.CyclicSurgery

open AlgebraicSet IntermediateField

/-- **Two vectors of least seminorm are at distance at most one.**  Let `t` be a trace function
of `ℤ²` in a function field in one variable, transcendental off the origin, and `a`, `b`
primitive vectors.  If at every place where `t a` or `t b` is regular all values of `t` are, and
if there `t a ^ 2 - 4` and `t b ^ 2 - 4` divide every `t v ^ 2 - 4`, then the distance of `a`
and `b` is at most one. -/
theorem slopeDistance_le_one_of_dvd {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [CharZero k] [Algebra.EssFiniteType k K] (hK : Algebra.trdeg k K ≤ 1)
    {t : ℤ × ℤ → K} (h0 : t 0 = 2) (hmul : ∀ a b, t a * t b = t (a + b) + t (a - b))
    (htr : ∀ v ≠ 0, Transcendental k (t v)) {a b : ℤ × ℤ}
    (ha : IsCoprime a.1 a.2) (hb : IsCoprime b.1 b.2)
    (hdet : ∀ c, c = a ∨ c = b → ∀ x : Place k K, t c ∈ x.ring → ∀ v, t v ∈ x.ring)
    (hdvd : ∀ c, c = a ∨ c = b → ∀ x : Place k K, (∀ v, t v ∈ x.ring) →
      ∀ v, ∃ q ∈ x.ring, q * (t c ^ 2 - 4) = t v ^ 2 - 4) :
    slopeDistance a b ≤ 1 := by
  classical
  obtain ⟨s, φ, hφ, hsum⟩ := Place.exists_forms_sum_abs_eq_finrank hK h0 hmul htr
  have hne : ∀ c : ℤ × ℤ, IsCoprime c.1 c.2 → c ≠ 0 := fun c hc h =>
    not_isCoprime_zero_zero (R := ℤ) (by simpa [h] using hc)
  have hle : ∀ c, c = a ∨ c = b → ∀ v ≠ 0, ∑ x ∈ s, |φ x c| ≤ ∑ x ∈ s, |φ x v| := by
    intro c hc v hv
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> exact hne _ ‹_›
    obtain ⟨sc, hsc, hcsum⟩ := Place.exists_sum_ord_sq_sub_four_eq hK (htr c hc0)
    obtain ⟨sv, hsv, hvsum⟩ := Place.exists_sum_ord_sq_sub_four_eq hK (htr v hv)
    have hord : ∀ x ∈ sc, x.ord (t c ^ 2 - 4) ≤ x.ord (t v ^ 2 - 4) := fun x hx => by
      have hreg : t c ∈ x.ring := by
        by_contra h
        obtain ⟨hP, hneg⟩ := x.poleOrder_of_notMem h
        have h2 := x.poleOrder_sq_sub_four (t c)
        have h3 := (hsc x).1 hx
        rw [Place.poleOrder, hP] at h2
        omega
      obtain ⟨q, hq, hqe⟩ := hdvd c hc x (hdet c hc x hreg) v
      have hfv : t v ^ 2 - 4 ≠ 0 := fun h =>
        Place.transcendental_sq_sub_four (htr v hv) (h ▸ isAlgebraic_zero)
      rw [← hqe] at hfv ⊢
      rw [Place.ord_mul x (left_ne_zero_of_mul hfv) (right_ne_zero_of_mul hfv)]
      linarith [x.ord_nonneg_iff.2 hq]
    have h2 : (2 * Module.finrank k⟮t c⟯ K : ℤ) ≤ 2 * Module.finrank k⟮t v⟯ K := by
      rw [← hcsum, ← hvsum]
      refine (Finset.sum_le_sum hord).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => ((hsv x).1 hx).le)
      exact (hsv x).2 (((hsc x).1 hx).trans_le (hord x hx))
    rw [hsum c hc0, hsum v hv]
    linarith
  refine slopeDistance_le_one_of_isLeast_sum_abs s φ ha hb ?_
    (fun v hv => ⟨hle a (Or.inl rfl) v hv, hle b (Or.inr rfl) v hv⟩) fun x _ hxa hxb => hxa ?_
  · rw [hsum a (hne a ha)]
    have := Place.finiteDimensional_adjoin_simple hK (htr a (hne a ha))
    exact_mod_cast Module.finrank_pos.ne' 
  · rw [← abs_eq_zero, ← hφ, Place.poleOrder_eq_zero_iff]
    exact hdet b (Or.inr rfl) x (by rw [← Place.poleOrder_eq_zero_iff, hφ, hxb, abs_zero]) a

end Manifold3.CyclicSurgery
