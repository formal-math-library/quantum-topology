import Mathlib

/-!
# The algebra of one step of the basic construction

Let `C ⊆ A ⊆ D` be star-subalgebras of a complex star-algebra with a linear functional `tr`, and
let `e` be a self-adjoint idempotent such that `e * x * e = E x * e` for `x` in `A`, where `E x` is
the element of `C` with the same traces against `C` as `x`. The lemmas of this file are the
consequences of such a step that do not depend on how the algebras are realised: `e` commutes
with `C`, `C` is the commutant of `e` in `A`, and two consecutive steps satisfy the
Temperley-Lieb relations. All hypotheses are stated in full, so that the lemmas apply to the
levels of a Jones tower and to any variant of it.

The positivity hypothesis `∀ x ∈ S, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r` says that `tr`
is positive and faithful on the star-subalgebra `S`.

One section compresses a trace by a projection `p`: the functional `x ↦ tr (p * x)` is
positive and dominated by `tr`, and it is not a multiple of `tr` unless `p` is `0` or `1`.

When `D` is the span of the products `x * e * y`, the unit is a finite sum `∑ i, a i * e * b i`.
Such a family is a basis of `A` over `C`: every `x` in `A` is `∑ i, a i * E (b i * x)`, the
element `τ • ∑ i, a i * b i` is `1`, and `A` is finitely generated as a module over `C`
(`exists_forall_eq_sum_mul`); the compression `e * D * e` is `C * e`, and the centre of `D` is
trivial when the centre of `C` is.

The last section proves that a step is unique: a trace-preserving isomorphism of `A` onto `A'`
that carries `C` onto `C'` extends to an isomorphism of `D` onto `D'` that carries `e` to `e'`
and preserves the trace (`exists_starAlgEquiv_of_span`).
-/

namespace Subfactor

namespace BasicConstruction

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {tr : B →ₗ[ℂ] ℂ}
  {S C A D : StarSubalgebra ℂ B} {e f : B} {τ : ℂ}

/-- Faithfulness of the trace on `S`, in the form `tr (star x * x) = 0 → x = 0`. -/
theorem eq_zero_of_tr_star_mul_self
    (hS : ∀ x ∈ S, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) {x : B} (hx : x ∈ S)
    (h0 : tr (star x * x) = 0) : x = 0 := by
  by_contra hne
  obtain ⟨r, hr, hr'⟩ := hS x hx hne
  rw [h0] at hr'
  have : (r : ℂ) = 0 := hr'.symm
  exact hr.ne' (by exact_mod_cast this)

/-- Faithfulness of the trace on `S`, in the form `tr (x * star x) = 0 → x = 0`. -/
theorem eq_zero_of_tr_mul_star_self
    (hS : ∀ x ∈ S, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) {x : B} (hx : x ∈ S)
    (h0 : tr (x * star x) = 0) : x = 0 := by
  have h1 : star x = 0 := eq_zero_of_tr_star_mul_self hS (star_mem hx) (by simpa using h0)
  simpa using congrArg star h1

/-- An element of `S` is determined by its traces against `S`. -/
theorem eq_of_tr_mul_eq (hS : ∀ x ∈ S, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    {y y' : B} (hy : y ∈ S) (hy' : y' ∈ S) (hyy' : ∀ z ∈ S, tr (y * z) = tr (y' * z)) :
    y = y' := by
  have hd : y - y' ∈ S := sub_mem hy hy'
  have h0 : tr ((y - y') * star (y - y')) = 0 := by
    rw [sub_mul, map_sub, hyy' _ (star_mem hd), sub_self]
  exact sub_eq_zero.mp (eq_zero_of_tr_mul_star_self hS hd h0)

/-- The projection fixes `C` under compression: `e * x * e = x * e` for `x` in `C`. -/
theorem e_mul_mul_e_of_mem (hCA : C ≤ A)
    (hC : ∀ x ∈ C, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    {x : B} (hx : x ∈ C) : e * x * e = x * e := by
  obtain ⟨y, hy, hyz, hye⟩ := hE x (hCA hx)
  have : y = x := eq_of_tr_mul_eq hC hy hx hyz
  rw [hye, this]

/-- The projection commutes with `C`. -/
theorem e_commute (hCA : C ≤ A)
    (hC : ∀ x ∈ C, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (he : IsStarProjection e)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    {x : B} (hx : x ∈ C) : e * x = x * e := by
  have h1 := e_mul_mul_e_of_mem hCA hC hE hx
  have h2 := e_mul_mul_e_of_mem hCA hC hE (star_mem hx)
  have hes := he.isSelfAdjoint.star_eq
  have h3 : e * x * e = e * x := by
    have := congrArg star h2
    simpa [mul_assoc, hes] using this
  rw [← h3, h1]

/-- If `D` is the span of the products `x * e * y` with `x`, `y` in `A`, then `e` lies in `D`. -/
theorem e_mem_of_span
    (hD : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule) : e ∈ D := by
  have h1 : e ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} :=
    Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by simp⟩
  rw [hD] at h1
  exact h1

/-- If `D` is the span of the products `x * e * y` and `tr 1 = 1`, then `e` is not zero. -/
theorem e_ne_zero_of_span (h1 : tr 1 = 1)
    (hD : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule) : e ≠ 0 := by
  intro h0
  have h2 : (1 : B) ∈ D.toSubalgebra.toSubmodule := one_mem D
  rw [← hD, h0] at h2
  have h3 : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * 0 * y} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro z ⟨x, -, y, -, rfl⟩
    simp
  rw [h3, Submodule.mem_bot] at h2
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

/-- The span of the products `x * e * y` with `x`, `y` in `A` is stable under multiplication by
`A` on the left. -/
theorem mul_mem_span {a z : B} (ha : a ∈ A)
    (hz : z ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y}) :
    a * z ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact Submodule.subset_span ⟨a * x, mul_mem ha hx, y, hy, by simp [mul_assoc]⟩
  | zero => simp
  | add z w _ _ hz hw => rw [mul_add]; exact add_mem hz hw
  | smul c z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz

/-- If `D` is the span of the products `x * e * y` with `x`, `y` in `A`, then `A ⊆ D`. -/
theorem le_of_span
    (hD : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule) : A ≤ D := by
  intro a ha
  have h1 : (1 : B) ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} := by
    rw [hD]
    exact one_mem D
  have h2 := mul_mem_span ha h1
  rw [mul_one, hD] at h2
  exact h2

/-- If `D` is the span of the products `x * e * y` with `x`, `y` in `A`, then `D` is generated,
as a star-algebra, by `A` and `e`. -/
theorem adjoin_eq_of_span
    (hD : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule) : StarAlgebra.adjoin ℂ ((A : Set B) ∪ {e}) = D := by
  apply le_antisymm
  · refine StarAlgebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact le_of_span hD hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact e_mem_of_span hD
  · intro z hz
    have hz' : z ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} := by
      rw [hD]
      exact hz
    clear hz
    have hA : ∀ x ∈ A, x ∈ StarAlgebra.adjoin ℂ ((A : Set B) ∪ {e}) := fun x hx =>
      StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)
    have he : e ∈ StarAlgebra.adjoin ℂ ((A : Set B) ∪ {e}) :=
      StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)
    induction hz' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      exact mul_mem (mul_mem (hA x hx) he) (hA y hy)
    | zero => exact zero_mem _
    | add z w _ _ hz hw => exact add_mem hz hw
    | smul c z _ hz => exact (StarAlgebra.adjoin ℂ _).smul_mem hz c

/-- Under the Markov property, the scalar `τ` has the same traces against `A` as `e`: it is the
conditional expectation of `e` onto `A`. -/
theorem tr_e_mul (hAD : A ≤ D) (heD : e ∈ D) (hD : ∀ x ∈ D, ∀ y ∈ D, tr (x * y) = tr (y * x))
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x) {z : B} (hz : z ∈ A) :
    tr (e * z) = tr ((τ • (1 : B)) * z) := by
  rw [hD _ heD _ (hAD hz), hM z hz]
  simp

/-- First Temperley-Lieb relation. Let `e` in `D` have the Markov property over `A` with constant
`τ`, and let `f` implement the conditional expectation of `D` onto `A`. Then
`f * e * f = τ • f`. -/
theorem f_mul_e_mul_f (hAD : A ≤ D)
    (hA : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (heD : e ∈ D)
    (hD : ∀ x ∈ D, ∀ y ∈ D, tr (x * y) = tr (y * x)) (hM : ∀ x ∈ A, tr (x * e) = τ * tr x)
    (hF : ∀ x ∈ D, ∃ y ∈ A, (∀ z ∈ A, tr (y * z) = tr (x * z)) ∧ f * x * f = y * f) :
    f * e * f = τ • f := by
  obtain ⟨y, hy, hyz, hye⟩ := hF e heD
  have hy' : y = τ • (1 : B) := by
    refine eq_of_tr_mul_eq hA hy (A.smul_mem (one_mem _) _) fun z hz => ?_
    rw [hyz z hz, tr_e_mul hAD heD hD hM hz]
  rw [hye, hy']
  simp

/-- Second Temperley-Lieb relation. Let `e` and `f` be self-adjoint idempotents of a
star-subalgebra `S` on which `tr` is a faithful positive trace, with `f * e * f = τ • f`,
`tr e = τ`, `tr (e * f) = τ * τ` and `τ` real. Then `e * f * e = τ • e`. -/
theorem e_mul_f_mul_e (hS : ∀ x ∈ S, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    (hS' : ∀ x ∈ S, ∀ y ∈ S, tr (x * y) = tr (y * x)) (he : IsStarProjection e)
    (hf : IsStarProjection f) (heS : e ∈ S) (hfS : f ∈ S) (hfef : f * e * f = τ • f)
    (hτ : star τ = τ) (hte : tr e = τ) (htef : tr (e * f) = τ * τ) :
    e * f * e = τ • e := by
  have hpp : e * e = e := he.isIdempotentElem.eq
  have hps : star e = e := he.isSelfAdjoint.star_eq
  have hqs : star f = f := hf.isSelfAdjoint.star_eq
  set X := e * f * e - τ • e with hX
  have hXm : X ∈ S := sub_mem (mul_mem (mul_mem heS hfS) heS) (S.smul_mem heS _)
  have hXs : star X = X := by
    simp only [hX, star_sub, star_mul, star_smul, hps, hqs, hτ, mul_assoc]
  have hXX : X * X = (-τ) • (e * f * e) + (τ * τ) • e := by
    have e1 : e * f * e * (e * f * e) = τ • (e * f * e) := by
      calc e * f * e * (e * f * e) = e * (f * (e * e) * f) * e := by noncomm_ring
        _ = e * (f * e * f) * e := by rw [hpp]
        _ = τ • (e * f * e) := by rw [hfef]; simp [mul_assoc]
    have e2 : e * f * e * e = e * f * e := by rw [mul_assoc, hpp]
    have e3 : e * (e * f * e) = e * f * e := by rw [← mul_assoc, ← mul_assoc, hpp]
    simp only [hX, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, e1, e2, e3, hpp]
    module
  have htr : tr (e * f * e) = τ * τ := by
    rw [hS' _ (mul_mem heS hfS) _ heS, ← mul_assoc, hpp]
    exact htef
  have h0 : tr (star X * X) = 0 := by
    rw [hXs, hXX, map_add, map_smul, map_smul, htr, hte]
    simp only [smul_eq_mul]
    ring
  exact sub_eq_zero.mp (eq_zero_of_tr_star_mul_self hS hXm h0)

/-- Under the Markov property with `τ ≠ 0`, right multiplication by `e` is injective on `A`. -/
theorem eq_zero_of_mul_e (hA : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x) (hτ : τ ≠ 0) {x : B} (hx : x ∈ A)
    (h0 : x * e = 0) : x = 0 := by
  refine eq_zero_of_tr_star_mul_self hA hx ?_
  have h1 := hM (star x * x) (mul_mem (star_mem hx) hx)
  rw [mul_assoc, h0, mul_zero, map_zero] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hτ

/-- The algebra `C` is the commutant of `e` in `A`. -/
theorem mem_iff_commute_e (hCA : C ≤ A)
    (hC : ∀ x ∈ C, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    (hA : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (he : IsStarProjection e)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x) (hτ : τ ≠ 0) {x : B} (hx : x ∈ A) :
    x ∈ C ↔ e * x = x * e := by
  refine ⟨fun hx' => e_commute hCA hC he hE hx', fun hc => ?_⟩
  obtain ⟨y, hy, -, hye⟩ := hE x hx
  have h1 : (x - y) * e = 0 := by
    rw [sub_mul, ← hye, hc, mul_assoc, he.isIdempotentElem.eq, sub_self]
  have h2 : x - y = 0 := eq_zero_of_mul_e hA hM hτ (sub_mem hx (hCA hy)) h1
  rw [sub_eq_zero.mp h2]
  exact hy

/-- If `e` is a self-adjoint idempotent that commutes with `A` and the span of the products
`x * e * y` with `x`, `y` in `A` contains the unit, then `e = 1`: the basic construction of an
algebra over itself adds nothing. -/
theorem eq_one_of_commute (he : IsStarProjection e) (hc : ∀ x ∈ A, e * x = x * e)
    (h1 : (1 : B) ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y}) : e = 1 := by
  have h2 : ∀ z ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y}, z * e = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      rw [mul_assoc, ← hc y hy, ← mul_assoc, mul_assoc x, he.isIdempotentElem.eq]
    | zero => simp
    | add z w _ _ hz hw => rw [add_mul, hz, hw]
    | smul c z _ hz => rw [smul_mul_assoc, hz]
  simpa using h2 1 h1

/-- The Markov constant is determined by the inclusion: if `1 = ∑ i, x i * e * y i` with `x i`,
`y i` in `A`, then `τ * ∑ i, tr (y i * x i) = 1`. So `τ⁻¹` is the index `∑ i, tr (y i * x i)`. -/
theorem tau_mul_sum_eq_one (h1 : tr 1 = 1) (hAD : A ≤ D) (heD : e ∈ D)
    (hD : ∀ x ∈ D, ∀ y ∈ D, tr (x * y) = tr (y * x)) (hM : ∀ x ∈ A, tr (x * e) = τ * tr x)
    {ι : Type*} (s : Finset ι) (x y : ι → B) (hx : ∀ i ∈ s, x i ∈ A) (hy : ∀ i ∈ s, y i ∈ A)
    (h : ∑ i ∈ s, x i * e * y i = 1) : τ * ∑ i ∈ s, tr (y i * x i) = 1 := by
  rw [← h1, ← h, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hD _ (mul_mem (hAD (hx i hi)) heD) _ (hAD (hy i hi)), ← mul_assoc,
    hM _ (mul_mem (hy i hi) (hx i hi))]

/-! ### Compressing a trace by a projection -/

omit [StarModule ℂ B] in
/-- For a trace `tr` and a self-adjoint idempotent `p`, the value of `x ↦ tr (p * x)` at
`star x * x` is the value of `tr` at `star (x * p) * (x * p)`. -/
theorem tr_mul_star_mul_self (htr : ∀ x y, tr (x * y) = tr (y * x)) {p : B}
    (hp : IsStarProjection p) (x : B) :
    tr (p * (star x * x)) = tr (star (x * p) * (x * p)) := by
  have h1 : star (x * p) * (x * p) = p * (star x * x) * p := by
    rw [star_mul, hp.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  rw [h1, htr (p * (star x * x)) p]
  congr 1
  rw [← mul_assoc p p, hp.isIdempotentElem.eq]

omit [StarModule ℂ B] in
/-- For a positive trace `tr` and a self-adjoint idempotent `p`, the functional
`x ↦ tr (p * x)` is positive and dominated by `tr`: its value at `star x * x` is a real number
between `0` and `tr (star x * x)`. -/
theorem exists_tr_mul_star_mul_self (htr : ∀ x y, tr (x * y) = tr (y * x))
    (hpos : ∀ x : B, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) {p : B}
    (hp : IsStarProjection p) (x : B) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ (tr (star x * x)).re ∧ tr (p * (star x * x)) = r := by
  have hnn : ∀ y : B, ∃ r : ℝ, 0 ≤ r ∧ tr (star y * y) = r := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, le_rfl, by rw [hy, mul_zero, map_zero, Complex.ofReal_zero]⟩
    · obtain ⟨r, hr, hr'⟩ := hpos y hy
      exact ⟨r, hr.le, hr'⟩
  obtain ⟨r, hr, hr'⟩ := hnn (x * p)
  obtain ⟨s, hs, hs'⟩ := hnn (x * (1 - p))
  rw [← tr_mul_star_mul_self htr hp] at hr'
  rw [← tr_mul_star_mul_self htr hp.one_sub] at hs'
  have h1 : tr (star x * x) = r + s := by
    rw [← hr', ← hs', ← map_add, ← add_mul, add_sub_cancel, one_mul]
  refine ⟨r, hr, ?_, hr'⟩
  rw [h1, ← Complex.ofReal_add, Complex.ofReal_re]
  exact le_add_of_nonneg_right hs

/-- For a faithful positive trace `tr` and a self-adjoint idempotent `p` other than `0` and `1`,
the functional `x ↦ tr (p * x)` is not a multiple of `tr` on a star-subalgebra that
contains `p`. -/
theorem not_exists_forall_tr_mul_eq
    (hpos : ∀ x : B, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) {p : B}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hpS : p ∈ S) :
    ¬ ∃ c : ℂ, ∀ x ∈ S, tr (p * x) = c * tr x := by
  rintro ⟨c, hc⟩
  have h1 := hc (1 - p) (sub_mem (one_mem S) hpS)
  rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self, map_zero] at h1
  have hq : IsStarProjection (1 - p) := hp.one_sub
  obtain ⟨r, hr, hr'⟩ := hpos (1 - p) (sub_ne_zero.2 (Ne.symm hp1))
  rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] at hr'
  have hc0 : c = 0 := by
    rw [hr'] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd (by exact_mod_cast h) hr.ne'
  have h2 := hc p hpS
  rw [hp.isIdempotentElem.eq, hc0, zero_mul] at h2
  obtain ⟨s, hs, hs'⟩ := hpos p hp0
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, h2] at hs'
  exact hs.ne' (by exact_mod_cast hs'.symm)

/-! ### Finite families that resolve the unit -/

/-- An element of the span of the products `x * e * y` is a finite sum of such products. -/
theorem exists_sum_eq_of_mem_span {z : B}
    (hz : z ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y}) :
    ∃ (n : ℕ) (a b : Fin n → B), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ A) ∧
      z = ∑ i, a i * e * b i := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact ⟨1, fun _ => x, fun _ => y, fun _ => hx, fun _ => hy, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨n, a, b, ha, hb, rfl⟩ := hz
    obtain ⟨m, a', b', ha', hb', rfl⟩ := hw
    refine ⟨n + m, Fin.append a a', Fin.append b b', fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact ha j
      · rw [Fin.append_right]
        exact ha' j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact hb j
      · rw [Fin.append_right]
        exact hb' j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  | smul c z _ hz =>
    obtain ⟨n, a, b, ha, hb, rfl⟩ := hz
    refine ⟨n, fun i => c • a i, b, fun i => A.smul_mem (ha i) c, hb, ?_⟩
    rw [Finset.smul_sum]
    simp only [smul_mul_assoc]

/-- The compression by `e` of an element `x` of `A` is given by any element of `C` that has the
same traces against `C` as `x`. -/
theorem e_mul_mul_e_eq (hC : ∀ x ∈ C, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    {x y : B} (hx : x ∈ A) (hy : y ∈ C) (hyx : ∀ z ∈ C, tr (y * z) = tr (x * z)) :
    e * x * e = y * e := by
  obtain ⟨y', hy', hy'z, hye⟩ := hE x hx
  have : y' = y := eq_of_tr_mul_eq hC hy' hy fun z hz => by rw [hy'z z hz, hyx z hz]
  rw [hye, this]

/-- The compression by `e` of `D` is `C * e`. -/
theorem exists_e_mul_mul_e_eq (hCA : C ≤ A)
    (hC : ∀ x ∈ C, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (he : IsStarProjection e)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hD : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule) {z : B} (hz : z ∈ D) : ∃ c ∈ C, e * z * e = c * e := by
  have hz' : z ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} := by
    rw [hD]
    exact hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    obtain ⟨c, hc, -, hce⟩ := hE x hx
    obtain ⟨d, hd, -, hde⟩ := hE y hy
    refine ⟨c * d, mul_mem hc hd, ?_⟩
    calc e * (x * e * y) * e = e * x * e * (e * y * e) := by
          rw [show e * x * e * (e * y * e) = e * x * (e * e) * y * e by simp only [mul_assoc],
            he.isIdempotentElem.eq]
          simp only [mul_assoc]
      _ = c * e * (d * e) := by rw [hce, hde]
      _ = c * (e * d) * e := by simp only [mul_assoc]
      _ = c * d * e := by
          rw [e_commute hCA hC he hE hd, mul_assoc c, mul_assoc d, he.isIdempotentElem.eq,
            ← mul_assoc]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨c, hc, h⟩ := hz
    obtain ⟨d, hd, h'⟩ := hw
    exact ⟨c + d, add_mem hc hd, by rw [mul_add, add_mul, h, h', add_mul]⟩
  | smul a z _ hz =>
    obtain ⟨c, hc, h⟩ := hz
    exact ⟨a • c, C.smul_mem hc a, by rw [mul_smul_comm, smul_mul_assoc, h, smul_mul_assoc]⟩

/-- A finite family with `∑ i, a i * e * b i = 1` is a basis of `A` over `C`: every `x` in `A`
is `∑ i, a i * y i`, where `y i` is the element of `C` with the same traces against `C` as
`b i * x`. -/
theorem sum_mul_eq_of_sum_eq_one
    (hA : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (hCA : C ≤ A)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x) (hτ : τ ≠ 0) {n : ℕ} {a b : Fin n → B}
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (h1 : ∑ i, a i * e * b i = 1) {x : B} (hx : x ∈ A)
    {y : Fin n → B} (hy : ∀ i, y i ∈ C)
    (hyx : ∀ i, ∀ z ∈ C, tr (y i * z) = tr (b i * x * z)) : ∑ i, a i * y i = x := by
  have hC : ∀ x ∈ C, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r := fun x hx =>
    hA x (hCA hx)
  have h2 : (x - ∑ i, a i * y i) * e = 0 := by
    have h3 : x * e = (∑ i, a i * e * b i) * (x * e) := by rw [h1, one_mul]
    rw [sub_mul, Finset.sum_mul, h3, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h4 := e_mul_mul_e_eq hC hE (mul_mem (hb i) hx) (hy i) (hyx i)
    rw [show a i * e * b i * (x * e) = a i * (e * (b i * x) * e) by simp only [mul_assoc], h4,
      mul_assoc, sub_self]
  have h5 := eq_zero_of_mul_e hA hM hτ
    (sub_mem hx (sum_mem fun i _ => mul_mem (ha i) (hCA (hy i)))) h2
  exact (sub_eq_zero.mp h5).symm

/-- The basis property on the other side: for a finite family with `∑ i, a i * e * b i = 1`,
every `x` in `A` is `∑ i, y i * b i`, where `y i` is the element of `C` with the same traces
against `C` as `x * a i`. -/
theorem sum_mul_eq_of_sum_eq_one'
    (hA : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (hCA : C ≤ A)
    (he : IsStarProjection e)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x) (hτ : τ ≠ 0) {n : ℕ} {a b : Fin n → B}
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (h1 : ∑ i, a i * e * b i = 1) {x : B} (hx : x ∈ A)
    {y : Fin n → B} (hy : ∀ i, y i ∈ C)
    (hyx : ∀ i, ∀ z ∈ C, tr (y i * z) = tr (x * a i * z)) : ∑ i, y i * b i = x := by
  have hC : ∀ x ∈ C, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r := fun x hx =>
    hA x (hCA hx)
  have h2 : e * (x - ∑ i, y i * b i) = 0 := by
    have h3 : e * x = e * x * ∑ i, a i * e * b i := by rw [h1, mul_one]
    rw [mul_sub, Finset.mul_sum, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h4 := e_mul_mul_e_eq hC hE (mul_mem hx (ha i)) (hy i) (hyx i)
    rw [show e * x * (a i * e * b i) = e * (x * a i) * e * b i by simp only [mul_assoc], h4,
      ← mul_assoc, e_commute hCA hC he hE (hy i), sub_self]
  have hd : x - ∑ i, y i * b i ∈ A := sub_mem hx (sum_mem fun i _ => mul_mem (hCA (hy i)) (hb i))
  have h5 : star (x - ∑ i, y i * b i) * e = 0 := by
    rw [← he.isSelfAdjoint.star_eq, ← star_mul, h2, star_zero]
  have h6 := eq_zero_of_mul_e hA hM hτ (star_mem hd) h5
  exact (sub_eq_zero.mp (star_eq_zero.mp h6)).symm

/-- The index is a scalar: a finite family with `∑ i, a i * e * b i = 1` satisfies
`τ • ∑ i, a i * b i = 1`. -/
theorem tau_smul_sum_mul_eq_one
    (hA : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (hAD : A ≤ D) (heD : e ∈ D)
    (hD : ∀ x ∈ D, ∀ y ∈ D, tr (x * y) = tr (y * x)) (hM : ∀ x ∈ A, tr (x * e) = τ * tr x)
    {n : ℕ} {a b : Fin n → B} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A)
    (h1 : ∑ i, a i * e * b i = 1) : τ • ∑ i, a i * b i = 1 := by
  refine eq_of_tr_mul_eq hA (A.smul_mem (sum_mem fun i _ => mul_mem (ha i) (hb i)) τ)
    (one_mem A) fun z hz => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul, map_sum, Finset.mul_sum, ← h1,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : tr (a i * e * b i * z) = tr (b i * z * a i * e) := by
    rw [show a i * e * b i * z = a i * (e * (b i * z)) by simp only [mul_assoc],
      hD _ (hAD (ha i)) _ (mul_mem heD (hAD (mul_mem (hb i) hz))),
      show e * (b i * z) * a i = e * (b i * z * a i) by simp only [mul_assoc],
      hD _ heD _ (hAD (mul_mem (mul_mem (hb i) hz) (ha i)))]
  rw [h2, hM _ (mul_mem (mul_mem (hb i) hz) (ha i)),
    show a i * b i * z = a i * (b i * z) by rw [mul_assoc],
    hD _ (hAD (ha i)) _ (hAD (mul_mem (hb i) hz))]

/-- Finite index: `A` is finitely generated as a module over `C`. -/
theorem exists_forall_eq_sum_mul
    (hA : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (hCA : C ≤ A)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hD : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x) (hτ : τ ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → B), (∀ i, a i ∈ A) ∧
      ∀ x ∈ A, ∃ y : Fin n → B, (∀ i, y i ∈ C) ∧ x = ∑ i, a i * y i := by
  have h1 : (1 : B) ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} := by
    rw [hD]
    exact one_mem D
  obtain ⟨n, a, b, ha, hb, hab⟩ := exists_sum_eq_of_mem_span h1
  refine ⟨n, a, ha, fun x hx => ?_⟩
  choose y hy hyz _ using fun i => hE (b i * x) (mul_mem (hb i) hx)
  exact ⟨y, hy, (sum_mul_eq_of_sum_eq_one hA hCA hE hM hτ ha hb hab.symm hx hy hyz).symm⟩

/-- The basic construction of a step with trivial centre has trivial centre: if the only central
elements of `C` are the scalars, then the only central elements of `D` are the scalars. -/
theorem exists_eq_algebraMap_of_central
    (hA : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) (hCA : C ≤ A)
    (he : IsStarProjection e)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hD : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x) (hτ : τ ≠ 0)
    (hC0 : ∀ c ∈ C, (∀ x ∈ C, c * x = x * c) → ∃ a : ℂ, c = algebraMap ℂ B a)
    {z : B} (hz : z ∈ D) (hzc : ∀ w ∈ D, z * w = w * z) : ∃ a : ℂ, z = algebraMap ℂ B a := by
  have hC : ∀ x ∈ C, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r := fun x hx =>
    hA x (hCA hx)
  have hAD : A ≤ D := le_of_span hD
  have heD : e ∈ D := e_mem_of_span hD
  obtain ⟨c, hc, hce⟩ := exists_e_mul_mul_e_eq hCA hC he hE hD hz
  have hze : z * e = c * e := by
    rw [← hce, ← hzc e heD, mul_assoc, he.isIdempotentElem.eq]
  have hcc : ∀ x ∈ C, c * x = x * c := fun x hx => by
    have h0 : (c * x - x * c) * e = 0 := by
      rw [sub_mul, mul_assoc c, ← e_commute hCA hC he hE hx, ← mul_assoc c, ← hze,
        mul_assoc x, ← hze, ← mul_assoc x, ← hzc x (hAD (hCA hx)), mul_assoc z,
        e_commute hCA hC he hE hx, mul_assoc, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mul_e hA hM hτ
      (sub_mem (mul_mem (hCA hc) (hCA hx)) (mul_mem (hCA hx) (hCA hc))) h0)
  obtain ⟨a, rfl⟩ := hC0 c hc hcc
  refine ⟨a, ?_⟩
  have hw : ∀ w ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y},
      z * w = algebraMap ℂ B a * w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, -, rfl⟩ := hw
      rw [← mul_assoc, ← mul_assoc, hzc x (hAD hx), mul_assoc x, hze, ← mul_assoc x,
        ← Algebra.commutes a x, mul_assoc, mul_assoc, mul_assoc]
    | zero => simp
    | add w w' _ _ hw hw' => rw [mul_add, mul_add, hw, hw']
    | smul b w _ hw => rw [mul_smul_comm, mul_smul_comm, hw]
  have h1 := hw 1 (by rw [hD]; exact one_mem D)
  rwa [mul_one, mul_one] at h1

/-! ### Uniqueness of the basic construction -/

section Uniqueness

variable {B' : Type*} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
  {tr' : B' →ₗ[ℂ] ℂ} {C' A' D' : StarSubalgebra ℂ B'} {e' : B'} {τ' : ℂ}

/-- Induction on the elements of the span of the products `x * e * y`. -/
theorem induction_of_span
    (hD : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule) {p : D → Prop}
    (hgen : ∀ (x y : A) (h : (x : B) * e * y ∈ D), p ⟨(x : B) * e * y, h⟩) (hzero : p 0)
    (hadd : ∀ z w, p z → p w → p (z + w)) (hsmul : ∀ (c : ℂ) z, p z → p (c • z)) (z : D) :
    p z := by
  have hz : (z : B) ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} := by
    rw [hD]
    exact z.2
  have key : ∀ w ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y},
      ∀ hw : w ∈ D, p ⟨w, hw⟩ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      intro h
      exact hgen ⟨x, hx⟩ ⟨y, hy⟩ h
    | zero =>
      intro h
      exact hzero
    | add w₁ w₂ h₁ h₂ ih₁ ih₂ =>
      intro h
      have hw₁ : w₁ ∈ D := by
        have := h₁
        rw [hD] at this
        exact this
      have hw₂ : w₂ ∈ D := by
        have := h₂
        rw [hD] at this
        exact this
      exact hadd ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ (ih₁ hw₁) (ih₂ hw₂)
    | smul c w h₁ ih =>
      intro h
      have hw₁ : w ∈ D := by
        have := h₁
        rw [hD] at this
        exact this
      exact hsmul c ⟨w, hw₁⟩ (ih hw₁)
  exact key z hz z.2

/-- A trace-preserving isomorphism `θ` of `A` onto `A'` that carries `C` onto `C'` intertwines
the conditional expectations: if `y` in `C` has the same traces against `C` as `x`, then
`e' * θ x * e' = θ y * e'`. -/
theorem e_mul_map_mul_e (hCA' : C' ≤ A')
    (hC' : ∀ x ∈ C', x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr' (star x * x) = r)
    (hE' : ∀ x ∈ A', ∃ y ∈ C', (∀ z ∈ C', tr' (y * z) = tr' (x * z)) ∧ e' * x * e' = y * e')
    (θ : A ≃⋆ₐ[ℂ] A') (hθC : ∀ x : A, (θ x : B') ∈ C' ↔ (x : B) ∈ C)
    (hθtr : ∀ x : A, tr' (θ x) = tr x) (x y : A) (hy : (y : B) ∈ C)
    (hyz : ∀ z ∈ C, tr ((y : B) * z) = tr ((x : B) * z)) :
    e' * (θ x : B') * e' = (θ y : B') * e' := by
  obtain ⟨y', hy', hy'z, hye⟩ := hE' (θ x) (θ x).2
  have h1 : y' = θ y := by
    refine eq_of_tr_mul_eq hC' hy' ((hθC y).2 hy) fun z' hz' => ?_
    rw [hy'z z' hz']
    obtain ⟨z, hz⟩ := θ.surjective ⟨z', hCA' hz'⟩
    have hz1 : z' = (θ z : B') := (congrArg Subtype.val hz).symm
    have hzC : (z : B) ∈ C := (hθC z).1 (by rw [← hz1]; exact hz')
    have h2 := hθtr (x * z)
    have h3 := hθtr (y * z)
    rw [map_mul] at h2 h3
    rw [hz1]
    exact h2.trans ((hyz z hzC).symm.trans h3.symm)
  rw [hye, h1]

/-- The element `z'` of the second construction corresponds to the element `z` of the first one
under `θ`: the two have proportional traces against corresponding products `x * e * y`. -/
def Corresponds (tr : B →ₗ[ℂ] ℂ) (tr' : B' →ₗ[ℂ] ℂ) (e : B) (e' : B') (τ τ' : ℂ)
    (θ : A ≃⋆ₐ[ℂ] A') (z : B) (z' : B') : Prop :=
  ∀ x y : A, τ * tr' (z' * ((θ x : B') * e' * (θ y : B'))) = τ' * tr (z * ((x : B) * e * y))

/-- Corresponding products: `x₀ * e * y₀` corresponds to `θ x₀ * e' * θ y₀`. -/
theorem corresponds_mul_e_mul (hCA : C ≤ A) (hAD : A ≤ D) (heD : e ∈ D)
    (htr : ∀ x ∈ D, ∀ y ∈ D, tr (x * y) = tr (y * x))
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x)
    (hCA' : C' ≤ A') (hAD' : A' ≤ D') (heD' : e' ∈ D')
    (hC' : ∀ x ∈ C', x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr' (star x * x) = r)
    (htr' : ∀ x ∈ D', ∀ y ∈ D', tr' (x * y) = tr' (y * x))
    (hE' : ∀ x ∈ A', ∃ y ∈ C', (∀ z ∈ C', tr' (y * z) = tr' (x * z)) ∧ e' * x * e' = y * e')
    (hM' : ∀ x ∈ A', tr' (x * e') = τ' * tr' x)
    (θ : A ≃⋆ₐ[ℂ] A') (hθC : ∀ x : A, (θ x : B') ∈ C' ↔ (x : B) ∈ C)
    (hθtr : ∀ x : A, tr' (θ x) = tr x) (x₀ y₀ : A) :
    Corresponds tr tr' e e' τ τ' θ ((x₀ : B) * e * y₀) ((θ x₀ : B') * e' * (θ y₀ : B')) := by
  intro x y
  obtain ⟨c, hc, hcz, hce⟩ := hE ((y₀ : B) * x) (mul_mem y₀.2 x.2)
  have h2 : e' * ((θ y₀ : B') * (θ x : B')) * e' = (θ ⟨c, hCA hc⟩ : B') * e' := by
    have := e_mul_map_mul_e hCA' hC' hE' θ hθC hθtr (y₀ * x) ⟨c, hCA hc⟩ hc hcz
    rwa [map_mul] at this
  have hL : tr' ((θ x₀ : B') * e' * (θ y₀ : B') * ((θ x : B') * e' * (θ y : B'))) =
      τ' * tr ((y : B) * x₀ * c) := by
    calc tr' ((θ x₀ : B') * e' * (θ y₀ : B') * ((θ x : B') * e' * (θ y : B')))
        = tr' ((θ x₀ : B') * (e' * ((θ y₀ : B') * (θ x : B')) * e') * (θ y : B')) := by
          simp only [mul_assoc]
      _ = tr' ((θ x₀ : B') * (θ ⟨c, hCA hc⟩ : B') * e' * (θ y : B')) := by
          rw [h2]
          simp only [mul_assoc]
      _ = tr' ((θ y : B') * ((θ x₀ : B') * (θ ⟨c, hCA hc⟩ : B') * e')) :=
          htr' _ (mul_mem (mul_mem (hAD' (θ x₀).2) (hAD' (θ _).2)) heD') _ (hAD' (θ y).2)
      _ = tr' (((θ (y * x₀ * ⟨c, hCA hc⟩) : A') : B') * e') := by
          simp only [map_mul, MulMemClass.coe_mul, mul_assoc]
      _ = τ' * tr' ((θ (y * x₀ * ⟨c, hCA hc⟩) : A') : B') := hM' _ (θ _).2
      _ = τ' * tr ((y : B) * x₀ * c) := by
          rw [hθtr]
          rfl
  have hR : tr ((x₀ : B) * e * y₀ * ((x : B) * e * y)) = τ * tr ((y : B) * x₀ * c) := by
    calc tr ((x₀ : B) * e * y₀ * ((x : B) * e * y))
        = tr ((x₀ : B) * (e * ((y₀ : B) * x) * e) * y) := by simp only [mul_assoc]
      _ = tr ((x₀ : B) * c * e * y) := by
          rw [hce]
          simp only [mul_assoc]
      _ = tr ((y : B) * ((x₀ : B) * c * e)) :=
          htr _ (mul_mem (mul_mem (hAD x₀.2) (hAD (hCA hc))) heD) _ (hAD y.2)
      _ = tr ((y : B) * x₀ * c * e) := by simp only [mul_assoc]
      _ = τ * tr ((y : B) * x₀ * c) := hM _ (mul_mem (mul_mem y.2 x₀.2) (hCA hc))
  rw [hL, hR]
  ring

/-- An element `a` of `A` corresponds to `θ a`. -/
theorem corresponds_of_mem (hAD : A ≤ D) (heD : e ∈ D)
    (htr : ∀ x ∈ D, ∀ y ∈ D, tr (x * y) = tr (y * x)) (hM : ∀ x ∈ A, tr (x * e) = τ * tr x)
    (hAD' : A' ≤ D') (heD' : e' ∈ D')
    (htr' : ∀ x ∈ D', ∀ y ∈ D', tr' (x * y) = tr' (y * x))
    (hM' : ∀ x ∈ A', tr' (x * e') = τ' * tr' x)
    (θ : A ≃⋆ₐ[ℂ] A') (hθtr : ∀ x : A, tr' (θ x) = tr x) (a : A) :
    Corresponds tr tr' e e' τ τ' θ (a : B) (θ a : B') := by
  intro x y
  have hL : tr' ((θ a : B') * ((θ x : B') * e' * (θ y : B'))) = τ' * tr ((y : B) * a * x) := by
    calc tr' ((θ a : B') * ((θ x : B') * e' * (θ y : B')))
        = tr' ((θ a : B') * (θ x : B') * e' * (θ y : B')) := by simp only [mul_assoc]
      _ = tr' ((θ y : B') * ((θ a : B') * (θ x : B') * e')) :=
          htr' _ (mul_mem (mul_mem (hAD' (θ a).2) (hAD' (θ x).2)) heD') _ (hAD' (θ y).2)
      _ = tr' (((θ (y * a * x) : A') : B') * e') := by
          simp only [map_mul, MulMemClass.coe_mul, mul_assoc]
      _ = τ' * tr' ((θ (y * a * x) : A') : B') := hM' _ (θ _).2
      _ = τ' * tr ((y : B) * a * x) := by
          rw [hθtr]
          rfl
  have hR : tr ((a : B) * ((x : B) * e * y)) = τ * tr ((y : B) * a * x) := by
    calc tr ((a : B) * ((x : B) * e * y)) = tr ((a : B) * x * e * y) := by
          simp only [mul_assoc]
      _ = tr ((y : B) * ((a : B) * x * e)) :=
          htr _ (mul_mem (mul_mem (hAD a.2) (hAD x.2)) heD) _ (hAD y.2)
      _ = tr ((y : B) * a * x * e) := by simp only [mul_assoc]
      _ = τ * tr ((y : B) * a * x) := hM _ (mul_mem (mul_mem y.2 a.2) x.2)
  rw [hL, hR]
  ring

/-- Every element of `D` has a corresponding element of `D'`. -/
theorem exists_corresponds (hCA : C ≤ A) (hAD : A ≤ D) (heD : e ∈ D)
    (htr : ∀ x ∈ D, ∀ y ∈ D, tr (x * y) = tr (y * x))
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hspan : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x)
    (hCA' : C' ≤ A') (hAD' : A' ≤ D') (heD' : e' ∈ D')
    (hC' : ∀ x ∈ C', x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr' (star x * x) = r)
    (htr' : ∀ x ∈ D', ∀ y ∈ D', tr' (x * y) = tr' (y * x))
    (hE' : ∀ x ∈ A', ∃ y ∈ C', (∀ z ∈ C', tr' (y * z) = tr' (x * z)) ∧ e' * x * e' = y * e')
    (hM' : ∀ x ∈ A', tr' (x * e') = τ' * tr' x)
    (θ : A ≃⋆ₐ[ℂ] A') (hθC : ∀ x : A, (θ x : B') ∈ C' ↔ (x : B) ∈ C)
    (hθtr : ∀ x : A, tr' (θ x) = tr x) {z : B} (hz : z ∈ D) :
    ∃ z' ∈ D', Corresponds tr tr' e e' τ τ' θ z z' := by
  have hz' : z ∈ Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} := by
    rw [hspan]
    exact hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact ⟨(θ ⟨x, hx⟩ : B') * e' * (θ ⟨y, hy⟩ : B'),
      mul_mem (mul_mem (hAD' (θ _).2) heD') (hAD' (θ _).2),
      corresponds_mul_e_mul hCA hAD heD htr hE hM hCA' hAD' heD' hC' htr' hE' hM' θ hθC hθtr
        ⟨x, hx⟩ ⟨y, hy⟩⟩
  | zero => exact ⟨0, zero_mem _, fun x y => by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨z', hz', h⟩ := hz
    obtain ⟨w', hw', h'⟩ := hw
    exact ⟨z' + w', add_mem hz' hw', fun x y => by
      rw [add_mul, add_mul, map_add, map_add, mul_add, mul_add, h x y, h' x y]⟩
  | smul c z _ hz =>
    obtain ⟨z', hz', h⟩ := hz
    exact ⟨c • z', D'.smul_mem hz' c, fun x y => by
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        mul_left_comm, h x y, mul_left_comm]⟩

/-- The corresponding element is unique. -/
theorem corresponds_unique (hτ : τ ≠ 0)
    (hpos' : ∀ x ∈ D', x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr' (star x * x) = r)
    (hspan' : Submodule.span ℂ {z : B' | ∃ x ∈ A', ∃ y ∈ A', z = x * e' * y} =
      D'.toSubalgebra.toSubmodule)
    (θ : A ≃⋆ₐ[ℂ] A') {z : B} {z' z'' : B'} (hz' : z' ∈ D') (hz'' : z'' ∈ D')
    (h' : Corresponds tr tr' e e' τ τ' θ z z') (h'' : Corresponds tr tr' e e' τ τ' θ z z'') :
    z' = z'' := by
  refine eq_of_tr_mul_eq hpos' hz' hz'' fun w hw => ?_
  have hw' : w ∈ Submodule.span ℂ {z : B' | ∃ x ∈ A', ∃ y ∈ A', z = x * e' * y} := by
    rw [hspan']
    exact hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x', hx', y', hy', rfl⟩ := hw
    obtain ⟨x, hx⟩ := θ.surjective ⟨x', hx'⟩
    obtain ⟨y, hy⟩ := θ.surjective ⟨y', hy'⟩
    have hx1 : x' = (θ x : B') := (congrArg Subtype.val hx).symm
    have hy1 : y' = (θ y : B') := (congrArg Subtype.val hy).symm
    have := (h' x y).trans (h'' x y).symm
    rw [hx1, hy1]
    exact mul_left_cancel₀ hτ this
  | zero => simp
  | add w₁ w₂ _ _ h₁ h₂ => rw [mul_add, mul_add, map_add, map_add, h₁, h₂]
  | smul c w _ h => rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, h]

/-- Uniqueness of the basic construction. Let `C ⊆ A ⊆ D` with `e`, `tr`, `τ` and
`C' ⊆ A' ⊆ D'` with `e'`, `tr'`, `τ'` be two steps of the basic construction, and let `θ` be a
trace-preserving star-isomorphism of `A` onto `A'` that carries `C` onto `C'`. Then `τ' = τ`
and `θ` extends to a trace-preserving star-isomorphism of `D` onto `D'` that carries `e`
to `e'`. -/
theorem exists_starAlgEquiv_of_span (h1 : tr 1 = 1) (hCA : C ≤ A)
    (htr : ∀ x ∈ D, ∀ y ∈ D, tr (x * y) = tr (y * x))
    (hpos : ∀ x ∈ D, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    (he : IsStarProjection e)
    (hE : ∀ x ∈ A, ∃ y ∈ C, (∀ z ∈ C, tr (y * z) = tr (x * z)) ∧ e * x * e = y * e)
    (hspan : Submodule.span ℂ {z : B | ∃ x ∈ A, ∃ y ∈ A, z = x * e * y} =
      D.toSubalgebra.toSubmodule)
    (hM : ∀ x ∈ A, tr (x * e) = τ * tr x) (hτ : τ ≠ 0)
    (hCA' : C' ≤ A')
    (htr' : ∀ x ∈ D', ∀ y ∈ D', tr' (x * y) = tr' (y * x))
    (hpos' : ∀ x ∈ D', x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr' (star x * x) = r)
    (he' : IsStarProjection e')
    (hE' : ∀ x ∈ A', ∃ y ∈ C', (∀ z ∈ C', tr' (y * z) = tr' (x * z)) ∧ e' * x * e' = y * e')
    (hspan' : Submodule.span ℂ {z : B' | ∃ x ∈ A', ∃ y ∈ A', z = x * e' * y} =
      D'.toSubalgebra.toSubmodule)
    (hM' : ∀ x ∈ A', tr' (x * e') = τ' * tr' x) (hτ' : τ' ≠ 0)
    (θ : A ≃⋆ₐ[ℂ] A') (hθC : ∀ x : A, (θ x : B') ∈ C' ↔ (x : B) ∈ C)
    (hθtr : ∀ x : A, tr' (θ x) = tr x) :
    τ' = τ ∧ ∃ Θ : D ≃⋆ₐ[ℂ] D', (∀ x : A, (Θ ⟨x, le_of_span hspan x.2⟩ : B') = θ x) ∧
      (Θ ⟨e, e_mem_of_span hspan⟩ : B') = e' ∧ ∀ z : D, tr' (Θ z) = tr z := by
  have hAD : A ≤ D := le_of_span hspan
  have hAD' : A' ≤ D' := le_of_span hspan'
  have heD : e ∈ D := e_mem_of_span hspan
  have heD' : e' ∈ D' := e_mem_of_span hspan'
  have hC' : ∀ x ∈ C', x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr' (star x * x) = r := fun x hx =>
    hpos' x (hAD' (hCA' hx))
  have hex : ∀ z : D, ∃ z' : D', Corresponds tr tr' e e' τ τ' θ (z : B) (z' : B') := fun z => by
    obtain ⟨z', hz', h⟩ := exists_corresponds hCA hAD heD htr hE hspan hM hCA' hAD' heD' hC' htr'
      hE' hM' θ hθC hθtr z.2
    exact ⟨⟨z', hz'⟩, h⟩
  choose Θ hΘ using hex
  have huniq : ∀ (z : D) (z' : D'), Corresponds tr tr' e e' τ τ' θ (z : B) (z' : B') →
      Θ z = z' := fun z z' h =>
    Subtype.ext (corresponds_unique hτ hpos' hspan' θ (Θ z).2 z'.2 (hΘ z) h)
  have hadd : ∀ z w : D, Θ (z + w) = Θ z + Θ w := fun z w => huniq _ _ fun x y => by
    show τ * tr' (((Θ z : B') + (Θ w : B')) * _) = τ' * tr (((z : B) + (w : B)) * _)
    rw [add_mul, add_mul, map_add, map_add, mul_add, mul_add, hΘ z x y, hΘ w x y]
  have hsmul : ∀ (c : ℂ) (z : D), Θ (c • z) = c • Θ z := fun c z => huniq _ _ fun x y => by
    show τ * tr' ((c • (Θ z : B')) * _) = τ' * tr ((c • (z : B)) * _)
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_left_comm, hΘ z x y, mul_left_comm]
  have hzero : Θ 0 = 0 := by
    have := hsmul 0 0
    rwa [zero_smul, zero_smul] at this
  have hmem' : ∀ x y : A, (θ x : B') * e' * (θ y : B') ∈ D' := fun x y =>
    mul_mem (mul_mem (hAD' (θ x).2) heD') (hAD' (θ y).2)
  have hgen : ∀ (x y : A) (h : (x : B) * e * y ∈ D),
      Θ ⟨(x : B) * e * y, h⟩ = ⟨(θ x : B') * e' * (θ y : B'), hmem' x y⟩ := fun x y h =>
    huniq _ _ (corresponds_mul_e_mul hCA hAD heD htr hE hM hCA' hAD' heD' hC' htr' hE' hM' θ hθC
      hθtr x y)
  have hA : ∀ x : A, Θ ⟨x, hAD x.2⟩ = ⟨θ x, hAD' (θ x).2⟩ := fun x =>
    huniq _ _ (corresponds_of_mem hAD heD htr hM hAD' heD' htr' hM' θ hθtr x)
  have hone : Θ 1 = 1 := by
    have h := hA 1
    have h2 : (⟨((1 : A) : B), hAD (1 : A).2⟩ : D) = 1 := rfl
    have h3 : (⟨((θ 1 : A') : B'), hAD' (θ 1).2⟩ : D') = 1 := by
      apply Subtype.ext
      show ((θ 1 : A') : B') = 1
      rw [map_one]
      rfl
    rw [h2, h3] at h
    exact h
  have hmulgen : ∀ (x y : A) (h : (x : B) * e * y ∈ D) (w : D),
      Θ (⟨(x : B) * e * y, h⟩ * w) = Θ ⟨(x : B) * e * y, h⟩ * Θ w := by
    intro x y h w
    induction w using induction_of_span hspan with
    | hgen u v h' =>
      obtain ⟨c, hc, hcz, hce⟩ := hE ((y : B) * u) (mul_mem y.2 u.2)
      have h2 : e' * ((θ y : B') * (θ u : B')) * e' = (θ ⟨c, hCA hc⟩ : B') * e' := by
        have := e_mul_map_mul_e hCA' hC' hE' θ hθC hθtr (y * u) ⟨c, hCA hc⟩ hc hcz
        rwa [map_mul] at this
      have h3 : (⟨(x : B) * e * y, h⟩ * ⟨(u : B) * e * v, h'⟩ : D) =
          ⟨((x * ⟨c, hCA hc⟩ : A) : B) * e * v,
            mul_mem (mul_mem (hAD (x * ⟨c, hCA hc⟩ : A).2) heD) (hAD v.2)⟩ := by
        apply Subtype.ext
        show (x : B) * e * y * ((u : B) * e * v) = (x : B) * c * e * v
        calc (x : B) * e * y * ((u : B) * e * v) = (x : B) * (e * ((y : B) * u) * e) * v := by
              simp only [mul_assoc]
          _ = (x : B) * c * e * v := by
              rw [hce]
              simp only [mul_assoc]
      rw [h3, hgen, hgen, hgen]
      apply Subtype.ext
      show ((θ (x * ⟨c, hCA hc⟩) : A') : B') * e' * (θ v : B') =
        (θ x : B') * e' * (θ y : B') * ((θ u : B') * e' * (θ v : B'))
      calc ((θ (x * ⟨c, hCA hc⟩) : A') : B') * e' * (θ v : B')
          = (θ x : B') * ((θ ⟨c, hCA hc⟩ : B') * e') * (θ v : B') := by
            simp only [map_mul, MulMemClass.coe_mul, mul_assoc]
        _ = (θ x : B') * e' * (θ y : B') * ((θ u : B') * e' * (θ v : B')) := by
            rw [← h2]
            simp only [mul_assoc]
    | hzero => rw [mul_zero, hzero, mul_zero]
    | hadd w₁ w₂ h₁ h₂ => rw [mul_add, hadd, h₁, h₂, hadd, mul_add]
    | hsmul c w h₁ => rw [mul_smul_comm, hsmul, h₁, hsmul, mul_smul_comm]
  have hmul : ∀ z w : D, Θ (z * w) = Θ z * Θ w := by
    intro z
    induction z using induction_of_span hspan with
    | hgen x y h => exact hmulgen x y h
    | hzero =>
      intro w
      rw [zero_mul, hzero, zero_mul]
    | hadd z₁ z₂ h₁ h₂ =>
      intro w
      rw [add_mul, hadd, h₁, h₂, hadd, add_mul]
    | hsmul c z h₁ =>
      intro w
      rw [smul_mul_assoc, hsmul, h₁, hsmul, smul_mul_assoc]
  have hstar : ∀ z : D, Θ (star z) = star (Θ z) := by
    intro z
    induction z using induction_of_span hspan with
    | hgen x y h =>
      have h3 : star (⟨(x : B) * e * y, h⟩ : D) =
          ⟨((star y : A) : B) * e * ((star x : A) : B),
            mul_mem (mul_mem (hAD (star y : A).2) heD) (hAD (star x : A).2)⟩ := by
        apply Subtype.ext
        show star ((x : B) * e * y) = star (y : B) * e * star (x : B)
        rw [star_mul, star_mul, he.isSelfAdjoint.star_eq, mul_assoc]
      rw [h3, hgen, hgen]
      apply Subtype.ext
      show ((θ (star y) : A') : B') * e' * ((θ (star x) : A') : B') =
        star ((θ x : B') * e' * (θ y : B'))
      rw [star_mul, star_mul, he'.isSelfAdjoint.star_eq, mul_assoc, map_star, map_star]
      rfl
    | hzero => rw [star_zero, hzero, star_zero]
    | hadd z₁ z₂ h₁ h₂ => rw [star_add, hadd, h₁, h₂, hadd, star_add]
    | hsmul c z h₁ => rw [star_smul, hsmul, h₁, hsmul, star_smul]
  have htrace : ∀ z : D, τ * tr' (Θ z) = τ' * tr z := by
    intro z
    induction z using induction_of_span hspan with
    | hgen x y h =>
      rw [hgen]
      have hL : tr' ((θ x : B') * e' * (θ y : B')) = τ' * tr ((y : B) * x) := by
        calc tr' ((θ x : B') * e' * (θ y : B'))
            = tr' ((θ y : B') * ((θ x : B') * e')) :=
              htr' _ (mul_mem (hAD' (θ x).2) heD') _ (hAD' (θ y).2)
          _ = tr' (((θ (y * x) : A') : B') * e') := by
              simp only [map_mul, MulMemClass.coe_mul, mul_assoc]
          _ = τ' * tr' ((θ (y * x) : A') : B') := hM' _ (θ _).2
          _ = τ' * tr ((y : B) * x) := by
              rw [hθtr]
              rfl
      have hR : tr ((x : B) * e * y) = τ * tr ((y : B) * x) := by
        calc tr ((x : B) * e * y) = tr ((y : B) * ((x : B) * e)) :=
              htr _ (mul_mem (hAD x.2) heD) _ (hAD y.2)
          _ = tr ((y : B) * x * e) := by simp only [mul_assoc]
          _ = τ * tr ((y : B) * x) := hM _ (mul_mem y.2 x.2)
      show τ * tr' ((θ x : B') * e' * (θ y : B')) = τ' * tr ((x : B) * e * y)
      rw [hL, hR]
      ring
    | hzero =>
      rw [hzero]
      show τ * tr' 0 = τ' * tr 0
      rw [map_zero, map_zero, mul_zero, mul_zero]
    | hadd z₁ z₂ h₁ h₂ =>
      rw [hadd]
      show τ * tr' ((Θ z₁ : B') + (Θ z₂ : B')) = τ' * tr ((z₁ : B) + (z₂ : B))
      rw [map_add, map_add, mul_add, mul_add, h₁, h₂]
    | hsmul c z h₁ =>
      rw [hsmul]
      show τ * tr' (c • (Θ z : B')) = τ' * tr (c • (z : B))
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, h₁, mul_left_comm]
  have h1' : tr' 1 = 1 := by
    have := hθtr 1
    rw [map_one] at this
    exact this.trans h1
  have hττ : τ' = τ := by
    have := htrace 1
    rw [hone] at this
    have h2 : τ * tr' (1 : B') = τ' * tr (1 : B) := this
    rw [h1', h1, mul_one, mul_one] at h2
    exact h2.symm
  let f : D →⋆ₐ[ℂ] D' :=
    { toFun := Θ
      map_one' := hone
      map_mul' := hmul
      map_zero' := hzero
      map_add' := hadd
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hsmul, hone]
      map_star' := hstar }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : Θ z = 0 := hz
    have h2 := htrace (star z * z)
    rw [hmul, hstar, hz', mul_zero] at h2
    have h3 : τ * tr' (0 : B') = τ' * tr (star (z : B) * (z : B)) := h2
    rw [map_zero, mul_zero] at h3
    have h4 : tr (star (z : B) * (z : B)) = 0 := (mul_eq_zero.1 h3.symm).resolve_left hτ'
    exact Subtype.ext (eq_zero_of_tr_star_mul_self hpos z.2 h4)
  have hsurj : Function.Surjective f := by
    intro w
    induction w using induction_of_span hspan' with
    | hgen x' y' h =>
      obtain ⟨x, hx⟩ := θ.surjective x'
      obtain ⟨y, hy⟩ := θ.surjective y'
      refine ⟨⟨(x : B) * e * y, mul_mem (mul_mem (hAD x.2) heD) (hAD y.2)⟩, ?_⟩
      show Θ _ = _
      rw [hgen]
      apply Subtype.ext
      show (θ x : B') * e' * (θ y : B') = (x' : B') * e' * (y' : B')
      rw [← hx, ← hy]
      rfl
    | hzero => exact ⟨0, hzero⟩
    | hadd w₁ w₂ h₁ h₂ =>
      obtain ⟨z₁, hz₁⟩ := h₁
      obtain ⟨z₂, hz₂⟩ := h₂
      exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
    | hsmul c w h₁ =>
      obtain ⟨z, hz⟩ := h₁
      exact ⟨c • z, by rw [map_smul, hz]⟩
  refine ⟨hττ, StarAlgEquiv.ofBijective f ⟨hinj, hsurj⟩, fun x => ?_, ?_, fun z => ?_⟩
  · exact congrArg Subtype.val (hA x)
  · have h2 : (⟨e, heD⟩ : D) = ⟨((1 : A) : B) * e * ((1 : A) : B),
        mul_mem (mul_mem (hAD (1 : A).2) heD) (hAD (1 : A).2)⟩ := by
      apply Subtype.ext
      show e = (1 : B) * e * (1 : B)
      rw [one_mul, mul_one]
    show (Θ ⟨e, heD⟩ : B') = e'
    rw [h2, hgen]
    show ((θ 1 : A') : B') * e' * ((θ 1 : A') : B') = e'
    rw [map_one]
    show (1 : B') * e' * (1 : B') = e'
    rw [one_mul, mul_one]
  · have h2 := htrace z
    rw [hττ] at h2
    exact mul_left_cancel₀ hτ h2

/-- A star-isomorphism of `U` onto `U'` restricts to a star-isomorphism of `V ⊆ U` onto
`V' ⊆ U'` when it carries `V` onto `V'`. -/
theorem exists_starAlgEquiv_restrict {U V : StarSubalgebra ℂ B} {U' V' : StarSubalgebra ℂ B'}
    (hV : V ≤ U) (hV' : V' ≤ U') (Ξ : U ≃⋆ₐ[ℂ] U')
    (hΞ : ∀ x : U, (Ξ x : B') ∈ V' ↔ (x : B) ∈ V) :
    ∃ Ψ : V ≃⋆ₐ[ℂ] V', ∀ x : V, (Ψ x : B') = Ξ ⟨x, hV x.2⟩ := by
  let φ : V →⋆ₐ[ℂ] V' :=
    { toFun := fun x => ⟨Ξ ⟨x, hV x.2⟩, (hΞ _).2 x.2⟩
      map_one' := Subtype.ext (congrArg (fun z : U' => (z : B')) (map_one Ξ))
      map_mul' := fun x y =>
        Subtype.ext (congrArg (fun z : U' => (z : B')) (map_mul Ξ ⟨x, hV x.2⟩ ⟨y, hV y.2⟩))
      map_zero' := Subtype.ext (congrArg (fun z : U' => (z : B')) (map_zero Ξ))
      map_add' := fun x y =>
        Subtype.ext (congrArg (fun z : U' => (z : B')) (map_add Ξ ⟨x, hV x.2⟩ ⟨y, hV y.2⟩))
      commutes' := fun c => Subtype.ext <| by
        have h1 : (⟨((algebraMap ℂ V c : V) : B), hV (algebraMap ℂ V c).2⟩ : U) =
            c • (1 : U) := Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
        have h2 := congrArg Subtype.val (map_smul Ξ c (1 : U))
        rw [map_one] at h2
        refine ((congrArg (fun z => ((Ξ z : U') : B')) h1).trans h2).trans ?_
        simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun x =>
        Subtype.ext (congrArg (fun z : U' => (z : B')) (map_star Ξ ⟨x, hV x.2⟩)) }
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 : Ξ ⟨x, hV x.2⟩ = Ξ ⟨y, hV y.2⟩ :=
      Subtype.ext (congrArg (fun z : V' => (z : B')) hxy)
    have h2 : (x : B) = y := congrArg (fun z : U => (z : B)) (Ξ.injective h1)
    exact Subtype.ext h2
  have hsurj : Function.Surjective φ := by
    intro y
    have h1 : ((Ξ.symm ⟨y, hV' y.2⟩ : U) : B) ∈ V := by
      rw [← hΞ, Ξ.apply_symm_apply]
      exact y.2
    refine ⟨⟨_, h1⟩, Subtype.ext ?_⟩
    exact congrArg (fun z : U' => (z : B')) (Ξ.apply_symm_apply ⟨y, hV' y.2⟩)
  exact ⟨StarAlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun x => rfl⟩

end Uniqueness

end BasicConstruction

end Subfactor
