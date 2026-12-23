import Canon.Subfactor.TraceExpectation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Choosing the trace-preserving conditional expectation

A conditional expectation of a star-subalgebra `R` onto `S` that preserves a faithful trace is
unique on `R`, so a formula may refer to *the* conditional expectation. This file fixes a choice,
`Subfactor.traceExpectationOnto tr S R`, proves that its values on `R` do not depend on it, and
shows that the expectation exists whenever `S` is finite-dimensional.

## Main definitions

* `Subfactor.traceExpectationOnto tr S R`: a conditional expectation of `R` onto `S` preserving
  `tr` if there is one, the zero map otherwise.

## Main statements

* `Subfactor.IsTraceExpectation.apply_eq_of_forall_tr_mul`: the value of a conditional
  expectation at `x` is the only element of `S` with the traces of `x` against `S`.
* `Subfactor.IsTraceExpectation.traceExpectationOnto_apply`: the chosen expectation agrees on `R`
  with every conditional expectation.
* `Subfactor.exists_isTraceExpectation_of_finite`: a conditional expectation onto a
  finite-dimensional star-subalgebra exists.
-/

namespace Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {tr : B →ₗ[ℂ] ℂ}
  {S R : StarSubalgebra ℂ B} {E : B → B}

open Classical in
/-- The conditional expectation of the star-subalgebra `R` onto its star-subalgebra `S` that
preserves `tr`, as a function on the ambient algebra: a map `E` with `IsTraceExpectation tr S R E`
if there is one, and the zero map if there is none. Any two such maps agree on `R`. -/
noncomputable def traceExpectationOnto (tr : B →ₗ[ℂ] ℂ) (S R : StarSubalgebra ℂ B) : B → B :=
  if h : ∃ E : B → B, IsTraceExpectation tr S R E then h.choose else 0

/-- The chosen map is a conditional expectation as soon as there is one. -/
theorem isTraceExpectation_traceExpectationOnto (h : ∃ E : B → B, IsTraceExpectation tr S R E) :
    IsTraceExpectation tr S R (traceExpectationOnto tr S R) := by
  unfold traceExpectationOnto
  rw [dif_pos h]
  exact h.choose_spec

/-- The chosen map is zero when there is no conditional expectation. -/
theorem traceExpectationOnto_eq_zero (h : ¬ ∃ E : B → B, IsTraceExpectation tr S R E) :
    traceExpectationOnto tr S R = 0 := by
  unfold traceExpectationOnto
  rw [dif_neg h]

/-- The values of the chosen map on `R` lie in `S`, whether or not a conditional expectation
exists. -/
theorem traceExpectationOnto_mem (tr : B →ₗ[ℂ] ℂ) (S R : StarSubalgebra ℂ B) {x : B}
    (hx : x ∈ R) : traceExpectationOnto tr S R x ∈ S := by
  by_cases h : ∃ E : B → B, IsTraceExpectation tr S R E
  · exact ((isTraceExpectation_traceExpectationOnto h).apply_mem x hx).1
  · rw [traceExpectationOnto_eq_zero h]
    exact S.zero_mem

/-- The value of a conditional expectation at `x` is the only element of `S` that has the traces
of `x` against `S`. -/
theorem IsTraceExpectation.apply_eq_of_forall_tr_mul (hE : IsTraceExpectation tr S R E) {x y : B}
    (hx : x ∈ R) (hy : y ∈ S) (h : ∀ z ∈ S, tr (z * y) = tr (z * x)) : E x = y := by
  obtain ⟨hmem, htr⟩ := hE.apply_mem x hx
  have hd : E x - y ∈ S := sub_mem hmem hy
  have h1 : tr (star (E x - y) * (E x - y)) = 0 := by
    rw [mul_sub, map_sub, htr _ (star_mem hd), h _ (star_mem hd), sub_self]
  by_contra hne
  obtain ⟨r, hr, hre⟩ := hE.tr_star_mul_self_pos _ (hE.le hd) (sub_ne_zero.mpr hne)
  rw [h1] at hre
  exact hr.ne (Complex.ofReal_eq_zero.mp hre.symm).symm

/-- The chosen map agrees on `R` with every conditional expectation. -/
theorem IsTraceExpectation.traceExpectationOnto_apply (hE : IsTraceExpectation tr S R E) {x : B}
    (hx : x ∈ R) : traceExpectationOnto tr S R x = E x :=
  (isTraceExpectation_traceExpectationOnto ⟨E, hE⟩).apply_eq_of_forall_tr_mul hx
    (hE.apply_mem x hx).1 (hE.apply_mem x hx).2

/-- The chosen map sends `0` to `0`, whether or not a conditional expectation exists. -/
theorem traceExpectationOnto_zero (tr : B →ₗ[ℂ] ℂ) (S R : StarSubalgebra ℂ B) :
    traceExpectationOnto tr S R 0 = 0 := by
  by_cases h : ∃ E : B → B, IsTraceExpectation tr S R E
  · exact (isTraceExpectation_traceExpectationOnto h).apply_eq_of_forall_tr_mul R.zero_mem
      S.zero_mem fun _ _ => rfl
  · rw [traceExpectationOnto_eq_zero h]
    rfl

/-- A conditional expectation is additive on `R`. -/
theorem IsTraceExpectation.apply_add (hE : IsTraceExpectation tr S R E) {x y : B} (hx : x ∈ R)
    (hy : y ∈ R) : E (x + y) = E x + E y :=
  hE.apply_eq_of_forall_tr_mul (add_mem hx hy)
    (add_mem (hE.apply_mem x hx).1 (hE.apply_mem y hy).1) fun z hz => by
      rw [mul_add, mul_add, map_add, map_add, (hE.apply_mem x hx).2 z hz,
        (hE.apply_mem y hy).2 z hz]

/-- A conditional expectation is homogeneous on `R`. -/
theorem IsTraceExpectation.apply_smul (hE : IsTraceExpectation tr S R E) (c : ℂ) {x : B}
    (hx : x ∈ R) : E (c • x) = c • E x :=
  hE.apply_eq_of_forall_tr_mul (R.smul_mem hx c) (S.smul_mem (hE.apply_mem x hx).1 c)
    fun z hz => by
      rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, (hE.apply_mem x hx).2 z hz]

/-- A conditional expectation onto a finite-dimensional star-subalgebra `S` of `R` that preserves
a faithful trace of `R` exists: the form `(z, y) ↦ tr (z * y)` on `S` is non-degenerate, so every
linear functional on `S` is of the form `z ↦ tr (z * y)`. -/
theorem exists_isTraceExpectation_of_finite (hSR : S ≤ R) [Module.Finite ℂ S]
    (hcomm : ∀ a ∈ R, ∀ b ∈ R, tr (a * b) = tr (b * a))
    (hpos : ∀ y ∈ R, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star y * y) = r) :
    ∃ E : B → B, IsTraceExpectation tr S R E := by
  -- the map of `S` into its dual given by the trace form
  let Φ : S →ₗ[ℂ] Module.Dual ℂ S :=
    { toFun := fun y =>
        { toFun := fun z => tr ((z : B) * (y : B))
          map_add' := fun z z' => by
            change tr (((z : B) + (z' : B)) * (y : B)) = _
            rw [add_mul, map_add]
          map_smul' := fun c z => by
            change tr ((c • (z : B)) * (y : B)) = c • tr ((z : B) * (y : B))
            rw [smul_mul_assoc, map_smul] }
      map_add' := fun y y' => by
        refine LinearMap.ext fun z => ?_
        change tr ((z : B) * ((y : B) + (y' : B))) = tr ((z : B) * y) + tr ((z : B) * y')
        rw [mul_add, map_add]
      map_smul' := fun c y => by
        refine LinearMap.ext fun z => ?_
        change tr ((z : B) * (c • (y : B))) = c • tr ((z : B) * y)
        rw [mul_smul_comm, map_smul] }
  have hΦ : ∀ y z : S, Φ y z = tr ((z : B) * (y : B)) := fun _ _ => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    by_contra hne
    have hne' : (y : B) ≠ 0 := fun h0 => hne (Subtype.ext h0)
    obtain ⟨r, hr, hre⟩ := hpos _ (hSR y.2) hne'
    have h1 : Φ y (star y) = 0 := by rw [hy]; rfl
    rw [hΦ] at h1
    change tr (star (y : B) * (y : B)) = 0 at h1
    rw [h1] at hre
    exact hr.ne (Complex.ofReal_eq_zero.mp hre.symm).symm
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℂ) (V := S)).symm).1 hinj
  -- the functional `z ↦ tr (z * x)` of each `x`
  let φ : B → Module.Dual ℂ S := fun x =>
    { toFun := fun z => tr ((z : B) * x)
      map_add' := fun z z' => by
        change tr (((z : B) + (z' : B)) * x) = _
        rw [add_mul, map_add]
      map_smul' := fun c z => by
        change tr ((c • (z : B)) * x) = c • tr ((z : B) * x)
        rw [smul_mul_assoc, map_smul] }
  choose g hg using hsurj
  refine ⟨fun x => (g (φ x) : B), hSR, fun x _ => ⟨(g (φ x)).2, fun z hz => ?_⟩, hcomm, hpos⟩
  have h2 : Φ (g (φ x)) ⟨z, hz⟩ = φ x ⟨z, hz⟩ := by rw [hg]
  exact h2

end Subfactor
