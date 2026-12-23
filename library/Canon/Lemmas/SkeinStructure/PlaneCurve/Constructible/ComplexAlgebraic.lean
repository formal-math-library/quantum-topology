/-
Complex algebraic sets in real coordinates.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexRational
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Integral
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Matrices

/-!
# Complex algebraic sets in real coordinates

A complex algebraic set is the common zero set of finitely many complex polynomials, seen in the
real coordinates of `complexCoord`; it is a real algebraic set.  Zero patterns of finitely many
polynomials cut a constructible set into differences of two algebraic sets, over which the Euler
characteristic adds up.

## Main definitions

* `SkeinStructure.Constructible.IsComplexAlgebraic`.
* `SkeinStructure.Constructible.realForm`: a complex polynomial in real variables.
* `SkeinStructure.Constructible.patternSet`: the points with a given zero pattern.

## Main results

* `SkeinStructure.Constructible.chi_eq_sum_patternSet`.
-/

open Set MvPolynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {ι σ α : Type}

/-- The set `S` is the common zero set of finitely many complex polynomials. -/
def IsComplexAlgebraic (S : Set (ι × Bool → ℝ)) : Prop :=
  ∃ F : Finset (MvPolynomial ι ℂ), S = {x | ∀ q ∈ F, eval (complexCoord x) q = 0}

/-- A complex polynomial as a polynomial in the real coordinates. -/
def realForm (q : MvPolynomial ι ℂ) : MvPolynomial (ι × Bool) ℂ :=
  bind₁ (fun i => X (i, false) + C Complex.I * X (i, true)) q

/-- The real form has the values of the polynomial. -/
theorem eval_realForm (q : MvPolynomial ι ℂ) (x : ι × Bool → ℝ) :
    eval (fun t => (x t : ℂ)) (realForm q) = eval (complexCoord x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [realForm]
  | add p q hp hq => simp only [realForm, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [realForm, map_mul, bind₁_X_right] at hp ⊢
    rw [hp]
    simp [complexCoord, Complex.ext_iff]

/-- The complex coordinates are continuous. -/
theorem continuous_complexCoord :
    Continuous (complexCoord : (ι × Bool → ℝ) → ι → ℂ) := by
  have h : (complexCoord : (ι × Bool → ℝ) → ι → ℂ) =
      fun x i => (x (i, false) : ℂ) + (x (i, true) : ℂ) * Complex.I := by
    funext x i
    simp [complexCoord, Complex.ext_iff]
  rw [h]
  fun_prop

/-- The real coordinates are continuous. -/
theorem continuous_realCoord : Continuous (realCoord : (ι → ℂ) → ι × Bool → ℝ) := by
  refine continuous_pi fun t => ?_
  obtain ⟨i, _ | _⟩ := t
  · simpa [realCoord, Function.comp_def] using (Complex.continuous_re.comp (continuous_apply i))
  · simpa [realCoord, Function.comp_def] using (Complex.continuous_im.comp (continuous_apply i))

/-- Finitely many equations in real coordinates with complex coefficients define an algebraic
set. -/
theorem isAlgebraic_setOf_eval_eq_zero (U : Finset (MvPolynomial σ ℂ)) :
    IsAlgebraic {x : σ → ℝ | ∀ t ∈ U, eval (fun j => (x j : ℂ)) t = 0} := by
  simpa using isAlgebraic_setOf_forall_eval_eq_zero fun t : U => t.1

/-- A complex algebraic set is algebraic. -/
theorem IsComplexAlgebraic.isAlgebraic {S : Set (ι × Bool → ℝ)} (hS : IsComplexAlgebraic S) :
    IsAlgebraic S := by
  classical
  obtain ⟨F, rfl⟩ := hS
  simpa [eval_realForm] using isAlgebraic_setOf_eval_eq_zero (F.image realForm)

/-- The points at which exactly the polynomials in `U` vanish, among those in `T`. -/
def patternSet (v : α → σ → ℂ) (T U : Finset (MvPolynomial σ ℂ)) : Set α :=
  {a | ∀ t ∈ T, eval (v a) t = 0 ↔ t ∈ U}

/-- A pattern is given by the equations of `U` and the non-vanishing of the product of the
others. -/
theorem patternSet_eq_diff [DecidableEq (MvPolynomial σ ℂ)] (v : α → σ → ℂ)
    {T U : Finset (MvPolynomial σ ℂ)} (hU : U ⊆ T) :
    patternSet v T U = {a | ∀ t ∈ U, eval (v a) t = 0} \
      {a | eval (v a) (∏ t ∈ T \ U, t) = 0} := by
  ext a
  simp only [patternSet, mem_ofPred_eq, mem_sdiff, map_prod, Finset.prod_eq_zero_iff,
    Finset.mem_sdiff, not_exists, not_and, and_imp]
  exact ⟨fun h => ⟨fun t ht => (h t (hU ht)).2 ht, fun t ht hn h0 => hn ((h t ht).1 h0)⟩,
    fun ⟨h1, h2⟩ t ht => ⟨fun h0 => by_contra fun hn => h2 t ht hn h0, h1 t⟩⟩

/-- Points with one pattern satisfy the same equations. -/
theorem eval_eq_zero_iff_of_mem_patternSet {v : α → σ → ℂ} {T U : Finset (MvPolynomial σ ℂ)}
    {a b : α} (ha : a ∈ patternSet v T U) (hb : b ∈ patternSet v T U) :
    ∀ t ∈ T, eval (v a) t = 0 ↔ eval (v b) t = 0 :=
  fun t ht => (ha t ht).trans (hb t ht).symm

variable {τ : Type} [Fintype τ]

/-- **Decomposition by patterns.** The Euler characteristic of a constructible set is the sum over
the zero patterns of those of its parts. -/
theorem chi_eq_sum_patternSet (v : (τ → ℝ) → σ → ℂ) (T : Finset (MvPolynomial σ ℂ))
    {X : Set (τ → ℝ)} (hX : ∀ U ⊆ T, IsConstructible (X ∩ patternSet v T U)) :
    chi X = ∑ U ∈ T.powerset, chi (X ∩ patternSet v T U) := by
  classical
  have hU : X = ⋃ U ∈ T.powerset, X ∩ patternSet v T U := by
    refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun _ _ => inter_subset_left)
    refine mem_iUnion₂.2 ⟨T.filter fun t => eval (v x) t = 0,
      Finset.mem_powerset.2 (Finset.filter_subset _ _), hx, fun t ht => ?_⟩
    simp [ht]
  conv_lhs => rw [hU]
  refine chi_iUnion_finset _ (fun U hU => hX U (Finset.mem_powerset.1 hU)) ?_
  intro U hU U' hU' hne
  refine disjoint_left.2 fun x hx hx' => hne (Finset.ext fun t => ?_)
  rw [Finset.mem_coe, Finset.mem_powerset] at hU hU'
  exact ⟨fun ht => (hx'.2 t (hU ht)).1 ((hx.2 t (hU ht)).2 ht),
    fun ht => (hx.2 t (hU' ht)).1 ((hx'.2 t (hU' ht)).2 ht)⟩

omit [Fintype τ] in
/-- The parts by the patterns of equations in real coordinates are constructible. -/
theorem isConstructible_patternSet {T U : Finset (MvPolynomial τ ℂ)} (hU : U ⊆ T) :
    IsConstructible (patternSet (fun x (j : τ) => (x j : ℂ)) T U) := by
  classical
  rw [patternSet_eq_diff _ hU]
  refine (isAlgebraic_setOf_eval_eq_zero U).isConstructible.diff ?_
  have := (isAlgebraic_setOf_eval_eq_zero {∏ t ∈ T \ U, t}).isConstructible
  simpa using this

end SkeinStructure.Constructible

end
