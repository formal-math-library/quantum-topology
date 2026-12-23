import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Changing the heights over a projection

A link in general position keeps its shadow when the height along each component is replaced by
another periodic function that separates the two branches at every double point. Periodic bumps
change the height at one visit of a crossing and at no other.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A smooth function of period one that is `1` at `s` and `0` at finitely many other points of
the circle. -/
theorem exists_periodic_bump {F : Set ℝ} (hF : F.Finite) {s : ℝ}
    (hs : ∀ r ∈ F, ¬∃ k : ℤ, r = s + k) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Function.Periodic β 1 ∧ β s = 1 ∧ ∀ r ∈ F, β r = 0 := by
  have hlt : ∀ r ∈ F, Real.cos (2 * Real.pi * (r - s)) < 1 := by
    intro r hr
    refine (Real.cos_le_one _).lt_of_ne fun h => ?_
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
    exact hs r hr ⟨k, by
      have hp : (2 * Real.pi) ≠ 0 := by positivity
      have : (k : ℝ) = r - s := mul_left_cancel₀ hp (by linarith)
      linarith⟩
  obtain ⟨a, ha, hle⟩ : ∃ a < (1 : ℝ), ∀ r ∈ F, Real.cos (2 * Real.pi * (r - s)) ≤ a := by
    classical
    refine ⟨(insert (0 : ℝ) (hF.toFinset.image fun r => Real.cos (2 * Real.pi * (r - s)))).max'
      (Finset.insert_nonempty _ _), ?_, fun r hr => Finset.le_max' _ _ ?_⟩
    · rw [Finset.max'_lt_iff]
      simp only [Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset]
      rintro _ (rfl | ⟨r, hr, rfl⟩)
      · exact one_pos
      · exact hlt r hr
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hF.mem_toFinset.2 hr))
  refine ⟨fun r => Real.smoothTransition ((Real.cos (2 * Real.pi * (r - s)) - a) / (1 - a)),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun r => ?_, ?_, fun r hr => ?_⟩
  · simp only [show 2 * Real.pi * (r + 1 - s) = 2 * Real.pi * (r - s) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · simp only [sub_self, mul_zero, Real.cos_zero, div_self (sub_ne_zero.2 ha.ne'),
      Real.smoothTransition.one]
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hle r hr]) (by linarith))

namespace Link

variable (L : Link)

/-- Heights separate the double points when the two branches over each of them get different
values. -/
def SeparatesDoublePoints (f : Fin L.numComponents → ℝ → ℝ) : Prop :=
  ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 →
    L.shadow p.1 p.2 = L.shadow q.1 q.2 → f p.1 p.2 = f q.1 q.2 → p = q

/-- The link with the same shadow and the heights `f`. -/
def withHeight (hg : L.IsGeneric) (f : Fin L.numComponents → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : ∀ i, Function.Periodic (f i) 1)
    (hsep : L.SeparatesDoublePoints f) : Link where
  numComponents := L.numComponents
  curve i t := !₂[L.curve i t 0, L.curve i t 1, f i t]
  smooth i := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp
    · exact contDiff_euclidean.1 (L.smooth i) 0
    · exact contDiff_euclidean.1 (L.smooth i) 1
    · exact hf i
  periodic i t := by simp [L.periodic i t, hp i t]
  deriv_ne_zero i t := by
    have hd : ∀ j : Fin 3, HasDerivAt (fun u => L.curve i u j) (deriv (L.curve i) t j) t :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
        ((L.smooth i).differentiable (by simp) t).hasDerivAt
    intro h0
    have hdiff : DifferentiableAt ℝ (fun u => !₂[L.curve i u 0, L.curve i u 1, f i u]) t := by
      refine differentiableAt_euclidean.2 fun j => ?_
      fin_cases j <;> simp
      · exact (hd 0).differentiableAt
      · exact (hd 1).differentiableAt
      · exact (hf i).differentiable (by simp) t
    have hcoord := fun j : Fin 3 =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    refine hg.immersed i t (((hd 0).prodMk (hd 1)).deriv.trans ?_)
    refine Prod.ext ?_ ?_
    · have := (hcoord 0).unique (by simpa [Function.comp_def] using hd 0)
      rw [h0] at this
      simpa using this.symm
    · have := (hcoord 1).unique (by simpa [Function.comp_def] using hd 1)
      rw [h0] at this
      simpa using this.symm
  eq_imp i j s t h := by
    have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have e₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have e₃ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp at e₁ e₂ e₃
    have hs : ∀ i t, f i (Int.fract t) = f i t := fun i t => by
      rw [Int.fract]; simpa using (hp i).sub_int_mul_eq (x := t) ⌊t⌋
    have hc : ∀ i t, L.shadow i (Int.fract t) = L.shadow i t := fun i t => by
      rw [← L.shadow_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
    have := hsep (i, Int.fract s) (j, Int.fract t) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      (by simp only [hc]; exact Prod.ext e₁ e₂) (by simp only [hs]; exact e₃)
    simp only [Prod.mk.injEq, Int.fract_eq_fract] at this
    obtain ⟨hij, k, hk⟩ := this
    exact ⟨hij, -k, by push_cast; linarith⟩

variable {L} {hg : L.IsGeneric} {f : Fin L.numComponents → ℝ → ℝ}
  {hf : ∀ i, ContDiff ℝ ∞ (f i)} {hp : ∀ i, Function.Periodic (f i) 1}
  {hsep : L.SeparatesDoublePoints f}

/-- The new link has the given heights. -/
lemma withHeight_apply_two (i : Fin L.numComponents) (t : ℝ) :
    (L.withHeight hg f hf hp hsep).curve i t 2 = f i t := by
  simp [withHeight]

/-- Changing the heights keeps the shadow. -/
lemma shadow_withHeight : (L.withHeight hg f hf hp hsep).shadow = L.shadow := by
  funext i t
  simp [shadow, withHeight]

/-- Changing the heights keeps general position. -/
lemma isGeneric_withHeight : (L.withHeight hg f hf hp hsep).IsGeneric := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [shadow_withHeight]
  · exact hg.immersed
  · exact hg.double
  · exact hg.transverse

/-- Changing the heights keeps the double points. -/
lemma isDoublePoint_withHeight (p : Fin L.numComponents × ℝ) :
    (L.withHeight hg f hf hp hsep).IsDoublePoint p ↔ L.IsDoublePoint p := by
  simp only [IsDoublePoint, shadow_withHeight]
  exact Iff.rfl

end Link

end Canon
