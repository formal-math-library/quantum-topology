/-
Double points of curves on the line and of maps of the circle, through derivatives.
-/
import Canon.Geometry.Manifold.DoublePoint
import Canon.Lemmas.Manifold.CircleTangent
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Double points of curves

`Manifold.IsDoublePoint` is stated with the differential of a map of manifolds.  For a curve on
the real line, and for a map of the circle read through `t ↦ exp (i t)`, it becomes a statement
on the derivative of a function of one real variable.

## Main results

* `Manifold.isDoublePoint_real_iff`: `p` is a double point of `γ : ℝ → F` exactly when it has
  exactly two preimages `s ≠ t` and `deriv γ s`, `deriv γ t` are linearly independent.
* `Manifold.isDoublePoint_circle_iff`: the same for a differentiable map `f` of the circle and
  the curve `t ↦ f (exp (i t))`.
* `Manifold.IsDoublePoint.circle_pair`: at a double point of `f`, any two parameters with
  different images on the circle that are sent to it give the two preimages and linearly
  independent derivatives.
* `Manifold.forall_isDoublePoint_circle_iff`: every point with more than one preimage under `f`
  is a double point exactly when any two parameters with the same image and different points
  on the circle have linearly independent derivatives and are the only parameters, modulo
  `2π`, with that image.
* `Manifold.forall_mfderiv_circle_ne_zero_iff`: the differential of `f` vanishes nowhere
  exactly when the derivative of `t ↦ f (exp (i t))` vanishes nowhere.
* `Manifold.isDoublePoint_circleDescent_iff` and the lemmas around it: the same statements for
  the map `Manifold.circleDescent γ` of the circle given by a smooth periodic curve `γ`.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Double points of a curve on the line.**  A point `p` is a double point of a curve
`γ : ℝ → F` exactly when its preimage consists of two parameters `s ≠ t` and the derivatives of
`γ` at `s` and at `t` are linearly independent. -/
theorem isDoublePoint_real_iff (γ : ℝ → F) (p : F) :
    IsDoublePoint 𝓘(ℝ, ℝ) γ p ↔
      ∃ s t : ℝ, s ≠ t ∧ γ ⁻¹' {p} = {s, t} ∧ LinearIndependent ℝ ![deriv γ s, deriv γ t] := by
  constructor
  · rintro ⟨s, t, hst, hpre, v₁, v₂, h⟩
    refine ⟨s, t, hst, hpre, ?_⟩
    have key : ∀ a b : ℝ,
        LinearIndependent ℝ ![mvfderiv 𝓘(ℝ, ℝ) γ s a, mvfderiv 𝓘(ℝ, ℝ) γ t b] →
          LinearIndependent ℝ ![deriv γ s, deriv γ t] := by
      intro a b h
      rw [mvfderiv_real_apply, mvfderiv_real_apply] at h
      have hne := ne_zero_of_linearIndependent_pair h
      have ha : a ≠ 0 := fun h0 => hne.1 (by rw [h0, zero_smul])
      have hb : b ≠ 0 := fun h0 => hne.2 (by rw [h0, zero_smul])
      exact (linearIndependent_pair_smul_iff ha hb).1 h
    exact key v₁ v₂ h
  · rintro ⟨s, t, hst, hpre, h⟩
    refine ⟨s, t, hst, hpre, (1 : ℝ), (1 : ℝ), ?_⟩
    have h1 : mvfderiv 𝓘(ℝ, ℝ) γ s (1 : ℝ) = deriv γ s := by
      rw [mvfderiv_real_apply, one_smul]
    have h2 : mvfderiv 𝓘(ℝ, ℝ) γ t (1 : ℝ) = deriv γ t := by
      rw [mvfderiv_real_apply, one_smul]
    rw [h1, h2]
    exact h

/-- For a map `f` of the circle and parameters `s`, `t` of two points `z`, `w` of the circle,
there are tangent vectors at `z` and at `w` with linearly independent images exactly when the
derivatives of `t ↦ f (exp (i t))` at `s` and `t` are linearly independent. -/
theorem exists_linearIndependent_mvfderiv_iff_of_circleExp_eq {f : Circle → F}
    (hf : MDifferentiable (𝓡 1) 𝓘(ℝ, F) f) {z w : Circle} {s t : ℝ} (hs : Circle.exp s = z)
    (ht : Circle.exp t = w) :
    (∃ (v₁ : TangentSpace (𝓡 1) z) (v₂ : TangentSpace (𝓡 1) w),
        LinearIndependent ℝ ![mvfderiv (𝓡 1) f z v₁, mvfderiv (𝓡 1) f w v₂]) ↔
      LinearIndependent ℝ ![deriv (f ∘ Circle.exp) s, deriv (f ∘ Circle.exp) t] := by
  subst hs
  subst ht
  exact exists_linearIndependent_mvfderiv_circle_iff (hf _) (hf _)

/-- **Double points of a map of the circle.**  A point `p` is a double point of a differentiable
map `f` of the circle exactly when its preimage consists of two different points `exp (i s)`
and `exp (i t)` of the circle and the derivatives of the curve `t ↦ f (exp (i t))` at `s` and
at `t` are linearly independent. -/
theorem isDoublePoint_circle_iff {f : Circle → F} (hf : MDifferentiable (𝓡 1) 𝓘(ℝ, F) f)
    (p : F) :
    IsDoublePoint (𝓡 1) f p ↔
      ∃ s t : ℝ, Circle.exp s ≠ Circle.exp t ∧ f ⁻¹' {p} = {Circle.exp s, Circle.exp t} ∧
        LinearIndependent ℝ ![deriv (f ∘ Circle.exp) s, deriv (f ∘ Circle.exp) t] := by
  constructor
  · rintro ⟨z, w, hzw, hpre, h⟩
    refine ⟨Complex.arg z, Complex.arg w, ?_, ?_, ?_⟩
    · rwa [Circle.exp_arg, Circle.exp_arg]
    · rwa [Circle.exp_arg, Circle.exp_arg]
    · exact (exists_linearIndependent_mvfderiv_iff_of_circleExp_eq hf (Circle.exp_arg z)
        (Circle.exp_arg w)).1 h
  · rintro ⟨s, t, hst, hpre, h⟩
    exact ⟨Circle.exp s, Circle.exp t, hst, hpre,
      (exists_linearIndependent_mvfderiv_iff_of_circleExp_eq hf rfl rfl).2 h⟩

/-- At a double point `p` of a differentiable map `f` of the circle, any two parameters `s`, `t`
with different images on the circle that are sent to `p` give the two preimages of `p`, and the
derivatives of `t ↦ f (exp (i t))` at `s` and `t` are linearly independent. -/
theorem IsDoublePoint.circle_pair {f : Circle → F} (hf : MDifferentiable (𝓡 1) 𝓘(ℝ, F) f)
    {p : F} (h : IsDoublePoint (𝓡 1) f p) {s t : ℝ} (hst : Circle.exp s ≠ Circle.exp t)
    (hs : f (Circle.exp s) = p) (ht : f (Circle.exp t) = p) :
    f ⁻¹' {p} = {Circle.exp s, Circle.exp t} ∧
      LinearIndependent ℝ ![deriv (f ∘ Circle.exp) s, deriv (f ∘ Circle.exp) t] := by
  obtain ⟨z, w, hzw, hpre, hli⟩ := h
  have hs' : Circle.exp s ∈ ({z, w} : Set Circle) := by rw [← hpre]; exact hs
  have ht' : Circle.exp t ∈ ({z, w} : Set Circle) := by rw [← hpre]; exact ht
  rcases hs' with hs' | hs' <;> rcases ht' with ht' | ht'
  · exact absurd (hs'.trans ht'.symm) hst
  · have ht'' : Circle.exp t = w := ht'
    have hs'' : Circle.exp s = z := hs'
    refine ⟨by rw [hpre, hs'', ht''], ?_⟩
    exact (exists_linearIndependent_mvfderiv_iff_of_circleExp_eq hf hs'' ht'').1 hli
  · have ht'' : Circle.exp t = z := ht'
    have hs'' : Circle.exp s = w := hs'
    refine ⟨by rw [hpre, hs'', ht'', Set.pair_comm], ?_⟩
    have h1 := (exists_linearIndependent_mvfderiv_iff_of_circleExp_eq hf ht'' hs'').1 hli
    rw [LinearIndependent.pair_iff] at h1 ⊢
    intro a b hab
    have h2 := h1 b a (by rw [add_comm]; exact hab)
    exact ⟨h2.2, h2.1⟩
  · have ht'' : Circle.exp t = w := ht'
    have hs'' : Circle.exp s = w := hs'
    exact absurd (hs''.trans ht''.symm) hst

/-! ### Points of the circle and parameters -/

/-- Two parameters give the same point of the circle exactly when they differ by a multiple of
`2π`. -/
theorem circleExp_eq_iff_sub (s t : ℝ) :
    Circle.exp s = Circle.exp t ↔ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  rw [Circle.exp_eq_exp]
  constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨m, by linarith⟩

/-- A map of the circle is injective exactly when two parameters with the same image always
differ by a multiple of `2π`. -/
theorem injective_circle_iff {X : Type*} (f : Circle → X) :
    Function.Injective f ↔
      ∀ s t : ℝ, (f ∘ Circle.exp) s = (f ∘ Circle.exp) t →
        ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  constructor
  · intro h s t hst
    exact (circleExp_eq_iff_sub s t).1 (h hst)
  · intro h z w hzw
    have h1 : (f ∘ Circle.exp) (Complex.arg z) = (f ∘ Circle.exp) (Complex.arg w) := by
      change f (Circle.exp (Complex.arg z)) = f (Circle.exp (Complex.arg w))
      rw [Circle.exp_arg, Circle.exp_arg]; exact hzw
    rw [← Circle.exp_arg z, ← Circle.exp_arg w]
    exact (circleExp_eq_iff_sub _ _).2 (h _ _ h1)

/-- The differential of a differentiable map `f` of the circle vanishes nowhere exactly when
the derivative of the curve `t ↦ f (exp (i t))` vanishes nowhere. -/
theorem forall_mfderiv_circle_ne_zero_iff {f : Circle → F}
    (hf : MDifferentiable (𝓡 1) 𝓘(ℝ, F) f) :
    (∀ z, mfderiv (𝓡 1) 𝓘(ℝ, F) f z ≠ 0) ↔ ∀ t, deriv (f ∘ Circle.exp) t ≠ 0 := by
  constructor
  · intro h t
    exact (mfderiv_circle_ne_zero_iff (hf _)).1 (h _)
  · intro h z
    have h1 := (mfderiv_circle_ne_zero_iff (hf (Circle.exp (Complex.arg z)))).2 (h _)
    rwa [Circle.exp_arg] at h1

/-- **Maps of the circle whose multiple points are double points.**  For a differentiable map
`f` of the circle with curve `γ t = f (exp (i t))`: every point with more than one preimage
under `f` is a double point of `f` exactly when, whenever `γ s = γ t` for parameters that do
not differ by a multiple of `2π`, the derivatives of `γ` at `s` and `t` are linearly
independent and every parameter with the same image differs from `s` or from `t` by a multiple
of `2π`. -/
theorem forall_isDoublePoint_circle_iff {f : Circle → F}
    (hf : MDifferentiable (𝓡 1) 𝓘(ℝ, F) f) :
    (∀ p, (∃ z w, z ≠ w ∧ f z = p ∧ f w = p) → IsDoublePoint (𝓡 1) f p) ↔
      ∀ s t : ℝ, (f ∘ Circle.exp) s = (f ∘ Circle.exp) t →
        (¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) →
        LinearIndependent ℝ ![deriv (f ∘ Circle.exp) s, deriv (f ∘ Circle.exp) t] ∧
          ∀ r : ℝ, (f ∘ Circle.exp) r = (f ∘ Circle.exp) s →
            (∃ m : ℤ, r - s = m * (2 * Real.pi)) ∨ ∃ m : ℤ, r - t = m * (2 * Real.pi) := by
  constructor
  · intro hdp s t hst hne
    have hne' : Circle.exp s ≠ Circle.exp t := fun h => hne ((circleExp_eq_iff_sub s t).1 h)
    have h1 := hdp (f (Circle.exp s)) ⟨Circle.exp s, Circle.exp t, hne', rfl, hst.symm⟩
    obtain ⟨hpre, hli⟩ := h1.circle_pair hf hne' rfl hst.symm
    refine ⟨hli, fun r hr => ?_⟩
    have hr' : Circle.exp r ∈ ({Circle.exp s, Circle.exp t} : Set Circle) := by
      rw [← hpre]; exact hr
    rcases hr' with hr' | hr'
    · exact Or.inl ((circleExp_eq_iff_sub r s).1 hr')
    · exact Or.inr ((circleExp_eq_iff_sub r t).1 hr')
  · rintro hdp p ⟨z, w, hzw, hz, hw⟩
    have hz' : f (Circle.exp (Complex.arg z)) = p := by rw [Circle.exp_arg]; exact hz
    have hw' : f (Circle.exp (Complex.arg w)) = p := by rw [Circle.exp_arg]; exact hw
    have hne : ¬ ∃ m : ℤ, Complex.arg z - Complex.arg w = m * (2 * Real.pi) := by
      intro h
      apply hzw
      rw [← Circle.exp_arg z, ← Circle.exp_arg w]
      exact (circleExp_eq_iff_sub _ _).2 h
    obtain ⟨hli, hall⟩ := hdp (Complex.arg z) (Complex.arg w) (hz'.trans hw'.symm) hne
    refine (isDoublePoint_circle_iff hf p).2 ⟨Complex.arg z, Complex.arg w, ?_, ?_, hli⟩
    · rwa [Circle.exp_arg, Circle.exp_arg]
    · rw [Circle.exp_arg, Circle.exp_arg]
      ext u
      constructor
      · intro hu
        have hu' : (f ∘ Circle.exp) (Complex.arg u) = (f ∘ Circle.exp) (Complex.arg z) := by
          change f (Circle.exp (Complex.arg u)) = f (Circle.exp (Complex.arg z))
          rw [Circle.exp_arg, hz']; exact hu
        rcases hall (Complex.arg u) hu' with h1 | h1
        · left
          rw [← Circle.exp_arg u, ← Circle.exp_arg z]
          exact (circleExp_eq_iff_sub _ _).2 h1
        · right
          rw [Set.mem_singleton_iff, ← Circle.exp_arg u, ← Circle.exp_arg w]
          exact (circleExp_eq_iff_sub _ _).2 h1
      · rintro (rfl | rfl)
        · exact hz
        · exact hw

/-! ### Maps of the circle given by periodic curves -/

/-- The map of the circle given by a periodic curve `γ`, read along `t ↦ exp (i t)`, is `γ`. -/
theorem circleDescent_comp_circleExp {X : Type*} {γ : ℝ → X}
    (hper : Function.Periodic γ (2 * Real.pi)) : circleDescent γ ∘ Circle.exp = γ :=
  funext (circleDescent_exp hper)

/-- The map of the circle given by a periodic curve `γ` is injective exactly when two
parameters with the same image under `γ` always differ by a multiple of `2π`. -/
theorem injective_circleDescent_iff {X : Type*} {γ : ℝ → X}
    (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Injective (circleDescent γ) ↔
      ∀ s t : ℝ, γ s = γ t → ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  rw [injective_circle_iff, circleDescent_comp_circleExp hper]

section Descent

variable {γ : ℝ → F}

/-- The map of the circle given by a smooth periodic curve in a normed space is smooth. -/
theorem contMDiff_circleDescent_of_contDiff (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ (circleDescent γ) :=
  contMDiff_circleDescent hγ.contMDiff hper

/-- The map of the circle given by a smooth periodic curve in a normed space is
differentiable. -/
theorem mdifferentiable_circleDescent (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    MDifferentiable (𝓡 1) 𝓘(ℝ, F) (circleDescent γ) :=
  (contMDiff_circleDescent_of_contDiff hγ hper).mdifferentiable (by simp)

/-- The differential of the map of the circle given by a smooth periodic curve `γ` vanishes
nowhere exactly when the derivative of `γ` vanishes nowhere. -/
theorem forall_mfderiv_circleDescent_ne_zero_iff (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    (∀ z, mfderiv (𝓡 1) 𝓘(ℝ, F) (circleDescent γ) z ≠ 0) ↔ ∀ t, deriv γ t ≠ 0 := by
  rw [forall_mfderiv_circle_ne_zero_iff (mdifferentiable_circleDescent hγ hper),
    circleDescent_comp_circleExp hper]

/-- Every point with more than one preimage under the map of the circle given by a smooth
periodic curve `γ` is a double point of it exactly when, whenever `γ s = γ t` for parameters
that do not differ by a multiple of `2π`, the derivatives of `γ` at `s` and `t` are linearly
independent and every parameter with the same image differs from `s` or from `t` by a multiple
of `2π`. -/
theorem forall_isDoublePoint_circleDescent_iff (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    (∀ p, (∃ z w, z ≠ w ∧ circleDescent γ z = p ∧ circleDescent γ w = p) →
        IsDoublePoint (𝓡 1) (circleDescent γ) p) ↔
      ∀ s t : ℝ, γ s = γ t → (¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) →
        LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
          ∀ r : ℝ, γ r = γ s →
            (∃ m : ℤ, r - s = m * (2 * Real.pi)) ∨ ∃ m : ℤ, r - t = m * (2 * Real.pi) := by
  rw [forall_isDoublePoint_circle_iff (mdifferentiable_circleDescent hγ hper),
    circleDescent_comp_circleExp hper]

/-- **Double points of a closed curve.**  A point `p` is a double point of the map of the
circle given by a smooth periodic curve `γ` exactly when there are parameters `s`, `t`, not
differing by a multiple of `2π`, that are sent to `p`, such that every parameter sent to `p`
differs from `s` or from `t` by a multiple of `2π`, and the derivatives of `γ` at `s` and `t`
are linearly independent. -/
theorem isDoublePoint_circleDescent_iff (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (p : F) :
    IsDoublePoint (𝓡 1) (circleDescent γ) p ↔
      ∃ s t : ℝ, (¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∧ γ s = p ∧ γ t = p ∧
        (∀ r : ℝ, γ r = p →
          (∃ m : ℤ, r - s = m * (2 * Real.pi)) ∨ ∃ m : ℤ, r - t = m * (2 * Real.pi)) ∧
        LinearIndependent ℝ ![deriv γ s, deriv γ t] := by
  rw [isDoublePoint_circle_iff (mdifferentiable_circleDescent hγ hper),
    circleDescent_comp_circleExp hper]
  constructor
  · rintro ⟨s, t, hst, hpre, hli⟩
    have hs : circleDescent γ (Circle.exp s) = p := by
      have : Circle.exp s ∈ circleDescent γ ⁻¹' {p} := by rw [hpre]; exact Or.inl rfl
      exact this
    have ht : circleDescent γ (Circle.exp t) = p := by
      have : Circle.exp t ∈ circleDescent γ ⁻¹' {p} := by rw [hpre]; exact Or.inr rfl
      exact this
    rw [circleDescent_exp hper] at hs ht
    refine ⟨s, t, fun h => hst ((circleExp_eq_iff_sub s t).2 h), hs, ht, fun r hr => ?_, hli⟩
    have hr' : Circle.exp r ∈ ({Circle.exp s, Circle.exp t} : Set Circle) := by
      rw [← hpre]
      change circleDescent γ (Circle.exp r) = p
      rw [circleDescent_exp hper]; exact hr
    rcases hr' with hr' | hr'
    · exact Or.inl ((circleExp_eq_iff_sub r s).1 hr')
    · exact Or.inr ((circleExp_eq_iff_sub r t).1 hr')
  · rintro ⟨s, t, hst, hs, ht, hall, hli⟩
    refine ⟨s, t, fun h => hst ((circleExp_eq_iff_sub s t).1 h), ?_, hli⟩
    ext u
    constructor
    · intro hu
      have hu' : γ (Complex.arg u) = p := hu
      rcases hall _ hu' with h1 | h1
      · left
        rw [← Circle.exp_arg u]
        exact (circleExp_eq_iff_sub _ _).2 h1
      · right
        rw [Set.mem_singleton_iff, ← Circle.exp_arg u]
        exact (circleExp_eq_iff_sub _ _).2 h1
    · rintro (rfl | rfl)
      · change circleDescent γ (Circle.exp s) = p
        rw [circleDescent_exp hper]; exact hs
      · change circleDescent γ (Circle.exp t) = p
        rw [circleDescent_exp hper]; exact ht

end Descent

end Manifold
