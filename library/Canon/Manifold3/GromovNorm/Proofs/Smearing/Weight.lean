/-
Averages of functions of configurations of points over a quotient, made odd under a reflection.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphere
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Average
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Symmetry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.ConeLift

/-!
# Smeared weights

For a group of isometries with a fundamental domain `D` of finite measure, a bounded invariant
function of configurations of points is averaged over the isometries `g` with `g • (0, 1) ∈ D`
applied to a fixed configuration `x`, minus the same average for the mirror image of `x`.  The
average does not change when an isometry of `SL(2, ℂ)` moves `x`, so it vanishes on functions
that only depend on three of the points: three points are fixed by a reflection.  Applied to the
indicators of the values of a map into singular simplices, these are the coefficients of the
smeared chain, and the vanishing says that it is a cycle.

Route: Thurston's smearing, with the Haar measure read on finitely many simplices.

## Main results

* `Manifold3.GromovThurston.oddAverage_comp_face`: functions of three of four points average to
  zero.
* `Manifold3.GromovThurston.sum_smearWeight_mul`: averaging commutes with reading a function
  on finitely many values.
-/

noncomputable section

open MeasureTheory Measure Matrix Set
open scoped MatrixGroups

namespace Manifold3.GromovThurston

open Canon Canon.UpperHalfSpace3

attribute [local instance] borelSpecialLinear

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {D : Set UpperHalfSpace3} {k : ℕ}

/-- What is needed of a group of isometries and a fundamental domain to smear. -/
structure IsSmearDomain (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (D : Set UpperHalfSpace3) : Prop where
  countable : Countable Γ
  isFundamentalDomain : IsFundamentalDomain Γ D hyperbolicMeasure
  measurableSet : MeasurableSet D
  measure_ne_top : hyperbolicMeasure D ≠ ⊤
  lift : ∀ γ : Γ, ∃ a : SL(2, ℂ), toIsometryEquiv a = γ.1

/-- A bounded measurable function of configurations, invariant under the group. -/
structure IsConfigObservable (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (f : (Fin k → UpperHalfSpace3) → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C, ∀ v, |f v| ≤ C
  invariant : ∀ γ ∈ Γ, ∀ v, f (fun j => γ (v j)) = f v

/-- The isometries carrying the base point into a set. -/
def orbitWindow (D : Set UpperHalfSpace3) : Set SL(2, ℂ) :=
  {g | g • (default : UpperHalfSpace3) ∈ D}

/-- The average of a function of configurations over the translates of one of them. -/
def windowIntegral (D : Set UpperHalfSpace3) (f : (Fin k → UpperHalfSpace3) → ℝ)
    (x : Fin k → UpperHalfSpace3) : ℝ :=
  ∫ g in orbitWindow D, f (fun j => g • x j) ∂haar

/-- The mirror image of a configuration. -/
def mirror (x : Fin k → UpperHalfSpace3) : Fin k → UpperHalfSpace3 := fun j => conjugation (x j)

/-- The average made odd under the reflection. -/
def oddAverage (D : Set UpperHalfSpace3) (f : (Fin k → UpperHalfSpace3) → ℝ)
    (x : Fin k → UpperHalfSpace3) : ℝ :=
  windowIntegral D f x - windowIntegral D f (mirror x)

/-- A point is determined by its form. -/
theorem lorentzPoint_injective : Function.Injective lorentzPoint :=
  Function.LeftInverse.injective (g := rayPoint) fun p => by
    simpa using rayPoint_smul_lorentzPoint one_pos p

/-- Three points are moved to their mirror images by an isometry of `SL(2, ℂ)`. -/
theorem exists_smul_eq_mirror (x : Fin 3 → UpperHalfSpace3) :
    ∃ a : SL(2, ℂ), ∀ j, a • x j = mirror x j := by
  let w : Fin 4 → Fin 4 → ℝ := Fin.cons (lorentzPoint (x 0)) fun j => lorentzPoint (x j)
  have hdet : (Matrix.of w).det = 0 :=
    Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
  obtain ⟨a, ha⟩ := exists_congr_flipLast_eq
    (w := w) (Fin.cases (lorentzPoint_timelike _) fun j => lorentzPoint_timelike _) hdet
  refine ⟨a⁻¹, fun j => inv_smul_eq_iff.2 (lorentzPoint_injective ?_)⟩
  rw [mirror, lorentzPoint_smul, lorentzPoint_conjugation, ← flipLast_apply]
  exact (ha j.succ).symm

/-- The translates of a configuration depend continuously on the isometry. -/
theorem continuous_translate (x : Fin k → UpperHalfSpace3) :
    Continuous fun (g : SL(2, ℂ)) j => g • x j :=
  continuous_pi fun j => continuous_orbitMap (x j)

variable {f f' : (Fin k → UpperHalfSpace3) → ℝ}

/-- The translates of a configuration give a measurable observable. -/
theorem IsConfigObservable.measurable_translate (hf : IsConfigObservable Γ f)
    (x : Fin k → UpperHalfSpace3) : Measurable fun g : SL(2, ℂ) => f fun j => g • x j :=
  hf.measurable.comp (continuous_translate x).measurable

/-- The isometries carrying the base point into the domain have finite measure. -/
theorem IsSmearDomain.haar_orbitWindow_ne_top (hD : IsSmearDomain Γ D) :
    (haar : Measure SL(2, ℂ)) (orbitWindow D) ≠ ⊤ :=
  haar_orbit_preimage_ne_top default hD.measurableSet hD.measure_ne_top

/-- An observable is integrable over the window. -/
theorem IsConfigObservable.integrableOn (hf : IsConfigObservable Γ f) (hD : IsSmearDomain Γ D)
    (x : Fin k → UpperHalfSpace3) :
    IntegrableOn (fun g : SL(2, ℂ) => f fun j => g • x j) (orbitWindow D) haar := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact IntegrableOn.of_bound hD.haar_orbitWindow_ne_top.lt_top
    (hf.measurable_translate x).aestronglyMeasurable C
    (.of_forall fun g => by simpa using hC _)

/-- Moving the configuration by an isometry of `SL(2, ℂ)` keeps the average. -/
theorem IsConfigObservable.windowIntegral_smul (hf : IsConfigObservable Γ f)
    (hD : IsSmearDomain Γ D) (a : SL(2, ℂ)) (x : Fin k → UpperHalfSpace3) :
    windowIntegral D f (fun j => a • x j) = windowIntegral D f x := by
  have := hD.countable
  obtain ⟨C, hC⟩ := hf.bounded
  have h := setIntegral_orbit_mul_right hD.isFundamentalDomain hD.measurableSet hD.measure_ne_top
    hD.lift (hf.measurable_translate x) (fun g => hC _) (fun b hb g => by
      simp only [mul_smul]
      exact hf.invariant _ hb fun j => g • x j) a
  simp only [mul_smul] at h
  exact h

/-- A function of one face. -/
theorem IsConfigObservable.comp_face {h : (Fin k → UpperHalfSpace3) → ℝ}
    (hh : IsConfigObservable Γ h) (i : Fin (k + 1)) :
    IsConfigObservable Γ fun v => h (v ∘ i.succAbove) where
  measurable := hh.measurable.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  bounded := hh.bounded.imp fun _ hC _ => hC _
  invariant γ hγ v := hh.invariant γ hγ (v ∘ i.succAbove)

/-- A function of three of four points averages to zero. -/
theorem oddAverage_comp_face {h : (Fin 3 → UpperHalfSpace3) → ℝ} (hh : IsConfigObservable Γ h)
    (hD : IsSmearDomain Γ D) (x : Fin 4 → UpperHalfSpace3) (i : Fin 4) :
    oddAverage D (fun v => h (v ∘ i.succAbove)) x = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mirror (x ∘ i.succAbove)
  have e : windowIntegral D h (mirror (x ∘ i.succAbove)) =
      windowIntegral D h (x ∘ i.succAbove) := by
    rw [← funext ha]
    exact hh.windowIntegral_smul hD a _
  exact sub_eq_zero.2 e.symm

/-- The indicator of an invariant measurable set of configurations. -/
theorem isConfigObservable_indicator {A : Set (Fin k → UpperHalfSpace3)} (hA : MeasurableSet A)
    (hAΓ : ∀ γ ∈ Γ, ∀ v, (fun j => γ (v j)) ∈ A ↔ v ∈ A) :
    IsConfigObservable Γ (A.indicator fun _ => (1 : ℝ)) where
  measurable := measurable_const.indicator hA
  bounded := ⟨1, fun v => by by_cases h : v ∈ A <;> simp [h]⟩
  invariant γ hγ v := by
    by_cases h : v ∈ A
    · simp [h, (hAΓ γ hγ v).2 h]
    · simp [h, mt (hAΓ γ hγ v).1 h]

/-- The odd average of two observables that agree on all translates agree. -/
theorem oddAverage_congr {x : Fin k → UpperHalfSpace3}
    (h : ∀ (g : SL(2, ℂ)), ∀ v ∈ ({x, mirror x} : Set (Fin k → UpperHalfSpace3)),
      f (fun j => g • v j) = f' fun j => g • v j) :
    oddAverage D f x = oddAverage D f' x := by
  unfold oddAverage windowIntegral
  simp only [fun g => h g x (Or.inl rfl), fun g => h g (mirror x) (Or.inr rfl)]

/-- The odd average of a difference. -/
theorem IsConfigObservable.oddAverage_sub (hf : IsConfigObservable Γ f)
    (hf' : IsConfigObservable Γ f') (hD : IsSmearDomain Γ D) (x : Fin k → UpperHalfSpace3) :
    oddAverage D (fun v => f v - f' v) x = oddAverage D f x - oddAverage D f' x := by
  simp only [oddAverage, windowIntegral]
  rw [integral_sub (hf.integrableOn hD x) (hf'.integrableOn hD x),
    integral_sub (hf.integrableOn hD _) (hf'.integrableOn hD _)]
  ring

/-- The odd average is linear in observables. -/
theorem oddAverage_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {F : ι → (Fin k → UpperHalfSpace3) → ℝ} (hF : ∀ i ∈ s, IsConfigObservable Γ (F i))
    (hD : IsSmearDomain Γ D) (x : Fin k → UpperHalfSpace3) :
    oddAverage D (fun v => ∑ i ∈ s, c i * F i v) x = ∑ i ∈ s, c i * oddAverage D (F i) x := by
  simp only [oddAverage, windowIntegral]
  rw [integral_finsetSum _ fun i hi => ((hF i hi).integrableOn hD x).const_mul (c i),
    integral_finsetSum _ fun i hi => ((hF i hi).integrableOn hD _).const_mul (c i),
    ← Finset.sum_sub_distrib]
  simp only [integral_const_mul, mul_sub]

/-- The coefficient of a value of a map in the smeared chain. -/
def smearWeight {T : Type*} (D : Set UpperHalfSpace3) (φ : (Fin k → UpperHalfSpace3) → T)
    (x : Fin k → UpperHalfSpace3) (σ : T) : ℝ :=
  oddAverage D ((φ ⁻¹' {σ}).indicator fun _ => 1) x

/-- A map of configurations whose fibres are measurable and invariant. -/
structure IsConfigMap {T : Type*} (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (φ : (Fin k → UpperHalfSpace3) → T) : Prop where
  measurableSet_fibre : ∀ σ, MeasurableSet (φ ⁻¹' {σ})
  invariant : ∀ γ ∈ Γ, ∀ v, φ (fun j => γ (v j)) = φ v

variable {T : Type*} {φ : (Fin k → UpperHalfSpace3) → T}

/-- The indicator of a value is an observable. -/
theorem IsConfigMap.indicator (hφ : IsConfigMap Γ φ) (σ : T) :
    IsConfigObservable Γ ((φ ⁻¹' {σ}).indicator fun _ => (1 : ℝ)) :=
  isConfigObservable_indicator (hφ.measurableSet_fibre σ) fun γ hγ v => by
    simp [hφ.invariant γ hγ v]

/-- Reading a function on the weights of finitely many values is averaging it, when the function
vanishes on the other values taken. -/
theorem sum_smearWeight_mul (hφ : IsConfigMap Γ φ) (hD : IsSmearDomain Γ D)
    (x : Fin k → UpperHalfSpace3) (s : Finset T) (ν : T → ℝ)
    (hν : ∀ (g : SL(2, ℂ)), ∀ v ∈ ({x, mirror x} : Set (Fin k → UpperHalfSpace3)),
      φ (fun j => g • v j) ∉ s → ν (φ fun j => g • v j) = 0) :
    ∑ σ ∈ s, ν σ * smearWeight D φ x σ = oddAverage D (ν ∘ φ) x := by
  classical
  simp only [smearWeight]
  rw [← oddAverage_sum s ν (fun σ _ => hφ.indicator σ) hD x]
  refine oddAverage_congr fun g v hv => ?_
  simp only [indicator_apply, mem_preimage, mem_singleton_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (hν g v hv h).symm

/-- The weights of finitely many values are bounded by twice the measure of the window. -/
theorem sum_abs_smearWeight_le (hφ : IsConfigMap Γ φ) (hD : IsSmearDomain Γ D)
    (x : Fin k → UpperHalfSpace3) (s : Finset T) :
    ∑ σ ∈ s, |smearWeight D φ x σ| ≤ 2 * (haar : Measure SL(2, ℂ)).real (orbitWindow D) := by
  classical
  have hb : ∀ y : Fin k → UpperHalfSpace3,
      (∀ σ, 0 ≤ windowIntegral D ((φ ⁻¹' {σ}).indicator fun _ => 1) y) ∧
      ∑ σ ∈ s, windowIntegral D ((φ ⁻¹' {σ}).indicator fun _ => 1) y ≤
        (haar : Measure SL(2, ℂ)).real (orbitWindow D) := by
    intro y
    refine ⟨fun σ => integral_nonneg fun g => indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
    simp only [windowIntegral]
    rw [← integral_finsetSum _ fun σ _ => (hφ.indicator σ).integrableOn hD y]
    refine le_trans (integral_mono_ae (integrable_finsetSum _ fun σ _ =>
      (hφ.indicator σ).integrableOn hD y)
      (integrableOn_const (C := (1 : ℝ)) hD.haar_orbitWindow_ne_top)
      (.of_forall fun g => ?_)) (le_of_eq (by simp))
    simp only [indicator_apply, mem_preimage, mem_singleton_iff, Finset.sum_ite_eq]
    split_ifs <;> simp
  calc ∑ σ ∈ s, |smearWeight D φ x σ|
      ≤ ∑ σ ∈ s, (windowIntegral D ((φ ⁻¹' {σ}).indicator fun _ => 1) x +
          windowIntegral D ((φ ⁻¹' {σ}).indicator fun _ => 1) (mirror x)) :=
        Finset.sum_le_sum fun σ _ => (abs_sub _ _).trans (le_of_eq (by
          rw [abs_of_nonneg ((hb x).1 σ), abs_of_nonneg ((hb _).1 σ)]))
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, two_mul]
        exact add_le_add (hb x).2 (hb _).2

end Manifold3.GromovThurston
