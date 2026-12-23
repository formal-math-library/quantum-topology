/-
General position of a knot and its band for a height.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandMap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandLift
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Algebra.Order.Round

/-!
# General position

A knot and a band avoid the critical set of a height when the knot misses it and the band meets it
only inside, transversely to given curves and off given points.  They are in general position when
moreover the height is Morse on both, has no critical point on the edges of the band, and takes at
the critical points off its critical set distinct values which are no critical values of it.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsTransverseMeeting`
* `Manifold3.SeifertIsotopy.Thin.AvoidsCritical`
* `Manifold3.SeifertIsotopy.Thin.IsGeneralPosition`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsBandMap.comp_diffeomorph`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The band at `z` and the curve at `t` together span space. -/
def IsTransverseMeeting (c : ℝ → M) (a : ℝ × ℝ → M) (z : ℝ × ℝ) (t : ℝ) : Prop :=
  Surjective fun u : (ℝ × ℝ) × ℝ => planeDeriv a z u.1 - u.2 • curveVelocity c t

/-- The knot misses the critical set of the height, and the band meets it inside alone, off the
points of `P` and transversely to one of the curves `c`. -/
structure AvoidsCritical {ι : Type*} (h : M → ℝ) (c : ι → ℝ → M) (P : Finset M) (γ : ℝ → M)
    (a : ℝ × ℝ → M) : Prop where
  knot_regular : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0
  band_crossing : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) = 0 →
    |z.1| < 1 ∧ a z ∉ P ∧ ∃ i, ∃ t, c i t = a z ∧ IsTransverseMeeting (c i) a z t

/-- The height is Morse on knot and band, regular on the edges, and separates the critical points
off its critical set from each other and from its critical values. -/
structure IsGeneralPosition (h : M → ℝ) (γ : ℝ → M) (a : ℝ × ℝ → M) : Prop where
  knot_regular : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0
  knot_morse : ∀ s, deriv (h ∘ γ) s = 0 → deriv (deriv (h ∘ γ)) s ≠ 0
  band_morse : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → fderiv ℝ (h ∘ a) z = 0 →
    |z.1| < 1 ∧ ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ (h ∘ a)) z u v ≠ 0
  knot_value : ∀ s, deriv (h ∘ γ) s = 0 →
    h (γ s) ∉ h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0}
  band_value : ∀ z : ℝ × ℝ, |z.1| < 1 → fderiv ℝ (h ∘ a) z = 0 →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0 → h (a z) ∉ h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0}
  knot_separated : ∀ s r, deriv (h ∘ γ) s = 0 → deriv (h ∘ γ) r = 0 → h (γ s) = h (γ r) →
    ∃ k : ℤ, r = s + k
  band_separated : ∀ z w : ℝ × ℝ, |z.1| < 1 → |w.1| < 1 → fderiv ℝ (h ∘ a) z = 0 →
    fderiv ℝ (h ∘ a) w = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0 →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a w) ≠ 0 → h (a z) = h (a w) → ∃ k : ℤ, w = z + (0, (k : ℝ))
  knot_band_separated : ∀ s, ∀ z : ℝ × ℝ, deriv (h ∘ γ) s = 0 → |z.1| < 1 →
    fderiv ℝ (h ∘ a) z = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0 → h (γ s) ≠ h (a z)

/-- Every point of the strip has a translate in one period. -/
theorem exists_translate_mem (z : ℝ × ℝ) :
    ∃ k : ℤ, ((z.1, z.2 - (k : ℝ)) : ℝ × ℝ) + (0, (k : ℝ)) = z ∧ z.2 - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨⌊z.2⌋, Prod.ext (by simp) (by simp), by
    constructor <;> linarith [Int.floor_le z.2, Int.lt_floor_add_one z.2]⟩

/-- A map of period one has at each point its value at the fractional part. -/
theorem apply_fract_of_periodic {X : Type*} {g : ℝ → X} (hg : Periodic g 1) (s : ℝ) :
    g (Int.fract s) = g s := by
  have h := hg.sub_int_mul_eq ⌊s⌋ (x := s)
  rwa [mul_one] at h

/-- The differential of a periodic map is periodic. -/
theorem mfderiv_add_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M}
    {p : E} (hf : Periodic f p) {z : E} (hd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f (z + p)) :
    (mfderiv 𝓘(ℝ, E) (𝓡 3) f z : E →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, E) (𝓡 3) f (z + p) := by
  have ht : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w => w + p) z (ContinuousLinearMap.id ℝ E) :=
    ((hasFDerivAt_id z).add_const p).hasMFDerivAt
  have h := hd.hasMFDerivAt.comp z ht
  rw [show f ∘ (fun w => w + p) = f from funext hf] at h
  exact h.mfderiv.trans (ContinuousLinearMap.comp_id _)

/-- The differential of the height along a periodic map is periodic. -/
theorem fderiv_add_period {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} (hf : Periodic f p) :
    Periodic (fderiv ℝ f) p := fun z => by
  have h : fderiv ℝ (fun w => f (w + p)) z = fderiv ℝ f (z + p) := fderiv_comp_add_right p
  rw [show (fun w => f (w + p)) = f from funext hf] at h
  exact h.symm

/-- A diffeomorphism carries bands to bands. -/
theorem IsBandMap.comp_diffeomorph {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} (B : IsBandMap γ α a)
    (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : IsBandMap (f ∘ γ) α (f ∘ a) := by
  set L : M → EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun x => f.mfderivToContinuousLinearEquiv (by simp) x
  have hv : ∀ s, curveVelocity (f ∘ γ) s = L (γ s) (curveVelocity γ s) := fun s =>
    congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1)
      (mfderiv_comp s (f.contMDiff.mdifferentiableAt (by simp))
        (B.knot_smooth.mdifferentiableAt (by simp)))
  have hd : ∀ z, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (f ∘ a) z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun u => L (a z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a z u) := fun z =>
    funext fun u => congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A u)
      (mfderiv_comp z (f.contMDiff.mdifferentiableAt (by simp))
        (B.smooth.mdifferentiableAt (by simp)))
  have hin : ∀ z, inwardDirection (f ∘ a) z = L (a z) (inwardDirection a z) := fun z =>
    congrFun (hd z) _
  refine ⟨B.two_le, f.contMDiff.comp B.knot_smooth, fun s => congrArg f (B.knot_period s),
    fun s r h => B.knot_injective s r (f.injective h), fun s h => ?_,
    f.contMDiff.comp B.smooth, fun z => congrArg f (B.period z),
    fun θ => congrArg f (B.left_edge θ), ?_,
    fun z w hz hw h => B.interior_injective z w hz hw (f.injective h), fun z hz h => ?_,
    fun z hz => ?_, fun s φ hφ h0 => ?_, fun z w hz hw h hne s hs c d hc heq => ?_⟩
  · rw [hv] at h
    exact B.knot_immersed s ((L _).map_eq_zero_iff.1 h)
  · obtain ⟨c, hc⟩ := B.right_edge
    exact ⟨c, fun θ => congrArg f (hc θ)⟩
  · obtain ⟨s, hs⟩ := h
    exact B.interior_off z hz ⟨s, f.injective hs⟩
  · rw [hd]
    exact (L (a z)).injective.comp (B.immersed z hz)
  · obtain ⟨z, hz, hzs, hneg⟩ := B.spread s
      (φ.comp (L (γ s) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
      (fun h => hφ (ContinuousLinearMap.ext fun v => by
        obtain ⟨u, rfl⟩ := (L (γ s)).surjective v
        exact DFunLike.congr_fun h u))
      (by rw [hv] at h0; exact h0)
    refine ⟨z, hz, congrArg f hzs, ?_⟩
    rw [hin, hzs]
    exact hneg
  · refine B.distinct_sheets z w hz hw (f.injective h) hne s (f.injective hs) c d hc ?_
    have hwz : a z = a w := f.injective h
    have hsz : γ s = a z := f.injective hs
    rw [hin, hin, hv, ← hwz, hsz] at heq
    apply (L (a z)).injective
    rw [map_add, map_smul, map_smul]
    exact heq

end Manifold3.SeifertIsotopy.Thin
