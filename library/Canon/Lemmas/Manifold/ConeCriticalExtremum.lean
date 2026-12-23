/-
A point where a function on a manifold with corners is least or greatest is a critical point
in the sense of the inward tangent cone.
-/
import Canon.Geometry.Manifold.Corners.CriticalPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Extrema are critical for the inward tangent cone

Let `f` be a real function on a manifold with corners, differentiable at `p`.  If `f` is least
at `p`, its derivative is non-negative on the inward tangent cone at `p`: along a path that
starts at `p` the function cannot decrease.  Hence `p` is a critical point of `f` in the sense
of the inward tangent cone, and likewise where `f` is greatest.

* `Manifold.mfderiv_nonneg_of_forall_le`: the sign of the derivative on the cone.
* `Manifold.isConeCriticalPoint_of_forall_le`, `Manifold.isConeCriticalPoint_of_forall_ge`:
  a least or greatest point is critical.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Where `f` is least its derivative is non-negative on the inward tangent cone. -/
theorem mfderiv_nonneg_of_forall_le {f : M → ℝ} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (hmin : ∀ x, f p ≤ f x) {v : TangentSpace I p}
    (hv : v ∈ inwardTangentCone I p) : (0 : ℝ) ≤ mfderiv I 𝓘(ℝ, ℝ) f p v := by
  obtain ⟨ε, hε, γ, rfl, hsmooth, rfl⟩ := hv
  have h0ε : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 hε.le
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc 0 ε) 0 :=
    (hsmooth 0 h0ε).mdifferentiableWithinAt (by simp)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) ε) 0 :=
    (uniqueDiffOn_Icc hε 0 h0ε).uniqueMDiffWithinAt
  have hcomp := mfderiv_comp_mfderivWithin (0 : ℝ) hf hmd hu
  have hdiff : DifferentiableWithinAt ℝ (f ∘ γ) (Icc 0 ε) 0 :=
    (hf.comp_mdifferentiableWithinAt (0 : ℝ) hmd).differentiableWithinAt
  have hminOn : IsLocalMinOn (f ∘ γ) (Icc 0 ε) 0 :=
    Filter.Eventually.of_forall fun τ => hmin (γ τ)
  have hy : ε ∈ posTangentConeAt (Icc (0 : ℝ) ε) 0 :=
    mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc hε.le])
  have h := hminOn.hasFDerivWithinAt_nonneg hdiff.hasFDerivWithinAt hy
  rw [← mfderivWithin_eq_fderivWithin, hcomp] at h
  have key : ∀ L : ℝ →L[ℝ] ℝ, 0 ≤ L ε → 0 ≤ L 1 := by
    intro L hL
    have e : L ε = ε * L 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [e] at hL
    exact (mul_nonneg_iff_of_pos_left hε).1 hL
  exact key _ h

/-- A point where `f` is least is a critical point of `f` in the sense of the inward tangent
cone. -/
theorem isConeCriticalPoint_of_forall_le {f : M → ℝ} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (hmin : ∀ x, f p ≤ f x) :
    IsConeCriticalPoint I f p := by
  intro h
  obtain ⟨v, hv, hv'⟩ := h (-1)
  have h0 := mfderiv_nonneg_of_forall_le I hf hmin hv
  rw [hv'] at h0
  norm_num at h0

/-- A point where `f` is greatest is a critical point of `f` in the sense of the inward tangent
cone. -/
theorem isConeCriticalPoint_of_forall_ge {f : M → ℝ} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (hmax : ∀ x, f x ≤ f p) :
    IsConeCriticalPoint I f p := by
  intro h
  obtain ⟨v, hv, hv'⟩ := h 1
  have hneg : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => -f x) p := hf.neg
  have h0 := mfderiv_nonneg_of_forall_le I hneg (fun x => neg_le_neg (hmax x)) hv
  have e : mfderiv I 𝓘(ℝ, ℝ) (fun x => -f x) p = -mfderiv I 𝓘(ℝ, ℝ) f p := mfderiv_neg
  rw [e] at h0
  have h1 : (0 : ℝ) ≤ -(mfderiv I 𝓘(ℝ, ℝ) f p v) := h0
  rw [hv'] at h1
  have h2 : (0 : ℝ) ≤ -1 := h1
  norm_num at h2

end Manifold
