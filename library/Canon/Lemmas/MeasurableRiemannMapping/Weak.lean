/-
Weak Wirtinger derivatives of functions on the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weak Wirtinger derivatives

A function `f` on the plane has the locally square integrable functions `p` and `q` as weak
derivatives `∂f` and `∂̄f` if integration by parts against test functions holds.

## Main definitions

* `MeasurableRiemann.HasWeakWirtinger f p q`: the pair `(p, q)` is the weak gradient of `f`.
-/

open Complex MeasureTheory Set
open scoped ContDiff

namespace MeasurableRiemann

open StableMappingClass.Moduli

/-- The functions `p` and `q` are square integrable on compact sets and are the weak derivatives
`∂f` and `∂̄f` of the function `f` on the plane.  Continuity or local integrability of `f` is asked
separately. -/
structure HasWeakWirtinger (f p q : ℂ → ℂ) : Prop where
  memLp_left : ∀ K : Set ℂ, IsCompact K → MemLp p 2 (volume.restrict K)
  memLp_right : ∀ K : Set ℂ, IsCompact K → MemLp q 2 (volume.restrict K)
  integral_left : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ z, f z * wirtinger φ z = -∫ z, p z * φ z
  integral_right : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ z, f z * wirtingerBar φ z = -∫ z, q z * φ z

variable {f p q p' q' : ℂ → ℂ}

/-- Weak derivatives may be changed on a null set. -/
theorem HasWeakWirtinger.congr (h : HasWeakWirtinger f p q) (hp : p =ᵐ[volume] p')
    (hq : q =ᵐ[volume] q') : HasWeakWirtinger f p' q' where
  memLp_left K hK := (h.memLp_left K hK).ae_eq (ae_restrict_of_ae hp)
  memLp_right K hK := (h.memLp_right K hK).ae_eq (ae_restrict_of_ae hq)
  integral_left φ hφ hc := by
    rw [h.integral_left φ hφ hc, neg_inj]
    exact integral_congr_ae (hp.mono fun z hz => by simp only [hz])
  integral_right φ hφ hc := by
    rw [h.integral_right φ hφ hc, neg_inj]
    exact integral_congr_ae (hq.mono fun z hz => by simp only [hz])

end MeasurableRiemann
