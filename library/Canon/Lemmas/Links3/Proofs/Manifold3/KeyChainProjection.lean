/-
The projection that fibres the surgeries on the key chain is not the Hopf map.
-/
import Canon.Lemmas.Manifold3.KeyChainFibration
import Canon.Published3.Seifert.HopfMap

/-!
# The projection of the key chain and the Hopf map

The projection `S³ → S²` that fibres the surgeries on the key chain forgets the argument of the
second coordinate `v` of a point `(u, v)`; the Hopf map forgets a common argument of `u` and `v`.

## Main results

* `Published3.Links.KeyChainProjection.proj_eq`: the projection is the Hopf map at `(u, |v|)`,
  followed by a reflection of the two-sphere.
* `Published3.Links.KeyChainProjection.proj_eq_hopfMap_iff`: the points where the two maps agree.
* `Published3.Links.KeyChainProjection.not_factors`: the projection is not constant on the fibres of
  the Hopf map.
-/

open Metric ComplexConjugate Manifold3.WeightedAction Manifold3.KeyChainSurgery

namespace Published3.Links.KeyChainProjection

variable (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The projection of a point `(u, v)` is the reflected value of the Hopf map at `(u, |v|)`. -/
theorem proj_eq : (proj x : EuclideanSpace ℝ (Fin 3)) =
    !₂[hopfMap !₂[fstCoord x, (‖sndCoord x‖ : ℂ)] 0, hopfMap !₂[fstCoord x, (‖sndCoord x‖ : ℂ)] 1,
      -hopfMap !₂[fstCoord x, (‖sndCoord x‖ : ℂ)] 2] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [proj, hopfMap] <;> ring

/-- The projection and the Hopf map agree at `(u, v)` exactly when `|u| = |v|` and `v` is a positive
real number. -/
theorem proj_eq_hopfMap_iff : (proj x : EuclideanSpace ℝ (Fin 3)) =
    hopfMap !₂[fstCoord x, sndCoord x] ↔
      ‖fstCoord x‖ = ‖sndCoord x‖ ∧ sndCoord x = (‖sndCoord x‖ : ℂ) := by
  constructor
  · intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp only [proj, hopfMap, Matrix.cons_val] at h0 h1 h2
    have huv : ‖fstCoord x‖ = ‖sndCoord x‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
    have hu : fstCoord x ≠ 0 := fun hu => by
      have := norm_sq_add_norm_sq x
      rw [← huv, hu, norm_zero] at this
      norm_num at this
    have hv : fstCoord x * (‖sndCoord x‖ : ℂ) = fstCoord x * conj (sndCoord x) :=
      Complex.ext (by rw [Complex.re_mul_ofReal]; linarith)
        (by rw [Complex.im_mul_ofReal]; linarith)
    refine ⟨huv, ?_⟩
    rw [← Complex.conj_conj (sndCoord x), ← mul_left_cancel₀ hu hv, Complex.conj_ofReal,
      Complex.norm_real, norm_norm]
  · rintro ⟨huv, hv⟩
    rw [proj_eq, ← hv]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [hopfMap, huv]

/-- The points `(3/5, 4/5)` and `(-3/5, -4/5)` lie on one fibre of the Hopf map and have different
projections: the projection is not the Hopf map followed by a map of the two-sphere. -/
theorem not_factors : ¬ ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ∀ x, (proj x : EuclideanSpace ℝ (Fin 3)) = f (hopfMap !₂[fstCoord x, sndCoord x]) := by
  rintro ⟨f, hf⟩
  have h := hf (ofCoord (3 / 5) (4 / 5) (by norm_num))
  have h' := hf (ofCoord (-(3 / 5)) (-(4 / 5)) (by norm_num))
  have hh : hopfMap !₂[-(3 / 5), -(4 / 5)] = hopfMap !₂[3 / 5, 4 / 5] := by
    simp [hopfMap]
  simp only [fstCoord_ofCoord, sndCoord_ofCoord] at h h'
  rw [hh, ← h] at h'
  have := congrArg (· 0) h'
  norm_num [proj] at this

end Published3.Links.KeyChainProjection
