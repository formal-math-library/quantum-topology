/-
The threadings along the shrunk loop around the right hole and a tilted circle around the left hole.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Cubic
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.LowLoop
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Tilted

/-!
# Threading along the loop around the right hole and a tilted circle

Threading a polynomial `p` along the shrunk loop around the right hole and `X` along the tilted
circle around the left hole gives an element of the skein algebra of the twice-punctured disc which
is linear in `p`.  It satisfies a recursion, the image of a cubic relation in the skein algebra of
the once-punctured torus.

## Main results

* `Skein.TwicePuncturedDisc.thread_tiltedPair_cubic`: the recursion.
* `Skein.TwicePuncturedDisc.thread_one_tiltedPair`, `Skein.TwicePuncturedDisc.thread_X_tiltedPair`:
  the first two values.
-/

open scoped Manifold ContDiff
open Real Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

open Plumbing Skein.Punctured

variable {R : Type*} [CommRing R] (A : Rˣ)

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- The threading along the shrunk loop and the tilted circle as an image from the torus. -/
theorem map_aeval_eq_thread_tiltedPair (P : Fin 2 → R[X]) :
    SkeinModule.map
        (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus))
        (thickenedOrientation orientation) R A
        (plumbingMap (planeMap ∘ squeeze (5 / 76)) (planeHeight ∘ squeeze (5 / 76)) level)
        (aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A (0, 1)) (P 0) *
          aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A (1, 1)) (P 1)) =
      threadFamily (thickenedOrientation orientation) A P (tiltedPair (-2)) := by
  have h := isPlumbingData.map_aeval_slopeClass_pair (R := R) (A := A) (c := ![loopY, loopX])
    (w := ![(0, 1), (1, 1)]) (by intro k; fin_cases k; exacts [isPLoop_loopY, isPLoop_loopX])
    (by intro k; fin_cases k <;> simp) (m := ![1, 0]) (r := fun _ => 1 / 4)
    (fun _ => by norm_num) (by norm_num) P
  have hsq : ∀ (k : Fin 2) (t : ℝ), squeeze (5 / 76) (![loopY, loopX] k t) =
      ![loopY, loopX] k t := by
    intro k t
    fin_cases k
    exacts [squeeze_loopY t, squeeze_loopX t]
  simp only [Function.comp_apply, hsq] at h
  exact h.trans (thread_loopPair A (fun _ => by norm_num) (by norm_num) P)

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- The recursion for the tilted circle with `d = -2`. -/
theorem thread_tiltedPair_neg_cubic (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A ![p * X ^ 2, X] (tiltedPair (-2)) +
        threadFamily (thickenedOrientation orientation) A ![p, X] (tiltedPair (-2)) *
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]) ^ 2)
            (fun _ => secondLoop) +
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 •
          threadFamily (thickenedOrientation orientation) A ![p, X] (tiltedPair (-2)) =
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
        (threadFamily (thickenedOrientation orientation) A ![p * X, X] (tiltedPair (-2)) *
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            fun _ => secondLoop) := by
  have h := slopeClass_cubic (Manifold.Orientation.restrictOpens_preserves
    Surface.torusOrientation Surface.puncturedTorus) A
  have e0 := fun q : R[X] => map_aeval_eq_thread_tiltedPair A ![q, X]
  have e1 := fun q r : R[X] => map_mul_aeval_loopY A ![q, X] r
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, aeval_X] at e0 e1
  simp only [← e0, ← e1]
  rw [← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  simp only [map_mul, map_pow, aeval_X]
  have h' := congrArg (fun z => aeval (slopeClass (Surface.torusOrientation.restrictOpens
    Surface.puncturedTorus) R A (0, 1)) p * z) h
  simpa only [mul_add, mul_smul_comm, pow_two, mul_assoc] using h'

/-- **The recursion.**  Let `G p` be the threading of `p` along the shrunk loop around the right
hole and of `X` along the tilted circle around the left hole with `d = 2`, and let `x₂` be the loop
around the right hole.  Then `G (p X²) + x₂² G p + (A² - A⁻²)² G p = (A² + A⁻²) x₂ G (p X)`. -/
theorem thread_tiltedPair_cubic (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A ![p * X ^ 2, X] (tiltedPair 2) +
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]) ^ 2)
            (fun _ => secondLoop) *
          threadFamily (thickenedOrientation orientation) A ![p, X] (tiltedPair 2) +
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 •
          threadFamily (thickenedOrientation orientation) A ![p, X] (tiltedPair 2) =
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => secondLoop) *
          threadFamily (thickenedOrientation orientation) A ![p * X, X] (tiltedPair 2)) := by
  obtain ⟨B, rfl⟩ : ∃ B : Rˣ, B⁻¹ = A := ⟨A⁻¹, inv_inv A⟩
  have h := congrArg (SkeinAlgebra.mirror orientation R B) (thread_tiltedPair_neg_cubic B p)
  have e0 := fun q : R[X] => mirror_thread_tiltedPair B (d := -2) (by norm_num) ![q, X]
  have e1 : ∀ q : R[X], SkeinAlgebra.mirror orientation R B
      (threadFamily (thickenedOrientation orientation) B (fun _ : Fin 1 => q) fun _ => secondLoop) =
        threadFamily (thickenedOrientation orientation) B⁻¹ (fun _ : Fin 1 => q)
          fun _ => secondLoop := fun q =>
    mirror_thread_verticalKnot B isBandFamily_secondLoop isBandFamily_secondLoop
      (fun _ => neg_zero.symm) q
  rw [neg_neg] at e0
  simp only [map_add, map_smul, SkeinAlgebra.mirror_mul, e0, e1] at h
  rw [inv_inv, ← neg_sub, neg_sq, add_comm (((B⁻¹ : Rˣ) : R) ^ 2)]
  exact h

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- **The first value**: without the loop around the right hole the tilted circle is the loop around
the left hole. -/
theorem thread_one_tiltedPair :
    threadFamily (thickenedOrientation orientation) A ![1, X] (tiltedPair 2) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
        fun _ => firstLoop := by
  obtain ⟨B, rfl⟩ : ∃ B : Rˣ, B⁻¹ = A := ⟨A⁻¹, inv_inv A⟩
  have h := map_aeval_eq_thread_tiltedPair B ![1, (X : R[X])]
  have h1 := isPlumbingData.map_aeval_slopeClass (R := R) (A := B) isPLoop_loopX (by simp) 0
    (r := 1 / 4) (by norm_num) X
  rw [thread_verticalBand_loopX B 0 (by norm_num)] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul] at h
  have h2 := congrArg (SkeinAlgebra.mirror orientation R B) (h.symm.trans h1)
  rw [mirror_thread_tiltedPair B (by norm_num), neg_neg] at h2
  exact h2.trans (mirror_thread_verticalKnot B isBandFamily_firstLoop isBandFamily_firstLoop
    (fun _ => neg_zero.symm) X)

/-- The link of the shrunk loop around the right hole and the tilted circle with `d = -2`. -/
theorem thread_X_tiltedPair_neg :
    threadFamily (thickenedOrientation orientation) A ![X, X] (tiltedPair (-2)) =
      (1 - ((A⁻¹ : Rˣ) : R) ^ 4) •
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => outerLoop) +
        (A : R) ^ 2 •
          (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              (fun _ => firstLoop) *
            threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              fun _ => secondLoop) := by
  have hX : (fun _ : Fin 2 => (X : R[X])) = ![X, X] := by
    funext k
    fin_cases k <;> rfl
  rw [← hX]
  exact (thread_loopPair A (m := ![1, 0]) (r := fun _ => 1 / 4) (fun _ => by norm_num)
    (by norm_num) fun _ => (X : R[X])).symm.trans
      (thread_X_loopPair A (fun _ => by norm_num) (by norm_num))

/-- **The second value**: the shrunk loop around the right hole and the tilted circle form a link
with the class `(1 - A⁴) y + A⁻² x₁ x₂`. -/
theorem thread_X_tiltedPair :
    threadFamily (thickenedOrientation orientation) A ![X, X] (tiltedPair 2) =
      (1 - (A : R) ^ 4) •
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => outerLoop) +
        ((A⁻¹ : Rˣ) : R) ^ 2 •
          (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              (fun _ => firstLoop) *
            threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              fun _ => secondLoop) := by
  obtain ⟨B, rfl⟩ : ∃ B : Rˣ, B⁻¹ = A := ⟨A⁻¹, inv_inv A⟩
  have h0 : ∀ t : ℝ, (0 : ℝ) = -0 := fun _ => neg_zero.symm
  have h' := congrArg (SkeinAlgebra.mirror orientation R B) (thread_X_tiltedPair_neg B)
  rw [map_add, map_smul, map_smul, SkeinAlgebra.mirror_mul,
    mirror_thread_tiltedPair B (by norm_num), neg_neg] at h'
  have e1 : SkeinAlgebra.mirror orientation R B (threadFamily (thickenedOrientation orientation) B
        (fun _ : Fin 1 => (X : R[X])) fun _ => firstLoop) =
      threadFamily (thickenedOrientation orientation) B⁻¹ (fun _ : Fin 1 => (X : R[X]))
        fun _ => firstLoop :=
    mirror_thread_verticalKnot B isBandFamily_firstLoop isBandFamily_firstLoop h0 X
  have e2 : SkeinAlgebra.mirror orientation R B (threadFamily (thickenedOrientation orientation) B
        (fun _ : Fin 1 => (X : R[X])) fun _ => secondLoop) =
      threadFamily (thickenedOrientation orientation) B⁻¹ (fun _ : Fin 1 => (X : R[X]))
        fun _ => secondLoop :=
    mirror_thread_verticalKnot B isBandFamily_secondLoop isBandFamily_secondLoop h0 X
  have e3 : SkeinAlgebra.mirror orientation R B (threadFamily (thickenedOrientation orientation) B
        (fun _ : Fin 1 => (X : R[X])) fun _ => outerLoop) =
      threadFamily (thickenedOrientation orientation) B⁻¹ (fun _ : Fin 1 => (X : R[X]))
        fun _ => outerLoop :=
    mirror_thread_verticalKnot B isBandFamily_outerLoop isBandFamily_outerLoop h0 X
  rw [e1, e2, e3] at h'
  rw [h', inv_inv, (commute_thread_of_fst_ne orientation B⁻¹ (fun _ : Fin 1 => (X : R[X]))
    (fun _ : Fin 1 => (X : R[X])) fun _ p _ q => firstLoop_fst_ne_secondLoop_fst p q).eq]

/-- The band of the loop around the right hole over the circle of radius `7 / 4` may be used in
place of the one over the circle of radius `5 / 4`. -/
theorem thread_sideBand (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => sideBand) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => secondLoop := by
  refine thread_verticalBand_eq_of_radial A (a := 2) (b := 5 / 4) (ρ := fun _ => 7 / 4)
    (φ := angle) (φ' := fun _ => 2 * π) contDiff_const (by unfold angle; fun_prop) contDiff_const
    (fun _ => rfl) (fun t => by unfold angle; ring) (fun _ => rfl) hasDerivAt_two_pi_mul
    (fun _ => by positivity) (fun _ => by norm_num) (by norm_num) (by norm_num) (fun u hu t => ?_) p
  exact radial_mem_interior_twicePuncturedDisc (Or.inl rfl) (cos_sq_add_sin_sq _) (by norm_num) hu
    (sideCircle_mem _) (Or.inl (by norm_num))

end Skein.TwicePuncturedDisc
