/-
Frame loops of a band of a thickened surface.
-/
import Canon.Skein.Algebra
import Canon.Manifold.SpinStructure
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# Frame loops of a band

A frame loop of a band `b` of a thickened surface is a closed curve of positively oriented frames
along the core of the band whose first two vectors are the velocity of the core and the derivative
of `b` across the band.  Two frame loops of one band differ in their third vectors only, so they
are homotopic, and a spin structure takes the same value on their classes.

## Main definitions and results

* `Skein.IsBandFrameLoop o h b φ`: the closed curve `φ` of frames is a frame loop of the band `b`.
* `Skein.IsBandFrameLoop.homotopic`: two frame loops of one band are homotopic.
* `Skein.IsBandFrameLoop.homotopic_comp_sq`: a loop of frames that follows the band at half the
  speed of the circle is homotopic to a frame loop run twice.
* `Skein.IsBandFrameLoop.spinStructure_eq`: a spin structure takes the same value on the classes
  of two frame loops of one band.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein

open Manifold FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The closed curve `φ` of positively oriented frames of the thickened surface `F × ℝ` is a
frame loop of the band `b`: for every real `t`, the first vector of the frame `φ (exp (2πit))` is
the derivative of `b` along the band at `(t, 0)` and its second vector is the derivative of `b`
across the band at `(t, 0)`, both tangent vectors at `b (t, 0)`.  The first two indices of the
frames are named through the equality `h` of the dimension of `F × ℝ` with `3`. -/
def IsBandFrameLoop (o : Manifold.Orientation I F) (h : 3 = finrank ℝ (E × ℝ))
    (b : ℝ × ℝ → F × ℝ) (φ : C(Circle, OrientedFrameBundle (thickenedOrientation o))) : Prop :=
  ∀ t : ℝ,
    (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
        ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (1, 0)⟩ ∧
      (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) =
        ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (0, 1)⟩

variable {o : Manifold.Orientation I F} {h : 3 = finrank ℝ (E × ℝ)} {b : ℝ × ℝ → F × ℝ}
  {φ φ' : C(Circle, OrientedFrameBundle (thickenedOrientation o))}

/-- The frames of a frame loop of a band lie over the core of the band. -/
theorem IsBandFrameLoop.proj_eq (hφ : IsBandFrameLoop o h b φ) (t : ℝ) :
    (φ (Circle.exp (2 * Real.pi * t))).1.1 = b (t, 0) := by
  have h1 := OrientedFrameBundle.totalSpaceMk_vec (φ (Circle.exp (2 * Real.pi * t)))
    (Fin.cast h 0)
  rw [(hφ t).1] at h1
  exact congrArg Bundle.TotalSpace.proj h1

/-- Two frame loops of one band are homotopic: they have the same base points and the same first
two vectors, and the third vector of one is moved to that of the other in a straight line. -/
theorem IsBandFrameLoop.homotopic (hφ : IsBandFrameLoop o h b φ)
    (hφ' : IsBandFrameLoop o h b φ') : φ.Homotopic φ' := by
  refine OrientedFrameBundle.homotopic_of_eq_off φ φ' (Fin.cast h 2) (fun z => ?_)
    (fun z i hi => ?_)
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hφ.proj_eq, hφ'.proj_eq]
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.cast h j := ⟨Fin.cast h.symm i, by simp⟩
    fin_cases j
    · exact ((hφ t).1).trans ((hφ' t).1).symm
    · exact ((hφ t).2).trans ((hφ' t).2).symm
    · exact absurd rfl hi

/-- Let `φ'` be a frame loop of the band `b`, and let `φ` be a closed curve of frames whose frame
at `exp (πit)`, and not at `exp (2πit)`, has the velocity and the framing vector of the band at
the parameter `t` as first two vectors.  Then `φ` runs twice along the knot: it is homotopic to
the loop `z ↦ φ' (z * z)`. -/
theorem IsBandFrameLoop.homotopic_comp_sq (hφ' : IsBandFrameLoop o h b φ')
    (hφ : ∀ t : ℝ,
      (φ (Circle.exp (Real.pi * t))).1.2 (Fin.cast h 0) =
          ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (1, 0)⟩ ∧
        (φ (Circle.exp (Real.pi * t))).1.2 (Fin.cast h 1) =
          ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (0, 1)⟩) :
    φ.Homotopic (φ'.comp ⟨fun z : Circle => z * z, by fun_prop⟩) := by
  have key : ∀ z : Circle, ∃ t : ℝ, Circle.exp (Real.pi * t) = z ∧
      (φ'.comp ⟨fun z : Circle => z * z, by fun_prop⟩) z =
        φ' (Circle.exp (2 * Real.pi * t)) := by
    intro z
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨θ / Real.pi, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    · change φ' (Circle.exp θ * Circle.exp θ) = _
      rw [← Circle.exp_add]
      congr 2
      field_simp
      ring
  refine OrientedFrameBundle.homotopic_of_eq_off _ _ (Fin.cast h 2) (fun z => ?_)
    (fun z i hi => ?_)
  · obtain ⟨t, rfl, e⟩ := key z
    rw [e, hφ'.proj_eq]
    have h1 := OrientedFrameBundle.totalSpaceMk_vec (φ (Circle.exp (Real.pi * t)))
      (Fin.cast h 0)
    rw [(hφ t).1] at h1
    exact congrArg Bundle.TotalSpace.proj h1
  · obtain ⟨t, rfl, e⟩ := key z
    rw [e]
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.cast h j := ⟨Fin.cast h.symm i, by simp⟩
    fin_cases j
    · exact ((hφ t).1).trans ((hφ' t).1).symm
    · exact ((hφ t).2).trans ((hφ' t).2).symm
    · exact absurd rfl hi

/-- The oriented frame bundle of a connected manifold with a frame is path connected. -/
theorem pathConnectedSpace_orientedFrameBundle {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M] [ConnectedSpace M]
    {oM : Manifold.Orientation J M} (p₀ : OrientedFrameBundle oM) :
    PathConnectedSpace (OrientedFrameBundle oM) :=
  ⟨⟨p₀⟩, fun p q => OrientedFrameBundle.joined p q⟩

/-- A spin structure takes the same value on the classes of two frame loops of one band. -/
theorem IsBandFrameLoop.spinStructure_eq [ConnectedSpace F] (hφ : IsBandFrameLoop o h b φ)
    (hφ' : IsBandFrameLoop o h b φ') {p₀ : OrientedFrameBundle (thickenedOrientation o)}
    (σ : SpinStructureB (thickenedOrientation o) p₀)
    {g g' : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀}
    (hg : RepresentsLoop g φ) (hg' : RepresentsLoop g' φ') : σ.1 g = σ.1 g' :=
  RepresentsLoop.map_eq σ.1 (hg.of_homotopic (hφ.homotopic hφ')) hg'

/-- The two powers of `-1` in the units of the integers with exponents in `ℤ/2` determine their
exponents. -/
theorem eq_of_neg_one_pow_val_eq {s s' : ZMod 2}
    (hs : ((-1 : ℤˣ)) ^ s.val = (-1) ^ s'.val) : s = s' := by
  fin_cases s <;> fin_cases s' <;> first | rfl | exact absurd hs (by decide)

/-- The product of two powers of `-1` with exponents in `ℤ/2` is the power of the sum. -/
theorem neg_one_pow_val_mul (s e : ZMod 2) :
    ((-1 : ℤˣ)) ^ s.val * (-1) ^ e.val = (-1) ^ (s + e).val := by
  fin_cases s <;> fin_cases e <;> rfl

end Skein
