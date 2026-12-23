/-
The crossings of a circle of the torus and the sine wave over it.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.TorusTranslate
import Canon.Lemmas.Published5.CircleTranslates

/-!
# The signs of the crossings of the sine wave

The wave `y = sin x` on the torus of two angles is a translate of the circle `y = 0`, off the circle
`y = π`.  It crosses the circle positively at `x = 0` and negatively at `x = π`.

## Main results

* `Published5.WaveTranslates.eq_or_eq_of_inter`: the common points.
* `Published5.WaveTranslates.exists_homotopy`: the translation.
* `Published5.WaveTranslates.not_homotopy_reverse`: the circle is not homotopic to the reversed
  wave.
* `Published5.WaveTranslates.crossingSign_one`, `Published5.WaveTranslates.crossingSign_exp_pi`: the
  signs of the two crossings.
-/

open scoped Real
open Set FloerAnalysis FloerAnalysis.TorusTranslate FloerAnalysis.FramedUnknot HeegaardFloer
  TorusCircles

namespace Published5.WaveTranslates

/-- The circle on a point. -/
theorem curveA_apply (u : Circle) : curveA 0 u = AngleTorus.mk u 1 := by
  simp [curveA, meridianCurve]

/-- The two common points, in either order. -/
theorem eq_or_eq_of_inter {p q : AngleTorus} (h : range (curveA 0) ∩ range (wave 0) = {p, q}) :
    p = AngleTorus.mk 1 1 ∧ q = AngleTorus.mk (Circle.exp π) 1 ∨
      p = AngleTorus.mk (Circle.exp π) 1 ∧ q = AngleTorus.mk 1 1 := by
  have h' := h.symm.trans inter_eq
  rw [curveA_apply, curveA_apply] at h'
  exact pair_eq_pair_iff.1 h'

/-- A single point is determined by its unordered tuple. -/
theorem apply_zero_eq_of_mk_eq {S : Type*} [TopologicalSpace S] {p : Fin 1 → S} {q : S}
    (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk fun _ => q) : p 0 = q := by
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h.symm
  rw [hσ]
  rfl

/-- At the angle `0` the wave crosses the circle positively. -/
theorem crossingSign_one : crossingSign (curveA 0) (wave 0) 1 1 = 1 := by
  have hB : ∀ i s, velocity (curveA i) s = 1 := velocity_meridianCurve 1
  rw [crossingSign, hB, ← Circle.exp_zero, velocity_wave]
  simp

/-- At the angle `π` it crosses the circle negatively. -/
theorem crossingSign_exp_pi :
    crossingSign (curveA 0) (wave 0) (Circle.exp π) (Circle.exp π) = -1 := by
  have hB : ∀ i s, velocity (curveA i) s = 1 := velocity_meridianCurve 1
  rw [crossingSign, hB, velocity_wave]
  simp

/-- The circle moves to the wave off the circle `y = π`. -/
theorem exists_homotopy : ∃ F : unitInterval × Circle → AngleTorus, Continuous F ∧
    (∀ u, F (0, u) = curveA 0 u ∧ F (1, u) = wave 0 u) ∧ ∀ v, (F v).2 ≠ Circle.exp π := by
  refine ⟨fun p => AngleTorus.mk p.2 (Circle.exp ((p.1 : ℝ) * (p.2 : ℂ).im)),
    AngleTorus.continuous_mk continuous_snd (Circle.exp.continuous.comp (by fun_prop)),
    fun u => ⟨?_, ?_⟩, fun v => exp_mul_im_ne v.1 v.2⟩
  · simp [curveA_apply]
  · simp [wave, graphCurve]

/-- The circle does not move to the wave run backwards. -/
theorem not_homotopy_reverse (F : unitInterval × Circle → AngleTorus) (hF : Continuous F)
    (h : ∀ u, F (0, u) = curveA 0 u ∧ F (1, u) = wave 0 u⁻¹) : False := by
  have H : (ContinuousMap.id Circle).Homotopic Circle.invMap :=
    ⟨⟨⟨fun v => (F v).1, AngleTorus.continuous_fst.comp hF⟩,
      fun u => congrArg Prod.fst ((h u).1.trans (curveA_apply u)),
      fun u => congrArg Prod.fst (h u).2⟩⟩
  have h' := Circle.degree_eq_of_homotopic H
  rw [Circle.degree_id, degree_invMap] at h'
  norm_num at h'

/-- The sign of a crossing for the direction in which the wave is a translate of the circle is the
sign for its parameter. -/
theorem crossingSign_eq {u s t : Circle} {ε : ℤ} {P : Prop} {z : Set AngleTorus}
    (hs : curveA 0 s = AngleTorus.mk u 1) (ht : wave 0 t = AngleTorus.mk u 1)
    (h : P ∧ crossingSign (curveA 0) (wave 0) s t = ε ∨
      (∃ F : unitInterval × Circle → AngleTorus, Continuous F ∧
        (∀ u, F (0, u) = curveA 0 u ∧ F (1, u) = (wave 0 ∘ Inv.inv) u) ∧ ∀ v, F v ∉ z) ∧
        crossingSign (curveA 0) (wave 0) s t = -ε) :
    crossingSign (curveA 0) (wave 0) u u = ε := by
  obtain rfl : s = u := congrArg Prod.fst ((curveA_apply s).symm.trans hs)
  obtain rfl : t = s := congrArg Prod.fst ht
  rcases h with h | ⟨⟨F, hF, h, -⟩, -⟩
  exacts [h.2, (not_homotopy_reverse F hF h).elim]

end Published5.WaveTranslates
