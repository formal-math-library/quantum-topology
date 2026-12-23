/-
The flat coordinates near an elliptic orbit are holomorphic.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChart
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatCurvature

/-!
# Flat tubes as boxes

In a linear tube that turns with a constant speed the almost complex structure of the frame is
constant in the flat coordinates. These are coordinates on pieces of the tube, and the fibres are
glued by a rotation.

## Main results

* `SeibergWitten.VortexLine.LinearTube.isBox_flatBox`: the almost complex structure.
* `SeibergWitten.VortexLine.LinearTube.flatBox_add_zsmul`: the rotation.
-/

open Complex EmbeddedContact Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface (leftMul)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}

namespace VortexLine.LinearTube

variable {T : LinearTube e} {ν : ℝ}

/-- The fibres of the tube are glued by a rotation. -/
theorem flatBox_add_zsmul (T : LinearTube e) (ν : ℝ) (k : ℤ) (b : ℂ) {x : ℂ} (hx : ‖x‖ < T.radius) :
    T.flatBox ν (b + k * T.period * I, x) =
      T.flatBox ν (b, exp (k * (ν * T.period : ℝ) * I) * x) := by
  have h1 : ‖exp (k * (ν * T.period : ℝ) * I) * x‖ < T.radius := by
    rwa [norm_mul, ← ofReal_intCast, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
  refine Prod.ext (by simp [flatBox]) ?_
  refine ((T.eq_iff _ _ ((norm_exp_mul_snd ν (_, _)).trans_lt hx)
    ((norm_exp_mul_snd ν (b, _)).trans_lt h1)).2 ⟨?_, -k, ?_⟩)
  · change exp (ν * (b + k * T.period * I).im * I) * x = exp (ν * b.im * I) * (_ * x)
    rw [← mul_assoc, ← exp_add]
    congr 2
    simp
    ring
  · simp

/-- **The almost complex structure** in flat coordinates. -/
theorem isBox_flatBox (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hv : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → v (T p) = ![1, 0, 0]) (t : ℝ) :
    IsBox (leftMul he v) {c | ‖c.2‖ < T.radius ∧ |c.1.im - t| < T.period / 2} (T.flatBox ν)
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) where
  contMDiffOn := (contMDiffOn_flatBox T ν).mono fun c hc => hc.1
  injOn := by
    rintro c ⟨hc, hct⟩ c' ⟨hc', hct'⟩ h
    obtain ⟨h1, k, h2⟩ := (T.eq_iff _ _ ((norm_exp_mul_snd ν c).trans_lt hc)
      ((norm_exp_mul_snd ν c').trans_lt hc')).1 (congrArg Prod.snd h)
    change c'.1.im = c.1.im + k * T.period at h2
    have h3 : c.1.im = c'.1.im := by
      rw [abs_lt] at hct hct'
      have h4 : k = 0 := by
        have h5 := T.period_pos
        have h6 : (k : ℝ) < 1 := by nlinarith
        have h7 : (-1 : ℝ) < k := by nlinarith
        have h8 : k < 1 := by exact_mod_cast h6
        have h9 : -1 < k := by exact_mod_cast h7
        omega
      simp [h2, h4]
    rw [← h3] at h1
    exact Prod.ext (Complex.ext (congrArg Prod.fst h) h3) (mul_left_cancel₀ (exp_ne_zero _) h1)
  injective_boxDeriv c hc := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 (i : Option (Fin 3)) : boxComponent he (T.flatBox ν) c i x = 0 := by
      rcases i with _ | k
      · exact congrArg Prod.fst hx
      · exact (congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (he.toBasisAt (mem_univ (T.flatBox ν c).2)).equivFun w.2 k) hx).trans (congrFun (map_zero
            (he.toBasisAt (mem_univ (T.flatBox ν c).2)).equivFun) k)
    have h2 : boxQuaternion he (T.flatBox ν) c x = 0 := by
      simp [boxQuaternion, h1]
    obtain ⟨a1, a2, a3, a4⟩ := boxQuaternion_flatBox (he := he) hν hc.1 x
    rw [h2] at a1 a2 a3 a4
    refine Prod.ext (Complex.ext a1.symm a2.symm) ?_
    exact (mul_eq_zero.1 (Complex.ext a3.symm a4.symm)).resolve_left (exp_ne_zero _)
  contDiffOn := contDiffOn_const
  boxDeriv_apply c hc x := by
    refine VortexPosition.boxDeriv_eq_leftMul ?_
    have h1 := boxQuaternion_flatBox_I_smul (he := he) hν hc.1 x
    rwa [← hv (c.1.im, exp (ν * c.1.im * I) * c.2) ((norm_exp_mul_snd ν c).trans_lt hc.1)] at h1

end VortexLine.LinearTube

end SeibergWitten
