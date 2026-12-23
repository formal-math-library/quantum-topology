/-
Smooth paths of contact forms with orthonormal frames.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.MonopoleFloer.Levels.Slow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# Paths of contact forms

A path of contact forms with orthonormal frames is a path of monopole data.  The “from” complexes
are those of the opposite frames, and they change slowly if the metric and the forms do.

## Main results

* `SeibergWitten.LargeField.HasFrameBounds.of_areOpposite`: bounds for the opposite frame.
* `SeibergWitten.VortexSurface.apply_eq_sum_frameMatrix_mul`: one-forms in another frame.
* `SeibergWitten.VortexSurface.exists_isSlow_of_isReebFrame`: the path of data.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {K : ℝ}
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem frameDeriv_neg_of_areOpposite (h : AreOpposite e e' u u' q q') (i : Fin 3)
    (f : Y → ℝ) (y : Y) : frameDeriv e' i (fun z => -f z) y = frameDeriv e i f y := by
  change frameDeriv e' i (-f) y = _
  rw [h.frameDeriv, frameDeriv, mfderiv_neg]
  exact neg_neg _

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The components of a one-form in another frame. -/
theorem VortexSurface.apply_eq_sum_frameMatrix_mul
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) {y : Y}
    (β : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (k : Fin 3) :
    (β fun _ => e' k y) = ∑ j, frameMatrix he e' y k j * β fun _ => e j y := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ
    (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm β
  let G (j : Fin 3) : EuclideanSpace ℝ (Fin 3) := e j y
  have h : L (∑ j, frameMatrix he e' y k j • G j) = L (e' k y) :=
    congrArg L (sum_frameMatrix_smul he e' k y)
  simp only [map_sum, map_smul] at h
  exact h.symm

/-- Larger bounds. -/
theorem LargeField.HasFrameBounds.mono {K' : ℝ} (h : LargeField.HasFrameBounds he u v K)
    (hK : K ≤ K') : LargeField.HasFrameBounds he u v K' :=
  { h with
    volume_le := h.volume_le.trans hK
    abs_structureFunction_le := fun i j k y => (h.abs_structureFunction_le i j k y).trans hK
    abs_frameDeriv_le := fun i k y => (h.abs_frameDeriv_le i k y).trans hK
    abs_frameDeriv_direction_le := fun i k y => (h.abs_frameDeriv_direction_le i k y).trans hK
    integral_structureFunction_le := fun i j k l =>
      (h.integral_structureFunction_le i j k l).trans hK
    integral_frameDeriv_le := fun i j k => (h.integral_frameDeriv_le i j k).trans hK }

/-- The opposite frame has the same bounds. -/
theorem LargeField.HasFrameBounds.of_areOpposite
    (hb : LargeField.HasFrameBounds he u v K) (h : AreOpposite e e' u u' q q') :
    LargeField.HasFrameBounds he' u' v K := by
  have hd := h.direction he he'
  have hn := frameDeriv_neg_of_areOpposite h
  exact
    { smooth := hb.smooth
      dotProduct_self := hb.dotProduct_self
      codifferential_eq_zero := fun y => by
        rw [← neg_zero, ← hb.codifferential_eq_zero y]
        simp only [FrameHodge.codifferential, frameDivergence, h.frameDeriv,
          h.structureFunction he he', Finset.sum_neg_distrib, neg_mul, ← neg_add]
      contMDiff_direction := by
        rw [hd]
        exact hb.contMDiff_direction
      dotProduct_direction := by
        rw [hd]
        exact hb.dotProduct_direction
      volume_le := by
        rw [h.frameVolume he]
        exact hb.volume_le
      abs_structureFunction_le := fun i j k y => by
        rw [h.structureFunction he he', abs_neg]
        exact hb.abs_structureFunction_le i j k y
      abs_frameDeriv_le := fun i k y => by
        rw [h.frameDeriv, abs_neg]
        exact hb.abs_frameDeriv_le i k y
      abs_frameDeriv_direction_le := fun i k y => by
        rw [h.frameDeriv, abs_neg, hd]
        exact hb.abs_frameDeriv_direction_le i k y
      integral_structureFunction_le := fun i j k l => by
        rw [h.frameVolume he, funext (h.structureFunction he he' j k l)]
        simpa only [hn] using hb.integral_structureFunction_le i j k l
      integral_frameDeriv_le := fun i j k => by
        rw [h.frameVolume he, funext (h.frameDeriv j fun z => v z k)]
        simpa only [hn] using hb.integral_frameDeriv_le i j k }

end

namespace VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {hE : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (E s) univ}
  {A : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {V : ℝ → Y → Fin 3 → ℝ}
  {n : Y → Fin 3 → ℝ} {K c : ℝ}

/-- **A path of contact forms** with orthonormal frames is a path of data.  It is slow if the metric
and the forms change slowly. -/
theorem exists_isSlow_of_isReebFrame (h : ∀ s, IsReebFrame o (hE s) (A s) (V s))
    (hM : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × Y => frameMatrix (hE 0) (E p.1) p.2 i j)
    (hA : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun (p : ℝ × Y) k => A p.1 p.2 fun _ => E p.1 k p.2)
    (hV : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0)
    (hb : ∀ s, LargeField.HasFrameBounds (hE s) (fun y => ∑ k, n y k • E s k y) (V s) K)
    (hAK : ∀ s y k, |A s y fun _ => E s k y| ≤ K)
    (hs : ∀ t y i j, |deriv (fun s => frameMatrix (hE t) (E s) y i j) t +
      deriv (fun s => frameMatrix (hE t) (E s) y j i) t| ≤ 2 * c)
    (hA' : ∀ t y k, |deriv (fun s => A s y fun _ => E t k y) t| ≤ c) :
    ∃ (Q : DataPath Y) (l : ℝ → Y → Fin 3 → ℝ), Q.opposite.IsSlow l K c ∧ Q.direction = n ∧
      Q.frame = E ∧ Q.form = V := by
  have hξ (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => A s y fun _ => E s k y :=
    contMDiff_pi_space.2 (h s).contMDiff_apply
  have hv (s : ℝ) : exactForm (hE s) (fun y k => A s y fun _ => E s k y) = V s :=
    funext fun y => funext fun k => (h s).frameCurl_eq k y
  let Q : DataPath Y :=
    { frame := E
      isLocalFrameOn := hE
      contMDiff_frame := hM
      direction := n
      contMDiff_direction := hn
      direction_ne_zero := hn0
      form := V
      contMDiff_form := hV
      isTame := fun t => by
        borelize Y
        have h1 : exactPerturbation (hE t) (fun y k => A t y fun _ => E t k y) =
            fun _ => (V t, 0) := funext fun _ => Prod.ext (hv t) rfl
        exact h1 ▸ isTame_exactPerturbation (hξ t) }
  have hQ (t : ℝ) : AreOpposite (Q.frame t) (Q.opposite.frame t)
      (fun y => ∑ k, n y k • Q.frame t k y) (fun y => ∑ k, n y k • Q.opposite.frame t k y)
      (fun _ => 0) fun _ => 0 :=
    ⟨rfl, funext fun y => by simp [DataPath.opposite], fun x => by simp [oppositeField]; rfl⟩
  have hM' (s t : ℝ) (y : Y) : frameMatrix (Q.opposite.isLocalFrameOn t) (Q.opposite.frame s) y =
      frameMatrix (hE t) (E s) y := by
    ext i j
    refine ((hQ t).coeff (hE t) _ j y (-E s i y)).trans ?_
    rw [map_neg, neg_neg]
    rfl
  refine ⟨Q, fun s y k => -A s y fun _ => E s k y, ?_, rfl, rfl, rfl⟩
  exact
    { contMDiff := hA.neg
      frameCurl_eq := fun t k y => by
        refine Eq.trans ?_ ((h t).frameCurl_eq k y)
        simp only [frameCurl, frameDeriv_neg_of_areOpposite (hQ t), mul_neg,
          (hQ t).structureFunction (hE t), neg_mul, neg_neg]
        rfl
      dotProduct_form := fun t y => by
        rw [← (h t).dotProduct_eq_one y]
        exact neg_dotProduct _ _
      hasFrameBounds := fun t => (hb t).of_areOpposite (hQ t)
      abs_le := fun t y k => by
        rw [abs_neg]
        exact hAK t y k
      abs_strain_le := fun t y i j => by
        simp only [DataPath.strain, hM']
        rw [abs_div, abs_two, div_le_iff₀ two_pos, mul_comm c]
        exact hs t y i j
      abs_formSpeed_le := fun t y k => by
        have h1 (s : ℝ) : (frameMatrix (Q.opposite.isLocalFrameOn s) (Q.opposite.frame t) y *ᵥ
            fun k => -A s y fun _ => E s k y) k = -A s y fun _ => E t k y := by
          rw [hM', ← Pi.neg_def, Matrix.mulVec_neg, Pi.neg_apply,
            apply_eq_sum_frameMatrix_mul (hE s)]
          rfl
        simp only [DataPath.formSpeed, h1]
        rw [deriv.fun_neg, abs_neg]
        exact hA' t y k }

end VortexSurface

end SeibergWitten
