/-
Functions on a strip as normal fields along a curve that an isometry carries.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedIntegrals
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedNormalFields

/-!
# Functions on a strip along carried curves

An isometry carries a curve and the frame to another curve and another frame. Functions on a strip
that are normal fields along the first curve are normal fields along the second one.

## Main results

* `SeibergWitten.VortexSurface.FrameTurn.Carries.isStripLift`: functions on a strip.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.isWideLift`: functions on a wide strip.
-/

open Manifold MeasureTheory SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y} (hT : T.Carries he u he' u')
include hT

/-- The spinors at corresponding points correspond to each other by isometries. -/
private theorem exists_isometryEquiv : ∃ M : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ y p, M y p = T.turn y p) ∧
    Continuous fun p : Y × ℍ[ℝ] => (M p.1).symm p.2 := by
  have h1 (y : Y) (p : ℍ[ℝ]) : (T.turn y).adjoint (T.turn y p) = p :=
    congr($((T.turn y).norm_map_iff_adjoint_comp_self.1 (hT.norm_turn y)) p)
  let M (y : Y) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    LinearIsometry.toLinearIsometryEquiv ⟨(T.turn y).toLinearMap, hT.norm_turn y⟩ rfl
  have h2 (p : Y × ℍ[ℝ]) : (M p.1).symm p.2 = (T.turn p.1).adjoint p.2 := by
    obtain ⟨q, hq⟩ := (M p.1).surjective p.2
    rw [← hq, LinearIsometryEquiv.symm_apply_apply]
    exact (h1 p.1 q).symm
  refine ⟨M, fun _ _ => rfl, Continuous.congr ?_ fun p => (h2 p).symm⟩
  exact (ContinuousLinearMap.adjoint.continuous.comp
    (hT.contMDiff_turn.continuous.comp continuous_fst)).clm_apply continuous_snd

omit [IsManifold (𝓡 3) ∞ Y] hT in
/-- The feet correspond to each other. -/
private theorem map_foot_curve {g : ℕ} (X : WideCurve Y g) (p : ℝ × Y) :
    Prod.map id T.map ((T.curve X).foot p) = X.foot (Prod.map id T.map p) :=
  Prod.ext rfl (T.map.apply_symm_apply _)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {g : ℕ}
  {X : WideCurve Y g} (hp : T.IsParallel he u e' X.v X.Ω X.σ)
  (hS : IsCurveSetting he' u' (T.curve X).v (T.curve X).Ω (T.curve X).σ (T.curve X).P
    (T.curve X).B (T.curve X).d (T.curve X).foot (T.curve X).R)
include hp hS

/-- **Functions on a strip** are normal fields along the carried curve. -/
theorem isStripLift {K : ℝ} {W : Fin g → Set ℂ}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hX : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot X.R)
    (ht : IsTransverseSection he u X.v X.σ)
    (h : IsStripLift he u X.v X.Ω X.σ X.P X.B X.d X.foot K W X.π X.L X.L' A A' C) :
    IsStripLift he' u' (T.curve X).v (T.curve X).Ω (T.curve X).σ (T.curve X).P (T.curve X).B
      (T.curve X).d (T.curve X).foot K W (T.curve X).π (T.curve X).L (T.curve X).L' A A' C where
  mem_interior i t y h0 hi := by
    have h1 : X.σ t (T.map y) = 0 :=
      norm_eq_zero.1 ((hT.norm_turn y _).symm.trans (norm_eq_zero.2 h0))
    exact preimage_interior_subset_interior_preimage (continuous_fst.prodMk
      (T.map.continuous.comp continuous_snd)) (h.mem_interior i t _ h1 hi)
  exists_field a ha := hT.exists_field hX (hT.isTransverseSection ht) hp hS h a ha
  exists_conormal a ha := hT.exists_conormal hX hS h a ha
  curveIntegral_le φ hφ a ha h0 := by
    obtain ⟨M, hM, hM'⟩ := hT.exists_isometryEquiv
    exact h.curveIntegral_comp_le he' (fun y => by rw [hT.det_eq_one, abs_one]) hT.mfderiv_frame
      (fun t y => hT.norm_turn y _) (map_foot_curve X) hM'
      (fun t y b => ⟨(hM y _).symm, (hM y _).symm⟩) hφ ha h0

/-- **Functions on a wide strip** are normal fields along the carried curve. -/
theorem isWideLift {K κ A r ℓ α β k : ℝ} {p q q' : Fin g → Bool → ℝ}
    (hX : X.IsWide he u K κ A r ℓ α β k p q q') :
    IsWideLift r ℓ (T.curve X).Z p q' he' u' (T.curve X).v (T.curve X).Ω (T.curve X).σ
      (T.curve X).P (T.curve X).B (T.curve X).d (T.curve X).foot K (T.curve X).π (T.curve X).L
      (T.curve X).L' (T.curve X).S (T.curve X).m (T.curve X).c (T.curve X).A (T.curve X).C := by
  obtain ⟨K', h⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨M, hM, -⟩ := hT.exists_isometryEquiv
  exact hX.isWideLift.carried (fun y => by rw [hT.det_eq_one, abs_one]) hT.mfderiv_frame
    (fun t y => hT.norm_turn y _) (map_foot_curve X) (fun t y b => ⟨(hM y _).symm, (hM y _).symm⟩)
    (hT.isStripLift hp hS hX.isCurveSetting hX.isTransverseSection h)

end SeibergWitten.VortexSurface.FrameTurn.Carries
