/-
The family of a change of framing.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Family
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.EndValue
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.Rows
import Canon.Lemmas.Manifold3.KKT.Families.Slice

/-!
# The family from a change of framing

For two framings standard at infinity the primitive of the boundary data of the change between
them is a transgression form, so the data extends to a family that starts at a given propagator
of the first framing; at the end of the parameter the family is a propagator of the second.

## Main definitions

* `Manifold3.KKT.changeRows`: the rows of the change between two framings.

## Main results

* `Manifold3.KKT.isTransgression_framingPrimitive`
* `Manifold3.KKT.exists_isFamily_framingData`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {r : M → Fin 3 → R3} (hdet : ∀ x, 0 < tripleDet (r x 0) (r x 1) (r x 2))
  (hr : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ r)

include hdet hr

/-- At the start the primitive kills the vectors that do not move the parameter. -/
theorem framingPrimitive_initial {x : M} {d : R3} (hd : d ≠ 0) (a v : R3) :
    framingPrimitive r (0, x, d) ![(0, a, v)] = 0 := by
  set q : ℝ × (M × R3) := (0, x, d)
  obtain ⟨-, ht, ha⟩ := contMDiffAt_points hdet hr (q := q) hd
  have hev : ∀ᶠ w in 𝓝 q, w ∈ directionsSet ∧ w.1 < 2 / 3 :=
    Filter.Eventually.and (p := fun w => w ∈ directionsSet)
      (isOpen_directionsSet.mem_nhds (show q ∈ directionsSet from hd))
      ((isOpen_Iio.preimage continuous_fst).mem_nhds (show (0 : ℝ) < 2 / 3 by norm_num))
  have hstill : (frameMotion (alignPoint r) q (0, a, v)).2.2 = 0 := by
    have h := frameMotion_comp (φ := ⇑frameVelocity) frameVelocity.differentiableAt
      (ha.mdifferentiableAt (by simp)) ((0 : ℝ), a, v)
    rw [frameVelocity.fderiv, Filter.EventuallyEq.mfderiv_eq
      (f := fun _ => fun i => EuclideanSpace.single i (1 : ℝ))
      (f₁ := ⇑frameVelocity ∘ alignPoint r), mfderiv_const] at h
    · exact h.symm
    · filter_upwards [hev] with w hw
      refine (congrArg (alignedFrame w.2.2) (movedDirection_of_le r hw.2.le w.2.1 w.2.2)).trans ?_
      exact funext (alignedFrame_self hw.1)
  rw [framingPrimitive_apply, rotationForm_apply, rotationForm_apply]
  simp [hstill, turningPoint, turningTime_of_le le_rfl, q]

variable [IsManifold (𝓡 3) ∞ M]

/-- The primitive of rows standard near infinity is a transgression form. -/
theorem isTransgression_of_rows {e : R3 → M} {s : ℝ}
    (hstd : ∀ w : R3, ‖w‖ < s → ∀ᶠ y in 𝓝 (e w), r y = fun i => EuclideanSpace.single i 1) :
    IsTransgression e s (framingPrimitive r) where
  smooth := isSmoothFormOn_framingPrimitive hdet hr
  basic _ _ _ c hd hc s t a v := (framingPrimitive_odd_basic hdet hr hd s a v).2 c t hc
  odd _ _ _ hd s a v := (framingPrimitive_odd_basic hdet hr hd s a v).1
  nearInfinity u w d hd hw :=
    (framingData_eq_directionForm hdet hr (q := (u, e w, d)) hd (hstd w hw)).1
  initial _ _ hd a v := framingPrimitive_initial hdet hr hd a v

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : R3 → M} {r : ℝ}
  {τ τ' : (x : M) → R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) x}

/-- The rows of the change between two framings, standard at the point at infinity. -/
def changeRows (e : R3 → M) (τ τ' : (x : M) → R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (x : M) :
    Fin 3 → R3 :=
  endRows (endRatio e τ τ' x)

variable (hs : IsStandardAtInfinity o e r τ) (hs' : IsStandardAtInfinity o e r τ')
include hs hs'

/-- The rows are positive. -/
theorem tripleDet_changeRows (x : M) :
    0 < tripleDet (changeRows e τ τ' x 0) (changeRows e τ τ' x 1) (changeRows e τ τ' x 2) := by
  rw [changeRows, tripleDet_endRows]
  exact det_endRatio_pos hs hs' x

/-- The rows are smooth. -/
theorem contMDiff_changeRows [T1Space M] :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ (changeRows e τ τ') :=
  endRows.contDiff.comp_contMDiff (contMDiff_endRatio hs hs')

/-- Near infinity the rows are standard. -/
theorem changeRows_standard {w : R3} (hw : ‖w‖ < r) :
    ∀ᶠ y in 𝓝 (e w), changeRows e τ τ' y = fun i => EuclideanSpace.single i 1 := by
  have hm : w ∈ Metric.ball (0 : R3) 1 := mem_ball_zero_iff.2 (hw.trans_le hs.2.2.1)
  have h := hs.1.1.isLocalHomeomorphOn.map_nhds_eq hm
  rw [← h, eventually_map]
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with u hu
  rw [changeRows, endRatio_eq_one hs hs' (mem_ball_zero_iff.1 hu), endRows_one]

variable [T2Space M]

/-- **The primitive is a transgression form.** -/
theorem isTransgression_framingPrimitive :
    IsTransgression e r (framingPrimitive (changeRows e τ τ')) :=
  isTransgression_of_rows (tripleDet_changeRows hs hs') (contMDiff_changeRows hs hs')
    fun _ hw => changeRows_standard hs hs' hw

omit [T2Space M] in
/-- The place of a direction at the end is the direction read in the second framing. -/
theorem movedPlace_changeRows {x : M} (hx : x ≠ e 0) (d : R3) :
    movedPlace (changeRows e τ τ') (1, x, d) = frameChange τ τ' (x, d) := by
  refine (bijective_endRatio (e := e) (τ := τ) (τ' := τ') x).injective ?_
  have h1 : endRatio e τ τ' x (movedPlace (changeRows e τ τ') (1, x, d)) = d := by
    rw [← rowEnd_endRows (endRatio e τ τ' x)]
    ext i
    rw [rowEnd_apply]
    exact inner_movedPlace_one (tripleDet_changeRows hs hs') x d i
  rw [h1, endRatio_of_ne hx, frameRatio_apply, frameChange, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- At the parameter one the data is the solid angle of the direction read in the second
framing. -/
theorem framingData_changeRows_one {x : M} {d : R3} (hx : x ≠ e 0) (hd : d ≠ 0)
    (a a' v v' : R3) :
    framingData (changeRows e τ τ') (1, x, d) ![(0, a, v), (0, a', v')] =
      solidAngleForm (frameChange τ τ' (x, d))
        ![mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (frameChange τ τ') (x, d) (a, v),
          mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (frameChange τ τ') (x, d) (a', v')] := by
  have hdet := tripleDet_changeRows hs hs'
  have hr := contMDiff_changeRows hs hs'
  have hev : frameChange τ τ' =ᶠ[𝓝 (x, d)]
      movedPlace (changeRows e τ τ') ∘ fun p : M × R3 => ((1 : ℝ), p) := by
    filter_upwards [(isOpen_compl_singleton.preimage continuous_fst).mem_nhds
      (show (x, d).1 ∈ ({e 0}ᶜ : Set M) from hx)] with p hp
    exact (movedPlace_changeRows hs hs' hp p.2).symm
  have hmoved : MDifferentiableAt familyModel (𝓡 3) (movedPlace (changeRows e τ τ'))
      ((1 : ℝ), x, d) :=
    ((contDiff_framePlace.contDiffAt).comp_contMDiffAt
      (contMDiffAt_points hdet hr (q := ((1 : ℝ), x, d)) hd).2.1).mdifferentiableAt (by simp)
  have hι : HasMFDerivAt ((𝓡 3).prod (𝓡 3)) familyModel (fun p : M × R3 => ((1 : ℝ), p)) (x, d)
      (ContinuousLinearMap.inr ℝ ℝ (R3 × R3)) :=
    (hasMFDerivAt_const (I := (𝓡 3).prod (𝓡 3)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) (x, d)).prodMk
      (hasMFDerivAt_id (x, d))
  have key : ∀ X : R3 × R3,
      (mfderiv familyModel (𝓡 3) (movedPlace (changeRows e τ τ')) (1, x, d) (0, X) : R3) =
        mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (frameChange τ τ') (x, d) X := fun X => by
    rw [hev.mfderiv_eq, (hmoved.hasMFDerivAt.comp (x, d) hι).mfderiv]
    rfl
  rw [framingData_one_apply hdet hr hd, movedPlace_changeRows hs hs' hx]
  erw [key (a, v), key (a', v')]

omit hs in
variable [CompactSpace M] in
/-- **The family of the change**: it starts at the given propagator and ends at a propagator of
the second framing. -/
theorem exists_isFamily_framingData
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsPropagator o e r τ η) :
    ∃ Ω, IsFamily o e r τ (framingData (changeRows e τ τ')) Ω ∧
      (∀ x y : M, x ≠ y → slice Ω 0 (x, y) = η (x, y)) ∧
      IsPropagator o e r τ' (slice Ω 1) := by
  have hs := hη.1
  have hdet := tripleDet_changeRows hs hs'
  have hr := contMDiff_changeRows hs hs'
  have hcont : ContinuousAt e 0 :=
    ((hs.1.1 ⟨0, Metric.mem_ball_self one_pos⟩).contMDiffAt).continuousAt
  have hB : IsBoundaryData e (framingData (changeRows e τ τ')) :=
    isBoundaryData_framingData hdet hr hcont
      (changeRows_standard hs hs' (by rw [norm_zero]; exact hs.2.1))
  obtain ⟨Ω, hΩ, h0⟩ := exists_isFamily_of_isTransgression hη
    (isTransgression_framingPrimitive hs hs') hB fun u x d _ hd s s' a a' v v' => by
      rw [framingData_eq hdet hr (q := (u, x, d)) hd, ContinuousAlternatingMap.add_apply]
      exact congrArg (· + _) (directionForm_apply (u, x, d) (s, a, v) (s', a', v'))
  exact ⟨Ω, hΩ, h0, isPropagator_slice hΩ hs' fun x d hx hd =>
    framingData_changeRows_one hs hs' hx hd⟩

end Manifold3.KKT

end
