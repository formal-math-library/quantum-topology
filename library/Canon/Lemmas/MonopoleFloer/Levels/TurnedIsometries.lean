/-
Continuous families of isometries and terms over a family of data, composed with fields of maps.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FieldChange
import Canon.Lemmas.MonopoleFloer.Levels.SliceIsometries

/-!
# Families of isometries and fields of linear maps

Strongly continuous isometries to the square integrable sections of a family of data stay strongly
continuous if fields of linear maps are multiplied with their values.  Differences of operators and
such fields have adjoints which move continuously in norm.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.adjoint_fieldTerm`: the adjoint of a field.
* `FurtherProofs.MonopoleKnot.DataPath.continuous_fieldTerm_isometry`: **turned isometries**.
* `FurtherProofs.MonopoleKnot.DataPath.continuous_symm_fieldTerm`: **their inverses**.
* `FurtherProofs.MonopoleKnot.DataPath.continuous_adjoint_sub_fieldTerm`: **terms**.
-/

open Filter Manifold MeasureTheory UniformSpace
open ContinuousLinearMap (adjoint)
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

/-- Bounded families of linear maps which are strongly continuous act continuously on continuous
families. -/
private theorem continuous_apply_of_bounded {W E H : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {B : W → E →L[ℝ] H} (hB : ∀ t, ∃ C : ℝ, ∀ᶠ w in 𝓝 t, ∀ x, ‖B w x‖ ≤ C * ‖x‖)
    (h : ∀ x, Continuous fun w => B w x) {x : W → E} (hx : Continuous x) :
    Continuous fun w => B w (x w) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨C, hC⟩ := hB t
  have h1 : Tendsto (fun w => C * ‖x w - x t‖) (𝓝 t) (𝓝 0) :=
    (continuous_const.mul (hx.sub continuous_const).norm).tendsto' t 0 (by simp)
  have h2 := (squeeze_zero_norm' (hC.mono fun w hw => hw (x w - x t)) h1).add ((h (x t)).tendsto t)
  rw [zero_add] at h2
  exact h2.congr fun w => by rw [← map_add, sub_add_cancel]

section Abstract

variable {X S S' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup S'] [NormedSpace ℝ S']

/-- Adjoint operators after an isometry. -/
private theorem adjoint_eq_of_isometry (U : X ≃ₗᵢ[ℝ] S) {T T' : S →L[ℝ] S} {T₀ T₀' : X → X}
    (h : ∀ x, T (U x) = U (T₀ x)) (h' : ∀ x, T' (U x) = U (T₀' x))
    (h₀ : ∀ x y, ⟪T₀' x, y⟫ = ⟪x, T₀ y⟫) : adjoint T = T' := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  obtain ⟨x, rfl⟩ := U.surjective x
  obtain ⟨y, rfl⟩ := U.surjective y
  rw [h, h', U.inner_map_map, U.inner_map_map, h₀]

/-- The adjoint of the difference of a symmetric operator and another one. -/
private theorem arrowCongr_adjoint_sub (U : S ≃L[ℝ] S') {β F F' : S →L[ℝ] S} {G : S' →L[ℝ] S'}
    (hβ : adjoint β = β) (hF : adjoint F = F') (hG : ∀ x, G (U x) = U (F' x)) :
    U.arrowCongr U (adjoint (β - F)) = U.arrowCongr U β - G := by
  rw [map_sub, hβ, hF, map_sub]
  refine congrArg (_ - ·) (ContinuousLinearMap.ext fun x => ?_)
  exact (hG _).symm.trans (congrArg G (U.apply_symm_apply x))

end Abstract

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The adjoint of a field** of linear maps. -/
theorem SliceDatum.adjoint_fieldTerm {D : SliceDatum}
    {K K' : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} (h : ∀ y p q, ⟪K y p, q⟫ = ⟪p, K' y q⟫) :
    adjoint (D.fieldTerm K) = D.fieldTerm K' := by
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D.isLocalFrameOn
  have h1 := FarTopology.InstantonClosed.coeFn_fieldOp (frameVolume D.frame) K
  have h2 := FarTopology.InstantonClosed.coeFn_fieldOp (frameVolume D.frame) K'
  refine adjoint_eq_of_isometry D.sliceLp (fun x => fieldTerm_sliceLp (h1 x))
    (fun x => fieldTerm_sliceLp (h2 x)) fun x y => ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h2 x, h1 y] with t h2 h1
  rw [h2, h1, real_inner_comm, ← h, real_inner_comm]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {W : Type*} [TopologicalSpace W]
  {γ : W → V} {r b : V} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {L : ∀ w, H ≃ₗᵢ[ℝ] Completion (SmoothSection (P.datum (γ w)).pairs)}
  {K : W → C(Y, SpinorPair →L[ℝ] SpinorPair)}

/-- Strongly continuous isometries act continuously on continuous families. -/
private theorem continuous_symm_apply (hγ : Continuous γ)
    (hL : ∀ x, Continuous fun w => (L w).symm (P.sliceChange r (γ w) x))
    {x : W → Completion (SmoothSection (P.datum r).pairs)} (hx : Continuous x) :
    Continuous fun w => (L w).symm (P.sliceChange r (γ w) (x w)) := by
  let B (w : W) : Completion (SmoothSection (P.datum r).pairs) →L[ℝ] H :=
    (L w).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (P.sliceChange r (γ w)).toContinuousLinearMap
  have h1 (t : W) : ∃ C : ℝ, ∀ᶠ w in 𝓝 t, ∀ x, ‖B w x‖ ≤ C * ‖x‖ := by
    obtain ⟨C, hC⟩ := P.exists_eventually_norm_sliceChange_le r (γ t)
    refine ⟨C, (hγ.continuousAt.eventually hC).mono fun w hw x => ?_⟩
    exact ((L w).symm.norm_map (P.sliceChange r (γ w) x)).trans_le (hw.1 x)
  have h2 (x : Completion (SmoothSection (P.datum r).pairs)) : Continuous fun w => B w x := hL x
  have h3 := continuous_apply_of_bounded h1 h2 hx
  exact h3

/-- **Strongly continuous isometries** stay so if they are composed with fields of linear maps. -/
theorem continuous_fieldTerm_isometry (hK : Continuous K)
    (hL : ∀ x, Continuous fun w => P.sliceChange (γ w) r (L w x)) (x : H) :
    Continuous fun w => P.sliceChange (γ w) b ((P.datum (γ w)).fieldTerm (K w) (L w x)) := by
  have h1 (w : W) : P.sliceChange (γ w) b ((P.datum (γ w)).fieldTerm (K w) (L w x)) =
      (P.datum b).fieldTerm (K w) (P.sliceChange r b (P.sliceChange (γ w) r (L w x))) := by
    rw [P.sliceChange_sliceChange, P.fieldTerm_sliceChange]
  simp only [h1]
  exact ((P.datum b).fieldTerm.continuous.comp hK).clm_apply
    ((P.sliceChange r b).continuous.comp (hL x))

/-- **The inverses** stay strongly continuous, too. -/
theorem continuous_symm_fieldTerm (hγ : Continuous γ) (hK : Continuous K)
    (hL : ∀ x, Continuous fun w => (L w).symm (P.sliceChange r (γ w) x))
    (x : Completion (SmoothSection (P.datum b).pairs)) :
    Continuous fun w => (L w).symm ((P.datum (γ w)).fieldTerm (K w) (P.sliceChange b (γ w) x)) := by
  have h1 (w : W) : (P.datum (γ w)).fieldTerm (K w) (P.sliceChange b (γ w) x) =
      P.sliceChange r (γ w) ((P.datum r).fieldTerm (K w) (P.sliceChange b r x)) := by
    rw [← P.fieldTerm_sliceChange, P.sliceChange_sliceChange]
  simp only [h1]
  exact continuous_symm_apply hγ hL (((P.datum r).fieldTerm.continuous.comp hK).clm_apply
    continuous_const)

/-- **Terms**: the adjoints of differences of symmetric operators and fields of linear maps move
continuously in norm. -/
theorem continuous_adjoint_sub_fieldTerm {β : ∀ w, (P.datum (γ w)).ZeroTerm}
    (hβ : Continuous fun w => (P.sliceChange (γ w) b).arrowCongr (P.sliceChange (γ w) b) (β w))
    (hβs : ∀ w, adjoint (β w) = β w) (hK : Continuous K) :
    Continuous fun w => (P.sliceChange (γ w) b).arrowCongr (P.sliceChange (γ w) b)
      (adjoint (β w - (P.datum (γ w)).fieldTerm (K w))) := by
  let A : C(SpinorPair →L[ℝ] SpinorPair, SpinorPair →L[ℝ] SpinorPair) :=
    ⟨fun T => adjoint T, adjoint.continuous⟩
  refine (continuous_congr fun w => arrowCongr_adjoint_sub (P.sliceChange (γ w) b) (hβs w)
    (SliceDatum.adjoint_fieldTerm (D := P.datum (γ w)) (K' := A.comp (K w)) fun y p q =>
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm)
        (P.fieldTerm_sliceChange (γ w) b _)).2 ?_
  exact hβ.sub ((P.datum b).fieldTerm.continuous.comp (A.continuous_postcomp.comp hK))

end DataPath

end FurtherProofs.MonopoleKnot
