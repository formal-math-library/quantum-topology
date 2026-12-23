/-
The numbers of points of a curve on the chain of a brane do not change by a shift of the curve.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.SkeinCount.Shift.Map

/-!
# Shifted curves

Shift a curve along `Jν` near its boundary.  If it leaves the four-chain at its boundary, as
holomorphic curves do, then the shifted curve meets the chain only near the interior points where
the curve itself does.  So the linking numbers are the numbers of these points.

## Main definitions

* `SkeinsOnBranes.NodalMap.LeavesChain`: curves that leave the chain at their boundary.

## Main results

* `SkeinsOnBranes.NodalMap.LeavesChain.shiftNumber_eq`: the numbers of the shifted curve.
* `SkeinsOnBranes.NodalMap.LeavesChain.existsUnique_isShiftNumber`: they are determined.
* `SkeinsOnBranes.NodalMap.leavesChain_of_isHolomorphicOn`: holomorphic curves leave the chain.
* `SkeinsOnBranes.NodalMap.leavesChain_of_boundary_eq_empty`: so do closed curves.
-/

open scoped Manifold Topology ContDiff
open Set Filter

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P} {u : NodalMap E X}

/-- The curve `u` **leaves the chain at its boundary**: its boundary lies on the Lagrangian and
meets the chain in the boundary of the chain only, and there the form pairs the direction in which
`u` leaves the Lagrangian with the plane spanned by the boundary and `ξ` in another way than the
direction of the chain. -/
def LeavesChain (u : NodalMap E X) (B : BraneFamily σ IM M) (s : P) : Prop :=
  B.LeavesChain s u.toFun

theorem IsShift.shiftsBoundary {K : Set u.carrier} {Φ : ℝ × u.carrier → X}
    (h : u.IsShift B s K Φ) : B.ShiftsBoundary s u.toFun Φ :=
  ⟨h.1, h.2.1, fun p hp => by
    obtain ⟨m, τ, ν, hm, hτ, hν, hV⟩ := h.2.2.2 p hp
    exact ⟨m, τ, ν, hm, hτ, ⟨hν.1, hν.2.1, hν.2.2.1⟩, hV⟩⟩

theorem IsShift.mono {K K' : Set u.carrier} {Φ : ℝ × u.carrier → X} (h : u.IsShift B s K Φ)
    (hK : K ⊆ K') : u.IsShift B s K' Φ :=
  ⟨h.1, h.2.1, fun t p hp => h.2.2.1 t p fun hp' => hp (hK hp'), h.2.2.2⟩

/-- **Shifts along `Jν` do not change the numbers of points on the chain**, if the curve leaves the
chain at its boundary. -/
theorem LeavesChain.isShiftNumber [T2Space X] (h : u.LeavesChain B s)
    (c : B.Chain → ConnectedComponents M) :
    u.IsShiftNumber B s c (u.chainCount B s c u.toFun) := by
  obtain ⟨K, hK, h⟩ := BraneFamily.LeavesChain.exists_intersectionSign_eq h u.orientation
    B.chainOrientation B.ambientOrientation
  refine ⟨K, hK, fun Φ hΦ => (h Φ hΦ.shiftsBoundary hΦ.2.2.1).mono fun t ht _ =>
    finsum_congr fun q => ?_⟩
  split_ifs with hq
  · rw [ht q.1 hq q.2]
  · rfl

/-- **The numbers of the shifted curve are determined**, if the curve leaves the chain at its
boundary, is transverse to it elsewhere, and has a shift in each neighbourhood of its boundary. -/
theorem LeavesChain.existsUnique_isShiftNumber [T2Space X] (h : u.LeavesChain B s)
    (hu : ∀ p ∈ (𝓡∂ 2).interior u.carrier, ∀ w, u.toFun p = B.chainMap s w → Function.Surjective
      (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s) p w))
    (hΦ : ∀ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary u.carrier), ∃ Φ, u.IsShift B s K Φ)
    (c : B.Chain → ConnectedComponents M) : ∃! N, u.IsShiftNumber B s c N := by
  obtain ⟨K₁, hK₁, h₁⟩ := BraneFamily.LeavesChain.exists_transverse h hu
  obtain ⟨K₂, hK₂, h₂⟩ := h.isShiftNumber c
  refine ⟨_, ⟨K₂, hK₂, h₂⟩, fun N ⟨K, hK, hN⟩ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := hΦ (K ∩ (K₁ ∩ K₂)) (inter_mem hK (inter_mem hK₁ hK₂))
  obtain ⟨t, ht, ht₁, ht₂⟩ := ((h₁ Φ hΦ.shiftsBoundary fun t p hp => hΦ.2.2.1 t p fun h =>
    hp h.2.1).and ((hN Φ (hΦ.mono inter_subset_left)).and
      (h₂ Φ (hΦ.mono (inter_subset_right.trans inter_subset_right))))).exists
  exact (ht₁ ht).symm.trans (ht₂ ht)

/-- **The linking numbers are the numbers of interior points on the chain**, if the curve leaves the
chain at its boundary. -/
theorem LeavesChain.shiftNumber_eq [T2Space X] (h : u.LeavesChain B s)
    (c : B.Chain → ConnectedComponents M) :
    u.shiftNumber B s c = u.chainCount B s c u.toFun := by
  unfold shiftNumber
  split_ifs with h'
  · exact (h'.choose_spec.2 _ (h.isShiftNumber c)).symm
  · rfl

/-- A curve which is holomorphic along its boundary leaves the chain there, if the direction of the
chain is dual to `Jξ`. -/
theorem leavesChain_of_isHolomorphicOn
    (hL : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)))
    (hC : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ w, u.toFun p = B.chainMap s w →
      w ∈ range B.boundaryParam)
    (hξ : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, B.map s m = u.toFun p →
      LinearIndependent ℝ ![u.partialDeriv p 1,
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))])
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJ : (σ s).IsTamed J)
    (hB : ∀ m, ∃ k : ℝ, ∀ w : TangentSpace IM m, (σ s).toFun (B.map s m)
      ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w,
        J (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))] =
      k * (B.metric s).inner m (B.vectorField s m) w)
    (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary u.carrier)) : u.LeavesChain B s :=
  BraneFamily.leavesChain_of_isHolomorphic hL hC hξ hJ hB hu

/-- Closed curves leave the chain, as they have no boundary. -/
theorem leavesChain_of_boundary_eq_empty (h : (𝓡∂ 2).boundary u.carrier = ∅) :
    u.LeavesChain B s :=
  ⟨h ▸ mapsTo_empty _ _, fun _ hp => absurd (h ▸ hp) (notMem_empty _)⟩

section Radial

variable [T2Space X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ}

/-- **The linking numbers of a curve with a radial brane** are the numbers of its interior points on
the parts of the chain, if it leaves the chain at its boundary. -/
theorem LeavesChain.linkingNumber_eq {B : RadialBraneFamily σ IM M}
    (h : u.LeavesChain B.toBraneFamily s) :
    u.linkingNumber B s = u.chainCount B.toBraneFamily s B.chainComponent u.toFun :=
  h.shiftNumber_eq B.chainComponent

omit [T2Space X]

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Transverse curves that are holomorphic along their boundary leave the chain there, if the
direction of the chain is dual to `Jξ`. -/
theorem IsTransverse.leavesChain_of_dual (h : u.IsTransverse B s) (hJ : (σ s).IsTamed J)
    (hB : ∀ (m : M) (w : TangentSpace IM m), (σ s).toFun (B.map s m)
      ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w,
        J (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))] =
      (B.metric s).inner m (B.vectorField s m) w)
    (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary u.carrier)) : u.LeavesChain B s :=
  leavesChain_of_isHolomorphicOn h.1
    (fun p hp w hw => (h.2.1 p ⟨hp, notMem_empty p⟩).1.2.2 w hw.symm)
    (fun p hp => (h.2.1 p ⟨hp, notMem_empty p⟩).2) hJ
    (fun m => ⟨1, fun w => (hB m w).trans (one_mul _).symm⟩) hu

/-- Transverse curves that are holomorphic along their boundary, for a compatible `J`, leave the
chain there. -/
theorem IsTransverse.leavesChain (h : u.IsTransverse B s) (hB : B.IsCompatible s J)
    (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary u.carrier)) :
    u.LeavesChain B s :=
  leavesChain_of_isHolomorphicOn h.1
    (fun p hp w hw => (h.2.1 p ⟨hp, notMem_empty p⟩).1.2.2 w hw.symm)
    (fun p hp => (h.2.1 p ⟨hp, notMem_empty p⟩).2) hB.isTamed hB.exists_form_eq hu

/-- Transverse curves whose boundary is orthogonal to the vector field leave the chain there. -/
theorem IsTransverse.leavesChain_of_orthogonal (h : u.IsTransverse B s)
    (h' : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, B.map s m = u.toFun p → ∀ τ : TangentSpace IM m,
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m τ) = u.partialDeriv p 1 →
        (B.metric s).inner m (B.vectorField s m) τ = 0) : u.LeavesChain B s := by
  refine ⟨h.1, fun p hp => ⟨fun w hw =>
    (h.2.1 p ⟨hp, notMem_empty p⟩).1.2.2 w hw.symm, fun m hm τ hτ => ?_⟩⟩
  obtain ⟨⟨h1, -⟩, h2⟩ := h.2.1 p ⟨hp, notMem_empty p⟩
  have h3 : B.vectorField s m ≠ 0 := fun h0 => (h2 m hm).ne_zero 1
    ((congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) m) h0).trans (map_zero _))
  rw [h' p hp m hm τ hτ, zero_mul]
  refine (mul_pos ((B.metric s).pos m _ h3) ?_).ne
  rw [← hm] at h1
  exact h1.trans_eq
    (congrArg (fun v : E => (σ s).toFun (B.map s m) ![v, u.partialDeriv p 0]) hτ.symm)

end Radial

end SkeinsOnBranes.NodalMap
