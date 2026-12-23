/-
Stability of holomorphic curves.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.SkeinCount.StableArea

/-!
# Holomorphic curves and stability

A component of a holomorphic map has symplectic area zero exactly if the map is constant on it.  So
for holomorphic maps stability and bareness have their usual sense.

## Main results

* `SkeinsOnBranes.NodalMap.componentArea_eq_zero_iff`: the components of area zero.
* `SkeinsOnBranes.NodalMap.isBare_iff`: bare holomorphic maps have no components of area zero.
* `SkeinsOnBranes.exists_curve_iff_of_isHolomorphicOn`: a holomorphic map is a stable map exactly if
  the components on which it is constant are stable curves.
-/

open Set
open scoped Manifold ContDiff Topology

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {u : NodalMap E X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

namespace NodalMap

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The components of the domain are open. -/
private theorem isOpen_component (p : u.carrier) : IsOpen (connectedComponent p) := by
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  exact isOpen_connectedComponent

/-- A map whose derivative vanishes on a component is constant there. -/
private theorem eq_of_mfderiv_eq_zero {p : u.carrier}
    (h : ∀ q ∈ connectedComponent p, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q = 0) {q : u.carrier}
    (hq : q ∈ connectedComponent p) : u.toFun q = u.toFun p := by
  have hd := u.contMDiff_toFun.mdifferentiable (by simp)
  have hloc : IsLocallyConstant fun q : connectedComponent p => u.toFun q := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_
    set c := extChartAt 𝓘(ℝ, E) (u.toFun q)
    have hU : IsOpen (connectedComponent p ∩ u.toFun ⁻¹' c.source) :=
      (isOpen_component p).inter
        ((isOpen_extChartAt_source _).preimage u.contMDiff_toFun.continuous)
    have hc : ∀ y ∈ connectedComponent p ∩ u.toFun ⁻¹' c.source,
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (u.toFun y) := fun y hy =>
      mdifferentiableAt_extChartAt ((extChartAt_source 𝓘(ℝ, E) (u.toFun q)) ▸ hy.2)
    have h1 := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2) hU (s := c ∘ u.toFun)
      (fun y hy => (hc y hy).comp y (hd y))
      (fun y hy => by
        rw [mfderiv_comp y (hc y hy) (hd y), h y hy.1]
        exact ContinuousLinearMap.comp_zero _) ⟨q.2, mem_extChartAt_source _⟩
    have h2 : ∀ᶠ y in 𝓝 (q : u.carrier), u.toFun y = u.toFun q := by
      filter_upwards [h1, hU.mem_nhds ⟨q.2, mem_extChartAt_source _⟩] with y hy hy'
      exact c.injOn hy'.2 (mem_extChartAt_source _) hy
    exact (continuous_subtype_val.tendsto q).eventually h2
  have : PreconnectedSpace (connectedComponent p) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  exact hloc.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨p, mem_connectedComponent⟩

open Classical in
/-- **Components of area zero.**  A component of a holomorphic map has symplectic area zero exactly
if the map is constant on it. -/
theorem componentArea_eq_zero_iff (hJ : σ.IsTamed J) (hu : u.IsHolomorphicOn J univ)
    (p : u.carrier) : u.componentArea σ p = 0 ↔
      ∀ q ∈ connectedComponent p, u.toFun q = u.toFun p := by
  have hd (q : u.carrier) : σ.toFun (u.toFun q) ![u.partialDeriv q 1, u.partialDeriv q 0] =
      σ.toFun (u.toFun q) ![u.partialDeriv q 1, J (u.toFun q) (u.partialDeriv q 1)] := by
    rw [hu q (mem_univ q)]
  constructor
  · intro h0 q hq
    refine eq_of_mfderiv_eq_zero (fun q hq => ?_) hq
    have h1 : u.partialDeriv q 1 = 0 := by
      by_contra h1
      refine (componentArea_pos (σ := σ) (u := u) (p := p) (fun q _ => ?_)
        ⟨q, hq, (hJ (u.toFun q) _ h1).trans_eq (hd q).symm⟩).ne' h0
      by_cases h2 : u.partialDeriv q 1 = 0
      · refine (((σ.toFun (u.toFun q)).map_coord_zero (0 : Fin 2) ?_)).ge
        exact h2
      · exact (hJ (u.toFun q) _ h2).le.trans_eq (hd q).symm
    have h2 : u.partialDeriv q 0 = 0 := by
      rw [hu q (mem_univ q), h1]
      exact map_zero _
    refine ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 2)) => ?_
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k
      fin_cases k <;> simp
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q
    have h3 : D v = v 0 • u.partialDeriv q 0 + v 1 • u.partialDeriv q 1 :=
      (congrArg D hv).trans ((map_add D _ _).trans (congrArg₂ _ (map_smul D _ _) (map_smul D _ _)))
    exact h3.trans (by rw [h1, h2, smul_zero, smul_zero, add_zero]; rfl)
  · intro h
    have h0 : (fun q => if q ∈ connectedComponent p then
        Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun q else 0) = fun _ => 0 := by
      refine funext fun q => ite_eq_right_iff.2 fun hq => ContinuousAlternatingMap.ext fun v => ?_
      have h1 : u.toFun =ᶠ[𝓝 q] fun _ => u.toFun p :=
        Filter.eventually_of_mem ((isOpen_component p).mem_nhds hq) h
      have h2 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (v 0) = 0 := by
        rw [h1.mfderiv_eq, mfderiv_const]
        rfl
      exact (σ.toFun (u.toFun q)).map_coord_zero 0 h2
    refine (congrArg (Manifold.integral (𝓡∂ 2) u.orientation) h0).trans ?_
    unfold Manifold.integral
    split_ifs
    · exact (finsum_congr fun c => (MeasureTheory.integral_congr_ae
        (.of_forall fun y => smul_zero _)).trans (MeasureTheory.integral_zero _ _)).trans
          finsum_zero
    · rfl

/-- **Bare curves.**  A holomorphic map is bare exactly if it has no component of area zero. -/
theorem isBare_iff (hJ : σ.IsTamed J) (hu : u.IsHolomorphicOn J univ) :
    u.IsBare ↔ ∀ p, u.componentArea σ p ≠ 0 :=
  forall_congr' fun p => by
    rw [Ne, componentArea_eq_zero_iff hJ hu]
    push Not
    exact Iff.rfl

end NodalMap

/-- **Stable maps.**  A holomorphic map is a stable map to `(X, L)` exactly if its boundary goes to
`L`, with the elliptic nodes, and every component on which it is constant is a stable curve. -/
theorem exists_curve_iff_of_isHolomorphicOn [FiniteDimensional ℝ E] {L : Set X}
    (hJ : σ.IsTamed J) (hu : u.IsHolomorphicOn J univ) :
    (∃ v : Curve σ L, v.toNodalMap = u) ↔ MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) L ∧
      (∀ p, s(p, p) ∈ u.nodes → u.toFun p ∈ L) ∧
        ∀ p, (∀ q ∈ connectedComponent p, u.toFun q = u.toFun p) → u.IsStableComponent p := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.mapsTo_boundary, v.mapsTo_elliptic, fun p hp =>
      v.isStable p ((NodalMap.componentArea_eq_zero_iff hJ hu p).2 hp)⟩
  · exact fun h => ⟨{ u with
      mapsTo_boundary := h.1
      mapsTo_elliptic := h.2.1
      isStable := fun p hp => h.2.2 p ((NodalMap.componentArea_eq_zero_iff hJ hu p).1 hp) }, rfl⟩

end SkeinsOnBranes
