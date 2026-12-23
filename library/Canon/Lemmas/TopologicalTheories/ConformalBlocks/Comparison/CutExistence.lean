/-
Non-separating cuts of connected marked surfaces of positive rank.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutCurves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutRank
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.Port.Manifold.Surface.CircleLevel

/-!
# Non-separating cuts

On a connected surface with a first cohomology class which is not zero, a map to the circle
without lift has a level circle which does not separate.  Moved off finitely many points it is the
curve of a non-separating cut.

## Main results

* `FarTopology.ConformalBlocks.exists_circleMap_no_lift`: classes give maps to the circle.
* `FarTopology.ConformalBlocks.exists_nonseparating_curve`: circles off finitely many points.
* `FarTopology.ConformalBlocks.exists_surfaceCut`: non-separating cuts.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Module
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **A class which is not zero gives a map to the circle without lift.** -/
theorem exists_circleMap_no_lift {M : BordismB.ClosedOrientedManifold 2} [ConnectedSpace M.carrier]
    {a : singularCohomologyB ℤ M.carrier ℤ 1} (ha : a ≠ 0) :
    ∃ f : C(M.carrier, Circle), ¬∃ θ : C(M.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x₀⟩ : Nonempty M.carrier := inferInstance
  set ψ := singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ a with hψ
  obtain ⟨f, -, hf⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡 2)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) M.carrier)
    (AddMonoidHom.toMultiplicativeRight ψ)
  refine ⟨f, fun ⟨θ, hθ⟩ => ha ((singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀).injective ?_)⟩
  rw [map_zero, ← hψ]
  refine AddMonoidHom.ext fun γ => ?_
  have h := hf γ.toMul
  rw [Circle.map_eq_one_of_lift f θ hθ, map_one] at h
  exact congrArg Multiplicative.toAdd h.symm

/-- **A map to the circle without lift gives a circle off any finitely many points which does
not separate.** -/
theorem exists_nonseparating_curve {M : BordismB.ClosedOrientedManifold 2}
    [ConnectedSpace M.carrier] (f : C(M.carrier, Circle))
    (hf : ¬∃ θ : C(M.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x)
    {F : Set M.carrier} (hF : F.Finite) :
    ∃ γ : Port.SimpleClosedCurve (𝓡 2) M.carrier, γ.range ⊆ Fᶜ ∧
      IsPreconnected γ.rangeᶜ := by
  obtain ⟨x₀⟩ : Nonempty M.carrier := inferInstance
  let P : Port.ClosedOrientedManifold 2 :=
    { carrier := M.carrier, orientation := M.orientation.toPort }
  have : ConnectedSpace P.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨γ, hγx, hγc⟩ := Port.exists_nonseparating_curve_of_no_lift P x₀ f hf
  have hopen : IsOpen γ.rangeᶜ := γ.isCompact_range.isClosed.isOpen_compl
  have hinf : (γ.range)ᶜ.Infinite := by
    set c := chartAt (EuclideanSpace ℝ (Fin 2)) x₀
    exact ((infinite_of_mem_nhds _ ((c.isOpen_image_of_subset_source
      (c.open_source.inter hopen) inter_subset_left).mem_nhds
        ⟨x₀, ⟨mem_chart_source _ x₀, hγx⟩, rfl⟩)).of_image _).mono inter_subset_right
  have := hF.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  let y : F → M.carrier := fun z => (hinf.natEmbedding _ (e z)).1
  have hy : Function.Injective y := fun z w h =>
    e.injective (Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h)))
  obtain ⟨h, hh, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (M := M.carrier) (x := fun z : F => (z : M.carrier)) (y := y)
    (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) Subtype.val_injective hy
    (fun _ => mem_univ _) (fun _ => mem_univ _)
  let δ : Port.SimpleClosedCurve (𝓡 2) M.carrier :=
    { toFun := fun t => h.symm (γ.toFun t)
      contMDiff_toFun := h.symm.contMDiff.comp γ.contMDiff_toFun
      periodic := fun t => congrArg h.symm (γ.periodic t)
      injective_mod := fun s t hst => γ.injective_mod s t (h.symm.injective hst)
      immersion := fun t h0 => by
        rw [show (fun s => h.symm (γ.toFun s)) = ⇑h.symm ∘ γ.toFun from rfl,
          mfderiv_comp t (h.symm.mdifferentiable (by simp) _)
            (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h0
        refine γ.immersion t
          ((h.symm.mfderivToContinuousLinearEquiv (by simp) (γ.toFun t)).injective ?_)
        rw [map_zero]
        exact h0 }
  have hrange : δ.range = h.symm '' γ.range := by
    show range (h.symm ∘ γ.toFun) = h.symm '' range γ.toFun
    exact range_comp _ _
  refine ⟨δ, ?_, ?_⟩
  · rw [hrange]
    rintro _ ⟨w, hw, rfl⟩ hwF
    have := hh ⟨_, hwF⟩
    simp only [Diffeomorph.apply_symm_apply] at this
    rw [this] at hw
    exact ((hinf.natEmbedding _ (e ⟨_, hwF⟩)).2) hw
  · rw [hrange, show (h.symm '' γ.range)ᶜ = h.symm '' γ.rangeᶜ from
      (image_compl_eq h.symm.bijective).symm]
    exact hγc.image _ h.symm.continuous.continuousOn

/-- A positive rank gives a class which is not zero. -/
theorem exists_ne_zero_of_not_hasRankLE {Y : MarkedSurface} (hY : ¬ HasRankLE 0 Y) :
    ∃ a : singularCohomologyB ℤ Y.surface.carrier ℤ 1, a ≠ 0 := by
  by_contra! h
  refine hY fun x => le_of_eq ?_
  have : Y.surface.componentClasses x = ⊥ := (Submodule.eq_bot_iff _).2 fun b _ => h b
  rw [this, finrank_bot]

/-- A map to the circle without lift gives a non-separating cut. -/
theorem exists_surfaceCut_of_no_lift {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier]
    (f : C(Y.surface.carrier, Circle))
    (hf : ¬∃ θ : C(Y.surface.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x) :
    ∃ D : SurfaceCut Y, ConnectedSpace D.source.surface.carrier := by
  obtain ⟨γ, hγ, hc⟩ := exists_nonseparating_curve f hf Y.points.finite_toSet
  obtain ⟨D, hD⟩ := exists_surfaceCut_curve_eq hγ
  refine ⟨D, D.connectedSpace_source_iff.2 ?_⟩
  rw [hD, sdiff_eq, inter_comm, ← sdiff_eq]
  exact Manifold.isPreconnected_diff_finite (I := 𝓡 2)
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
    γ.isCompact_range.isClosed.isOpen_compl hc
    (fun _ _ => BoundarylessManifold.isInteriorPoint) Y.points.finite_toSet

/-- **A connected surface of positive rank has a non-separating cut.** -/
theorem exists_surfaceCut {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier]
    (hY : ¬ HasRankLE 0 Y) :
    ∃ D : SurfaceCut Y, ConnectedSpace D.source.surface.carrier := by
  obtain ⟨a, ha⟩ := exists_ne_zero_of_not_hasRankLE hY
  obtain ⟨f, hf⟩ := exists_circleMap_no_lift ha
  exact exists_surfaceCut_of_no_lift f hf

end FarTopology.ConformalBlocks
