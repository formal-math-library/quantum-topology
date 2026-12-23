import Canon.Other.Proofs.Lemmas.Manifold.Double.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.Double

/-!
# Existence of doubles

A compact oriented smooth 3-manifold with boundary has a smooth oriented double: the hypersurface
`t² = τ x` of its product with the line, for a boundary function `τ`.

## Main results

* `Canon.exists_isDouble`: existence;
* `Canon.IsDouble.connectedSpace`: the double of a connected manifold with boundary is connected.
-/

noncomputable section

open Set Filter Module Topology
open scoped Manifold ContDiff

namespace Canon

/-- A double of a connected manifold with non-empty boundary is connected. -/
theorem IsDouble.connectedSpace {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M] [ConnectedSpace M]
    {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin n)) D]
    [IsManifold (𝓡 n) 1 D] {o : ManifoldOrientation (𝓡∂ n) M}
    {oD : ManifoldOrientation (𝓡 n) D} (h : IsDouble o oD)
    (hb : ((𝓡∂ n).boundary M).Nonempty) : ConnectedSpace D := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨x, hx⟩ := hb
  rw [connectedSpace_iff_univ, ← h.union_eq]
  exact (isConnected_range h.isClosedEmbedding_left.continuous).union
    ⟨i x, ⟨x, rfl⟩, x, (h.eq_on_boundary x hx).symm⟩
    (isConnected_range h.isClosedEmbedding_right.continuous)

namespace SquareRootGraph

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : ManifoldOrientation (𝓡∂ 3) M} {τ : M → ℝ}

/-- The sheets carry the orientation of the manifold and the opposite one. -/
theorem isTopologicallyOrientationPreserving_sheet (hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ)
    (hτ0 : ∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ manifoldBoundary 3 M))
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (SquareRootGraph τ)]
    (hat : ∀ Ψ ∈ atlas (EuclideanSpace ℝ (Fin 3)) (SquareRootGraph τ), IsSheetChart o Ψ)
    [IsManifold (𝓡 3) ∞ (SquareRootGraph τ)]
    {oD : ManifoldOrientation (𝓡 3) (SquareRootGraph τ)}
    (hoD : ∀ z, oD.orient z = euclideanOrientation 3) (s : Bool) :
    IsTopologicallyOrientationPreserving (bif s then o else -o) oD (sheet τ s) := by
  refine ⟨continuous_sheet hτ.continuous s, fun x hx => ?_⟩
  have hτx : 0 < τ x := lt_of_le_of_ne (hτ0 x).1 fun h => by
    have hb := (hτ0 x).2.1 h.symm
    rw [manifoldBoundary_eq_boundary] at hb
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hx
  set z := sheet τ s x
  set Ψ := chartAt (EuclideanSpace ℝ (Fin 3)) z
  set o' : ManifoldOrientation (𝓡∂ 3) M := bif s then o else -o
  have hzs : z ∈ Ψ.source := mem_chart_source _ z
  have hΨ := hat Ψ (chart_mem_atlas _ z)
  set φ : EuclideanSpace ℝ (Fin 3) → M := fun u => (Ψ.symm u).1.1
  set f : M → EuclideanSpace ℝ (Fin 3) := fun y => Ψ (sheet τ s y)
  have hroot : 0 < √(max (τ x) 0) := Real.sqrt_pos.2 (lt_max_of_lt_left hτx)
  have hφ : PreservesOrientationAt (standardOrientation 3) o' φ (f x) := by
    cases hs : s <;> simp only [o', hs, cond_true, cond_false]
    · refine hΨ.reversing _ (Ψ.map_source hzs) ?_
      rw [Ψ.left_inv hzs]
      simp [z, sheet, hs, hroot]
    · refine hΨ.preserving _ (Ψ.map_source hzs) ?_
      rw [Ψ.left_inv hzs]
      simp [z, sheet, hs, hroot]
  set W : Set M := sheet τ s ⁻¹' Ψ.source
  have hW : IsOpen W := Ψ.open_source.preimage (continuous_sheet hτ.continuous s)
  have hf : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ f x := by
    obtain ⟨O, F, hO, hF, hΨF⟩ := hΨ.smooth
    have hmax : ∀ y, max (τ y) 0 = τ y := fun y => max_eq_left (hτ0 y).1
    have hsq : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => √(τ y)) x :=
      ((Real.contDiffAt_sqrt (n := ∞) hτx.ne').contMDiffAt).comp x (hτ x)
    have hsec : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, ℝ)) ∞ (fun y => (sheet τ s y).1) x := by
      cases hs : s <;> simp only [sheet, hmax, cond_true, cond_false]
      · exact contMDiffAt_id.prodMk hsq.neg
      · exact contMDiffAt_id.prodMk hsq
    refine (((hF.contMDiffAt (hO.mem_nhds (hΨF _ hzs).1)).comp x hsec).congr_of_eventuallyEq ?_)
    filter_upwards [hW.mem_nhds hzs] with y hy using (hΨF _ hy).2
  have hfd : MDifferentiableAt (𝓡∂ 3) (𝓡 3) f x := hf.mdifferentiableAt (by simp)
  have hid : φ ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [hW.mem_nhds hzs] with y hy
    simp only [φ, f, Function.comp_apply]
    rw [Ψ.left_inv hy]
    rfl
  have hfo : PreservesOrientationAt o' (standardOrientation 3) f x :=
    hφ.of_comp_left ((preservesOrientationAt_id x).congr hid)
      (((contMDiff_fst.comp_contMDiffOn hΨ.smooth_symm).contMDiffAt
        (Ψ.open_target.mem_nhds (Ψ.map_source hzs))).mdifferentiableAt (by simp)) hfd
  have hb : Function.Bijective (differential (𝓡∂ 3) (𝓡 3) f x).toLinearMap := hfo.bijective
  set L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  refine ⟨L, by rw [hoD]; exact hfo, ?_⟩
  set e := extChartAt (𝓡∂ 3) x
  have hext : (fun v => L.symm (extChartAt (𝓡 3) (sheet τ s x) (sheet τ s (e.symm v)))) =
      fun v => L.symm (f (e.symm v)) := by
    funext v
    simp [f, Ψ, z]
  rw [hext]
  have he0 : e x ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.1 hx
  have hd : HasFDerivAt (fun v => f (e.symm v)) (differential (𝓡∂ 3) (𝓡 3) f x) (e x) := by
    have h := hfd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_self_apply, Function.comp_def] at h
    refine HasFDerivWithinAt.hasFDerivAt (s := range (𝓡∂ 3)) ?_
      (mem_interior_iff_mem_nhds.1 (interior_mono (extChartAt_target_subset_range x) he0))
    exact h
  have hLd : HasFDerivAt (fun v => L.symm (f (e.symm v)))
      ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (e x) :=
    (L.symm.hasFDerivAt.comp _ hd).congr_fderiv
      (ContinuousLinearMap.ext fun v => L.symm_apply_apply v)
  refine (isOrientationPreservingAt_iff_det_pos hLd ?_).2 (by simp [ContinuousLinearMap.det])
  have hT : IsOpen (interior e.target ∩ e.symm ⁻¹' W) :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hW
  filter_upwards [hT.mem_nhds ⟨he0, by
    rw [mem_preimage, e.left_inv (mem_extChartAt_source x)]; exact hzs⟩] with v hv
  refine L.symm.continuous.continuousAt.comp ?_
  refine (ContinuousOn.comp (g := f) (t := W) ?_
    ((continuousOn_extChartAt_symm x).mono (inter_subset_left.trans interior_subset))
    fun u hu => hu.2).continuousAt (hT.mem_nhds hv)
  exact Ψ.continuousOn.comp (continuous_sheet hτ.continuous s).continuousOn fun y hy => hy

end SquareRootGraph

open SquareRootGraph in
/-- A compact oriented smooth 3-manifold with boundary has a double which is a closed oriented
smooth manifold. -/
theorem exists_isDouble (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : ManifoldOrientation (𝓡∂ 3) M) :
    ∃ D : ClosedOrientedManifold 3, IsDouble o D.orientation := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology (Subtype _))
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨τ, hτ, hτ0, hτd⟩ := exists_boundaryFunction (M := M)
  choose Ψ hΨs hΨ using fun z => exists_isSheetChart (o := o) hτ hτ0 hτd z
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (SquareRootGraph τ) :=
    { atlas := range Ψ
      chartAt := Ψ
      mem_chart_source := hΨs
      chart_mem_atlas := mem_range_self }
  have hat : ∀ Φ ∈ atlas (EuclideanSpace ℝ (Fin 3)) (SquareRootGraph τ), IsSheetChart o Φ := by
    rintro _ ⟨z, rfl⟩
    exact hΨ z
  obtain ⟨hman, oD, hoD⟩ := exists_orientation hτ hτ0 hat
  have hc : ∀ s, Continuous (sheet τ s) := continuous_sheet hτ.continuous
  have hun : range (sheet τ true) ∪ range (sheet τ false) = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases le_total 0 z.1.2 with h | h
    · exact .inl ⟨_, (sheet_fst_eq z).1 h⟩
    · exact .inr ⟨_, (sheet_fst_eq z).2 h⟩
  have : CompactSpace (SquareRootGraph τ) :=
    ⟨hun ▸ (isCompact_range (hc true)).union (isCompact_range (hc false))⟩
  have hinj : ∀ s, Function.Injective (sheet τ s) := fun s a b h =>
    congrArg (fun z : SquareRootGraph τ => z.1.1) h
  refine ⟨⟨SquareRootGraph τ, oD⟩, sheet τ true, sheet τ false,
    (hc true).isClosedEmbedding (hinj true), (hc false).isClosedEmbedding (hinj false),
    isTopologicallyOrientationPreserving_sheet hτ hτ0 hat hoD true,
    isTopologicallyOrientationPreserving_sheet hτ hτ0 hat hoD false, hun, ?_, ?_⟩
  · rw [← manifoldBoundary_eq_boundary]
    ext z
    constructor
    · rintro ⟨⟨a, rfl⟩, b, hb⟩
      obtain rfl : b = a := congrArg (fun z : SquareRootGraph τ => z.1.1) hb
      refine ⟨b, (hτ0 b).2.1 (le_antisymm ?_ (hτ0 b).1), rfl⟩
      have := congrArg (fun z : SquareRootGraph τ => z.1.2) hb
      simp only [sheet, cond_true, cond_false, neg_eq_self] at this
      exact le_max_left _ _ |>.trans (Real.sqrt_eq_zero'.1 this)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, a, by simp [sheet, (hτ0 a).2.2 ha]⟩
  · intro a ha
    rw [← manifoldBoundary_eq_boundary] at ha
    simp [sheet, (hτ0 a).2.2 ha]

end Canon
