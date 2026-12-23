import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.TorusChart

/-!
# A stabilised splitting off its handle

In a positive chart of a stabilisation the new handlebodies are those of the model, and off the
handle they are the old ones. Pushing the handle down onto the plane retracts the new surface to
the old one.

## Main definitions

* `Canon.CassonHeegaard.IsHandleChart`

## Main results

* `Canon.CassonHeegaard.IsHandleChart.exists_retraction`
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

open StabilisedModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {U V U' V' : Set M}
  {φ ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The splitting `U', V'` is `U, V` with the handle of the side chart `φ` added to `U`. -/
structure IsHandleChart (o : ManifoldOrientation (𝓡 3) M) (U V U' V' : Set M)
    (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop extends IsSideChart o U V φ where
  left_eq : U' = U ∪ φ '' unknottedHandle
  right_eq : V' = closure (V \ φ '' unknottedHandle)

/-- A stabilisation of a connected oriented manifold has a handle chart. -/
theorem IsStabilisation.exists_isHandleChart [T2Space M] [ConnectedSpace M]
    (h : IsStabilisation U V U' V') (o : ManifoldOrientation (𝓡 3) M) :
    ∃ φ, IsHandleChart o U V U' V' φ :=
  let ⟨φ, h1, h2, h3, h4, h5, h6⟩ := h.exists_positive_chart o
  ⟨φ, ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩⟩

theorem isCompact_unknottedHandle : IsCompact unknottedHandle := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (isBounded_ball.subset unknottedHandle_subset_ball)
  have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 2 := by fun_prop
  exact (isClosed_le continuous_const h2).inter
    (isClosed_le continuous_coreDistSq continuous_const)

namespace IsHandleChart

variable (hφ : IsHandleChart o U V U' V' φ)
include hφ

theorem subset_left : U ⊆ U' := hφ.left_eq ▸ subset_union_left

theorem subset_right (hV : IsClosed V) : V' ⊆ V :=
  hφ.right_eq ▸ closure_minimal sdiff_subset hV

theorem isCompact_handle : IsCompact (φ '' unknottedHandle) :=
  isCompact_unknottedHandle.image hφ.isOpenEmbedding.continuous

theorem preimage_handle_left : φ ⁻¹' U' = lower := by
  rw [hφ.left_eq, preimage_union, hφ.preimage_left,
    preimage_image_eq _ hφ.isOpenEmbedding.injective]
  rfl

theorem preimage_handle_right : φ ⁻¹' V' = upper := by
  rw [hφ.right_eq, hφ.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    hφ.isOpenEmbedding.continuous, preimage_sdiff, hφ.preimage_right,
    preimage_image_eq _ hφ.isOpenEmbedding.injective]
  rfl

theorem mem_surface_iff {v : EuclideanSpace ℝ (Fin 3)} :
    φ v ∈ U' ∩ V' ↔ v ∈ lower ∩ upper :=
  and_congr (Set.ext_iff.1 hφ.preimage_handle_left v) (Set.ext_iff.1 hφ.preimage_handle_right v)

theorem mem_left_iff {x : M} (hx : x ∉ φ '' unknottedHandle) : x ∈ U' ↔ x ∈ U := by
  simp [hφ.left_eq, hx]

theorem mem_right_iff (hV : IsClosed V) {x : M} (hx : x ∉ φ '' unknottedHandle) :
    x ∈ V' ↔ x ∈ V :=
  ⟨fun h => hφ.subset_right hV h, fun h => hφ.right_eq ▸ subset_closure ⟨h, hx⟩⟩

theorem mem_surface_iff_of_notMem (hV : IsClosed V) {x : M} (hx : x ∉ φ '' unknottedHandle) :
    x ∈ U' ∩ V' ↔ x ∈ U ∩ V :=
  and_congr (hφ.mem_left_iff hx) (hφ.mem_right_iff hV hx)

/-- A side chart of the old splitting off the handle is one of the new. -/
theorem isSideChart_of_disjoint (hV : IsClosed V) (hψ : IsSideChart o U V ψ)
    (h : Disjoint (range ψ) (φ '' unknottedHandle)) : IsSideChart o U' V' ψ := by
  have hn := fun v : EuclideanSpace ℝ (Fin 3) => disjoint_left.1 h (mem_range_self v)
  refine ⟨hψ.isOpenEmbedding, hψ.orientation, ?_, ?_⟩
  · rw [← hψ.preimage_left]
    exact ext fun v => hφ.mem_left_iff (hn v)
  · rw [← hψ.preimage_right]
    exact ext fun v => hφ.mem_right_iff hV (hn v)

/-- A side chart of the new splitting off the handle is one of the old. -/
theorem isSideChart_old_of_disjoint (hV : IsClosed V) (hψ : IsSideChart o U' V' ψ)
    (h : Disjoint (range ψ) (φ '' unknottedHandle)) : IsSideChart o U V ψ := by
  have hn := fun v : EuclideanSpace ℝ (Fin 3) => disjoint_left.1 h (mem_range_self v)
  refine ⟨hψ.isOpenEmbedding, hψ.orientation, ?_, ?_⟩
  · rw [← hψ.preimage_left]
    exact ext fun v => (hφ.mem_left_iff (hn v)).symm
  · rw [← hψ.preimage_right]
    exact ext fun v => (hφ.mem_right_iff hV (hn v)).symm

/-- The chart at the top of the handle is a side chart of the new splitting. -/
theorem isSideChart_chart : IsSideChart o U' V' (φ ∘ chart) where
  isOpenEmbedding := hφ.isOpenEmbedding.comp isOpenEmbedding_chart
  orientation := isTopologicallyOrientationPreserving_of_at
    (hφ.isOpenEmbedding.continuous.comp isOpenEmbedding_chart.continuous)
    (hφ.isOpenEmbedding.injective.comp isOpenEmbedding_chart.injective)
    ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
      isOpenEmbedding_chart.continuous.continuousOn isOpenEmbedding_chart.injective.injOn
      isOpen_univ (mem_univ _) hφ.isOpenEmbedding.continuous.continuousOn
      hφ.isOpenEmbedding.injective.injOn
      (isTopologicallyOrientationPreserving_chart.at 0)).2 (hφ.orientation.at _))
  preimage_left := by
    rw [preimage_comp, hφ.preimage_handle_left]
    exact ext fun v => chart_mem_lower_iff
  preimage_right := by
    rw [preimage_comp, hφ.preimage_handle_right]
    exact ext fun v => chart_mem_upper_iff

/-- Pushing the handle down onto the plane retracts the new surface to the old one. -/
theorem exists_retraction [T2Space M] (hV : IsClosed V) :
    ∃ r : C(↥(U' ∩ V'), ↥(U ∩ V)),
      (∀ x : ↥(U' ∩ V'), (x : M) ∉ φ '' unknottedHandle → (r x : M) = x) ∧
      ∀ x : ↥(U' ∩ V'), (x : M) ∈ range φ →
        ∃ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 ∧ (r x : M) = φ w := by
  classical
  set e := hφ.isOpenEmbedding.toOpenPartialHomeomorph φ
  let down : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => !₂[v 0, v 1, 0]
  have hdown : Continuous down := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hplane : ∀ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 → φ w ∈ U ∩ V := fun w hw =>
    ⟨hφ.preimage_left.ge hw.le, hφ.preimage_right.ge hw.ge⟩
  have hval : ∀ v, e.symm (φ v) = v := fun v => e.left_inv (mem_univ v)
  let f : ↥(U' ∩ V') → ↥(U ∩ V) := fun x =>
    if hx : (x : M) ∈ φ '' unknottedHandle then ⟨φ (down (e.symm x)), hplane _ (by simp [down])⟩
    else ⟨x, (hφ.mem_surface_iff_of_notMem hV hx).1 x.2⟩
  set A : Set ↥(U' ∩ V') := Subtype.val ⁻¹' (φ '' unknottedHandle)
  have hAc : IsClosed A := hφ.isCompact_handle.isClosed.preimage continuous_subtype_val
  have hfA : ∀ x ∈ A, (f x : M) = φ (down (e.symm x)) := fun x hx => by
    simp only [f, dif_pos (show (x : M) ∈ φ '' unknottedHandle from hx)]
  have hfn : ∀ x, x ∉ A → (f x : M) = x := fun x hx => by
    simp only [f, dif_neg (show (x : M) ∉ φ '' unknottedHandle from hx)]
  have hedge : ∀ x ∈ A ∩ closure Aᶜ, φ (down (e.symm x)) = x := by
    rintro x ⟨hx, hxc⟩
    obtain ⟨v, hv, hvx⟩ := (show (x : M) ∈ φ '' unknottedHandle from hx)
    rw [← hvx, hval]
    suffices v 2 = 0 by
      congr 1
      ext i; fin_cases i <;> simp [down, this]
    have hx' : φ v ∈ closure ((U ∩ V) \ φ '' unknottedHandle) := hvx ▸
      map_mem_closure continuous_subtype_val hxc fun y hy =>
        ⟨(hφ.mem_surface_iff_of_notMem hV hy).1 y.2, hy⟩
    have hcl : v ∈ closure (φ ⁻¹' (U ∩ V)) := closure_mono (preimage_mono sdiff_subset)
      ((hφ.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
        hφ.isOpenEmbedding.continuous _).le hx')
    rw [preimage_inter, hφ.preimage_left, hφ.preimage_right] at hcl
    have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 2 := by fun_prop
    exact le_antisymm
      (closure_minimal inter_subset_left (isClosed_le h2 continuous_const) hcl)
      (closure_minimal inter_subset_right (isClosed_le continuous_const h2) hcl)
  have hf : Continuous f := by
    refine continuous_induced_rng.2 ?_
    rw [← continuousOn_univ, show (univ : Set ↥(U' ∩ V')) = A ∪ closure Aᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ A)).imp id fun h => subset_closure h).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hAc isClosed_closure
    · refine ContinuousOn.congr (f := fun x : ↥(U' ∩ V') => φ (down (e.symm x))) ?_ hfA
      refine hφ.isOpenEmbedding.continuous.comp_continuousOn (hdown.comp_continuousOn ?_)
      refine e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun x hx => ?_
      obtain ⟨v, -, hv⟩ := (show (x : M) ∈ φ '' unknottedHandle from hx)
      exact ⟨v, mem_univ v, hv⟩
    · refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
      by_cases hxA : x ∈ A
      · exact (hfA x hxA).trans (hedge x ⟨hxA, hx⟩)
      · exact hfn x hxA
  refine ⟨⟨f, hf⟩, fun x hx => hfn x hx, fun x ⟨v, hv⟩ => ?_⟩
  by_cases hxA : x ∈ A
  · exact ⟨down (e.symm x), by simp [down], hfA x hxA⟩
  · have h := hv.symm ▸ ((hφ.mem_surface_iff_of_notMem hV hxA).1 x.2 : (x : M) ∈ U ∩ V)
    exact ⟨v, le_antisymm (hφ.preimage_left.le h.1) (hφ.preimage_right.le h.2),
      (hfn x hxA).trans hv.symm⟩

end IsHandleChart

end Canon.CassonHeegaard

end
