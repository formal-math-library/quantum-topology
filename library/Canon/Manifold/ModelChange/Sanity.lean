import Canon.Manifold.ModelChange

/-!
# Checks for the change of model space

The charts of `Manifold.ModelChange ψ M h` are computed in three cases: the identity change, two
changes in a row, and the model space `H` itself, which gets the single chart `ψ`. The identity
diffeomorphism is inverted, and the boundary is followed through the change.
-/

namespace Manifold

namespace ModelChangeSanity

open scoped Manifold ContDiff Topology
open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {H'' : Type*} [TopologicalSpace H'']
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The hypothesis of `ModelChange` for the identity of the model space. -/
theorem chartAt_mem_source_refl (x : M) :
    chartAt H x x ∈ (OpenPartialHomeomorph.refl H).source :=
  mem_univ _

/-- Changing the model along the identity of `H` does not change the preferred charts. -/
theorem chartAt_refl
    (x : ModelChange (OpenPartialHomeomorph.refl H) M (chartAt_mem_source_refl M)) :
    chartAt H x = chartAt H (M := M) x := by
  rw [ModelChange.chartAt_eq, OpenPartialHomeomorph.trans_refl]

/-- Changing the model along the identity of `H` does not change the atlas. -/
theorem atlas_refl :
    atlas H (ModelChange (OpenPartialHomeomorph.refl H) M (chartAt_mem_source_refl M)) =
      atlas H M := by
  ext e
  rw [ModelChange.mem_atlas_iff]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    rwa [OpenPartialHomeomorph.trans_refl]
  · intro he
    exact ⟨e, he, OpenPartialHomeomorph.trans_refl e⟩

/-- After two changes of model in a row, the preferred charts are those of `M` followed by the
composite of the two partial homeomorphisms. -/
theorem chartAt_chartAt (ψ : OpenPartialHomeomorph H H') (ψ' : OpenPartialHomeomorph H' H'')
    (h : ∀ x : M, chartAt H x x ∈ ψ.source)
    (h' : ∀ x : ModelChange ψ M h, chartAt H' x x ∈ ψ'.source) (x : M) :
    chartAt H'' (ModelChange.equiv ψ' _ h' (ModelChange.equiv ψ M h x)) =
      chartAt H x ≫ₕ (ψ ≫ₕ ψ') :=
  OpenPartialHomeomorph.trans_assoc _ _ _

/-- Each chart of `ModelChange ψ M h` has the domain of a chart of `M`, cut down to the points
that the chart sends into the source of `ψ`; in particular it is no larger. -/
theorem chartAt_source_subset (ψ : OpenPartialHomeomorph H H')
    (h : ∀ x : M, chartAt H x x ∈ ψ.source) (x : ModelChange ψ M h) :
    (chartAt H' x).source ⊆ (chartAt H (M := M) x).source := by
  rw [ModelChange.chartAt_source]
  exact inter_subset_left

/-- The model space `H`, charted over `H'` along `ψ`, has the single chart `ψ`. -/
theorem chartAt_model (ψ : OpenPartialHomeomorph H H')
    (h : ∀ x : H, chartAt H x x ∈ ψ.source) (x : H) :
    chartAt H' (ModelChange.equiv ψ H h x) = ψ := by
  change chartAt H x ≫ₕ ψ = ψ
  rw [chartAt_self_eq, OpenPartialHomeomorph.refl_trans]

/-- The hypothesis of `ModelChange` for the model space `H` itself says that `ψ` is defined
everywhere. -/
theorem forall_chartAt_mem_source_model_iff (ψ : OpenPartialHomeomorph H H') :
    (∀ x : H, chartAt H x x ∈ ψ.source) ↔ ψ.source = univ := by
  simp [chartAt_self_eq, eq_univ_iff_forall]

/-- The hypothesis of `ModelChange` fails on a nonempty space for a partial homeomorphism with
empty source. -/
theorem not_forall_chartAt_mem_source [Nonempty M] (ψ : OpenPartialHomeomorph H H')
    (hψ : ψ.source = ∅) : ¬ ∀ x : M, chartAt H x x ∈ ψ.source := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have := h x
  rw [hψ] at this
  exact this

/-- The homeomorphism onto `ModelChange ψ M h` is the identity map, so that `ModelChange ψ M h`
has the topology of `M`. -/
theorem isOpen_image_homeomorph_iff (ψ : OpenPartialHomeomorph H H')
    (h : ∀ x : M, chartAt H x x ∈ ψ.source) (s : Set M) :
    IsOpen (ModelChange.homeomorph ψ M h '' s) ↔ IsOpen s :=
  (ModelChange.homeomorph ψ M h).isOpen_image

section Smooth

variable (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H') {n : WithTop ℕ∞}
  {ψ : OpenPartialHomeomorph H H'} [IsManifold I n M]

/-- The inverse of the diffeomorphism onto `ModelChange ψ M h` is the identity map. -/
theorem diffeomorph_symm_apply (hψ : ContMDiffOn I I' n ψ ψ.source)
    (hψ' : ContMDiffOn I' I n ψ.symm ψ.target) (h : ∀ x : M, chartAt H x x ∈ ψ.source)
    (y : ModelChange ψ M h) :
    (ModelChange.diffeomorph I I' hψ hψ' M h).symm y = (ModelChange.equiv ψ M h).symm y :=
  rfl

/-- The identity map from `M` to `ModelChange ψ M h` is `C^n`. -/
theorem contMDiff_equiv (hψ : ContMDiffOn I I' n ψ ψ.source)
    (hψ' : ContMDiffOn I' I n ψ.symm ψ.target) (h : ∀ x : M, chartAt H x x ∈ ψ.source) :
    ContMDiff I I' n (ModelChange.equiv ψ M h) :=
  (ModelChange.diffeomorph I I' hψ hψ' M h).contMDiff

/-- The identity map from `ModelChange ψ M h` to `M` is `C^n`. -/
theorem contMDiff_equiv_symm (hψ : ContMDiffOn I I' n ψ ψ.source)
    (hψ' : ContMDiffOn I' I n ψ.symm ψ.target) (h : ∀ x : M, chartAt H x x ∈ ψ.source) :
    ContMDiff I' I n (ModelChange.equiv ψ M h).symm :=
  (ModelChange.diffeomorph I I' hψ hψ' M h).symm.contMDiff

/-- A manifold without boundary stays without boundary under a change of model. -/
theorem boundary_eq_empty (hψ : ContMDiffOn I I' n ψ ψ.source)
    (hψ' : ContMDiffOn I' I n ψ.symm ψ.target) (h : ∀ x : M, chartAt H x x ∈ ψ.source)
    (hn : n ≠ 0) [BoundarylessManifold I M] : I'.boundary (ModelChange ψ M h) = ∅ := by
  rw [ModelChange.boundary_eq hψ hψ' hn M h, ModelWithCorners.Boundaryless.boundary_eq_empty,
    image_empty]

/-- A point of `M` is a boundary point of `ModelChange ψ M h` exactly when it is one of `M`. -/
theorem mem_boundary_iff (hψ : ContMDiffOn I I' n ψ ψ.source)
    (hψ' : ContMDiffOn I' I n ψ.symm ψ.target) (h : ∀ x : M, chartAt H x x ∈ ψ.source)
    (hn : n ≠ 0) (x : M) :
    ModelChange.equiv ψ M h x ∈ I'.boundary (ModelChange ψ M h) ↔ x ∈ I.boundary M := by
  rw [ModelChange.boundary_eq hψ hψ' hn M h]
  exact (ModelChange.equiv ψ M h).injective.mem_set_image

end Smooth

end ModelChangeSanity

end Manifold
