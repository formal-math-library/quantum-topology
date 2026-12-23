import Canon.Models.InvarianceOfDomain.Header

noncomputable section

open Set

namespace InvarianceOfDomain

variable {n : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

omit [ChartedSpace E M] [ChartedSpace F N] in
/-- Hatcher 2B.3 in charts: for `W` open inside the source of a chart `e` of `M`, with `f`
continuous and injective on `W` and `f '' W` inside the source of a chart `e'` of `N`, the image
`f '' W` is open. The chart expression `e' ∘ f ∘ e.symm` is continuous and injective on the open
set `e '' W` of `E`, so invariance of domain makes its image `e' '' (f '' W)` open. -/
theorem isOpen_image_of_subset_chart (hIoD : InvarianceOfDomainIn n)
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (e : OpenPartialHomeomorph M E) (e' : OpenPartialHomeomorph N F) {W : Set M} {f : M → N}
    (hW : IsOpen W) (hWe : W ⊆ e.source) (hWf : MapsTo f W e'.source) (hc : ContinuousOn f W)
    (hi : InjOn f W) : IsOpen (f '' W) := by
  have hV : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW hWe
  have hback : ∀ y ∈ e '' W, e.symm y ∈ W := by
    rintro _ ⟨p, hp, rfl⟩
    rw [e.left_inv (hWe hp)]
    exact hp
  have hgc : ContinuousOn (e' ∘ f ∘ e.symm) (e '' W) := by
    refine e'.continuousOn.comp (hc.comp (e.continuousOn_symm.mono ?_) hback) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact e.map_source (hWe hp)
    · intro y hy
      exact hWf (hback y hy)
  have hgi : InjOn (e' ∘ f ∘ e.symm) (e '' W) := by
    intro a ha b hb hab
    have h1 : f (e.symm a) = f (e.symm b) := e'.injOn (hWf (hback a ha)) (hWf (hback b hb)) hab
    have h2 : e.symm a = e.symm b := hi (hback a ha) (hback b hb) h1
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    rw [e.left_inv (hWe hp), e.left_inv (hWe hq)] at h2
    rw [h2]
  have hO : IsOpen ((e' ∘ f ∘ e.symm) '' (e '' W)) := hIoD E F hE hF _ _ hV hgc hgi
  have himg : (e' ∘ f ∘ e.symm) '' (e '' W) = e' '' (f '' W) := by
    rw [image_comp, image_comp]
    exact congrArg (fun s => e' '' (f '' s))
      (e.toPartialEquiv.symm_image_image_of_subset_source hWe)
  rw [himg] at hO
  exact (e'.isOpen_image_iff_of_subset_source (image_subset_iff.2 hWf)).1 hO

/-- Hatcher 2B.3 on charted spaces: a map between spaces charted on `n`-dimensional real normed
spaces that is continuous and injective on an open set `U` maps `U` to an open set. Near `x ∈ U`,
shrink `U` to the part inside the chart at `x` that `f` sends into the chart at `f x`. -/
theorem isOpen_image_of_charted_of_invarianceOfDomainIn (hIoD : InvarianceOfDomainIn n)
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) {U : Set M} {f : M → N}
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  set e := chartAt E x
  set e' := chartAt F (f x)
  set W := e.source ∩ (U ∩ f ⁻¹' e'.source)
  have hWU : W ⊆ U := fun _ hy => hy.2.1
  have hW : IsOpen W := e.open_source.inter (hc.isOpen_inter_preimage hU e'.open_source)
  refine ⟨f '' W, image_mono hWU, ?_, x, ⟨mem_chart_source E x, hx, mem_chart_source F (f x)⟩, rfl⟩
  exact isOpen_image_of_subset_chart hIoD hE hF e e' hW inter_subset_left (fun _ hy => hy.2.2)
    (hc.mono hWU) (hi.mono hWU)

/-- Hatcher 2B.3 on charted spaces: a continuous injective map between spaces charted on
`n`-dimensional real normed spaces is open. -/
theorem isOpenMap_of_charted_of_invarianceOfDomainIn (hIoD : InvarianceOfDomainIn n)
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) {f : M → N}
    (hc : Continuous f) (hi : Function.Injective f) :
    IsOpenMap f := fun _ hU =>
  isOpen_image_of_charted_of_invarianceOfDomainIn hIoD hE hF hU hc.continuousOn hi.injOn

/-- Invariance of domain for manifolds (Hatcher 2B.3 through charts): from invariance of domain in
dimension `n`, a continuous injective map between topological `n`-manifolds without boundary
(spaces charted on `ℝⁿ`) is open. -/
theorem openMapManifold_of_invarianceOfDomainIn (n : ℕ) :
    InvarianceOfDomainIn n → OpenMapManifold n := by
  intro hIoD M N _ _ _ _ f hc hi
  exact isOpenMap_of_charted_of_invarianceOfDomainIn hIoD (finrank_euclideanSpace_fin (𝕜 := ℝ))
    (finrank_euclideanSpace_fin (𝕜 := ℝ)) hc hi

end InvarianceOfDomain
