/-
Orientability of a smooth manifold, in the tangent spaces and in local homology.
-/
import Canon.Lemmas.Manifold.Orientation.SimplexClass
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.TopManifold.Orientation
import Canon.TopManifold.ROrientation
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# Smooth and homological orientability agree

A `C¹` manifold is orientable, in the sense of `Manifold.IsOrientableB`, when its tangent spaces
have orientations which are locally constant in charts.  A topological manifold of dimension `n`
is orientable, in the sense of `TopManifold.Orientation`, when the infinite cyclic groups
`H_n(M | x) = H_n(M, M ∖ {x})` have a locally consistent family of generators.  On a Hausdorff
`C¹` manifold without boundary the two notions agree.

From an orientation `o` to a family of generators: `μ_x` is the class of the affine simplices
of the preferred chart at `x` around `x` whose frames of edge vectors are positive for `o`
(`AlgebraicTopology.HasSimplexClass`).  One simplex gives the classes at all the points of its
open interior, and under a change of coordinates the class for an orientation `ω` becomes the
class for the image of `ω` under the derivative
(`Manifold.hasSimplexClass_extChartAt_change`); so the family is locally consistent because the
orientation is locally constant in charts.  From a family of generators to an orientation: the
orientation at `x` is the one whose positive simplices have the class `μ_x`, and it is locally
constant in charts for the same two reasons, since two classes along neighbourhoods of a point
which agree at the point agree near it.  In dimension zero every manifold is orientable in both
senses.

## Main results

* `Manifold.Orientation.exists_isLocallyConsistent`: the family of generators of an orientation.
* `Manifold.exists_orientation_of_isLocallyConsistent`: the orientation of a locally consistent
  family of generators.
* `Manifold.isOrientableB_iff_exists_isLocallyConsistent`,
  `Manifold.isOrientableB_iff_nonempty_rOrientation`,
  `Manifold.isOrientableB_iff_nonempty_orientation`: a Hausdorff `C¹` manifold without boundary
  is orientable exactly when it has a locally consistent family of generators of its local
  homology groups, a `ℤ`-orientation (`TopManifold.ROrientation`), an orientation in the sense
  of local homology (`TopManifold.Orientation`).
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Set
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M]

/-- **The class of the oriented simplices of a preferred chart.**  At an interior point `z` of
the domain of the preferred chart at `x` of a manifold of dimension `n ≠ 0`, the affine
simplices of the chart around `z` with frames of a given orientation `ω` have a class in
`H_n(M | z; ℤ)`, which generates the module. -/
theorem exists_hasSimplexClass_extChartAt (hn : finrank ℝ E ≠ 0) {x z : M}
    (hz : z ∈ (extChartAt I x).source) (hzi : I.IsInteriorPoint z)
    (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ κ : homologyAlong ℤ ({z} : Set M) (finrank ℝ E), Submodule.span ℤ {κ} = ⊤ ∧
      HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I) x) z ω κ := by
  have h := exists_hasSimplexClass (hg := continuousOn_extChartAt_symm_interior (I := I) x) rfl hn
    isOpen_interior (injOn_extChartAt_symm_interior x)
    (fun V hV hVo => isOpen_extChartAt_symm_image x hV hVo)
    (extChartAt_mem_interior_target hz hzi) ω
  rwa [(extChartAt I x).left_inv hz] at h

omit [IsManifold I 1 M] in
/-- At an interior point of a manifold of dimension `n`, two classes which generate the local
homology `H_n(M | z; ℤ)` are equal or opposite. -/
theorem eq_or_eq_neg_of_span_eq_top {z : M} (hzi : I.IsInteriorPoint z)
    {κ κ' : homologyAlong ℤ ({z} : Set M) (finrank ℝ E)} (hκ : Submodule.span ℤ {κ} = ⊤)
    (hκ' : Submodule.span ℤ {κ'} = ⊤) : κ' = κ ∨ κ' = -κ := by
  obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I z).1 hzi
  obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he rfl
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul
    ((span_singleton_eq_top_iff_bijective_smul hμ₀ κ).1 hκ) κ').1 hκ'
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl (hu.trans ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)))
  · exact Or.inr (hu.trans ((int_smul_eq_zsmul _ _ _).trans (neg_one_zsmul _)))

omit [IsManifold I 1 M] in
/-- At an interior point of a manifold of dimension `n`, a class which generates the local
homology `H_n(M | z; ℤ)` differs from its negative. -/
theorem neg_ne_self_of_span_eq_top {z : M} (hzi : I.IsInteriorPoint z)
    {κ : homologyAlong ℤ ({z} : Set M) (finrank ℝ E)} (hκ : Submodule.span ℤ {κ} = ⊤) :
    -κ ≠ κ := by
  obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I z).1 hzi
  obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he rfl
  exact neg_ne_self_of_bijective_smul ((span_singleton_eq_top_iff_bijective_smul hμ₀ κ).1 hκ)
    (by norm_num)

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- For `y` in the domain of the preferred chart at `x₀`, the derivative `A` at `y` of the
change of coordinates from the chart at `y` to the chart at `x₀` carries an orientation `ω` to
`ω₀` exactly when the derivative `L` of the inverse change of coordinates carries `ω₀` to `ω`. -/
theorem orientation_map_tangentCoordChange_eq_iff {x₀ y : M}
    (hys : y ∈ (extChartAt I x₀).source) (A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I x₀)
    (hA : ∀ v, A v = tangentCoordChange I y x₀ y v) (L : E ≃L[ℝ] E)
    (hL : ∀ v, L v = tangentCoordChange I x₀ y y v)
    (ω ω₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    _root_.Orientation.map (Fin (finrank ℝ E)) A ω = ω₀ ↔
      _root_.Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv ω₀ = ω := by
  have hy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hAL : A = L.toLinearEquiv.symm :=
    LinearEquiv.ext fun v => L.injective ((hL _).trans (((congrArg _ (hA v)).trans
      (tangentCoordChange_comp (I := I) (v := v) ⟨⟨hy, hys⟩, hy⟩)).trans
      ((tangentCoordChange_self hy).trans (L.apply_symm_apply v).symm)))
  have h1 : ∀ ω' : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      _root_.Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv
        (_root_.Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv.symm ω') = ω' := fun ω' => by
    rw [← _root_.Orientation.map_symm]
    exact Equiv.apply_symm_apply _ _
  have h2 : ∀ ω' : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      _root_.Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv.symm
        (_root_.Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv ω') = ω' := fun ω' => by
    rw [← _root_.Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _
  rw [hAL]
  constructor
  · rintro rfl
    exact h1 _
  · rintro rfl
    exact h2 _

/-- **The local homology classes of an orientation.**  Let `M` be a Hausdorff `C¹` manifold
without boundary of dimension `n ≠ 0` with an orientation `o`.  The classes `μ_x` in
`H_n(M | x; ℤ)` of the affine simplices of the preferred chart at `x` around `x` whose frames
are positive for `o` at `x` generate these modules and form a locally consistent family. -/
theorem Orientation.exists_isLocallyConsistent [BoundarylessManifold I M]
    (hn : finrank ℝ E ≠ 0) (o : Orientation I M) :
    ∃ μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) (finrank ℝ E),
      (∀ x, Submodule.span ℤ {μ x} = ⊤) ∧ IsLocallyConsistent ℤ (finrank ℝ E) μ ∧
      ∀ x, HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I) x) x (o.toFun x)
        (μ x) := by
  have hint : ∀ x : M, I.IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  choose μ hgen hcl using fun x : M =>
    exists_hasSimplexClass_extChartAt hn (mem_extChartAt_source (I := I) x) (hint x) (o.toFun x)
  refine ⟨μ, hgen, fun x₀ => ?_, hcl⟩
  obtain ⟨U, hU, hx₀U, ζ, hζ⟩ := (hcl x₀).exists_nhds (injOn_extChartAt_symm_interior x₀)
    (fun V hV hVo => isOpen_extChartAt_symm_image x₀ hV hVo)
  refine ⟨U ∩ interior {y | ∃ A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I y x₀ y v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun y) = o.toFun x₀} ∩
      (extChartAt I x₀).source,
    (hU.inter isOpen_interior).inter (isOpen_extChartAt_source x₀),
    ⟨⟨hx₀U, mem_interior_iff_mem_nhds.2 (o.locally_const x₀)⟩, mem_extChartAt_source x₀⟩,
    (homologyAlong.restrict ℤ (inter_subset_left.trans inter_subset_left) _).hom ζ, ?_⟩
  rintro y ⟨⟨hyU, hyS⟩, hys⟩
  rw [homologyAlong.restrict_restrict]
  obtain ⟨A, hA, hAo⟩ := interior_subset hyS
  have hov : y ∈ (extChartAt I x₀).source ∩ (extChartAt I y).source :=
    ⟨hys, mem_extChartAt_source y⟩
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_tangentCoordChange (I := I) hov
  have h1 := hasSimplexClass_extChartAt_change hn hov (hint y) (hζ y hyU) L hL
  have hLo := (orientation_map_tangentCoordChange_eq_iff hys A hA L hL _ _).1 hAo
  rw [hLo] at h1
  exact h1.unique (hcl y) isOpen_interior (injOn_extChartAt_symm_interior y)

/-- **The orientation of a locally consistent family of generators.**  Let `M` be a Hausdorff
`C¹` manifold without boundary of dimension `n ≠ 0`, and let `μ` be a locally consistent family
of generators `μ_x` of the groups `H_n(M | x; ℤ)`.  There is an orientation of `M` for which
`μ_x` is, at every point `x`, the class of the affine simplices of the preferred chart at `x`
around `x` with positive frames. -/
theorem exists_orientation_of_isLocallyConsistent [BoundarylessManifold I M]
    (hn : finrank ℝ E ≠ 0) (μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) (finrank ℝ E))
    (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hμ : IsLocallyConsistent ℤ (finrank ℝ E) μ) :
    ∃ o : Orientation I M, ∀ x,
      HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I) x) x (o.toFun x)
        (μ x) := by
  have hint : ∀ x : M, I.IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  -- the orientation at each point
  have hex : ∀ x : M, ∃ ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I) x) x ω (μ x) := by
    intro x
    obtain ⟨κ, hκ, hcl⟩ := exists_hasSimplexClass_extChartAt hn
      (mem_extChartAt_source (I := I) x) (hint x) (finBasis ℝ E).orientation
    rcases eq_or_eq_neg_of_span_eq_top (hint x) hκ (hgen x) with h | h
    · exact ⟨_, h ▸ hcl⟩
    · exact ⟨_, h ▸ hcl.neg rfl hn isOpen_interior (injOn_extChartAt_symm_interior x)⟩
  choose f hf using hex
  -- the orientation is determined by the class
  have huniq : ∀ (x : M) (ω ω' : _root_.Orientation ℝ E (Fin (finrank ℝ E))),
      HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I) x) x ω (μ x) →
      HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I) x) x ω' (μ x) →
      ω = ω' := by
    intro x ω ω' h h'
    rcases ω.eq_or_eq_neg ω' (by simp) with e | e
    · exact e
    · subst e
      have h1 := h'.neg rfl hn isOpen_interior (injOn_extChartAt_symm_interior x)
      exact absurd (h.unique h1 isOpen_interior (injOn_extChartAt_symm_interior x)).symm
        (neg_ne_self_of_span_eq_top (hint x) (hgen x))
  refine ⟨⟨f, fun x₀ => ?_⟩, hf⟩
  obtain ⟨U, hU, hx₀U, ζ, hζ⟩ := (hf x₀).exists_nhds (injOn_extChartAt_symm_interior x₀)
    (fun V hV hVo => isOpen_extChartAt_symm_image x₀ hV hVo)
  obtain ⟨U', hU', hx₀U', ζ', hζ'⟩ := hμ x₀
  obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x₀).1 (hint x₀)
  have h0 : (homologyAlong.restrict ℤ (singleton_subset_iff.2 hx₀U) (finrank ℝ E)).hom ζ =
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hx₀U') (finrank ℝ E)).hom ζ' := by
    rw [hζ' x₀ hx₀U']
    exact (hζ x₀ hx₀U).unique (hf x₀) isOpen_interior (injOn_extChartAt_symm_interior x₀)
  filter_upwards [homologyAlong.eventually_restrict_eq_iff ℤ e he (hU.mem_nhds hx₀U)
    (hU'.mem_nhds hx₀U') ζ ζ', hU.mem_nhds hx₀U, hU'.mem_nhds hx₀U',
    extChartAt_source_mem_nhds (I := I) x₀] with y hy hyU hyU' hys
  have hyz : (homologyAlong.restrict ℤ (singleton_subset_iff.2 hyU) (finrank ℝ E)).hom ζ =
      μ y := by
    rw [← hζ' y hyU']
    exact (hy hyU hyU').2 h0
  have hov : y ∈ (extChartAt I x₀).source ∩ (extChartAt I y).source :=
    ⟨hys, mem_extChartAt_source y⟩
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_tangentCoordChange (I := I) hov
  have h1 := hasSimplexClass_extChartAt_change hn hov (hint y) (hζ y hyU) L hL
  rw [hyz] at h1
  have hxc : y ∈ (chartAt H x₀).source := by rwa [extChartAt_source] at hys
  exact ⟨tangentCoordChangeEquiv (I := I) hxc, fun v => rfl,
    (orientation_map_tangentCoordChange_eq_iff hys _ (fun v => rfl) L hL _ _).2
      (huniq y _ _ h1 (hf y))⟩

omit [IsManifold I 1 M] in
/-- **Dimension zero.**  On a manifold of dimension zero whose points are interior points, any
choice of generators of the groups `H_0(M | x; ℤ)` is a locally consistent family: the points
are open. -/
theorem exists_isLocallyConsistent_of_finrank_eq_zero (h0 : finrank ℝ E = 0)
    (hint : ∀ x : M, I.IsInteriorPoint x) :
    ∃ μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) (finrank ℝ E),
      (∀ x, Submodule.span ℤ {μ x} = ⊤) ∧ IsLocallyConsistent ℤ (finrank ℝ E) μ := by
  have hE : Subsingleton E := Module.finrank_zero_iff.1 h0
  have hex : ∀ x : M, ∃ κ : homologyAlong ℤ ({x} : Set M) (finrank ℝ E),
      Submodule.span ℤ {κ} = ⊤ := by
    intro x
    obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 (hint x)
    obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he rfl
    exact ⟨μ₀, (span_singleton_eq_top_iff_bijective_smul hμ₀ μ₀).2 hμ₀⟩
  choose μ hμ using hex
  refine ⟨μ, hμ, fun x => ?_⟩
  obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 (hint x)
  have hsrc : e.source = {x} :=
    Set.ext fun y => ⟨fun hy => e.injOn hy he (Subsingleton.elim _ _), fun hy => hy ▸ he⟩
  refine ⟨{x}, hsrc ▸ e.open_source, rfl, μ x, fun y hy => ?_⟩
  obtain rfl : y = x := hy
  rw [homologyAlong.restrict_self]
  rfl

/-- **Smooth and homological orientability agree: families of generators.**  A Hausdorff `C¹`
manifold `M` without boundary, of finite dimension `n`, is orientable exactly when the groups
`H_n(M | x; ℤ)` have a locally consistent family of generators. -/
theorem isOrientableB_iff_exists_isLocallyConsistent [BoundarylessManifold I M] :
    IsOrientableB I M ↔ ∃ μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) (finrank ℝ E),
      (∀ x, Submodule.span ℤ {μ x} = ⊤) ∧ IsLocallyConsistent ℤ (finrank ℝ E) μ := by
  have hint : ∀ x : M, I.IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  by_cases hn : finrank ℝ E = 0
  · refine ⟨fun _ => exists_isLocallyConsistent_of_finrank_eq_zero hn hint, fun _ => ?_⟩
    have : IsEmpty (Fin (finrank ℝ E)) := by
      rw [hn]
      infer_instance
    refine ⟨⟨fun _ => (finBasis ℝ E).orientation, fun x₀ => ?_⟩⟩
    filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hxs
    have hxc : x ∈ (chartAt H x₀).source := by rwa [extChartAt_source] at hxs
    exact ⟨tangentCoordChangeEquiv (I := I) hxc, fun v => rfl,
      _root_.Orientation.map_of_isEmpty _ _ _⟩
  · constructor
    · rintro ⟨o⟩
      obtain ⟨μ, hgen, hμ, -⟩ := o.exists_isLocallyConsistent hn
      exact ⟨μ, hgen, hμ⟩
    · rintro ⟨μ, hgen, hμ⟩
      obtain ⟨o, -⟩ := exists_orientation_of_isLocallyConsistent (I := I) hn μ hgen hμ
      exact ⟨o⟩

/-- **Smooth and homological orientability agree: `ℤ`-orientations.**  A Hausdorff `C¹`
manifold `M` without boundary, of finite dimension `n`, is orientable exactly when it has a
`ℤ`-orientation: a locally consistent choice of generators of the groups `H_n(M | x; ℤ)`. -/
theorem isOrientableB_iff_nonempty_rOrientation [BoundarylessManifold I M] :
    IsOrientableB I M ↔ Nonempty (TopManifold.ROrientation ℤ (finrank ℝ E) M) := by
  rw [isOrientableB_iff_exists_isLocallyConsistent]
  constructor
  · rintro ⟨μ, hgen, hμ⟩
    refine ⟨⟨fun x => ⟨μ x, hgen x⟩, fun x => ?_⟩⟩
    obtain ⟨U, hU, hxU, z, hz⟩ := hμ x
    exact ⟨U, hU, hxU, z, fun y hy => by rw [hz y hy]; exact hgen y, hz⟩
  · rintro ⟨ρ⟩
    refine ⟨fun x => (ρ.toFun x).val, fun x => (ρ.toFun x).span_eq_top, fun x => ?_⟩
    obtain ⟨U, hU, hxU, z, -, hz⟩ := ρ.locally_consistent x
    exact ⟨U, hU, hxU, z, hz⟩

/-- **Smooth and homological orientability agree.**  A Hausdorff `C¹` manifold `M` without
boundary, of finite dimension `n`, is orientable, in the sense of orientations of its tangent
spaces, exactly when it is orientable as a topological manifold: when it has an orientation in
the sense of local homology, a locally consistent choice of generators of the infinite cyclic
groups `H_n(M | x) = H_n(M, M ∖ {x})`. -/
theorem isOrientableB_iff_nonempty_orientation [BoundarylessManifold I M] :
    IsOrientableB I M ↔ Nonempty (TopManifold.Orientation (finrank ℝ E) M) := by
  have hint : ∀ x : M, I.IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  -- charts with values in Euclidean space, and the interior
  have hchart : ∀ x : M,
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))), x ∈ e.source := by
    intro x
    obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 (hint x)
    let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    exact ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph, ⟨he, mem_univ _⟩⟩
  have hmem : ∀ x : M, x ∈ TopManifold.manifoldInterior (finrank ℝ E) M := fun x => by
    intro _
    rw [TopManifold.boundary_eq_empty_of_forall_exists_chart hchart]
    exact notMem_empty x
  have hopen : IsOpen (TopManifold.manifoldInterior (finrank ℝ E) M) := by
    rw [eq_univ_of_forall hmem]
    exact isOpen_univ
  have hemb : Topology.IsOpenEmbedding
      (Subtype.val : ↥(TopManifold.manifoldInterior (finrank ℝ E) M) → M) :=
    hopen.isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rw [isOrientableB_iff_exists_isLocallyConsistent]
  constructor
  · rintro ⟨μ, hgen, hμ⟩
    obtain ⟨μ', hμ'⟩ := homologyAlong.exists_map_eq Subtype.val hemb μ
    have hμ'c : IsLocallyConsistent ℤ (finrank ℝ E) μ' :=
      IsLocallyConsistent.of_map_eq Subtype.val hemb hμ hμ'
    have hgen' : ∀ w, Submodule.span ℤ {μ' w} = ⊤ := fun w =>
      (TopManifold.span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map ℤ Subtype.val hemb w (finrank ℝ E)) _).1
        (by rw [hμ' w]; exact hgen _)
    refine ⟨⟨fun w => ⟨μ' w, hgen' w⟩, fun w => ?_⟩⟩
    obtain ⟨e₀, he₀⟩ := hchart w.1
    have : Nonempty ↥(TopManifold.manifoldInterior (finrank ℝ E) M) := ⟨w⟩
    obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ
      ((hemb.toOpenPartialHomeomorph Subtype.val).trans e₀) (x := w) ⟨mem_univ w, he₀⟩
    obtain ⟨r, hr, μB, hB, hμB⟩ :=
      homologyAlong.exists_ball_of_isLocallyConsistent ℤ hμ'c hgen' e hx
    exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩
  · rintro ⟨o⟩
    have hμ' : IsLocallyConsistent ℤ (finrank ℝ E) fun x => (o.toFun x).val := fun x => by
      obtain ⟨e, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
      exact ⟨e.symm '' Metric.ball (e x) r,
        e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
        ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, μB, hμB⟩
    exact ⟨fun x => (homologyAlong.map ℤ Subtype.val continuous_subtype_val
        Subtype.val_injective (⟨x, hmem x⟩ : ↥(TopManifold.manifoldInterior (finrank ℝ E) M))
        (finrank ℝ E)).hom (o.toFun ⟨x, hmem x⟩).val,
      fun x => (TopManifold.span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map ℤ Subtype.val hemb ⟨x, hmem x⟩ (finrank ℝ E)) _).2
        (o.toFun ⟨x, hmem x⟩).span_eq_top,
      hμ'.of_map_eq_of_surjective Subtype.val hemb (fun x => ⟨⟨x, hmem x⟩, rfl⟩) fun _ => rfl⟩

end Manifold
