/-
Orientability of a manifold does not depend on the atlas.
-/
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Orientability does not depend on the atlas

Let a Hausdorff space `M` carry two `C¹` manifold structures of the same finite dimension
`n ≠ 0`, over any models, with boundary or corners allowed, and let the first be oriented.
Every chart of the second structure, on the interior of its target, is a topological chart of
`M`, so it has a sign against the orientation (`Canon/Lemmas/Manifold/ChartSign.lean`): the
orientation of the model vector space whose positive affine simplices, read through the chart,
represent the given orientation.  This sign is constant on the interior points of the chart near
a given point, which form a convex set, and so it orients the tangent space there for the second
atlas, boundary points included.  These orientations are compatible with the coordinate changes
of the second atlas: at interior points because an affine simplex read through a differentiable
coordinate change is homologous to an affine simplex whose frame is the image of the frame under
the derivative, and at boundary points because the derivative of a coordinate change is
continuous.  Hence the second atlas is orientable.

## Main results

* `AlgebraicTopology.HomologousRel.comp_chart`: relative homologies between simplices of the
  domain of a chart are carried to the space.
* `Manifold.ChartRep.extChartAt_change`: the sign of the preferred charts under a change of
  coordinates.
* `Manifold.atlasOrientation`, `Manifold.eventually_chartRep_atlasOrientation`,
  `Manifold.eventually_map_atlasOrientation`: the orientation of the second structure read from
  an orientation of the first.
* `Manifold.isOrientable_of_isOrientable`: a second `C¹` structure on an orientable manifold is
  orientable.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a multiple of a singular simplex under a continuous map. -/
theorem singularChainPush_single_ofMap {n : ℕ} (k : C(Y, X))
    (s : C(stdSimplex ℝ (Fin (n + 1)), Y)) (c : ℤ) :
    singularChainPush n k (Finsupp.single (SingularSimplex.ofMap s) c) =
      Finsupp.single (SingularSimplex.ofMap (k.comp s)) c := by
  rw [singularChainPush_single]
  rfl

/-- **Simplices of the domain of a chart, read through the chart.**  Let `g` be continuous and
injective on an open subset `D` of a space `F`.  If two multiples of singular simplices of `D`
are homologous in `F` relative to the complement of a point `p` of `D`, the same multiples of
the simplices read through `g` are homologous relative to the complement of `g p`. -/
theorem HomologousRel.comp_chart [T1Space X] [T1Space Y] {D : Set Y} {g : Y → X}
    (hD : IsOpen D) (hg : ContinuousOn g D) (hinj : Set.InjOn g D) {p : Y} (hp : p ∈ D) {n : ℕ}
    (σ₁ σ₂ : C(stdSimplex ℝ (Fin (n + 1)), Y)) (h₁ : ∀ t, σ₁ t ∈ D) (h₂ : ∀ t, σ₂ t ∈ D)
    (c₁ c₂ : ℤ)
    (h : HomologousRel {p}ᶜ (Finsupp.single (SingularSimplex.ofMap σ₁) c₁)
      (Finsupp.single (SingularSimplex.ofMap σ₂) c₂)) :
    HomologousRel {g p}ᶜ
      (Finsupp.single (SingularSimplex.ofMap
        ⟨fun t => g (σ₁ t), hg.comp_continuous σ₁.continuous h₁⟩) c₁)
      (Finsupp.single (SingularSimplex.ofMap
        ⟨fun t => g (σ₂ t), hg.comp_continuous σ₂.continuous h₂⟩) c₂) := by
  let j : C(D, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : Topology.IsOpenEmbedding j := hD.isOpenEmbedding_subtypeVal
  let f : C(D, X) := ⟨D.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have hf : Function.Injective f := Set.injOn_iff_injective.1 hinj
  let s₁ : C(stdSimplex ℝ (Fin (n + 1)), D) :=
    ⟨fun t => ⟨σ₁ t, h₁ t⟩, σ₁.continuous.subtype_mk h₁⟩
  let s₂ : C(stdSimplex ℝ (Fin (n + 1)), D) :=
    ⟨fun t => ⟨σ₂ t, h₂ t⟩, σ₂.continuous.subtype_mk h₂⟩
  have e₁ := singularChainPush_single_ofMap j s₁ c₁
  have e₂ := singularChainPush_single_ofMap j s₂ c₂
  have h' : HomologousRel (j '' {(⟨p, hp⟩ : D)})ᶜ (singularChainPush n j
      (Finsupp.single (SingularSimplex.ofMap s₂) c₂ -
        Finsupp.single (SingularSimplex.ofMap s₁) c₁)) 0 := by
    rw [Set.image_singleton, map_sub, e₁, e₂]
    exact h.sub_zero
  have h'' := homologousRel_compl_of_singularChainPush hj
    (by rw [Set.image_singleton]; exact isClosed_singleton) h'
  have h''' := HomologousRel.singularChainPush_compl hf h''.of_sub
  rw [Set.image_singleton, singularChainPush_single_ofMap, singularChainPush_single_ofMap]
    at h'''
  exact h'''

end AlgebraicTopology

/-- Two linear automorphisms whose determinants have the same sign act in the same way on the
orientations. -/
theorem Orientation.map_eq_map_of_det_mul_det_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Fintype.card ι = finrank ℝ E) (f g : E ≃ₗ[ℝ] E)
    (hfg : 0 < LinearMap.det (f : E →ₗ[ℝ] E) * LinearMap.det (g : E →ₗ[ℝ] E))
    (ω : Orientation ℝ E ι) : Orientation.map ι f ω = Orientation.map ι g ω := by
  rcases lt_trichotomy (LinearMap.det (f : E →ₗ[ℝ] E)) 0 with hf | hf | hf
  · have hg : LinearMap.det (g : E →ₗ[ℝ] E) < 0 := by
      by_contra hg
      exact absurd hfg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hf.le (not_lt.1 hg)))
    rw [(Orientation.map_eq_neg_iff_det_neg ω f h).2 hf,
      (Orientation.map_eq_neg_iff_det_neg ω g h).2 hg]
  · rw [hf, zero_mul] at hfg
    exact absurd hfg (lt_irrefl 0)
  · have hg : 0 < LinearMap.det (g : E →ₗ[ℝ] E) := (pos_iff_pos_of_mul_pos hfg).1 hf
    rw [(Orientation.map_eq_iff_det_pos ω f h).2 hf, (Orientation.map_eq_iff_det_pos ω g h).2 hg]

namespace Manifold

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inverse of the preferred chart at `x` is continuous on the interior of its target. -/
theorem continuousOn_extChartAt_symm_interior (x : M) :
    ContinuousOn (extChartAt I x).symm (interior (extChartAt I x).target) :=
  (continuousOn_extChartAt_symm x).mono interior_subset

/-- The inverse of the preferred chart at `x` is injective on the interior of its target. -/
theorem injOn_extChartAt_symm_interior (x : M) :
    Set.InjOn (extChartAt I x).symm (interior (extChartAt I x).target) :=
  (extChartAt I x).symm.injOn.mono interior_subset

/-- The inverse of the preferred chart at `x` maps the open subsets of the interior of its
target to open sets. -/
theorem isOpen_extChartAt_symm_image (x : M) {V : Set E}
    (hV : V ⊆ interior (extChartAt I x).target) (hVo : IsOpen V) :
    IsOpen ((extChartAt I x).symm '' V) := by
  rw [(extChartAt I x).symm_image_eq_source_inter_preimage (hV.trans interior_subset)]
  exact isOpen_extChartAt_preimage' x hVo

/-- The derivative of a change of coordinates at a point of the domains of both charts is
invertible. -/
theorem exists_continuousLinearEquiv_tangentCoordChange [IsManifold I 1 M] {x y z : M}
    (hz : z ∈ (extChartAt I x).source ∩ (extChartAt I y).source) :
    ∃ L : E ≃L[ℝ] E, ∀ v, L v = tangentCoordChange I x y z v :=
  ⟨ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I x y z) (tangentCoordChange I y x z)
    (fun v => by rw [tangentCoordChange_comp ⟨⟨hz.1, hz.2⟩, hz.1⟩, tangentCoordChange_self hz.1])
    (fun v => by rw [tangentCoordChange_comp ⟨⟨hz.2, hz.1⟩, hz.2⟩, tangentCoordChange_self hz.2]),
    fun _ => rfl⟩

/-- The interior of the range of the model accumulates at every point of the target of a chart. -/
theorem neBot_nhdsWithin_interior_range (x : M) :
    (𝓝[interior (Set.range I)] (extChartAt I x x)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (I.range_subset_closure_interior
    (extChartAt_target_subset_range x (mem_extChartAt_target x)))

end Charts

variable {M : Type} [TopologicalSpace M] [T2Space M]
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [ChartedSpace H₁ M] [IsManifold I₁ 1 M]
  {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [ChartedSpace H₂ M] [IsManifold I₂ 1 M]

omit [FiniteDimensional ℝ E₁] in
/-- **The sign of the preferred charts under a change of coordinates.**  Let `M` carry an
orientation `o` for one `C¹` structure, and a second `C¹` structure, of dimension `n ≠ 0`, with
an interior point `z` in the domains of the preferred charts at `x` and `x₀`.  If the affine
simplices of the chart at `x` around `z` with frames of the orientation `ω` represent `o` with
the sign `c`, then so do the affine simplices of the chart at `x₀` whose frames have the image
of `ω` under the derivative `L` at `z` of the change of coordinates. -/
theorem ChartRep.extChartAt_change (o : Orientation I₁ M) (hn : finrank ℝ E₂ ≠ 0) {x x₀ z : M}
    (hz : z ∈ (extChartAt I₂ x).source ∩ (extChartAt I₂ x₀).source)
    (hzi : I₂.IsInteriorPoint z) {ω : _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂))} {c : ℤ}
    (h : ChartRep o (continuousOn_extChartAt_symm_interior (I := I₂) x) (extChartAt I₂ x z)
      ω c)
    (L : E₂ ≃L[ℝ] E₂) (hL : ∀ v, L v = tangentCoordChange I₂ x x₀ z v) :
    ChartRep o (continuousOn_extChartAt_symm_interior (I := I₂) x₀) (extChartAt I₂ x₀ z)
      (_root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv ω) c := by
  have hq : extChartAt I₂ x z ∈ interior (extChartAt I₂ x).target :=
    extChartAt_mem_interior_target hz.1 hzi
  have hq₀ : extChartAt I₂ x₀ z ∈ interior (extChartAt I₂ x₀).target :=
    extChartAt_mem_interior_target hz.2 hzi
  have hgz : (extChartAt I₂ x).symm (extChartAt I₂ x z) = z := (extChartAt I₂ x).left_inv hz.1
  have hgz₀ : (extChartAt I₂ x₀).symm (extChartAt I₂ x₀ z) = z :=
    (extChartAt I₂ x₀).left_inv hz.2
  -- the open set on which the change of coordinates is defined
  have hO : IsOpen ((extChartAt I₂ x₀).symm '' interior (extChartAt I₂ x₀).target) :=
    isOpen_extChartAt_symm_image x₀ subset_rfl isOpen_interior
  set D' : Set E₂ := interior (extChartAt I₂ x).target ∩
    (extChartAt I₂ x).symm ⁻¹' ((extChartAt I₂ x₀).symm '' interior (extChartAt I₂ x₀).target)
    with hD'def
  have hD' : IsOpen D' :=
    (continuousOn_extChartAt_symm_interior (I := I₂) x).isOpen_inter_preimage isOpen_interior hO
  have hqD' : extChartAt I₂ x z ∈ D' :=
    ⟨hq, by rw [Set.mem_preimage, hgz]; exact ⟨_, hq₀, hgz₀⟩⟩
  -- the change of coordinates
  set τ : E₂ → E₂ := fun p => extChartAt I₂ x₀ ((extChartAt I₂ x).symm p) with hτdef
  have hτD : ∀ p ∈ D', τ p ∈ interior (extChartAt I₂ x₀).target ∧
      (extChartAt I₂ x₀).symm (τ p) = (extChartAt I₂ x).symm p := by
    rintro p ⟨-, p₀, hp₀, hpp₀⟩
    have h1 : τ p = p₀ := by
      rw [hτdef]
      change extChartAt I₂ x₀ ((extChartAt I₂ x).symm p) = p₀
      rw [← hpp₀, (extChartAt I₂ x₀).right_inv (interior_subset hp₀)]
    rw [h1]
    exact ⟨hp₀, hpp₀⟩
  have hτc : ContinuousOn τ D' := by
    refine (continuousOn_extChartAt (I := I₂) x₀).comp
      ((continuousOn_extChartAt_symm (I := I₂) x).mono fun p hp => interior_subset hp.1) ?_
    rintro p ⟨-, p₀, hp₀, hpp₀⟩
    rw [← hpp₀]
    exact (extChartAt I₂ x₀).map_target (interior_subset hp₀)
  have hτq : τ (extChartAt I₂ x z) = extChartAt I₂ x₀ z := by
    rw [hτdef]
    change extChartAt I₂ x₀ ((extChartAt I₂ x).symm (extChartAt I₂ x z)) = _
    rw [hgz]
  have hτinj : ∀ p ∈ D', τ p = τ (extChartAt I₂ x z) → p = extChartAt I₂ x z := by
    intro p hp hpq
    have h1 := (hτD p hp).2
    rw [hpq, (hτD _ hqD').2] at h1
    exact injOn_extChartAt_symm_interior x hp.1 hq h1.symm
  have hτd : HasFDerivAt τ (L : E₂ →L[ℝ] E₂) (extChartAt I₂ x z) := by
    have hLe : (L : E₂ →L[ℝ] E₂) = tangentCoordChange I₂ x x₀ z := ContinuousLinearMap.ext hL
    rw [hLe]
    exact (hasFDerivWithinAt_tangentCoordChange (I := I₂) hz).hasFDerivAt
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hq) (extChartAt_target_subset_range x))
  -- a small simplex of the chart at `x` around `z`, in the domain of the change of coordinates
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)), ∀ k, 0 < t₀ k := by
    obtain ⟨-, -, t₀, -, ht₀, -⟩ := h
    exact ⟨t₀, ht₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD' _ hqD'
  obtain ⟨w, hwω, hsub⟩ := exists_basis_simplexAround_subset_ball rfl hn (extChartAt I₂ x z) ω hr t₀
  have ha' : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)),
      SingularSimplex.affine (simplexAround (extChartAt I₂ x z) w t₀) t ∈ D' := fun t =>
    hball (hsub t)
  have hw : ∀ i, w i = simplexAround (extChartAt I₂ x z) w t₀ i.succ -
      simplexAround (extChartAt I₂ x z) w t₀ 0 := fun i =>
    (simplexAround_succ_sub _ w t₀ i).symm
  have h₀ : SingularSimplex.affine (simplexAround (extChartAt I₂ x z) w t₀) t₀ =
      extChartAt I₂ x z := sum_smul_simplexAround _ w (stdSimplex.sum_eq_one t₀)
  have hza := h.isLocalCycleAt (isOpen_interior.mem_nhds hq) (injOn_extChartAt_symm_interior x)
    _ (fun t => (ha' t).1) t₀ ht₀ h₀ w hw hwω
  -- a small simplex of the chart at `x₀` around `z`, with the image orientation
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 isOpen_interior _ hq₀
  obtain ⟨w₀, hw₀ω, hsub₀⟩ := exists_basis_simplexAround_subset_ball rfl hn (extChartAt I₂ x₀ z)
    (_root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv ω) hr₀ t₀
  have ha₀ : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)),
      SingularSimplex.affine (simplexAround (extChartAt I₂ x₀ z) w₀ t₀) t ∈
        interior (extChartAt I₂ x₀).target := fun t => hball₀ (hsub₀ t)
  have hw₀ : ∀ i, w₀ i = simplexAround (extChartAt I₂ x₀ z) w₀ t₀ i.succ -
      simplexAround (extChartAt I₂ x₀ z) w₀ t₀ 0 := fun i =>
    (simplexAround_succ_sub _ w₀ t₀ i).symm
  have h₀₀ : SingularSimplex.affine (simplexAround (extChartAt I₂ x₀ z) w₀ t₀) t₀ =
      extChartAt I₂ x₀ z := sum_smul_simplexAround _ w₀ (stdSimplex.sum_eq_one t₀)
  -- in the model vector space both simplices represent the image orientation
  have hint : ∀ y : E₂, (𝓘(ℝ, E₂)).IsInteriorPoint y := fun y =>
    BoundarylessManifold.isInteriorPoint
  let b : Basis (Fin (finrank ℝ E₂)) ℝ E₂ := w.map L.toLinearEquiv
  have hbo : b.orientation = _root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv ω :=
    (Basis.orientation_map w L.toLinearEquiv).trans (congrArg _ hwω)
  have hc1 := isLocalCycleAt_single_affineSimplexOn
    (o := Orientation.ofModel 𝓘(ℝ, E₂)
      (_root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv ω)) rfl hτc
    (hD'.mem_nhds hqD') (hint _) hτinj L
    (by simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hτd)
    _ ha' t₀ ht₀ h₀ b
    (fun i k hk => by
      obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
      exact (Basis.map_apply w L.toLinearEquiv i).trans (congrArg L (hw i))) 1
    (Or.inl ⟨hbo, rfl⟩)
  have hc2 := isLocalCycleAt_single_affineSimplexOn
    (o := Orientation.ofModel 𝓘(ℝ, E₂)
      (_root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv ω)) rfl
    (g := fun p : E₂ => p) (D := Set.univ) continuousOn_id Filter.univ_mem (hint _)
    (fun p _ hp => hp) (ContinuousLinearEquiv.refl ℝ E₂)
    (by
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      exact hasFDerivAt_id _)
    _ (fun _ => Set.mem_univ _) t₀ ht₀ h₀₀ w₀
    (fun i k hk => by
      obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
      exact hw₀ i) 1
    (Or.inl ⟨hw₀ω, rfl⟩)
  rw [hτq] at hc1
  have hhom := hc1.homologousRel rfl (hint _) hc2
  -- back in the manifold, through the chart at `x₀`
  let σ₁ : C(stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)), E₂) :=
    ⟨fun t => τ (SingularSimplex.affine (simplexAround (extChartAt I₂ x z) w t₀) t),
      hτc.comp_continuous (SingularSimplex.affine _).continuous ha'⟩
  have hσ₁ : ∀ t, σ₁ t ∈ interior (extChartAt I₂ x₀).target := fun t => (hτD _ (ha' t)).1
  have hhom' := HomologousRel.comp_chart isOpen_interior
    (continuousOn_extChartAt_symm_interior (I := I₂) x₀) (injOn_extChartAt_symm_interior x₀) hq₀
    σ₁ (SingularSimplex.affine (simplexAround (extChartAt I₂ x₀ z) w₀ t₀)) hσ₁ ha₀ 1 1 hhom
  have hA : affineSimplexOn (continuousOn_extChartAt_symm_interior (I := I₂) x)
      (simplexAround (extChartAt I₂ x z) w t₀) (fun t => (ha' t).1) =
      SingularSimplex.ofMap ⟨fun t => (extChartAt I₂ x₀).symm (σ₁ t),
        (continuousOn_extChartAt_symm_interior (I := I₂) x₀).comp_continuous σ₁.continuous hσ₁⟩ :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ((hτD _ (ha' t)).2).symm)
  rw [hgz₀, ← hA] at hhom'
  rw [hgz] at hza
  refine ⟨_, ha₀, t₀, w₀, ht₀, h₀₀, hw₀, hw₀ω, ?_⟩
  rw [hgz₀]
  have h3 := hhom'.single_mul c
  rw [mul_one] at h3
  exact hza.of_homologousRel h3

omit [IsManifold I₂ 1 M] in
/-- The orientation of the frames whose simplices represent the orientation with the sign `1`
is unique. -/
theorem ChartRep.orientation_unique {o : Orientation I₁ M} (hn : finrank ℝ E₂ ≠ 0)
    (hdim : finrank ℝ E₁ = finrank ℝ E₂) {x : M} {q : E₂}
    {ω ω' : _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂))}
    (h : ChartRep o (continuousOn_extChartAt_symm_interior (I := I₂) x) q ω 1)
    (h' : ChartRep o (continuousOn_extChartAt_symm_interior (I := I₂) x) q ω' 1) : ω = ω' := by
  rcases ω.eq_or_eq_neg ω' (by simp) with e | e
  · exact e
  · subst e
    have h1 := h'.neg rfl hn isOpen_interior (injOn_extChartAt_symm_interior x)
    have h2 := h.unique hn hdim rfl isOpen_interior (injOn_extChartAt_symm_interior x)
      (fun V hV hVo => isOpen_extChartAt_symm_image x hV hVo) h1
    exact absurd h2 (by norm_num)

variable (I₂) in
/-- The orientation of the model vector space of the second structure read from an orientation
`o` of the first at the point `x`: the orientation whose positive affine simplices around the
interior points near `x` of the preferred chart at `x` represent `o`. -/
def atlasOrientation (o : Orientation I₁ M) (x : M) :
    _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂)) :=
  open Classical in
  if ∀ᶠ q in 𝓝[interior (Set.range I₂)] (extChartAt I₂ x x),
      ChartRep o (continuousOn_extChartAt_symm_interior (I := I₂) x) q
        (finBasis ℝ E₂).orientation 1
  then (finBasis ℝ E₂).orientation else -(finBasis ℝ E₂).orientation

omit [IsManifold I₂ 1 M] in
/-- At the interior points near `x` of the preferred chart at `x`, the positive affine simplices
for `Manifold.atlasOrientation` represent the orientation. -/
theorem eventually_chartRep_atlasOrientation (o : Orientation I₁ M) (hn : finrank ℝ E₂ ≠ 0)
    (hdim : finrank ℝ E₁ = finrank ℝ E₂) (x : M) :
    ∀ᶠ q in 𝓝[interior (Set.range I₂)] (extChartAt I₂ x x),
      ChartRep o (continuousOn_extChartAt_symm_interior (I := I₂) x) q
        (atlasOrientation I₂ o x) 1 := by
  -- a convex open set of the chart, made of interior points, which accumulates at the point
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I₂) x)
  set W : Set E₂ := Metric.ball (extChartAt I₂ x x) r ∩ interior (Set.range I₂) with hW
  have hWo : IsOpen W := Metric.isOpen_ball.inter isOpen_interior
  have hWt : W ⊆ interior (extChartAt I₂ x).target :=
    interior_maximal (fun q hq => hball ⟨hq.1, interior_subset hq.2⟩) hWo
  have hWc : IsPreconnected W :=
    ((convex_ball _ _).inter I₂.convex_range.interior).isPreconnected
  have hWn : W ∈ 𝓝[interior (Set.range I₂)] (extChartAt I₂ x x) :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have hne := neBot_nhdsWithin_interior_range (I := I₂) x
  obtain ⟨q₀, hq₀⟩ : W.Nonempty := hne.nonempty_of_mem hWn
  obtain ⟨c, hc, hrep⟩ := exists_chartRep o hn hdim rfl isOpen_interior
    (continuousOn_extChartAt_symm_interior (I := I₂) x) (injOn_extChartAt_symm_interior x)
    (fun V hV hVo => isOpen_extChartAt_symm_image x hV hVo) (hWt hq₀)
    (finBasis ℝ E₂).orientation
  have hall : ∀ q ∈ W, ChartRep o (continuousOn_extChartAt_symm_interior (I := I₂) x) q
      (finBasis ℝ E₂).orientation c := fun q hq =>
    hrep.of_isPreconnected hn hdim rfl isOpen_interior (injOn_extChartAt_symm_interior x)
      (fun V hV hVo => isOpen_extChartAt_symm_image x hV hVo) hWc hWt hq₀ hq
  unfold atlasOrientation
  split_ifs with h
  · exact h
  · rcases hc with rfl | rfl
    · exact absurd (Filter.mem_of_superset hWn hall) h
    · refine Filter.mem_of_superset hWn fun q hq => ?_
      have h1 := (hall q hq).neg rfl hn isOpen_interior (injOn_extChartAt_symm_interior x)
      rwa [neg_neg] at h1

/-- **The orientations read in the preferred charts are compatible.**  For `x` near `x₀`, the
derivative at `x` of the change of coordinates from the preferred chart at `x` to the preferred
chart at `x₀` carries `Manifold.atlasOrientation` at `x` to that at `x₀`. -/
theorem eventually_map_atlasOrientation (o : Orientation I₁ M) (hn : finrank ℝ E₂ ≠ 0)
    (hdim : finrank ℝ E₁ = finrank ℝ E₂) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, ∀ L : E₂ ≃L[ℝ] E₂, (∀ v, L v = tangentCoordChange I₂ x x₀ x v) →
      _root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv (atlasOrientation I₂ o x) =
        atlasOrientation I₂ o x₀ := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (eventually_chartRep_atlasOrientation (I₂ := I₂) o hn hdim x₀)
  have h1 : ∀ᶠ x in 𝓝 x₀, extChartAt I₂ x₀ x ∈ Metric.ball (extChartAt I₂ x₀ x₀) r :=
    (continuousAt_extChartAt (I := I₂) x₀).eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [h1, extChartAt_source_mem_nhds (I := I₂) x₀] with x hxb hxs
  intro L hL
  have hov : x ∈ (extChartAt I₂ x).source ∩ (extChartAt I₂ x₀).source :=
    ⟨mem_extChartAt_source x, hxs⟩
  have hO : IsOpen ((extChartAt I₂ x).source ∩ (extChartAt I₂ x₀).source) :=
    (isOpen_extChartAt_source x).inter (isOpen_extChartAt_source x₀)
  have hLe : (L : E₂ →L[ℝ] E₂) = tangentCoordChange I₂ x x₀ x := ContinuousLinearMap.ext hL
  -- the points `z` near `x` at which the two charts can be compared
  have hz1 : ∀ᶠ z in 𝓝 x, z ∈ (extChartAt I₂ x).source ∩ (extChartAt I₂ x₀).source :=
    hO.mem_nhds hov
  have hz2 : ∀ᶠ z in 𝓝 x, extChartAt I₂ x₀ z ∈ Metric.ball (extChartAt I₂ x₀ x₀) r :=
    (continuousAt_extChartAt' hxs).eventually (Metric.isOpen_ball.mem_nhds hxb)
  have hz3 : ∀ᶠ z in 𝓝 x, 0 < (tangentCoordChange I₂ x x₀ z).det *
      (tangentCoordChange I₂ x x₀ x).det := by
    have hc : ContinuousAt (fun z => (tangentCoordChange I₂ x x₀ z).det *
        (tangentCoordChange I₂ x x₀ x).det) x :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        ((continuousOn_tangentCoordChange x x₀).continuousAt (hO.mem_nhds hov))).mul
        continuousAt_const
    refine hc.eventually (lt_mem_nhds ?_)
    have hne : (tangentCoordChange I₂ x x₀ x).det ≠ 0 := by
      rw [← hLe]
      exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
    exact mul_self_pos.2 hne
  -- an interior point `q` of the chart at `x`, close to the image of `x`
  have hT : Filter.Tendsto (extChartAt I₂ x).symm
      (𝓝[interior (Set.range I₂)] (extChartAt I₂ x x)) (𝓝 x) := by
    have h := continuousAt_extChartAt_symm (I := I₂) x
    rw [ContinuousAt, extChartAt_to_inv] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hne := neBot_nhdsWithin_interior_range (I := I₂) x
  have hq5 : ∀ᶠ q in 𝓝[interior (Set.range I₂)] (extChartAt I₂ x x),
      q ∈ (extChartAt I₂ x).target :=
    nhdsWithin_mono _ interior_subset (extChartAt_target_mem_nhdsWithin (I := I₂) x)
  obtain ⟨q, hqrep, hq1, hq2, hq3, hq5⟩ :=
    ((eventually_chartRep_atlasOrientation (I₂ := I₂) o hn hdim x).and
      ((hT.eventually hz1).and ((hT.eventually hz2).and ((hT.eventually hz3).and hq5)))).exists
  have hqz : extChartAt I₂ x ((extChartAt I₂ x).symm q) = q := (extChartAt I₂ x).right_inv hq5
  have hzi : I₂.IsInteriorPoint ((extChartAt I₂ x).symm q) :=
    isInteriorPoint_extChartAt_symm hqrep.mem
  -- there the chart at `x₀` has the sign of the orientation at `x₀`
  have hrep₀ : ChartRep o (continuousOn_extChartAt_symm_interior (I := I₂) x₀)
      (extChartAt I₂ x₀ ((extChartAt I₂ x).symm q)) (atlasOrientation I₂ o x₀) 1 :=
    hball ⟨hq2, interior_mono (extChartAt_target_subset_range x₀)
      (extChartAt_mem_interior_target hq1.2 hzi)⟩
  obtain ⟨Lz, hLz⟩ := exists_continuousLinearEquiv_tangentCoordChange (I := I₂) hq1
  rw [← hqz] at hqrep
  have huniq := ChartRep.orientation_unique hn hdim
    (hqrep.extChartAt_change o hn hq1 hzi Lz hLz) hrep₀
  rw [← huniq]
  refine _root_.Orientation.map_eq_map_of_det_mul_det_pos (by simp) _ _ ?_ _
  have e1 : LinearMap.det (Lz.toLinearEquiv : E₂ →ₗ[ℝ] E₂) =
      (tangentCoordChange I₂ x x₀ ((extChartAt I₂ x).symm q)).det :=
    congrArg ContinuousLinearMap.det (ContinuousLinearMap.ext hLz : (Lz : E₂ →L[ℝ] E₂) = _)
  have e2 : LinearMap.det (L.toLinearEquiv : E₂ →ₗ[ℝ] E₂) = (tangentCoordChange I₂ x x₀ x).det :=
    congrArg ContinuousLinearMap.det hLe
  rw [e1, e2, mul_comm]
  exact hq3

/-- **Orientability does not depend on the atlas.**  Let a Hausdorff space `M` carry two `C¹`
manifold structures of the same finite dimension `n ≠ 0`, with boundary or corners allowed in
both.  If the first is orientable, so is the second. -/
theorem isOrientable_of_isOrientable (hn : finrank ℝ E₂ ≠ 0)
    (hdim : finrank ℝ E₁ = finrank ℝ E₂) (h : IsOrientableB I₁ M) : IsOrientableB I₂ M := by
  obtain ⟨o⟩ := h
  let f : M → _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂)) := fun x => atlasOrientation I₂ o x
  refine ⟨⟨f, fun x₀ => ?_⟩⟩
  filter_upwards [eventually_map_atlasOrientation (I₂ := I₂) o hn hdim x₀,
    extChartAt_source_mem_nhds (I := I₂) x₀] with x hx hxs
  have hxc : x ∈ (chartAt H₂ x₀).source := by rwa [extChartAt_source] at hxs
  let A : E₂ ≃ₗ[ℝ] E₂ := tangentCoordChangeEquiv (I := I₂) hxc
  exact ⟨A, fun v => rfl, hx A.toContinuousLinearEquiv fun v => rfl⟩

end Manifold
