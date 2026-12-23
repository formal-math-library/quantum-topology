/-
The relative skein module of a dented thickened surface without a cocore of the handle.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.Relative.CocorePush.Map
import Canon.Lemmas.Skein.Relative.CocorePush.Transport
import Canon.Lemmas.Skein.RelKauffman.Flagpole
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Pushing relative framed links off a cocore

Let `D` be a smooth embedding of the plane in a surface `F`.  In the thickened surface
`F × [0, 1]` let `Skein.Dent.outer D` be the complement of the open disc times `[0, 1]`, and
`Skein.Dent.dented D` its union with the handle `D (closed disc) × [3/4, 1]`, as in
`Skein.isTwoHandleAttachment_dent`.  For a point `w` of the open unit disc the segment
`{D w} × [3/4, 1]` is a cocore of the handle (`Skein.Dent.cocore`).

A relative framed link of `Dent.dented D` which misses the cocore is a relative framed link of
the region `Dent.dented D \ Dent.cocore D w` (`Skein.Directed.IsRelLink.diff`), and likewise for
isotopies of bands, skein triples and unions with trivial framed knots.  Pushing radially away from
the cocore (`Skein.CocorePush.pushMap`) carries all of these into `Dent.outer D`.  Hence:

* `Skein.exists_linearEquiv_dent_diff_cocore`: the inclusion of `Dent.outer D` in
  `Dent.dented D \ Dent.cocore D w` induces an isomorphism of relative skein modules, for framed
  points on the boundary circle of the disc below height `5/8`;
* `Skein.exists_isRelLink_mk_eq_of_segment`: a relative framed link of `Dent.dented D` which
  misses the cocores over all the points of a segment of the open disc has, in the complements
  of the cocores over the two end points of the segment, the class of one and the same relative
  framed link of `Dent.outer D`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The linear maps near a bijective one `L` are `L` after an automorphism of positive
determinant. -/
private theorem eventually_exists_det_pos [FiniteDimensional ℝ E] {L : E →L[ℝ] E'}
    (hL : Function.Bijective L) :
    ∀ᶠ T : E →L[ℝ] E' in 𝓝 L, ∃ A : E ≃ₗ[ℝ] E,
      0 < LinearMap.det (A : E →ₗ[ℝ] E) ∧ ∀ v, L (A v) = T v := by
  let e : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective (L : E →ₗ[ℝ] E') hL
  have : FiniteDimensional ℝ E' := Module.Finite.equiv e
  let G : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E' →ₗ[ℝ] E)
  have hG : Continuous fun T : E →L[ℝ] E' => G.comp T :=
    continuous_const.clm_comp continuous_id
  have hc : Continuous fun T : E →L[ℝ] E' => (G.comp T).det :=
    ContinuousLinearMap.continuous_det.comp hG
  have hid : G.comp L = ContinuousLinearMap.id ℝ E := by
    ext v
    exact e.symm_apply_apply v
  have h0 : 0 < (G.comp L).det := by
    rw [hid]
    simp [ContinuousLinearMap.det]
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h0] with T hT
  have hT' : 0 < LinearMap.det ((G.comp T : E →L[ℝ] E) : E →ₗ[ℝ] E) := hT
  refine ⟨LinearMap.equivOfDetNeZero _ hT'.ne', ?_, fun v => ?_⟩
  · have hA : ((LinearMap.equivOfDetNeZero _ hT'.ne' : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
        ((G.comp T : E →L[ℝ] E) : E →ₗ[ℝ] E) := LinearMap.ext fun _ => rfl
    rw [hA]
    exact hT'
  · exact e.apply_symm_apply (T v)

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
is locally constant in the parameter where the differential is bijective. -/
private theorem eventually_preservesAt_iff [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : Function.Bijective (mfderiv I I' (f t₀) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t₀) x₀ ↔ o.PreservesAt o' (f t) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  let L : E →L[ℝ] E' := mfderiv I I' (f t₀) x₀
  have hL : Function.Bijective L := hbij
  have hDL : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = L := hD₀
  have h2 : ∀ᶠ T : E →L[ℝ] E' in 𝓝 (inTangentCoordinates I I' (fun _ : ℝ => x₀)
      (fun t => f t x₀) (fun t => mfderiv I I' (f t) x₀) t₀ t₀), ∃ A : E ≃ₗ[ℝ] E,
      0 < LinearMap.det (A : E →ₗ[ℝ] E) ∧ ∀ v, L (A v) = T v := by
    rw [hDL]
    exact eventually_exists_det_pos hL
  have h3 := hD.tendsto.eventually h2
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨A, hA, hAL⟩ := ht3
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t v = B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  let Lt : E →L[ℝ] E' := mfderiv I I' (f t) x₀
  let B : E' ≃ₗ[ℝ] E' := B'
  have hconj : ∀ v, L (A v) = B (Lt v) := fun v => (hAL v).trans (hDx v)
  have hconj' : ∀ v, Lt (A.symm v) = B.symm (L v) := fun v => by
    rw [LinearEquiv.eq_symm_apply, ← hconj, LinearEquiv.apply_symm_apply]
  have hsymm : ∀ (C : E' ≃ₗ[ℝ] E')
      (x y : _root_.Orientation ℝ E' (Fin (Module.finrank ℝ E'))),
      _root_.Orientation.map (Fin (Module.finrank ℝ E')) C x = y →
      _root_.Orientation.map (Fin (Module.finrank ℝ E')) C.symm y = x := by
    intro C x y hxy
    rw [← _root_.Orientation.map_symm]
    exact (Equiv.symm_apply_eq _).2 hxy.symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact CarriesOrientation.of_conj (E := E) (E' := E') A B
      ((_root_.Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 hA) hB'o h hconj
  · exact CarriesOrientation.of_conj (E := E) (E' := E') A.symm B.symm
      (by
        rw [← _root_.Orientation.map_symm]
        exact (Equiv.symm_apply_eq _).2
          ((_root_.Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 hA).symm)
      (hsymm B _ _ hB'o) h hconj'

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have h : ∀ s, ∀ᶠ t in 𝓝 s, (o.PreservesAt o' (f s) x₀ ↔ o.PreservesAt o' (f t) x₀) :=
    fun s => eventually_preservesAt_iff (hf s) (hbij s)
  have hopen : IsOpen {t | o.PreservesAt o' (f t) x₀} := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [h s] with t ht
    exact ht.1 hs
  have hclosed : IsClosed {t | o.PreservesAt o' (f t) x₀} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_)
    filter_upwards [h s] with t ht
    exact fun ht' => hs (ht.2 ht')
  exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h₀⟩) t

end Manifold

namespace Skein

namespace CocorePush

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F} {w : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}

/-! ### Cocores and tubes -/

omit [ChartedSpace H' F] in
/-- A cocore is closed. -/
theorem isClosed_cocore [T1Space F] (D : EuclideanSpace ℝ (Fin 2) → F)
    (w : EuclideanSpace ℝ (Fin 2)) : IsClosed (Dent.cocore D w) := by
  have h : Dent.cocore D w = ({D w} : Set F) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} := by
    ext x
    simp [Dent.cocore]
  rw [h]
  exact isClosed_singleton.prod (isClosed_le continuous_const continuous_subtype_val)

omit [ChartedSpace H' F] in
/-- A tube around a cocore is closed. -/
theorem isClosed_tube [T2Space F] (hD : Continuous D) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    IsClosed (tube D w τ) :=
  ((isCompact_closedBall w _).image hD).isClosed.prod
    (isClosed_le continuous_const continuous_subtype_val)

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The complement of the open disc times `[0, 1]` does not meet the cocores over the points of
the open disc. -/
theorem disjoint_outer_cocore (hw : ‖w‖ < 1) : Disjoint (Dent.outer D) (Dent.cocore D w) :=
  disjoint_left.2 fun _ hx hc =>
    hx.1 (hc.1 ▸ mem_image_of_mem D (mem_ball_zero_iff.2 hw))

omit [ChartedSpace H' F] in
/-- A compact set which misses the cocores over a compact set `K` of points misses the tubes
around all these cocores, for parameters close to `1`. -/
theorem exists_forall_disjoint_tube [T2Space F] (hD : Continuous D)
    {C : Set (F × unitInterval)} (hC : IsCompact C) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hCK : ∀ w ∈ K, Disjoint C (Dent.cocore D w)) :
    ∃ τ₀ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico τ₀ 1, ∀ w ∈ K, Disjoint C (tube D w τ) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    D ⁻¹' (Prod.fst '' (C ∩ {x : F × unitInterval | 3 / 4 ≤ (x.2 : ℝ)})) with hS
  have hSc : IsClosed S :=
    ((hC.inter_right (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).image continuous_fst).isClosed.preimage hD
  have hKS : Disjoint K S := by
    refine disjoint_left.2 fun w hw hwS => ?_
    obtain ⟨x, ⟨hxC, hxt⟩, hx1⟩ := hwS
    exact disjoint_left.1 (hCK w hw) hxC ⟨hx1, hxt⟩
  obtain ⟨δ, hδ, hdisj⟩ := hKS.exists_thickenings hK hSc
  refine ⟨max 0 (1 - δ / 4), ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩,
    fun τ hτ w hw => ?_⟩
  refine disjoint_left.2 ?_
  rintro x hxC ⟨⟨v, hv, hvx⟩, hxt⟩
  have hvS : v ∈ S := ⟨x, ⟨hxC, hxt⟩, hvx.symm⟩
  have h1 : 1 - δ / 4 ≤ τ := (le_max_right _ _).trans hτ.1
  have hdist : dist v w < δ := by
    rw [Metric.mem_closedBall] at hv
    linarith
  exact disjoint_left.1 hdisj (Metric.mem_thickening_iff.2 ⟨w, hw, hdist⟩)
    (Metric.self_subset_thickening hδ S hvS)

/-! ### The pushes as pushes of regions -/

section Push

variable [T2Space F] [IsManifold J ∞ F] {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval}

/-- The push away from a cocore pushes a part `C` of a region `N` into a region `N'` as soon as
it maps the points of `N` in an open set around `C` into `N'`, for framed points at heights up
to `5/8`. -/
theorem isRegionPush_pushMap (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8)
    {N N' C U : Set (F × unitInterval)} (hU : IsOpen U) (hCU : C ⊆ U)
    (hmaps : ∀ x ∈ N ∩ U, pushMap D w τ x ∈ N') :
    IsRegionPush (J.prod (𝓡∂ 1)) N N' ξ C (pushMap D w τ) :=
  have hinj : Injective D := hD.isEmbedding.injective
  ⟨contMDiff_pushMap hJ hD hw.le hτ,
    ⟨pullMap D w τ, contMDiff_pullMap hJ hD hw.le τ, pullMap_pushMap hinj w hτ,
      pushMap_pullMap hinj w hτ⟩,
    ⟨U, hU, hCU, hmaps⟩, fun i t ht => pushMap_of_le hinj w τ (hξ i t ht)⟩

/-- The push away from a cocore pushes into `Dent.outer D` every part, outside the tube around
the cocore, of a region contained in the dented thickened surface. -/
theorem isRegionPush_pushMap_of_disjoint_tube (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8)
    {N C : Set (F × unitInterval)} (hN : N ⊆ Dent.dented D) (hC : Disjoint C (tube D w τ)) :
    IsRegionPush (J.prod (𝓡∂ 1)) N (Dent.outer D) ξ C (pushMap D w τ) :=
  isRegionPush_pushMap hJ hD hw hτ hξ (isClosed_tube hD.contMDiff.continuous w τ).isOpen_compl
    (fun _ hx hxt => disjoint_left.1 hC hx hxt)
    fun _ hx => pushMap_mem_outer_of_notMem_tube hD.isEmbedding.injective hw hτ (hN hx.1) hx.2

/-- The pushes away from a cocore preserve every orientation of the thickened surface. -/
theorem preserves_pushMap (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval)) (hw : ‖w‖ ≤ 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) : o.Preserves o (pushMap D w τ) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  have : IsManifold (J.prod (𝓡∂ 1)) 1 (F × unitInterval) := IsManifold.of_le (n := ∞) (by simp)
  have hθ : ContDiff ℝ ∞ fun u : ℝ => τ * Real.smoothTransition u :=
    contDiff_const.mul Real.smoothTransition.contDiff
  have hθc : ∀ u : ℝ, τ * Real.smoothTransition u ∈ Icc (0 : ℝ) τ := fun u =>
    ⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg u),
      mul_le_of_le_one_right hτ.1 (Real.smoothTransition.le_one u)⟩
  have hτu : ∀ u : ℝ, τ * Real.smoothTransition u ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨(hθc u).1, (hθc u).2.trans_lt hτ.2⟩
  have hfam : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
      (Function.uncurry fun (u : ℝ) (x : F × unitInterval) =>
        pushMap D w (τ * Real.smoothTransition u) x) :=
    contMDiff_pushMap_comp hJ hD (γ := fun _ => w) (θ := fun u => τ * Real.smoothTransition u)
      contDiff_const (fun _ => hw) hθ hτ.2 hθc
  intro x
  have hbij : ∀ u : ℝ, Bijective (mfderiv (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
      (pushMap D w (τ * Real.smoothTransition u)) x) := by
    intro u
    have h1 : MDifferentiable (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
        (pushMap D w (τ * Real.smoothTransition u)) :=
      (contMDiff_pushMap hJ hD hw (hτu u)).mdifferentiable (by simp)
    have h2 : MDifferentiable (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
        (pullMap D w (τ * Real.smoothTransition u)) :=
      (contMDiff_pullMap hJ hD hw _).mdifferentiable (by simp)
    refine ⟨injective_mfderiv_of_leftInverse (h1 x) (h2 _) (pullMap_pushMap hinj w (hτu u)), ?_⟩
    have h3 := surjective_mfderiv_of_rightInverse
      (y := pushMap D w (τ * Real.smoothTransition u) x) (h1 _) (h2 _)
      (pushMap_pullMap hinj w (hτu u))
    rwa [pullMap_pushMap hinj w (hτu u)] at h3
  have h0 : o.PreservesAt o (pushMap D w (τ * Real.smoothTransition 0)) x := by
    have hid : pushMap D w (τ * Real.smoothTransition 0) = id := by
      funext y
      rw [Real.smoothTransition.zero, mul_zero, pushMap_zero hinj]
      rfl
    rw [hid]
    exact Manifold.Orientation.preservesAt_id o x
  have key := Manifold.Orientation.PreservesAt.of_family
    (f := fun (u : ℝ) (x : F × unitInterval) => pushMap D w (τ * Real.smoothTransition u) x)
    (t₀ := 0) (fun u => (hfam.of_le (by simp)).contMDiffAt) hbij h0 1
  have h1 : τ * Real.smoothTransition 1 = τ := by rw [Real.smoothTransition.one, mul_one]
  rwa [h1] at key

/-- **Moving pushes move a link by an isotopy of bands.**  Let the centre `γ u` of the push move
smoothly in the open unit disc and the parameter `θ u` in a compact part of `[0, 1)`.  If at
every time `u` in `[0, 1]` the bands `b`, `a` are those of a relative framed link of some region
`N`, and the push at time `u` carries the points of `N` in an open set around the link into
`N'`, then the pushes at the times `0` and `1` of the link are joined by an isotopy of bands of
`N'`. -/
theorem relBandIsotopic_pushMap_image (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8) {N' : Set (F × unitInterval)}
    (hξN' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary (J.prod (𝓡∂ 1)) N')
    {n m : ℕ} {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ u, ‖γ u‖ < 1)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {c : ℝ} (hc : c < 1) (hθc : ∀ u, θ u ∈ Icc (0 : ℝ) c)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, ∃ N : Set (F × unitInterval),
      IsRelLinkParam (J.prod (𝓡∂ 1)) N ξ b a ∧ ∃ U : Set (F × unitInterval), IsOpen U ∧
        bandSet b ∪ arcSet a ⊆ U ∧ ∀ x ∈ N ∩ U, pushMap D (γ u) (θ u) x ∈ N') :
    Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) N' ξ (pushMap D (γ 0) (θ 0) '' (bandSet b ∪ arcSet a))
      (pushMap D (γ 1) (θ 1) '' (bandSet b ∪ arcSet a)) := by
  obtain ⟨N0, hp0, -⟩ := hp 0 (left_mem_Icc.2 zero_le_one)
  exact relBandIsotopic_image_of_family hp0.1.1 hp0.2.2.1
    (fun u => pushMap D (γ u) (θ u))
    (contMDiff_pushMap_comp hJ hD hγ (fun u => (hγ1 u).le) hθ hc hθc) fun u hu => by
      obtain ⟨N, hpN, U, hU, hLU, hmaps⟩ := hp u hu
      exact hpN.regionPush (isRegionPush_pushMap hJ hD (hγ1 u)
        ⟨(hθc u).1, (hθc u).2.trans_lt hc⟩ hξ hU hLU hmaps) hξN'

/-- A relative framed link of a region which every push away from the cocore over `D w` keeps in
itself is joined to its pushes by isotopies of bands of the region. -/
theorem relBandIsotopic_image_pushMap_of_mapsTo (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8)
    {N : Set (F × unitInterval)}
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary (J.prod (𝓡∂ 1)) N)
    (hN : ∀ τ' ∈ Ico (0 : ℝ) 1, ∀ x ∈ N, pushMap D w τ' x ∈ N) {L : Set (F × unitInterval)}
    (hL : Directed.IsRelLink (J.prod (𝓡∂ 1)) N ξ L) :
    Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) N ξ L (pushMap D w τ '' L) := by
  have hinj : Injective D := hD.isEmbedding.injective
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  have hθc : ∀ u : ℝ, τ * Real.smoothTransition u ∈ Icc (0 : ℝ) τ := fun u =>
    ⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg u),
      mul_le_of_le_one_right hτ.1 (Real.smoothTransition.le_one u)⟩
  have key := relBandIsotopic_pushMap_image hJ hD hξ hξN (b := b) (a := a)
    (γ := fun _ => w) contDiff_const (fun _ => hw)
    (θ := fun u => τ * Real.smoothTransition u)
    (contDiff_const.mul Real.smoothTransition.contDiff) hτ.2 hθc
    fun u _ => ⟨N, hp, univ, isOpen_univ, subset_univ _, fun x hx =>
      hN _ ⟨(hθc u).1, (hθc u).2.trans_lt hτ.2⟩ x hx.1⟩
  have h0 : pushMap D w (τ * Real.smoothTransition 0) '' (bandSet b ∪ arcSet a) =
      bandSet b ∪ arcSet a := by
    rw [Real.smoothTransition.zero, mul_zero]
    refine (image_congr fun x _ => pushMap_zero hinj w x).trans (image_id' _)
  have h1 : τ * Real.smoothTransition 1 = τ := by rw [Real.smoothTransition.one, mul_one]
  rw [h0, h1] at key
  exact key

end Push

end CocorePush

open CocorePush

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  [T2Space F] [IsManifold J ∞ F] (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval))
  {D : EuclideanSpace ℝ (Fin 2) → F} {w : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
  {ξ : Fin k → ℝ → F × unitInterval}

/-! ### Framed points -/

/-- Framed points of `Dent.outer D` on the boundary circle of the disc below height `5/8` are framed
points of the dented thickened surface without a cocore. -/
theorem isFramedPoints_dent_diff_cocore (hD : Continuous D) (hinj : Injective D)
    (w : EuclideanSpace ℝ (Fin 2))
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8) :
    IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D w) ξ := by
  have h := isFramedPoints_dent hD hinj hξ hc
  refine ⟨h.1, h.2.1, h.2.2.1, fun i t ht => ?_⟩
  refine (mem_regionBoundary_diff_iff (isClosed_cocore D w) fun hmem => ?_).2 (h.2.2.2 i t ht)
  have h1 : (3 / 4 : ℝ) ≤ ((ξ i t).2 : ℝ) := hmem.2
  linarith [(hc i t ht).2]

/-- A compact part of the complement of the cocore misses the tubes around the cocore for
parameters close to `1`. -/
theorem exists_disjoint_tube (hD : Continuous D) {C : Set (F × unitInterval)}
    (hC : IsCompact C) (hCM : C ⊆ Dent.dented D \ Dent.cocore D w) :
    ∃ τ ∈ Ico (0 : ℝ) 1, Disjoint C (tube D w τ) := by
  obtain ⟨τ₀, hτ₀, h⟩ := exists_forall_disjoint_tube hD hC (isCompact_singleton (x := w))
    fun w' hw' => by
      rw [mem_singleton_iff.1 hw']
      exact disjoint_left.2 fun x hx hxc => (hCM hx).2 hxc
  exact ⟨τ₀, hτ₀, h τ₀ ⟨le_rfl, hτ₀.2⟩ w rfl⟩

/-! ### The class of the pushed link -/

section Class

variable (D w ξ) (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- The class in the relative skein module of `Dent.outer D` of a subset `K` of the thickened
surface pushed away from the cocore over `D w`, by a push whose tube does not meet `K`; it is
`0` when `K` meets all the tubes.  For a relative framed link of the complement of the cocore
the class does not depend on the push, see `Skein.pushClass_eq`. -/
def pushClass (K : Set (F × unitInterval)) : Directed.RelSkeinModule o (Dent.outer D) ξ R A :=
  if h : ∃ τ ∈ Ico (0 : ℝ) 1, Disjoint K (tube D w τ) then
    Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A (pushMap D w (Classical.choose h) '' K)
  else 0

variable {D w ξ}

/-- The class of the pushed link is the class of its image under every push whose tube does not
meet the link. -/
theorem pushClass_eq (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hw : ‖w‖ < 1)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.outer D) ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8)
    {K : Set (F × unitInterval)}
    (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D w) ξ K) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hd : Disjoint K (tube D w τ)) :
    pushClass o D w ξ R A K =
      Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A (pushMap D w τ '' K) := by
  have hex : ∃ τ ∈ Ico (0 : ℝ) 1, Disjoint K (tube D w τ) := ⟨τ, hτ, hd⟩
  obtain ⟨hτ', hd'⟩ := Classical.choose_spec hex
  set τ' := Classical.choose hex with hτ'def
  rw [pushClass, dif_pos hex]
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  set θ : ℝ → ℝ := fun u => τ' + Real.smoothTransition u * (τ - τ') with hθdef
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hθmem : ∀ u, min τ τ' ≤ θ u ∧ θ u ≤ max τ τ' := by
    intro u
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total τ τ' with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      constructor <;> simp only [hθdef] <;> nlinarith
    · rw [min_eq_right hle, max_eq_left hle]
      constructor <;> simp only [hθdef] <;> nlinarith
  have hmin : Disjoint (bandSet b ∪ arcSet a) (tube D w (min τ τ')) := by
    rcases le_total τ τ' with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  have hθc : ∀ u, θ u ∈ Icc (0 : ℝ) (max τ τ') := fun u =>
    ⟨(le_min hτ.1 hτ'.1).trans (hθmem u).1, (hθmem u).2⟩
  have key := relBandIsotopic_pushMap_image hJ hD hξh hξ.2.2.2 (b := b) (a := a)
    (γ := fun _ => w) contDiff_const (fun _ => hw) hθ (max_lt hτ.2 hτ'.2) hθc
    fun u _ => ⟨Dent.dented D \ Dent.cocore D w, hp, (tube D w (θ u))ᶜ,
      (isClosed_tube hD.contMDiff.continuous w _).isOpen_compl,
      fun x hx hxt => disjoint_left.1 hmin hx (tube_subset_tube D w (hθmem u).1 hxt),
      fun x hx => pushMap_mem_outer_of_notMem_tube hD.isEmbedding.injective hw
        ⟨(hθc u).1, (hθc u).2.trans_lt (max_lt hτ.2 hτ'.2)⟩ hx.1.1 hx.2⟩
  have h0 : θ 0 = τ' := by simp [hθdef, Real.smoothTransition.zero]
  have h1 : θ 1 = τ := by simp [hθdef, Real.smoothTransition.one]
  rw [h0, h1] at key
  exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A key

end Class

/-! ### The isomorphism -/

section Equiv

variable (R : Type*) [CommRing R] (A : Rˣ)

variable {o R A} in
/-- The linear map of relative skein modules which pushes the relative framed links of the
complement of a cocore in the dented thickened surface into `Dent.outer D`: it sends the class
of a link to the class of its image under every push whose tube does not meet the link. -/
theorem exists_pushHom (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hw : ‖w‖ < 1)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.outer D) ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8) :
    ∃ f : Directed.RelSkeinModule o (Dent.dented D \ Dent.cocore D w) ξ R A →ₗ[R]
        Directed.RelSkeinModule o (Dent.outer D) ξ R A,
      ∀ (K : Set (F × unitInterval)) (τ : ℝ),
        Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D w) ξ K →
        τ ∈ Ico (0 : ℝ) 1 →
        Disjoint K (tube D w τ) →
        f (Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w) ξ R A K) =
          Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A (pushMap D w τ '' K) := by
  have hDc : Continuous D := hD.contMDiff.continuous
  have hpush : ∀ {C : Set (F × unitInterval)} {τ : ℝ}, τ ∈ Ico (0 : ℝ) 1 →
      Disjoint C (tube D w τ) →
      IsRegionPush (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D w) (Dent.outer D) ξ C
        (pushMap D w τ) :=
    fun hτ hC => isRegionPush_pushMap_of_disjoint_tube hJ hD hw hτ hξh sdiff_subset hC
  have hcls : ∀ {K C : Set (F × unitInterval)} {τ : ℝ},
      Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D w) ξ K →
      K ⊆ C → τ ∈ Ico (0 : ℝ) 1 →
      Disjoint C (tube D w τ) →
      pushClass o D w ξ R A K =
        Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A (pushMap D w τ '' K) :=
    fun hK hKC hτ hC => pushClass_eq o R A hJ hD hw hξ hξh hK hτ (hC.mono_left hKC)
  refine ⟨Directed.RelSkeinModule.lift (pushClass o D w ξ R A) ?_ ?_ ?_, fun K τ hK hτ hd => ?_⟩
  · intro L L' h
    obtain ⟨C, hC, hCM, hLC, hL'C, hall⟩ := h.exists_regionPush
    obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hDc hC hCM
    rw [hcls h.isRelLink_fst hLC hτ hd, hcls h.isRelLink_snd hL'C hτ hd]
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
      (hall _ _ (hpush hτ hd) hξ.2.2.2)
  · intro Lp L0 Li h
    obtain ⟨C, hC, hCM, hpC, h0C, hiC, hall⟩ := h.exists_regionPush
    obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hDc hC hCM
    rw [hcls h.isRelLink_pos hpC hτ hd, hcls h.1 h0C hτ hd, hcls h.2.1 hiC hτ hd]
    exact Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o _ ξ R A
      (hall _ _ (hpush hτ hd) (preserves_pushMap hJ hD o hw.le hτ) hξ.2.2.2)
  · intro L L' h
    obtain ⟨C, hC, hCM, hLC, hL'C, hall⟩ := h.exists_regionPush
    obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hDc hC hCM
    rw [hcls h.1 hLC hτ hd, hcls h.2.1 hL'C hτ hd]
    exact Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o _ ξ R A
      (hall _ _ (hpush hτ hd) (preserves_pushMap hJ hD o hw.le hτ) hξ.2.2.2)
  · rw [Directed.RelSkeinModule.lift_mk _ _ _ _ hK]
    exact pushClass_eq o R A hJ hD hw hξ hξh hK hτ hd

/-- **Pushing off a cocore, with the push.**  The relative skein module of the complement of the
cocore over `D w` in the dented thickened surface is isomorphic to the relative skein module of
`Dent.outer D`, by an isomorphism which sends the class of every relative framed link of
`Dent.outer D` to its class and the class of every relative framed link `K` of the complement of
the cocore to the class of `pushMap D w τ '' K`, for every push whose tube does not meet `K`. -/
theorem exists_linearEquiv_pushMap (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hw : ‖w‖ < 1)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8) :
    ∃ e : Directed.RelSkeinModule o (Dent.dented D \ Dent.cocore D w) ξ R A ≃ₗ[R]
        Directed.RelSkeinModule o (Dent.outer D) ξ R A,
      (∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.outer D) ξ L →
        e (Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w) ξ R A L) =
          Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A L) ∧
      ∀ (K : Set (F × unitInterval)) (τ : ℝ),
        Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D w) ξ K →
        τ ∈ Ico (0 : ℝ) 1 →
        Disjoint K (tube D w τ) →
        e (Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w) ξ R A K) =
          Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A (pushMap D w τ '' K) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDc : Continuous D := hD.contMDiff.continuous
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8 := fun i t ht => by
    linarith [(hc i t ht).2]
  have hsub : Dent.outer D ⊆ Dent.dented D \ Dent.cocore D w := fun x hx =>
    ⟨Or.inl hx, fun hxc => disjoint_left.1 (disjoint_outer_cocore hw) hx hxc⟩
  have hξM : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D w) ξ :=
    isFramedPoints_dent_diff_cocore hDc hinj w hξ hc
  obtain ⟨f, hf⟩ := exists_pushHom (o := o) (R := R) (A := A) hJ hD hw hξ hξh
  -- the pushed link of a link of the complement of the cocore
  have hfK : ∀ K, Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D w) ξ K →
      ∃ τ ∈ Ico (0 : ℝ) 1,
        Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.outer D) ξ (pushMap D w τ '' K) ∧
        f (Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w) ξ R A K) =
          Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A (pushMap D w τ '' K) := by
    intro K hK
    obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hDc hK.isCompact_of_isRelLink hK.subset_of_isRelLink
    exact ⟨τ, hτ, hK.regionPush
      (isRegionPush_pushMap_of_disjoint_tube hJ hD hw hτ hξh sdiff_subset hd) hξ.2.2.2,
      hf K τ hK hτ hd⟩
  have h1 : f ∘ₗ Directed.RelSkeinModule.inclusion o R A hsub hξM = LinearMap.id := by
    refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    obtain ⟨τ, hτ, -, hτf⟩ := hfK L (hL.of_subset hsub hξM)
    rw [LinearMap.comp_apply, Directed.RelSkeinModule.inclusion_mk o R A hsub hξM hL, hτf,
      LinearMap.id_apply]
    exact (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
      (relBandIsotopic_image_pushMap_of_mapsTo hJ hD hw hτ hξh hξ.2.2.2
        (fun τ' hτ' x hx => pushMap_mem_outer hinj hw hτ' hx) hL)).symm
  have h2 : Directed.RelSkeinModule.inclusion o R A hsub hξM ∘ₗ f = LinearMap.id := by
    refine Directed.RelSkeinModule.hom_ext fun K hK => ?_
    obtain ⟨τ, hτ, hτL, hτf⟩ := hfK K hK
    rw [LinearMap.comp_apply, hτf, Directed.RelSkeinModule.inclusion_mk o R A hsub hξM hτL,
      LinearMap.id_apply]
    exact (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
      (relBandIsotopic_image_pushMap_of_mapsTo hJ hD hw hτ hξh hξM.2.2.2
        (fun τ' hτ' x hx => pushMap_mem_diff_cocore hinj hw hτ' hx) hK)).symm
  refine ⟨LinearEquiv.ofLinearMap f (Directed.RelSkeinModule.inclusion o R A hsub hξM) h1 h2,
    fun L hL => ?_, hf⟩
  have h3 := LinearMap.congr_fun h1 (Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A L)
  rwa [LinearMap.comp_apply, Directed.RelSkeinModule.inclusion_mk o R A hsub hξM hL,
    LinearMap.id_apply] at h3

end Equiv

/-- **Pushing off a cocore.**  Let `D` be a smooth embedding of the plane in a surface `F`, let
`Dent.outer D` be the complement of the open disc times `[0, 1]` in the thickened surface and
`Dent.dented D` its union with the handle `D (closed disc) × [3/4, 1]`.  For a point `w` of the
open disc and framed points on the boundary circle of the disc below height `5/8`, the relative
skein module of the complement in `Dent.dented D` of the cocore `{D w} × [3/4, 1]` is isomorphic
to the relative skein module of `Dent.outer D`, by an isomorphism which sends the class of every
relative framed link of `Dent.outer D` to its class: every relative framed link, isotopy and
skein relation of `Dent.dented D` that misses the cocore can be pushed radially into
`Dent.outer D`. -/
theorem exists_linearEquiv_dent_diff_cocore (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval))
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule o (Dent.dented D \ Dent.cocore D w) ξ R A ≃ₗ[R]
        Directed.RelSkeinModule o (Dent.outer D) ξ R A,
      ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.outer D) ξ L →
        e (Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w) ξ R A L) =
          Directed.RelSkeinModule.mk o (Dent.outer D) ξ R A L := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv_pushMap o R A hJ hD (mem_ball_zero_iff.1 hw) hξ hc
  exact ⟨e, he⟩

/-- **Cocores over a segment.**  Let `K` be a relative framed link of the dented thickened
surface `Dent.dented D` which misses the cocores over all the points of the segment from `w₀` to
`w₁` in the open disc.  Then there is a relative framed link `L` of `Dent.outer D` which has
the class of `K` both in the complement of the cocore over `D w₀` and in the complement of the
cocore over `D w₁`.
So the isomorphisms of `Skein.exists_linearEquiv_dent_diff_cocore` for `w₀` and for `w₁` take
the same value, the class of `L`, on the class of `K`. -/
theorem exists_isRelLink_mk_eq_of_segment (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval))
    {w₀ w₁ : EuclideanSpace ℝ (Fin 2)} (hw₀ : w₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw₁ : w₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    (R : Type*) [CommRing R] (A : Rˣ) {K : Set (F × unitInterval)}
    (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.dented D) ξ K)
    (hmiss : ∀ w ∈ segment ℝ w₀ w₁, Disjoint K (Dent.cocore D w)) :
    ∃ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.outer D) ξ L ∧
      Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w₀) ξ R A K =
        Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w₀) ξ R A L ∧
      Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w₁) ξ R A K =
        Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w₁) ξ R A L := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDc : Continuous D := hD.contMDiff.continuous
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8 := fun i t ht => by
    linarith [(hc i t ht).2]
  have hseg : ∀ w ∈ segment ℝ w₀ w₁, ‖w‖ < 1 := fun w hw =>
    mem_ball_zero_iff.1 ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).segment_subset hw₀ hw₁ hw)
  have hsegc : IsCompact (segment ℝ w₀ w₁) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨τ₀, hτ₀, hτall⟩ := exists_forall_disjoint_tube hDc hK.isCompact_of_isRelLink hsegc hmiss
  have hτ : τ₀ ∈ Ico τ₀ 1 := ⟨le_rfl, hτ₀.2⟩
  -- the two ends of the segment
  have hends : ∀ w ∈ segment ℝ w₀ w₁,
      Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w) ξ R A K =
        Directed.RelSkeinModule.mk o (Dent.dented D \ Dent.cocore D w) ξ R A
          (pushMap D w τ₀ '' K) := by
    intro w hw
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
      (relBandIsotopic_image_pushMap_of_mapsTo hJ hD (hseg w hw) hτ₀ hξh
        (isFramedPoints_dent_diff_cocore hDc hinj w hξ hc).2.2.2
        (fun τ' hτ' x hx => pushMap_mem_diff_cocore hinj (hseg w hw) hτ' hx)
        (hK.diff (isClosed_cocore D w) (hmiss w hw)))
  -- the moving push
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => w₀ + Real.smoothTransition u • (w₁ - w₀)
    with hγdef
  have hγ : ContDiff ℝ ∞ γ :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hγseg : ∀ u, γ u ∈ segment ℝ w₀ w₁ := fun u => by
    rw [segment_eq_image']
    exact ⟨Real.smoothTransition u,
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩, rfl⟩
  have key := relBandIsotopic_pushMap_image hJ hD hξh hξ.2.2.2 (b := b) (a := a) hγ
    (fun u => hseg _ (hγseg u)) (θ := fun _ => τ₀) contDiff_const hτ₀.2
    (fun _ => ⟨hτ₀.1, le_rfl⟩)
    fun u _ => ⟨Dent.dented D, hp, (tube D (γ u) τ₀)ᶜ, (isClosed_tube hDc _ _).isOpen_compl,
      fun x hx hxt => disjoint_left.1 (hτall τ₀ hτ _ (hγseg u)) hx hxt,
      fun x hx => pushMap_mem_outer_of_notMem_tube hinj (hseg _ (hγseg u)) hτ₀ hx.1 hx.2⟩
  have h0 : γ 0 = w₀ := by simp [hγdef, Real.smoothTransition.zero]
  have h1 : γ 1 = w₁ := by simp [hγdef, Real.smoothTransition.one]
  rw [h0, h1] at key
  have hsub : Dent.outer D ⊆ Dent.dented D \ Dent.cocore D w₁ := fun x hx =>
    ⟨Or.inl hx, fun hxc =>
      disjoint_left.1 (disjoint_outer_cocore (mem_ball_zero_iff.1 hw₁)) hx hxc⟩
  refine ⟨_, key.isRelLink_fst, hends w₀ (left_mem_segment ℝ w₀ w₁), ?_⟩
  rw [hends w₁ (right_mem_segment ℝ w₀ w₁)]
  exact (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
    (key.of_subset hsub (isFramedPoints_dent_diff_cocore hDc hinj w₁ hξ hc))).symm

end Skein
