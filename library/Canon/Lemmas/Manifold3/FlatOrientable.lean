/-
Closed locally flat surfaces in space are orientable.
-/
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.SliceSign
import Canon.Lemmas.Manifold3.FlatSeparation

/-!
# Locally flat surfaces in space are orientable

A closed locally flat surface in space is the frontier of a closed set.  The charts of space that
preserve orientation and carry this set to the upper half-space restrict to charts of the surface,
and the changes between these preserve orientation.

## Main results

* `TopManifold.isOrientationPreservingAt_slice`: a map of `ℝ² × ℝ` that keeps the sides of the
  plane and preserves orientation preserves the orientation of the plane.
* `TopManifold.exists_orientedAtlas_of_flat`: the charts of the surface.
-/

open Set Topology Filter Module

noncomputable section

namespace TopManifold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A reflection of the plane. -/
private theorem exists_reflection :
    ∃ ρ : E2 ≃L[ℝ] E2, LinearMap.det (ρ.toLinearEquiv : E2 →ₗ[ℝ] E2) < 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E2)
  refine ⟨(ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv, ?_⟩
  change LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : E2 →ₗ[ℝ] E2) < 0
  rw [SphereDegree.det_reflection_orthogonal_singleton hv]
  norm_num

/-- The reflection of space which reflects the planes. -/
private theorem det_prodCongr (ρ : E2 ≃L[ℝ] E2) :
    LinearMap.det ((ρ.prodCongr (.refl ℝ ℝ)).toLinearEquiv : E2 × ℝ →ₗ[ℝ] E2 × ℝ) =
      LinearMap.det (ρ.toLinearEquiv : E2 →ₗ[ℝ] E2) := by
  refine (LinearMap.det_prodMap (ρ.toLinearEquiv : E2 →ₗ[ℝ] E2)
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).trans ?_
  rw [LinearMap.det_id, mul_one]

/-- A map that preserves orientation and keeps the sides of the plane preserves the orientation of
the plane. -/
theorem isOrientationPreservingAt_slice {T : E2 × ℝ → E2 × ℝ} {D : Set (E2 × ℝ)} (hD : IsOpen D)
    (hc : ContinuousOn T D) (hi : InjOn T D) {u : E2} (hu : (u, (0 : ℝ)) ∈ D)
    (hs : ∀ q ∈ D, (0 < q.2 → 0 < (T q).2) ∧ (q.2 < 0 → (T q).2 < 0) ∧ (q.2 = 0 → (T q).2 = 0))
    (h : IsOrientationPreservingAt T (u, 0)) :
    IsOrientationPreservingAt (fun v => (T (v, 0)).1) u := by
  set τ : E2 → E2 := fun v => (T (v, 0)).1
  have hj : Continuous fun v : E2 => (v, (0 : ℝ)) := by fun_prop
  have hU : IsOpen ((fun v : E2 => (v, (0 : ℝ))) ⁻¹' D) := hD.preimage hj
  have h0 : ∀ v : E2, (v, (0 : ℝ)) ∈ D → T (v, 0) = (τ v, 0) := fun v hv =>
    Prod.ext rfl ((hs _ hv).2.2 rfl)
  have hτc : ContinuousOn τ ((fun v : E2 => (v, (0 : ℝ))) ⁻¹' D) :=
    (continuous_fst.comp_continuousOn hc).comp hj.continuousOn fun v hv => hv
  have hτi : InjOn τ ((fun v : E2 => (v, (0 : ℝ))) ⁻¹' D) := fun v hv w hw e =>
    congrArg Prod.fst (hi hv hw (by rw [h0 v hv, h0 w hw, e]))
  obtain ⟨ρ, hρ⟩ := exists_reflection
  refine (LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg (by simp) hU hτc hτi hu ρ
    hρ).resolve_right fun h' => ?_
  refine LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hD hc hi hu
    (ρ.prodCongr (.refl ℝ ℝ)) ((det_prodCongr ρ).trans_lt hρ) h ?_
  refine Checks.HomologicalDual.isOrientationPreservingAt_of_keeps_sides h' ?_ ?_ ?_
  · filter_upwards [hD.mem_nhds hu] with q hq
    exact (ρ.prodCongr (.refl ℝ ℝ)).continuous.continuousAt.comp (hc.continuousAt (hD.mem_nhds hq))
  · filter_upwards [hU.mem_nhds hu] with v hv
    simp [h0 v hv]
  · filter_upwards [hD.mem_nhds hu] with q hq
    exact ⟨(hs q hq).1, (hs q hq).2.1⟩

variable {M : Type*} [TopologicalSpace M]

/-- A chart read in an open embedding is continuous. -/
private theorem continuousOn_comp {g : M → E2 × ℝ} (hg : IsOpenEmbedding g) {k : E2 × ℝ → M}
    (hk : ∀ y, k (g y) = y) (φ : OpenPartialHomeomorph M (E2 × ℝ)) :
    ContinuousOn (φ ∘ k) (g '' φ.source) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ContinuousAt.continuousWithinAt (hg.continuousAt_iff.1 ?_)
  rw [Function.comp_assoc, show k ∘ g = id from funext hk]
  exact φ.continuousAt hy

/-- A chart read in an embedding is injective. -/
private theorem injOn_comp {g : M → E2 × ℝ} {k : E2 × ℝ → M} (hk : ∀ y, k (g y) = y)
    (φ : OpenPartialHomeomorph M (E2 × ℝ)) : InjOn (φ ∘ k) (g '' φ.source) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ e
  rw [Function.comp_apply, Function.comp_apply, hk, hk] at e
  rw [φ.injOn hy hz e]

/-- A flat side has a chart that preserves orientation. -/
private theorem exists_chart_of_isFlatSideAt {g : M → E2 × ℝ} (hg : IsOpenEmbedding g)
    {k : E2 × ℝ → M} (hk : ∀ y, k (g y) = y) {P : Set M} {x : M} (h : IsFlatSideAt 2 P x) :
    ∃ φ : OpenPartialHomeomorph M (E2 × ℝ), x ∈ φ.source ∧ φ.IsImage P {z | 0 ≤ z.2} ∧
      ∀ y ∈ φ.source, IsOrientationPreservingAt (φ ∘ k) (g y) := by
  obtain ⟨φ, hx, -, hφ⟩ := h
  obtain ⟨ρ, hρ⟩ := exists_reflection
  have key : ∀ φ : OpenPartialHomeomorph M (E2 × ℝ), x ∈ φ.source → φ.IsImage P {z | 0 ≤ z.2} →
      IsOrientationPreservingAt (φ ∘ k) (g x) →
      ∃ φ : OpenPartialHomeomorph M (E2 × ℝ), x ∈ φ.source ∧ φ.IsImage P {z | 0 ≤ z.2} ∧
        ∀ y ∈ φ.source, IsOrientationPreservingAt (φ ∘ k) (g y) := fun φ hx hφ ho => by
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
      (LocalDegree.eventually_isOrientationPreservingAt' (hg.isOpenMap _ φ.open_source)
        (continuousOn_comp hg hk φ) (injOn_comp hk φ) (mem_image_of_mem g hx) ho)
    exact ⟨φ.restrOpen (g ⁻¹' W) (hWo.preimage hg.continuous), ⟨hx, hxW⟩, fun y hy => hφ hy.1,
      fun y hy => hW _ hy.2⟩
  rcases LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg (by simp)
    (hg.isOpenMap _ φ.open_source) (continuousOn_comp hg hk φ) (injOn_comp hk φ)
    (mem_image_of_mem g hx) (ρ.prodCongr (.refl ℝ ℝ)) ((det_prodCongr ρ).trans_lt hρ) with ho | ho
  · exact key φ hx hφ ho
  · exact key (φ.transHomeomorph (ρ.prodCongr (.refl ℝ ℝ)).toHomeomorph) hx (fun y hy => hφ hy) ho

/-- **A closed locally flat surface in space is orientable**: it has charts whose changes preserve
orientation. -/
theorem exists_orientedAtlas_of_flat [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {g : M → E3} (hg : IsOpenEmbedding g) {S : Set M} (hS : IsClosed S)
    (h : ∀ x ∈ S, HasFlatChartAt 3 2 S x) :
    ∃ A : Set (OpenPartialHomeomorph S E2), (∀ x, ∃ e ∈ A, x ∈ e.source) ∧
      ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
        IsOrientationPreservingAt (e' ∘ e.symm) (e x) := by
  have hM : ∀ x : M, ∃ φ : OpenPartialHomeomorph M E3, x ∈ φ.source := fun x =>
    have : Nonempty M := ⟨x⟩
    ⟨hg.toOpenPartialHomeomorph g, mem_univ x⟩
  have := hg.isEmbedding.t2Space
  have : SecondCountableTopology M := hg.isEmbedding.isInducing.secondCountableTopology
  obtain ⟨P, hP, rfl, hflat⟩ := exists_flatSide_of_simplyConnected hM hS h
  have : Nonempty M := inferInstance
  let Λ : E3 ≃L[ℝ] E2 × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨g', hg'⟩ : ∃ g' : M → E2 × ℝ, IsOpenEmbedding g' :=
    ⟨Λ ∘ g, Λ.toHomeomorph.isOpenEmbedding.comp hg⟩
  obtain ⟨k, hk⟩ := hg'.injective.hasLeftInverse
  choose φ hx hφ ho using fun x : frontier P => exists_chart_of_isFlatSideAt hg' hk (hflat x x.2)
  have hfr : ∀ x, ∀ y ∈ (φ x).source, y ∈ frontier P ↔ (φ x y).2 = 0 := fun x y hy => by
    rw [← (hφ x).frontier hy, setOf_le_snd, frontier_univ_prod_eq, frontier_Ici]
    simp
  have hj : Continuous fun v : E2 => (v, (0 : ℝ)) := by fun_prop
  have h0 : ∀ x, ∀ y ∈ frontier P, y ∈ (φ x).source → ((φ x y).1, (0 : ℝ)) = φ x y :=
    fun x y hy hys => Prod.ext rfl ((hfr x y hys).1 hy).symm
  let e : frontier P → OpenPartialHomeomorph (frontier P) E2 := fun x =>
    subtypeChartTo (p := (· ∈ frontier P)) (fun y => (φ x y).1) (fun v => (φ x).symm (v, 0))
      (φ x).source ((fun v => (v, 0)) ⁻¹' (φ x).target) x (φ x).open_source
      ((φ x).open_target.preimage hj)
      (fun y hy hys => by
        rw [mem_preimage, h0 x y hy hys]
        exact (φ x).map_source hys)
      (fun v hv => ⟨(hfr x _ ((φ x).map_target hv)).2 (by rw [(φ x).right_inv hv]),
        (φ x).map_target hv⟩)
      (fun y hy hys => by rw [h0 x y hy hys, (φ x).left_inv hys])
      (fun v hv => by rw [(φ x).right_inv hv])
      (continuous_fst.comp_continuousOn ((φ x).continuousOn.mono inter_subset_right))
      ((φ x).continuousOn_symm.comp hj.continuousOn fun v hv => hv)
  refine ⟨range e, fun x => ⟨e x, mem_range_self x, hx x⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ y ⟨hy, hy'⟩
  -- the change of the charts of space
  let T := (φ x).symm.trans (φ x')
  have hT : IsOrientationPreservingAt T ((φ x y).1, 0) := by
    rw [h0 x y y.2 hy]
    have h1 := IsOrientationPreservingAt.of_comp_right (g := T)
      (f := φ x ∘ k) (x := g' y) ((ho x' y hy').congr ?_) (ho x y hy)
      (hg'.isOpenMap _ (φ x).open_source)
      (continuousOn_comp hg' hk (φ x)) (injOn_comp hk (φ x))
      (mem_image_of_mem _ hy)
    · rwa [Function.comp_apply, hk] at h1
    · filter_upwards [(hg'.isOpenMap _ (φ x).open_source).mem_nhds (mem_image_of_mem _ hy)]
      rintro _ ⟨z, hz, rfl⟩
      simp [T, hk z, (φ x).left_inv (show z ∈ (φ x).source from hz)]
  have hu : ((φ x y).1, (0 : ℝ)) ∈ T.source := by
    rw [h0 x y y.2 hy]
    refine ⟨(φ x).map_source hy, ?_⟩
    show (φ x).symm (φ x y) ∈ (φ x').source
    rwa [(φ x).left_inv hy]
  refine (isOrientationPreservingAt_slice T.open_source T.continuousOn T.injOn hu
    (fun q hq => ?_) hT).congr ?_
  · have h1 : 0 ≤ q.2 ↔ 0 ≤ (T q).2 := ((hφ x).symm hq.1).symm.trans (hφ x' hq.2).symm
    have h2 : q.2 = 0 ↔ (T q).2 = 0 := by
      have h := hfr x _ ((φ x).map_target hq.1)
      rw [(φ x).right_inv hq.1] at h
      exact h.symm.trans (hfr x' _ hq.2)
    refine ⟨fun h => lt_of_le_of_ne (h1.1 h.le) fun h' => h.ne' (h2.2 h'.symm), fun h => ?_, h2.1⟩
    exact not_le.1 fun h' => not_le.2 h (h1.2 h')
  · filter_upwards [(e x).open_target.mem_nhds ((e x).map_source hy)] with v hv
    have h1 : φ x ((e x).symm v) = (v, 0) := by
      rw [← h0 x _ ((e x).symm v).2 ((e x).map_target hv)]
      exact Prod.ext ((e x).right_inv hv) rfl
    show (φ x' ((φ x).symm (v, 0))).1 = (φ x' ((e x).symm v)).1
    rw [← h1, (φ x).left_inv ((e x).map_target hv)]

end TopManifold
