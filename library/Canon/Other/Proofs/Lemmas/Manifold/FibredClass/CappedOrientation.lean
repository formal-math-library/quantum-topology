import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PositiveChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped

/-!
# The capped surface of an orientable surface is orientable

Along each seam the charts that are positive on the surface have one sense on the cap, as the
circle is connected. With that sense on each cap the charts of the surface and of the caps have
positive charts along the seams.

## Main results

* `Canon.CircleBoundary.isOrientableManifold_cappedSet`
-/

noncomputable section

open Set Filter Topology Metric Function

namespace Canon

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

namespace CircleBoundary

variable {κ : Type*} (B : CircleBoundary S κ)

/-- The open cap on the `i`-th circle. -/
def capInterior (i : κ) : Set B.cappedSet := {p | 0 < p.1.2 i}

omit [CompactSpace S] in
theorem inclusion_notMem_capInterior (x : S) (i : κ) : B.inclusion x ∉ B.capInterior i := by
  simp [capInterior, inclusion, surfacePoint]

theorem disjoint_capInterior {i j : κ} (hij : i ≠ j) :
    Disjoint (B.capInterior i) (B.capInterior j) := by
  classical
  refine disjoint_left.2 fun p hi hj ↦ ?_
  rcases B.exists_inclusion_or_cap p with ⟨x, rfl⟩ | ⟨k, d, rfl⟩
  · exact B.inclusion_notMem_capInterior x i hi
  · rcases eq_or_ne k i with rfl | hk
    · simp [capInterior, cap, capPoint, Pi.single_eq_of_ne hij.symm] at hj
    · simp [capInterior, cap, capPoint, Pi.single_eq_of_ne hk.symm] at hi

theorem inclusion_circle_mem_closure_capInterior (i : κ) (z : Circle) :
    B.inclusion (B.circle i z) ∈ closure (B.capInterior i) := by
  classical
  let d : closedBall (0 : ℂ) 1 := ⟨(z : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
  have hd : B.cap i d = B.inclusion (B.circle i z) := by
    rw [B.cap_of_norm_eq_one (Circle.norm_coe z)]
    have := circleDir_mul one_pos z
    simp only [Complex.ofReal_one, one_mul] at this
    exact congrArg (fun w ↦ B.inclusion (B.circle i w)) this
  have hmem : d ∈ closure (Subtype.val ⁻¹' ball (0 : ℂ) 1 : Set (closedBall (0 : ℂ) 1)) := by
    rw [closure_subtype, Subtype.image_preimage_coe,
      inter_eq_right.2 ball_subset_closedBall, closure_ball 0 one_ne_zero]
    exact d.2
  refine hd ▸ map_mem_closure (B.cap i).continuous hmem fun w hw ↦ ?_
  simpa [capInterior, cap, capPoint] using mem_ball_zero_iff.1 hw

omit [CompactSpace S] in
theorem inclusion_mem_closure_image_interior (h : IsTopologicalManifoldWithBoundary 2 S) (x : S) :
    B.inclusion x ∈ closure (B.inclusion '' manifoldInterior 2 S) :=
  map_mem_closure B.inclusion.continuous (h.dense_manifoldInterior x) (mapsTo_image _ _)

variable [Fintype κ]

theorem isOpen_image_manifoldInterior : IsOpen (B.inclusion '' manifoldInterior 2 S) := by
  have h : B.inclusion '' manifoldInterior 2 S =
      (B.inclusion '' (manifoldInterior 2 S)ᶜ ∪ ⋃ i, B.cap i '' univ)ᶜ := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩ (⟨z, hz, hzy⟩ | hp)
      · exact hz (B.isEmbedding_inclusion.injective hzy ▸ hy)
      · obtain ⟨i, d, -, hd⟩ := mem_iUnion.1 hp
        obtain ⟨-, hy'⟩ := B.capPoint_eq_surfacePoint (congrArg Subtype.val hd)
        exact (B.iUnion_circle.subset (mem_iUnion_of_mem i ⟨_, hy'.symm⟩) :
          y ∈ manifoldBoundary 2 S) hy
    · intro hp
      simp only [mem_compl_iff, mem_union, not_or] at hp
      rcases B.exists_inclusion_or_cap p with ⟨z, rfl⟩ | ⟨i, d, rfl⟩
      · exact ⟨z, by_contra fun hz ↦ hp.1 ⟨z, hz, rfl⟩, rfl⟩
      · exact (hp.2 (mem_iUnion.2 ⟨i, d, mem_univ _, rfl⟩)).elim
  exact h ▸ B.isOpen_compl_pieces isOpen_manifoldInterior.isClosed_compl fun _ ↦ isClosed_univ

/-- The charts of an oriented atlas of the surface as compatible charts of the capped surface. -/
theorem exists_pushedCharts (hS : IsOrientableManifold 2 S) [Nonempty S] :
    ∃ A : Set (OpenPartialHomeomorph B.cappedSet (EuclideanSpace ℝ (Fin 2))),
      (∀ a ∈ A, IsPositiveFor A a) ∧
        ⋃ a ∈ A, a.source = B.inclusion '' manifoldInterior 2 S := by
  obtain ⟨hM, A, hcov, hA⟩ := hS
  have : Nonempty (manifoldInterior 2 S) := hM.dense_manifoldInterior.nonempty.to_subtype
  let j : manifoldInterior 2 S → B.cappedSet := fun y ↦ B.inclusion y
  have hj : range j = B.inclusion '' manifoldInterior 2 S := by
    ext; simp [j]
  have hjo : IsOpenEmbedding j :=
    ⟨B.isEmbedding_inclusion.comp IsEmbedding.subtypeVal, hj ▸ B.isOpen_image_manifoldInterior⟩
  let J := hjo.toOpenPartialHomeomorph j
  let V := (isOpen_manifoldInterior (n := 2) (M := S)).isOpenEmbedding_subtypeVal
    |>.toOpenPartialHomeomorph Subtype.val
  let push := fun a : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) ↦ J.symm.trans (V.trans a)
  have hJ : ∀ y, J.symm (j y) = y :=
    fun y ↦ IsOpenEmbedding.toOpenPartialHomeomorph_left_inv j _ (x := y)
  have hsrc : ∀ a y, j y ∈ (push a).source ↔ (y : S) ∈ a.source := fun a y ↦ by
    simp only [push, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hJ]
    simp [J, V]
  have happ : ∀ a y, push a (j y) = a (y : S) := fun a y ↦ by
    simp [push, hJ, V]
  have hrange : ∀ a, ∀ p ∈ (push a).source, ∃ y, j y = p := fun a p hp ↦ by
    simpa [push, J] using hp.1
  refine ⟨push '' A, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ p ⟨hp, hp'⟩
    obtain ⟨y, rfl⟩ := hrange a p hp
    have hy := (hsrc a y).1 hp
    have hy' := (hsrc a' y).1 hp'
    rw [happ]
    refine HasLocalClass.congr (hA a ha a' ha' y ⟨hy, hy'⟩) ?_
    filter_upwards [a.open_target.mem_nhds (a.map_source hy)] with v hv
    let y' : manifoldInterior 2 S := ⟨a.symm v, a, a.map_target hv⟩
    have hv' : push a (j y') = v := (happ a y').trans (a.right_inv hv)
    have hsymm : (push a).symm v = j y' :=
      hv' ▸ (push a).left_inv ((hsrc a y').2 (a.map_target hv))
    show a' (a.symm v) = push a' ((push a).symm v)
    rw [hsymm, happ]
  · ext p
    simp only [mem_iUnion, exists_prop, exists_mem_image]
    constructor
    · rintro ⟨a, -, hp⟩
      obtain ⟨y, rfl⟩ := hrange a p hp
      exact ⟨y, y.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, hxa⟩ := hcov x hx
      exact ⟨a, ha, (hsrc a ⟨x, hx⟩).2 hxa⟩

variable {A : Set (OpenPartialHomeomorph B.cappedSet (EuclideanSpace ℝ (Fin 2)))}
  (hA : ∀ a ∈ A, IsPositiveFor A a) (hU : ⋃ a ∈ A, a.source = B.inclusion '' manifoldInterior 2 S)
  (h : IsTopologicalManifoldWithBoundary 2 S)
include hA hU h

/-- A seam has charts positive on the surface and positive for a cap chart or its reflection. -/
theorem exists_positive_seamChart (i : κ) (z : Circle)
    {c : OpenPartialHomeomorph B.cappedSet (EuclideanSpace ℝ (Fin 2))}
    (hc : c.source = B.capInterior i) :
    ∃ e, B.inclusion (B.circle i z) ∈ e.source ∧ (∀ j ≠ i, Disjoint e.source (B.capInterior j)) ∧
      IsPositiveFor A e ∧ (IsPositiveFor {c} e ∨ IsPositiveFor {reflectedChart c} e) := by
  obtain ⟨e₀, hx, hx0, he₀⟩ := B.exists_seam_chart h i z
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1
    (e₀.open_target.mem_nhds (e₀.map_source hx))
  let v := e₀ (B.inclusion (B.circle i z))
  let e₁ := e₀.restrOpen (e₀.source ∩ e₀ ⁻¹' ball v r) (e₀.isOpen_inter_preimage isOpen_ball)
  have himage : ∀ (P : Set B.cappedSet) (H : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ p ∈ e₀.source, p ∈ P ↔ e₀ p ∈ H) → e₁ '' (e₁.source ∩ P) = ball v r ∩ H := by
    intro P H hPH
    ext w
    constructor
    · rintro ⟨p, ⟨⟨hp, -, hpb⟩, hpP⟩, rfl⟩
      exact ⟨hpb, (hPH p hp).1 hpP⟩
    · rintro ⟨hwb, hwH⟩
      have hw := e₀.map_target (hball hwb)
      refine ⟨e₀.symm w, ⟨⟨hw, hw, ?_⟩, (hPH _ hw).2 ?_⟩, e₀.right_inv (hball hwb)⟩
      · show e₀ (e₀.symm w) ∈ ball v r
        rwa [e₀.right_inv (hball hwb)]
      · rwa [e₀.right_inv (hball hwb)]
  have hhalf : ∀ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
      IsPreconnected (ball v r ∩ {w | 0 < L w}) := fun L ↦
    ((convex_ball v r).inter (convex_halfSpace_gt L.isLinear 0)).isPreconnected
  let π := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  have hO : IsPreconnected (e₁ '' (e₁.source ∩ ⋃ a ∈ A, a.source)) := by
    rw [hU, himage _ {w | 0 < π w} fun p hp ↦ (he₀ p hp).1]
    exact hhalf π
  have hC : IsPreconnected (e₁ '' (e₁.source ∩ B.capInterior i)) := by
    rw [himage (B.capInterior i) {w | 0 < (-π) w} fun p hp ↦
      (he₀ p hp).2.1.trans (by simp [π])]
    exact hhalf (-π)
  have hsrc : B.inclusion (B.circle i z) ∈ e₁.source := ⟨hx, hx, mem_ball_self hr⟩
  have hdisj : ∀ j ≠ i, Disjoint e₁.source (B.capInterior j) := fun j hj ↦
    disjoint_left.2 fun p hp hpj ↦ by
      have := (he₀ p hp.1).2.2 j hj
      simp [capInterior, this] at hpj
  obtain ⟨e, hesrc, hepos, heC⟩ : ∃ e, e.source = e₁.source ∧ IsPositiveFor A e ∧
      IsPreconnected (e '' (e.source ∩ B.capInterior i)) := by
    rcases isPositiveFor_or_reflection hA hO with he | he
    · exact ⟨e₁, rfl, he, hC⟩
    · refine ⟨_, reflectedChart_source, he, ?_⟩
      rw [reflectedChart_source, show ⇑(reflectedChart e₁) = coordReflection 2 ∘ e₁ from rfl,
        image_comp]
      exact hC.image _ (coordReflection 2).continuous.continuousOn
  refine ⟨e, hesrc ▸ hsrc, hesrc ▸ hdisj, hepos, ?_⟩
  have hcc : ∀ a ∈ ({c} : Set _), IsPositiveFor {c} a := by
    intro a ha b hb x hx'
    rw [mem_singleton_iff.1 ha] at hx' ⊢
    rw [mem_singleton_iff.1 hb]
    exact HasLocalClass.congr (isOrientationPreservingAt_id _)
      ((c.open_target.eventually_mem (c.map_source hx'.1)).mono fun y hy ↦ (c.right_inv hy).symm)
  rcases isPositiveFor_or_reflection hcc (e := e) (by simpa [hc] using heC) with he | he
  · exact Or.inl he
  refine Or.inr fun a ha x hxa ↦ ?_
  rw [mem_singleton_iff] at ha
  subst ha
  have hxc : x ∈ c.source := by simpa using hxa.2
  refine (isOrientationPreservingAt_or_reflectedChart hxa.1 hxc).resolve_left fun hpos ↦ ?_
  exact not_isOrientationPreservingAt_reflectedChart_symm hxa.1 hxc hpos
    (he c rfl x ⟨by simpa using hxa.1, hxc⟩)

/-- A cap has one chart for which every point of its seam has a positive chart. -/
theorem exists_positive_capChart (i : κ) :
    ∃ c : OpenPartialHomeomorph B.cappedSet (EuclideanSpace ℝ (Fin 2)),
      c.source = B.capInterior i ∧ ∀ z, ∃ e, B.inclusion (B.circle i z) ∈ e.source ∧
        (∀ j ≠ i, Disjoint e.source (B.capInterior j)) ∧ IsPositiveFor A e ∧
          IsPositiveFor {c} e := by
  obtain ⟨c, hc, -⟩ := B.exists_cap_chart i
  replace hc : c.source = B.capInterior i := hc
  let P := fun c' : OpenPartialHomeomorph B.cappedSet (EuclideanSpace ℝ (Fin 2)) ↦
    {z : Circle | ∃ e, B.inclusion (B.circle i z) ∈ e.source ∧
      (∀ j ≠ i, Disjoint e.source (B.capInterior j)) ∧ IsPositiveFor A e ∧
        IsPositiveFor {c'} e}
  have hopen : ∀ c', IsOpen (P c') := fun c' ↦ isOpen_iff_mem_nhds.2 fun z ⟨e, he, he'⟩ ↦
    mem_of_superset ((e.open_source.preimage
      (B.inclusion.continuous.comp (B.circle i).continuous)).mem_nhds he)
      fun w hw ↦ ⟨e, hw, he'⟩
  have hcover : P c ∪ P (reflectedChart c) = univ := eq_univ_of_forall fun z ↦ by
    obtain ⟨e, h1, h2, h3, h4 | h4⟩ := B.exists_positive_seamChart hA hU h i z hc
    exacts [Or.inl ⟨e, h1, h2, h3, h4⟩, Or.inr ⟨e, h1, h2, h3, h4⟩]
  have hdisj : Disjoint (P c) (P (reflectedChart c)) := by
    refine disjoint_left.2 fun z ⟨e, he, _, heA, hec⟩ ⟨e', he', _, he'A, hec'⟩ ↦ ?_
    set x := B.inclusion (B.circle i z)
    have hu : e x ∈ (e.symm.trans e').source := ⟨e.map_source he, by simpa [e.left_inv he]⟩
    obtain ⟨R, hR, hsub⟩ :=
      Metric.nhds_basis_ball.mem_iff.1 ((e.symm.trans e').open_source.mem_nhds hu)
    obtain ⟨w, ⟨hw, hwR⟩, hwC⟩ := mem_closure_iff.1
      (B.inclusion_circle_mem_closure_capInterior i z) _ (e.isOpen_inter_preimage isOpen_ball)
      ⟨he, show e x ∈ ball (e x) R from mem_ball_self hR⟩
    have hw' : w ∈ e'.source := by simpa [e.left_inv hw] using (hsub hwR).2
    have ht : IsOrientationPreservingAt (e' ∘ e.symm) (e w) :=
      (isOrientationPreservingAt_iff_of_isPreconnected (g := e.symm.trans e')
        (convex_ball (e x) R).isPreconnected hsub (mem_ball_self hR) hwR).1
        (heA.change he'A he he' (hU.symm ▸ B.inclusion_mem_closure_image_interior h _))
    have hwc : w ∈ c.source := hc ▸ hwC
    have hwc' : w ∈ (reflectedChart c).source := by simpa
    exact not_isOrientationPreservingAt_reflectedChart hw hwc (hec c rfl w ⟨hw, hwc⟩)
      (isOrientationPreservingAt_change hw hw' hwc' ht (hec' _ rfl w ⟨hw', hwc'⟩))
  have hcl : IsClopen (P c) := ⟨by
    rw [← isOpen_compl_iff, (IsCompl.of_eq hdisj.inter_eq hcover).compl_eq]
    exact hopen _, hopen c⟩
  rcases isClopen_iff.1 hcl with h0 | h1
  · refine ⟨reflectedChart c, by simpa, fun z ↦ ?_⟩
    exact (hcover.ge (mem_univ z)).resolve_left (h0 ▸ notMem_empty z)
  · exact ⟨c, hc, fun z ↦ h1.ge (mem_univ z)⟩

omit hA hU h in
/-- The capped surface of an orientable surface is orientable. -/
theorem isOrientableManifold_cappedSet (hS : IsOrientableManifold 2 S) [Nonempty S] :
    IsOrientableManifold 2 B.cappedSet := by
  obtain ⟨A, hA, hU⟩ := B.exists_pushedCharts hS
  choose c hc hseam using B.exists_positive_capChart hA hU hS.1
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have hmem : ∀ a ∈ A, a.source ⊆ B.inclusion '' manifoldInterior 2 S := fun a ha p hp ↦
    hU ▸ mem_biUnion ha hp
  have hAC : ∀ a ∈ A, ∀ i, Disjoint a.source (c i).source := fun a ha i ↦ by
    refine disjoint_left.2 fun p hp hpi ↦ ?_
    obtain ⟨y, -, rfl⟩ := hmem a ha hp
    exact B.inclusion_notMem_capInterior y i (hc i ▸ hpi)
  have hcompat : ∀ a ∈ A ∪ range c, IsPositiveFor (A ∪ range c) a := by
    rintro a (ha | ⟨i, rfl⟩) b (hb | ⟨j, rfl⟩) x hx
    · exact hA a ha b hb x hx
    · exact absurd hx.2 (disjoint_left.1 (hAC a ha j) hx.1)
    · exact absurd hx.1 (disjoint_left.1 (hAC b hb i) hx.2)
    · obtain rfl : i = j := by_contra fun hij ↦
        disjoint_left.1 (B.disjoint_capInterior hij) (hc i ▸ hx.1) (hc j ▸ hx.2)
      exact HasLocalClass.congr (isOrientationPreservingAt_id _)
        (((c i).open_target.eventually_mem ((c i).map_source hx.1)).mono fun y hy ↦
          ((c i).right_inv hy).symm)
  refine isOrientableManifold_of_isPositiveFor (A := A ∪ range c) (fun p ↦ ?_) fun p ↦ ?_
  · have hsurf : B.inclusion '' manifoldInterior 2 S ⊆ ⋃ a ∈ A ∪ range c, a.source :=
      hU ▸ biUnion_subset_biUnion_left subset_union_left
    have hx : ∀ x, B.inclusion x ∈ closure (⋃ a ∈ A ∪ range c, a.source) := fun x ↦
      closure_mono hsurf (B.inclusion_mem_closure_image_interior hS.1 x)
    rcases B.exists_inclusion_or_cap p with ⟨x, rfl⟩ | ⟨i, d, rfl⟩
    · exact hx x
    · rcases (mem_closedBall_zero_iff.1 d.2).lt_or_eq with hd | hd
      · refine subset_closure (mem_biUnion (Or.inr ⟨i, rfl⟩) ?_)
        simpa [hc, capInterior, cap, capPoint] using hd
      · exact B.cap_of_norm_eq_one hd ▸ hx _
  · have hsurf : ∀ x, ∃ e : OpenPartialHomeomorph B.cappedSet (EuclideanSpace ℝ (Fin 2)),
        B.inclusion x ∈ e.source ∧ IsPositiveFor (A ∪ range c) e := fun x ↦ by
      by_cases hx : x ∈ manifoldInterior 2 S
      · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hU.ge (mem_image_of_mem B.inclusion hx))
        exact ⟨a, hxa, hcompat a (Or.inl ha)⟩
      · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (B.iUnion_circle.ge hx)
        obtain ⟨e, h1, h2, h3, h4⟩ := hseam i z
        refine ⟨e, h1, ?_⟩
        rintro a (ha | ⟨j, rfl⟩) y hy
        · exact h3 a ha y hy
        · obtain rfl : j = i := by_contra fun hji ↦
            disjoint_left.1 (h2 j hji) hy.1 (hc j ▸ hy.2)
          exact h4 _ rfl y hy
    rcases B.exists_inclusion_or_cap p with ⟨x, rfl⟩ | ⟨i, d, rfl⟩
    · exact hsurf x
    · rcases (mem_closedBall_zero_iff.1 d.2).lt_or_eq with hd | hd
      · exact ⟨c i, by simpa [hc, capInterior, cap, capPoint] using hd,
          hcompat _ (Or.inr ⟨i, rfl⟩)⟩
      · exact B.cap_of_norm_eq_one hd ▸ hsurf _

end CircleBoundary

end Canon

end
