import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt

/-!
# Orientation and the two sides of a hyperplane

A continuous map, injective near a point of a hyperplane, which fixes the hyperplane and keeps its
two sides preserves orientation there, by a straight homotopy on small spheres. On a connected
manifold a continuous injective map preserving orientation at one point preserves it everywhere.

## Main results

* `isOrientationPreservingAt_of_sameSides`: the local degree is one;
* `IsTopologicallyOrientationPreservingAt.of_sameSides`: the same between two parametrisations;
* `IsTopologicallyOrientationPreservingAt.isTopologicallyOrientationPreserving`: one point
  suffices;
* `isTopologicallyOrientationPreservingAt_of_preservesOrientation`: a point of differentiability
  with differential preserving the tangent orientations.
-/

noncomputable section

open Filter Set Function Module Metric
open scoped Manifold Topology

namespace Canon

variable {n : ℕ}

/-- A continuous map injective near the origin which fixes a coordinate hyperplane and keeps its
sides has local degree one at the origin. -/
theorem isOrientationPreservingAt_of_sameSides
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {i : Fin n}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W ∈ 𝓝 0) (hc : ContinuousOn f W) (hi : InjOn f W)
    (hfix : ∀ v ∈ W, v i = 0 → f v = v) (hneg : ∀ v ∈ W, v i < 0 → f v i < 0)
    (hpos : ∀ v ∈ W, 0 < v i → 0 < f v i) : IsOrientationPreservingAt f 0 := by
  obtain ⟨R, hR, hRW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  obtain ⟨F, hF⟩ := exists_sphereMap (hc.mono hRW) (hi.mono hRW) ⟨hR, le_rfl⟩
  have h0 : f 0 = 0 := hfix 0 (mem_of_mem_nhds hW) (by simp)
  have hm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (0 : EuclideanSpace ℝ (Fin n)) + R • (u : EuclideanSpace ℝ (Fin n)) ∈ W := fun u =>
    hRW (add_smul_mem_closedBall u hR.le le_rfl)
  rw [isOrientationPreservingAt_iff]
  refine (hasLocalClass_of_injOn hR (hc.mono hRW) (hi.mono hRW) hF).of_homotopic ?_
  refine homotopic_of_family (fun t u => (1 - t) • (F u).1 + t • (u : EuclideanSpace ℝ (Fin n))) ?_
    (fun t u => ?_) (fun u => by simp) (fun u => by simp [sphereToPunctured])
  · have ht : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul (continuous_subtype_val.comp
      (F.continuous.comp continuous_snd))).add
      (ht.smul (continuous_subtype_val.comp continuous_snd))
  intro h
  have hu : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := ne_of_mem_sphere u.2 one_ne_zero
  simp only [hF u, h0, sub_zero, zero_add] at h
  rcases lt_trichotomy ((u : EuclideanSpace ℝ (Fin n)) i) 0 with hlt | heq | hgt
  · have hf := hneg _ (hm u) (by simpa using mul_neg_of_pos_of_neg hR hlt)
    have hi' := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) h
    simp at hi' hf
    nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) (neg_nonneg.2 hf.le),
      mul_nonneg t.2.1 (neg_nonneg.2 hlt.le)]
  · have hfix' := hfix _ (hm u) (by simp [heq])
    rw [zero_add] at hfix'
    rw [hfix', smul_smul, ← add_smul, smul_eq_zero] at h
    rcases h with h | h
    · nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) hR.le]
    · exact hu h
  · have hf := hpos _ (hm u) (by simpa using mul_pos hR hgt)
    have hi' := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) h
    simp at hi' hf
    nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) hf.le,
      mul_nonneg t.2.1 hgt.le]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
  {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) N} {f : M → N}

/-- A map carrying one parametrisation near the origin to another, both preserving orientation
there, equal to it on a hyperplane and keeping the sides, preserves orientation at that point. -/
theorem IsTopologicallyOrientationPreservingAt.of_sameSides {i : Fin n}
    {K' : EuclideanSpace ℝ (Fin n) → M} {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    (h0W : 0 ∈ W) (hK'c : ContinuousOn K' W) (hK'i : InjOn K' W)
    {K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) N} (h0K : 0 ∈ K.source)
    {V : Set M} (hV : IsOpen V) (h0V : K' 0 ∈ V) (hfc : ContinuousOn f V) (hfi : InjOn f V)
    (hfix : ∀ v ∈ W, v ∈ K.source → v i = 0 → f (K' v) = K v)
    (hneg : ∀ v ∈ W, v i < 0 → ∀ w ∈ K.source, K w = f (K' v) → w i < 0)
    (hpos : ∀ v ∈ W, 0 < v i → ∀ w ∈ K.source, K w = f (K' v) → 0 < w i)
    (hK' : IsTopologicallyOrientationPreservingAt (standardOrientation n) o K' 0)
    (hK : IsTopologicallyOrientationPreservingAt (standardOrientation n) o' K 0) :
    IsTopologicallyOrientationPreservingAt o o' f (K' 0) := by
  set h := fun v => K.symm (f (K' v))
  set W₀ := (W ∩ K' ⁻¹' V) ∩ (f ∘ K') ⁻¹' K.target ∩ K.source
  have hW₁ : IsOpen (W ∩ K' ⁻¹' V) := hK'c.isOpen_inter_preimage hW hV
  have hgc : ContinuousOn (f ∘ K') (W ∩ K' ⁻¹' V) :=
    hfc.comp (hK'c.mono inter_subset_left) fun v hv => hv.2
  have hW₀ : IsOpen W₀ := (hgc.isOpen_inter_preimage hW₁ K.open_target).inter K.open_source
  have hf0 : f (K' 0) = K 0 := hfix 0 h0W h0K (by simp)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ W₀ :=
    ⟨⟨⟨h0W, h0V⟩, show f (K' 0) ∈ K.target from hf0 ▸ K.map_source h0K⟩, h0K⟩
  have hhc : ContinuousOn h W₀ :=
    K.continuousOn_symm.comp (hgc.mono fun v hv => hv.1.1) fun v hv => hv.1.2
  have hhi : InjOn h W₀ := fun v hv w hw e =>
    hK'i hv.1.1.1 hw.1.1.1 (hfi hv.1.1.2 hw.1.1.2 (K.symm.injOn hv.1.2 hw.1.2 e))
  have hh0 : h 0 = 0 := by
    show K.symm (f (K' 0)) = 0
    rw [hf0, K.left_inv h0K]
  have hdeg : IsOrientationPreservingAt h 0 := by
    refine isOrientationPreservingAt_of_sameSides (i := i) (hW₀.mem_nhds h0) hhc hhi
      (fun v hv hvi => ?_) (fun v hv hvi => ?_) (fun v hv hvi => ?_)
    · show K.symm (f (K' v)) = v
      rw [hfix v hv.1.1.1 hv.2 hvi, K.left_inv hv.2]
    · exact hneg v hv.1.1.1 hvi _ (K.map_target hv.1.2) (K.right_inv hv.1.2)
    · exact hpos v hv.1.1.1 hvi _ (K.map_target hv.1.2) (K.right_inv hv.1.2)
  have hh : IsTopologicallyOrientationPreservingAt (standardOrientation n) (standardOrientation n)
      h 0 :=
    ⟨ContinuousLinearEquiv.refl ℝ _, preservesOrientation_id _, by
      simpa [chartAt_self_eq] using hdeg⟩
  have hKh : IsTopologicallyOrientationPreservingAt (standardOrientation n) o' (K ∘ h) 0 :=
    (isTopologicallyOrientationPreservingAt_comp_iff hW₀ h0 hhc hhi K.open_source
      (hh0.symm ▸ h0K) K.continuousOn K.injOn hh).2 (hh0.symm ▸ hK)
  exact (isTopologicallyOrientationPreservingAt_comp_iff hW₁ ⟨h0W, h0V⟩
    (hK'c.mono inter_subset_left) (hK'i.mono inter_subset_left) hV h0V hfc hfi hK').1
    (hKh.congr (eventuallyEq_of_mem (hW₀.mem_nhds h0) fun v hv => K.right_inv hv.1.2))

/-- On a connected manifold a continuous injective map preserving orientation at one point
preserves it. -/
theorem IsTopologicallyOrientationPreservingAt.isTopologicallyOrientationPreserving [NeZero n]
    [PreconnectedSpace M] (hf : Continuous f) (hi : Injective f) {x : M}
    (h : IsTopologicallyOrientationPreservingAt o o' f x) :
    IsTopologicallyOrientationPreserving o o' f := by
  set S := {y | IsTopologicallyOrientationPreservingAt o o' f y}
  have hev : ∀ y, ∀ᶠ z in 𝓝 y, (z ∈ S ↔ y ∈ S) := fun y =>
    IsTopologicallyOrientationPreservingAt.eventually_iff isOpen_univ hf.continuousOn hi.injOn
      (mem_univ y)
  have hS : IsClopen S :=
    ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => (hev y).mono fun z hz => mt hz.1 hy),
      isOpen_iff_mem_nhds.2 fun y hy => (hev y).mono fun z hz => hz.2 hy⟩
  exact isTopologicallyOrientationPreserving_iff_forall_at.2
    ⟨hf, fun y => (eq_univ_iff_forall.1 (hS.eq_univ ⟨x, h⟩)) y⟩

/-- A map continuous and injective near a point of differentiability whose differential carries
the one orientation to the other preserves orientation there. -/
theorem isTopologicallyOrientationPreservingAt_of_preservesOrientation {U : Set M}
    (hU : IsOpen U) {x : M} (hx : x ∈ U) (hf : ContinuousOn f U) (hi : InjOn f U)
    (hd : MDifferentiableAt (𝓡 n) (𝓡 n) f x)
    (h : PreservesOrientation (differential (𝓡 n) (𝓡 n) f x).toLinearMap (o.orient x)
      (o'.orient (f x))) : IsTopologicallyOrientationPreservingAt o o' f x := by
  let D := differential (𝓡 n) (𝓡 n) f x
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective D.toLinearMap h.bijective).toContinuousLinearEquiv
  obtain ⟨V, hV, hVo, hVc, -, -⟩ := eventually_chartExpression hU hx hf hi L
  refine ⟨L, h, (isOrientationPreservingAt_iff_det_pos (L := ContinuousLinearEquiv.refl ℝ _)
    ((hasFDerivAt_chartExpression hd L).congr_fderiv
      (ContinuousLinearMap.ext fun v => L.symm_apply_apply v)) ?_).2
    (by simp [ContinuousLinearMap.det])⟩
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, CompTriple.comp_eq]
  exact (eventually_mem_set.2 hV).mono fun v hv => hVc.continuousAt (hVo.mem_nhds hv)

end Canon

end
