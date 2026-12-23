import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereGluing
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Gluing three-spheres topologically

A closed oriented three-manifold made topologically of three-spheres less open balls, glued in
pairs along the boundary spheres, is glued in the oriented sense from three-spheres: each sphere
gets the orientation that its gluing map keeps, and then the two discs of a pair induce opposite
orientations, as the inversion in the unit sphere reverses orientation.

## Main results

* `Canon.SphereGluingData.exists_isGlued_of_sphereMaps`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

section Orientation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
  {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) N} {f : M → N}

/-- A map continuous at a point cannot preserve and reverse orientation there. -/
theorem IsTopologicallyOrientationPreservingAt.not_neg_left [NeZero n] {x : M}
    (h : IsTopologicallyOrientationPreservingAt o o' f x) (hf : ContinuousAt f x) :
    ¬ IsTopologicallyOrientationPreservingAt (-o) o' f x := by
  rintro ⟨L', hL', hd'⟩
  obtain ⟨L, hL, hd⟩ := h
  set F := fun v => extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v))
  set p := extChartAt (𝓡 n) x x
  set K := L.trans L'.symm
  have hFc : ContinuousAt F p :=
    ContinuousAt.comp_of_eq (continuousAt_extChartAt _)
      (hf.comp_of_eq (continuousAt_extChartAt_symm x) (extChartAt_to_inv x))
      (by simp [p])
  have hcomp := (hasLocalClass_linear K ((fun v => L.symm (F v)) p)).comp
    (f := fun v => L.symm (F v)) (isOrientationPreservingAt_iff.1 hd)
    (L.symm.continuous.continuousAt.comp hFc)
    (Eventually.of_forall fun _ => K.continuous.continuousAt)
    (eventually_nhdsWithin_of_forall fun y hy e => hy (K.injective e))
  rw [sphereClassComp_sphereToPunctured] at hcomp
  have hK := (linearSphereClass_homotopic_iff K).1 (hcomp.homotopic
    ((isOrientationPreservingAt_iff.1 hd').congr
      (Eventually.of_forall fun v => by simp [K, F])))
  have hKo : PreservesOrientation K.toLinearEquiv.toLinearMap (o.orient x) (-o.orient x) :=
    hL.comp (hL'.symm fun z => L'.apply_symm_apply z)
  exact ((preservesOrientation_self_iff_det_pos _ (o.orient x)).2 hK).not_neg hKo

/-- On a connected open set a continuous injective map preserves orientation at every point if at
one. -/
theorem IsTopologicallyOrientationPreservingAt.of_isPreconnected [NeZero n] {U : Set M}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hf : ContinuousOn f U) (hi : InjOn f U) {x y : M}
    (hx : x ∈ U) (hy : y ∈ U) (h : IsTopologicallyOrientationPreservingAt o o' f x) :
    IsTopologicallyOrientationPreservingAt o o' f y := by
  refine (hUc.induction₂ (fun a b => IsTopologicallyOrientationPreservingAt o o' f a ↔
    IsTopologicallyOrientationPreservingAt o o' f b) (fun a ha => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy).1 h
  exact mem_nhdsWithin_of_mem_nhds ((IsTopologicallyOrientationPreservingAt.eventually_iff hU hf
    hi ha).mono fun z hz => hz.symm)

end Orientation

/-- The inversion in the unit sphere reverses orientation. -/
theorem isTopologicallyOrientationPreservingAt_inversion {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) (-standardOrientation 3)
      (EuclideanGeometry.inversion 0 1) v := by
  have hd := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := 1) hv
  refine isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_compl_singleton
    (mem_compl_singleton_iff.2 hv) (fun w hw => ?_) (fun w _ u _ e => ?_)
    hd.differentiableAt.mdifferentiableAt ?_
  · exact (EuclideanGeometry.hasFDerivAt_inversion hw).continuousAt.continuousWithinAt
  · simpa [EuclideanGeometry.inversion_inversion] using
      congrArg (EuclideanGeometry.inversion (0 : E) (1 : ℝ)) e
  rw [show differential (𝓡 3) (𝓡 3) (EuclideanGeometry.inversion (0 : E) (1 : ℝ)) v =
    (1 / dist v 0) ^ 2 • (((ℝ ∙ (v - 0))ᗮ.reflection : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) from
    mfderiv_eq_fderiv.trans hd.fderiv]
  have hdet : LinearMap.det
      ((1 / dist v 0) ^ 2 • (((ℝ ∙ (v - 0))ᗮ.reflection : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E)).toLinearMap
        < 0 := by
    have hv0 : 0 < dist v 0 := dist_pos.2 hv
    have h0 : 0 < (1 / dist v 0) ^ 2 := by positivity
    have hr : LinearMap.det ((ℝ ∙ (v - 0))ᗮ.reflection).toLinearEquiv.toLinearMap = -1 := by
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (by simpa using hv), pow_one]
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    refine mul_neg_of_pos_of_neg (pow_pos h0 _) ?_
    exact hr.trans_lt (by norm_num)
  refine (preservesOrientation_or_neg ?_ _ _).resolve_left fun h => ?_
  · exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hdet.ne.isUnit)
  · exact hdet.not_gt ((preservesOrientation_self_iff_det_pos _ _).1 h)

/-- Outside finitely many disjoint closed balls a connected space is still connected. -/
theorem isPreconnected_compl_balls {X : Type*} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] {k : Type*} [Finite k] {i : k → E → X} (hi : ∀ u, IsOpenEmbedding (i u))
    (hdi : Pairwise fun u v => Disjoint (i u '' closedBall 0 1) (i v '' closedBall 0 1)) :
    IsPreconnected (⋃ u, i u '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
  set U : Set X := (⋃ u, i u '' closedBall 0 1)ᶜ with hU
  have hcl : ∀ u, IsClosed (i u '' closedBall 0 1) := fun u =>
    ((isCompact_closedBall _ _).image (hi u).continuous).isClosed
  have hUo : IsOpen U := (isClosed_iUnion_of_finite hcl).isOpen_compl
  -- each ball has a connected shell in the complement
  have hε : ∀ u, ∃ ε > 0, ∀ v : E, 1 < ‖v‖ → ‖v‖ < 1 + ε → i u v ∈ U := by
    intro u
    have ho : IsOpen (i u ⁻¹' (⋃ (w) (_ : w ≠ u), i w '' closedBall 0 1)ᶜ) :=
      (isClosed_iUnion_of_finite fun w => isClosed_iUnion_of_finite fun _ => hcl w).isOpen_compl
        |>.preimage (hi u).continuous
    obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open ho
      fun v hv h => by
        obtain ⟨w, hwu, hw⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hdi hwu) hw (mem_image_of_mem _ hv)
    rw [thickening_closedBall hε zero_le_one] at hsub
    refine ⟨ε, hε, fun v h1 h2 h => ?_⟩
    obtain ⟨w, x, hx, e⟩ := mem_iUnion.1 h
    by_cases hwu : w = u
    · subst hwu
      rw [(hi w).injective e, mem_closedBall_zero_iff] at hx
      linarith
    · exact hsub (mem_ball_zero_iff.2 (by linarith)) (mem_iUnion₂.2 ⟨w, hwu, x, hx, e⟩)
  choose ε hε0 hεU using hε
  let shell := fun u => i u '' ((fun p : ℝ × E => p.1 • p.2) '' (Ioo 1 (1 + ε u) ×ˢ sphere 0 1))
  have hshellc : ∀ u, IsPreconnected (shell u) := fun u =>
    (((isPreconnected_Ioo).prod (isPreconnected_sphere
      (by simp [← Module.finrank_eq_rank]) (0 : E) 1)).image _
      (continuous_fst.smul continuous_snd).continuousOn).image _ (hi u).continuous.continuousOn
  have hmem : ∀ u (v : E), 1 < ‖v‖ → ‖v‖ < 1 + ε u → i u v ∈ shell u := fun u v h1 h2 =>
    mem_image_of_mem _ ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨⟨h1, h2⟩, mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (by rintro rfl; simp at h1; linarith))⟩,
      smul_inv_smul₀ (by linarith) v⟩
  have hshellU : ∀ u, shell u ⊆ U := by
    rintro u _ ⟨_, ⟨⟨r, w⟩, ⟨⟨h1, h2⟩, hw⟩, rfl⟩, rfl⟩
    have : ‖r • w‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one, Real.norm_of_nonneg (by linarith)]
    exact hεU u _ (this.symm ▸ h1) (this.symm ▸ h2)
  -- a separation of the complement would separate the whole space
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hcov hAB
  have key : ∀ C : Set X, IsOpen C →
      IsOpen ((U ∩ C) ∪ ⋃ (u) (_ : shell u ⊆ C), i u '' closedBall 0 1) := fun C hC =>
    isOpen_iff_mem_nhds.2 fun z hz => by
      rcases hz with hz | hz
      · exact mem_of_superset ((hUo.inter hC).mem_nhds hz) subset_union_left
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_iUnion₂.1 hz
      refine mem_of_superset (((hi u).isOpenMap _ isOpen_ball).mem_nhds
        (mem_image_of_mem _ (closedBall_subset_ball (lt_add_of_pos_right 1 (hε0 u)) hv))) ?_
      rintro _ ⟨w, hw, rfl⟩
      rcases le_or_gt ‖w‖ 1 with h | h
      · exact Or.inr (mem_iUnion₂.2 ⟨u, hu, mem_image_of_mem _ (mem_closedBall_zero_iff.2 h)⟩)
      · have := hmem u w h (mem_ball_zero_iff.1 hw)
        exact Or.inl ⟨hshellU u this, hu this⟩
  have hside : ∀ u, shell u ⊆ A ∨ shell u ⊆ B := fun u =>
    isPreconnected_iff_subset_of_disjoint.1 (hshellc u) A B hA hB ((hshellU u).trans hcov)
      (subset_empty_iff.1 fun z ⟨hz, hz'⟩ => hAB.subset ⟨hshellU u hz, hz'⟩)
  have hne : ∀ u, (shell u).Nonempty := fun u =>
    ⟨_, hmem u ((1 + ε u / 2) • EuclideanSpace.single 0 1)
      (by simp [norm_smul, abs_of_pos (by linarith [hε0 u] : 0 < 1 + ε u / 2), hε0 u])
      (by simp [norm_smul, abs_of_pos (by linarith [hε0 u] : 0 < 1 + ε u / 2)]; linarith [hε0 u])⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_univ (α := X)) _ _
    (key A hA) (key B hB) (fun z _ => by
      by_cases hz : z ∈ U
      · exact (hcov hz).imp (fun h => Or.inl ⟨hz, h⟩) fun h => Or.inl ⟨hz, h⟩
      obtain ⟨u, hu⟩ := mem_iUnion.1 (not_not.1 hz)
      exact (hside u).imp (fun h => Or.inr (mem_iUnion₂.2 ⟨u, h, hu⟩))
        fun h => Or.inr (mem_iUnion₂.2 ⟨u, h, hu⟩))
    (eq_empty_iff_forall_notMem.2 fun z ⟨_, h, h'⟩ => by
      rcases h with ⟨hz, h⟩ | h <;> rcases h' with ⟨hz', h'⟩ | h'
      · exact hAB.subset ⟨hz, h, h'⟩
      · obtain ⟨w, -, hw⟩ := mem_iUnion₂.1 h'
        exact hz (mem_iUnion.2 ⟨w, hw⟩)
      · obtain ⟨w, -, hw⟩ := mem_iUnion₂.1 h
        exact hz' (mem_iUnion.2 ⟨w, hw⟩)
      · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 h
        obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h'
        obtain rfl : u = w := by_contra fun h => disjoint_left.1 (hdi h) hzu hzw
        obtain ⟨q, hq⟩ := hne u
        exact hAB.subset ⟨hshellU u hq, hu hq, hw hq⟩) with h | h
  · exact Or.inl fun z hz => ((h (mem_univ z)).resolve_right fun h => by
      obtain ⟨w, -, hw⟩ := mem_iUnion₂.1 h
      exact hz (mem_iUnion.2 ⟨w, hw⟩)).2
  · exact Or.inr fun z hz => ((h (mem_univ z)).resolve_right fun h => by
      obtain ⟨w, -, hw⟩ := mem_iUnion₂.1 h
      exact hz (mem_iUnion.2 ⟨w, hw⟩)).2

/-- On a connected open subset of the sphere a continuous injective map into a connected oriented
manifold preserves one of the two orientations of the sphere. -/
theorem exists_orientation_preserved {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    {U : Set SphereThree} (hU : IsOpen U) (hUc : IsPreconnected U) {f : SphereThree → N.carrier}
    (hf : ContinuousOn f U) (hi : InjOn f U) :
    ∃ o : ManifoldOrientation (𝓡 3) SphereThree,
      (o = ManifoldOrientation.sphere 3 ∨ o = -ManifoldOrientation.sphere 3) ∧
        ∀ x ∈ U, IsTopologicallyOrientationPreservingAt o N.orientation f x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨_, Or.inl rfl, fun x hx => absurd hx (notMem_empty x)⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨j, hj, hjU, hjo⟩ := exists_disc_subset (ManifoldOrientation.sphere 3) hU hx
  rw [range_subset_iff] at hjU
  have hc : Continuous (f ∘ j) := hf.comp_continuous hj.continuous hjU
  have hinj : Injective (f ∘ j) := fun a b e => hj.injective (hi (hjU a) (hjU b) e)
  have he : IsOpenEmbedding (f ∘ j) := .of_continuous_injective_isOpenMap hc hinj
    (isOpenMap_of_injective_interior
      (fun _ => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)).superset (mem_univ _))
      (fun _ => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)).superset (mem_univ _)) hc hinj)
  rcases isTopologicallyOrientationPreserving_or_neg N.orientation he with h | h
  · exact ⟨_, Or.inl rfl, fun y hy => .of_isPreconnected hU hUc hf hi (hjU 0) hy
      ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
        hj.continuous.continuousOn hj.injective.injOn hU (hjU 0) hf hi (hjo.at 0)).1 (h.at 0))⟩
  · exact ⟨_, Or.inr rfl, fun y hy => .of_isPreconnected hU hUc hf hi (hjU 0) hy
      ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
        hj.continuous.continuousOn hj.injective.injOn hU (hjU 0) hf hi (hjo.at 0).neg).1
          (h.at 0))⟩

/-- Two maps of the outer collar of the unit sphere into an oriented manifold that agree on the
sphere and otherwise have disjoint images do not both preserve one orientation of space. -/
theorem not_isTopologicallyOrientationPreservingAt_of_collars {N : ClosedOrientedManifold 3}
    {g h : EuclideanSpace ℝ (Fin 3) → N.carrier} {ε : ℝ} (hε : 0 < ε)
    (hgc : ContinuousOn g {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + ε})
    (hhc : ContinuousOn h {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + ε})
    (hgi : InjOn g {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + ε}) (hhi : InjOn h {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + ε})
    (hglue : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g v = h v)
    (hmix : ∀ v w, 1 ≤ ‖v‖ → ‖v‖ < 1 + ε → 1 < ‖w‖ → ‖w‖ < 1 + ε → g v ≠ h w)
    {τ : ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hτ : τ = standardOrientation 3 ∨ τ = -standardOrientation 3)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 < ‖v‖) (hv' : ‖v‖ < 1 + ε)
    (hg : IsTopologicallyOrientationPreservingAt τ N.orientation g v) :
    ¬ IsTopologicallyOrientationPreservingAt τ N.orientation h v := by
  intro hh
  set J : E → E := EuclideanGeometry.inversion 0 1
  have hJn : ∀ v : E, ‖J v‖ = ‖v‖⁻¹ := fun v => by
    simpa [J, dist_zero_right] using EuclideanGeometry.dist_inversion_center (0 : E) v 1
  have hJJ : ∀ v : E, J (J v) = v := fun v =>
    EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero v
  have hJc : ∀ v : E, v ≠ 0 → ContinuousAt J v := fun v hv =>
    (EuclideanGeometry.hasFDerivAt_inversion hv).continuousAt
  set G : E → N.carrier := fun v => if 1 ≤ ‖v‖ then g v else h (J v)
  set W : Set E := (fun p : ℝ × E => p.1 • p.2) '' (Ioo (1 + ε)⁻¹ (1 + ε) ×ˢ sphere 0 1)
  have hr : 0 < (1 + ε)⁻¹ := by positivity
  have hWm : ∀ v : E, v ∈ W ↔ (1 + ε)⁻¹ < ‖v‖ ∧ ‖v‖ < 1 + ε := fun v => by
    refine ⟨?_, fun h => ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨h, mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (norm_pos_iff.1 (hr.trans h.1)))⟩,
      smul_inv_smul₀ (hr.trans h.1).ne' v⟩⟩
    rintro ⟨⟨r, w⟩, ⟨hr', hw⟩, rfl⟩
    show _ < ‖r • w‖ ∧ ‖r • w‖ < _
    rwa [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one,
      Real.norm_of_nonneg (hr.trans hr'.1).le]
  have hWc : IsPreconnected W := (isPreconnected_Ioo.prod (isPreconnected_sphere
    (by simp [← Module.finrank_eq_rank]) (0 : E) 1)).image _
    (continuous_fst.smul continuous_snd).continuousOn
  have hWo : IsOpen W := by
    rw [show W = {v : E | (1 + ε)⁻¹ < ‖v‖ ∧ ‖v‖ < 1 + ε} from Set.ext hWm]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hW0 : ∀ v ∈ W, v ≠ 0 := fun v hv => norm_pos_iff.1 (hr.trans ((hWm v).1 hv).1)
  have hJW : ∀ v ∈ W, ‖v‖ ≤ 1 → 1 ≤ ‖J v‖ ∧ ‖J v‖ < 1 + ε := fun v hv h => by
    have hpos := norm_pos_iff.2 (hW0 v hv)
    exact ⟨hJn v ▸ (one_le_inv₀ hpos).2 h, hJn v ▸ (inv_lt_comm₀ (by linarith) hpos).1
      ((hWm v).1 hv).1⟩
  have hGc : ContinuousOn G W := by
    refine ContinuousOn.if (fun v hv => ?_) ?_ ?_
    · have h1 : ‖v‖ = 1 := (frontier_le_subset_eq continuous_const continuous_norm hv.2).symm
      rw [show J v = v from
        EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 h1)]
      exact hglue v (mem_sphere_zero_iff_norm.2 h1)
    · rw [(isClosed_le continuous_const continuous_norm).closure_eq]
      exact hgc.mono fun v hv => ⟨hv.2, ((hWm v).1 hv.1).2⟩
    · refine hhc.comp (fun v hv => (hJc v (hW0 v hv.1)).continuousWithinAt) fun v hv => ?_
      exact hJW v hv.1 (closure_minimal (fun w (hw : ¬ 1 ≤ ‖w‖) => (not_le.1 hw).le)
        (isClosed_le continuous_norm continuous_const) hv.2)
  have hmix' : ∀ v ∈ W, ∀ w ∈ W, 1 ≤ ‖v‖ → ‖w‖ < 1 → g v ≠ h (J w) := fun v hv w hw h1 h2 => by
    refine hmix v _ h1 ((hWm v).1 hv).2 ?_ (hJW w hw h2.le).2
    exact hJn w ▸ (one_lt_inv₀ (norm_pos_iff.2 (hW0 w hw))).2 h2
  have hGi : InjOn G W := fun v hv w hw e => by
    by_cases h1 : 1 ≤ ‖v‖ <;> by_cases h2 : 1 ≤ ‖w‖ <;>
      simp only [G, h1, h2, if_true, if_false] at e
    · exact hgi ⟨h1, ((hWm v).1 hv).2⟩ ⟨h2, ((hWm w).1 hw).2⟩ e
    · exact absurd e (hmix' v hv w hw h1 (not_le.1 h2))
    · exact absurd e.symm (hmix' w hw v hv h2 (not_le.1 h1))
    · rw [← hJJ v, ← hJJ w, hhi (hJW v hv (not_le.1 h1).le) (hJW w hw (not_le.1 h2).le) e]
  -- outside the sphere the map keeps the orientation and inside it changes it
  have hvW : v ∈ W := (hWm v).2 ⟨(inv_lt_one_of_one_lt₀ (by linarith)).trans hv, hv'⟩
  have hJ1 : ‖J v‖ < 1 := by rw [hJn]; exact inv_lt_one_of_one_lt₀ hv
  have hJvW : J v ∈ W := (hWm _).2 ⟨by rw [hJn]; gcongr, by linarith⟩
  have hout : IsTopologicallyOrientationPreservingAt τ N.orientation G v :=
    hg.congr <| eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hv)
      fun z hz => (if_pos (le_of_lt hz)).symm
  have hJor : IsTopologicallyOrientationPreservingAt (-τ) τ J (J v) := by
    have h := isTopologicallyOrientationPreservingAt_inversion (hW0 _ hJvW)
    rcases hτ with rfl | rfl
    · simpa using h.neg
    · simpa using h
  have hin : IsTopologicallyOrientationPreservingAt (-τ) N.orientation G (J v) := by
    have hS : IsOpen {z : E | 1 < ‖z‖ ∧ ‖z‖ < 1 + ε} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hsub : {z : E | 1 < ‖z‖ ∧ ‖z‖ < 1 + ε} ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ < 1 + ε} :=
      fun z hz => ⟨le_of_lt hz.1, hz.2⟩
    refine ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_compl_singleton (hW0 _ hJvW)
      (fun w hw => (hJc w hw).continuousWithinAt)
      (fun w _ z _ e => by simpa [hJJ] using congrArg J e) hS
      (show 1 < ‖J (J v)‖ ∧ ‖J (J v)‖ < 1 + ε by rw [hJJ]; exact ⟨hv, hv'⟩)
      (hhc.mono hsub) (hhi.mono hsub) hJor).2 (by rw [hJJ]; exact hh)).congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖J v‖ < (1 : ℝ) from hJ1)] with z hz
    exact (if_neg (not_le.2 hz)).symm
  exact (IsTopologicallyOrientationPreservingAt.of_isPreconnected hWo hWc hGc hGi hvW hJvW
    hout).not_neg_left (hGc.continuousAt (hWo.mem_nhds hJvW)) hin

/-- Three-spheres less balls glued topologically to an oriented manifold give data of gluing with
the same pairs of pieces from which it is glued in the oriented sense. -/
theorem SphereGluingData.exists_isGlued_of_sphereMaps {ι σ : Type} [Finite ι] [Finite σ]
    (piece : σ → Bool → ι) (disc : σ → Bool → E → SphereThree)
    (hd : ∀ s c, IsOpenEmbedding (disc s c))
    (hdisj : ∀ u v : σ × Bool, u ≠ v → piece u.1 u.2 = piece v.1 v.2 →
      Disjoint (disc u.1 u.2 '' closedBall 0 1) (disc v.1 v.2 '' closedBall 0 1))
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (f : ι → SphereThree → N.carrier)
    (hf : ∀ a, ContinuousOn (f a) (⋃ (s) (c) (_ : piece s c = a), disc s c '' ball 0 1)ᶜ)
    (hsurj : ∀ y, ∃ a, ∃ x ∈ (⋃ (s) (c) (_ : piece s c = a), disc s c '' ball 0 1)ᶜ, f a x = y)
    (heq : ∀ a, ∀ x ∈ (⋃ (s) (c) (_ : piece s c = a), disc s c '' ball 0 1)ᶜ,
      ∀ b, ∀ y ∈ (⋃ (s) (c) (_ : piece s c = b), disc s c '' ball 0 1)ᶜ,
        f a x = f b y ↔ (a = b ∧ x = y) ∨ ∃ s c, ∃ v ∈ sphere (0 : E) 1,
          piece s c = a ∧ piece s (!c) = b ∧ x = disc s c v ∧ y = disc s (!c) v) :
    ∃ D : SphereGluingData ι σ, D.piece = piece ∧
      (∀ a, AreOrientedHomeomorphic (D.part a).orientation (ManifoldOrientation.sphere 3)) ∧
      D.IsGlued N := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  set ext : ι → Set SphereThree := fun a =>
    (⋃ (s) (c) (_ : piece s c = a), disc s c '' ball 0 1)ᶜ
  have hext : ∀ {a x}, x ∈ ext a ↔
      ∀ s c, piece s c = a → ∀ v : E, ‖v‖ < 1 → disc s c v ≠ x := fun {a x} => by
    simp [ext]
  set U : ι → Set SphereThree := fun a =>
    (⋃ u : {u : σ × Bool // piece u.1 u.2 = a}, disc u.1.1 u.1.2 '' closedBall 0 1)ᶜ
  have hUext : ∀ a, U a ⊆ ext a := fun a x hx => hext.2 fun s c h v hv e =>
    hx (mem_iUnion.2 ⟨⟨(s, c), h⟩, v, mem_closedBall_zero_iff.2 hv.le, e⟩)
  have hUo : ∀ a, IsOpen (U a) := fun a => (isClosed_iUnion_of_finite fun u =>
    ((isCompact_closedBall _ _).image (hd _ _).continuous).isClosed).isOpen_compl
  have hUc : ∀ a, IsPreconnected (U a) := fun a =>
    isPreconnected_compl_balls (i := fun u : {u : σ × Bool // piece u.1 u.2 = a} =>
      disc u.1.1 u.1.2) (fun u => hd _ _)
      fun u v huv => hdisj _ _ (fun e => huv (Subtype.ext e)) (u.2.trans v.2.symm)
  have hUi : ∀ a, InjOn (f a) (U a) := fun a x hx y hy e => by
    rcases (heq a x (hUext a hx) a y (hUext a hy)).1 e with ⟨-, h⟩ | ⟨s, c, v, hv, h1, -, h2, -⟩
    · exact h
    · exact (hx (mem_iUnion.2 ⟨⟨(s, c), h1⟩, v, sphere_subset_closedBall hv, h2.symm⟩)).elim
  choose o ho hoN using fun a =>
    exists_orientation_preserved (hUo a) (hUc a) ((hf a).mono (hUext a)) (hUi a)
  -- the two discs of a pair induce opposite orientations
  have hpair : ∀ (s : σ) (τ : ManifoldOrientation (𝓡 3) E),
      (τ = standardOrientation 3 ∨ τ = -standardOrientation 3) →
      IsTopologicallyOrientationPreserving τ (o (piece s true)) (disc s true) →
      IsTopologicallyOrientationPreserving τ (-o (piece s false)) (disc s false) := by
    intro s τ hτ hx
    set a := piece s true
    set b := piece s false
    set x := disc s true
    set y := disc s false
    have hor : IsTopologicallyOrientationPreserving τ (o b) y ∨
        IsTopologicallyOrientationPreserving (-τ) (o b) y := by
      rcases hτ with rfl | rfl <;>
        rcases isTopologicallyOrientationPreserving_or_neg (o b) (hd s false) with h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (by rwa [neg_neg])
      · exact Or.inl h
    rcases hor with hy | hy
    swap
    · exact isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨(hd s false).continuous, fun v => by simpa using (hy.at v).neg⟩
    exfalso
    obtain ⟨O, hOo, hOd, hO⟩ : ∃ O : Bool → Set SphereThree, (∀ c, IsOpen (O c)) ∧
        (a = b → Disjoint (O true) (O false)) ∧ ∀ c, disc s c '' closedBall 0 1 ⊆ O c := by
      by_cases hab : a = b
      · obtain ⟨P, Q, hP, hQ, hP', hQ', hPQ⟩ := SeparatedNhds.of_isCompact_isCompact
          ((isCompact_closedBall (0 : E) 1).image (hd s true).continuous)
          ((isCompact_closedBall (0 : E) 1).image (hd s false).continuous)
          (hdisj (s, true) (s, false) (by simp) hab)
        exact ⟨fun c => cond c P Q, fun | true => hP | false => hQ, fun _ => hPQ,
          fun | true => hP' | false => hQ'⟩
      · exact ⟨fun _ => univ, fun _ => isOpen_univ, fun h => absurd h hab,
          fun _ => subset_univ _⟩
    have key : ∀ c, ∃ ε > 0, ∀ v : E, 1 ≤ ‖v‖ → ‖v‖ < 1 + ε →
        disc s c v ∈ ext (piece s c) ∧ disc s c v ∈ O c ∧
          (1 < ‖v‖ → disc s c v ∈ U (piece s c)) := by
      intro c
      have ho' : IsOpen (disc s c ⁻¹' (O c ∩ (⋃ (u : {u : σ × Bool // piece u.1 u.2 = piece s c})
          (_ : u.1 ≠ (s, c)), disc u.1.1 u.1.2 '' closedBall 0 1)ᶜ)) :=
        ((hOo c).inter (isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite fun _ =>
          ((isCompact_closedBall _ _).image (hd _ _).continuous).isClosed).isOpen_compl).preimage
          (hd s c).continuous
      obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open ho'
        fun v hv => ⟨hO c (mem_image_of_mem _ hv), fun h => by
          obtain ⟨u, hu, hu'⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hdisj u.1 (s, c) hu u.2) hu' (mem_image_of_mem _ hv)⟩
      rw [thickening_closedBall hε zero_le_one] at hsub
      refine ⟨ε, hε, fun v h1 h2 => ?_⟩
      obtain ⟨h3, h4⟩ := hsub (mem_ball_zero_iff.2 (h2.trans_eq (add_comm 1 ε)))
      refine ⟨hext.2 fun s' c' h' w hw e => ?_, h3, fun h h' => ?_⟩
      · by_cases hu : (s', c') = (s, c)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hu
          exact (hw.trans_le h1).ne (congrArg norm ((hd s' c').injective e))
        · exact h4 (mem_iUnion₂.2 ⟨⟨(s', c'), h'⟩, hu, w, mem_closedBall_zero_iff.2 hw.le, e⟩)
      · obtain ⟨⟨u, hu⟩, w, hw, e⟩ := mem_iUnion.1 h'
        by_cases hus : u = (s, c)
        · subst hus
          rw [(hd s c).injective e, mem_closedBall_zero_iff] at hw
          linarith
        · exact h4 (mem_iUnion₂.2 ⟨⟨u, hu⟩, hus, w, hw, e⟩)
    obtain ⟨ε, hε, hsh⟩ : ∃ ε > 0, ∀ c (v : E), 1 ≤ ‖v‖ → ‖v‖ < 1 + ε →
        disc s c v ∈ ext (piece s c) ∧ disc s c v ∈ O c ∧
          (1 < ‖v‖ → disc s c v ∈ U (piece s c)) := by
      obtain ⟨ε₁, h₁, h₁'⟩ := key true
      obtain ⟨ε₂, h₂, h₂'⟩ := key false
      refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun c v hv hv' => ?_⟩
      cases c
      · exact h₂' v hv (hv'.trans_le (by gcongr; exact min_le_right _ _))
      · exact h₁' v hv (hv'.trans_le (by gcongr; exact min_le_left _ _))
    -- a gluing map is injective on a shell
    have hinj : ∀ c (v w : E), 1 ≤ ‖v‖ → ‖v‖ < 1 + ε → 1 ≤ ‖w‖ → ‖w‖ < 1 + ε →
        f (piece s c) (disc s c v) = f (piece s c) (disc s c w) → v = w := by
      intro c v w hv hv' hw hw' e
      obtain ⟨hv1, -, hv3⟩ := hsh c v hv hv'
      obtain ⟨hw1, -, hw3⟩ := hsh c w hw hw'
      rcases (heq _ _ hv1 _ _ hw1).1 e with ⟨-, h⟩ | ⟨s', c', u, hu, h1, h2, h3, h4⟩
      · exact (hd s c).injective h
      · exfalso
        have hu' := sphere_subset_closedBall hu
        rcases hv.lt_or_eq with h | h
        · exact hv3 h (mem_iUnion.2 ⟨⟨(s', c'), h1⟩, u, hu', h3.symm⟩)
        rcases hw.lt_or_eq with h' | h'
        · exact hw3 h' (mem_iUnion.2 ⟨⟨(s', !c'), h2⟩, u, hu', h4.symm⟩)
        have hboth : ∀ (d : Bool) (z : E), ‖z‖ = 1 → piece s' d = piece s c →
            disc s c z = disc s' d u → (s', d) = (s, c) := fun d z hz hp e =>
          by_contra fun hne => disjoint_left.1 (hdisj (s', d) (s, c) hne hp)
            ⟨u, hu', e.symm⟩ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz.le))
        have e₁ := hboth c' v h.symm h1 h3
        have e₂ := hboth (!c') w h'.symm h2 h4
        simpa using e₁.trans e₂.symm
    obtain ⟨v, hv⟩ : ∃ v : E, ‖v‖ = 1 + ε / 2 :=
      ⟨(1 + ε / 2) • EuclideanSpace.single 0 1, by
        simp [norm_smul, abs_of_pos (by linarith : 0 < 1 + ε / 2)]⟩
    have hat : ∀ c (hc : IsTopologicallyOrientationPreserving τ (o (piece s c)) (disc s c)),
        IsTopologicallyOrientationPreservingAt τ N.orientation (f (piece s c) ∘ disc s c) v :=
      fun c hc =>
      (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
        (hd s c).continuous.continuousOn (hd s c).injective.injOn (hUo _)
        ((hsh c v (by linarith) (by linarith)).2.2 (by linarith))
        ((hf _).mono (hUext _)) (hUi _) (hc.at v)).2
        (hoN _ _ ((hsh c v (by linarith) (by linarith)).2.2 (by linarith)))
    refine not_isTopologicallyOrientationPreservingAt_of_collars hε
      ((hf a).comp (hd s true).continuous.continuousOn fun w hw => (hsh true w hw.1 hw.2).1)
      ((hf b).comp (hd s false).continuous.continuousOn fun w hw => (hsh false w hw.1 hw.2).1)
      (fun w hw z hz e => hinj true w z hw.1 hw.2 hz.1 hz.2 e)
      (fun w hw z hz e => hinj false w z hw.1 hw.2 hz.1 hz.2 e)
      (fun w hw => ?_) (fun w z hw hw' hz hz' e => ?_) hτ (by linarith : 1 < ‖v‖) (by linarith)
      (hat true hx) (hat false hy)
    · have hw' := mem_sphere_zero_iff_norm.1 hw
      exact (heq a _ (hsh true w hw'.ge (by linarith)).1 b _
        (hsh false w hw'.ge (by linarith)).1).2 (Or.inr ⟨s, true, w, hw, rfl, rfl, rfl, rfl⟩)
    · obtain ⟨hxe, hxO, -⟩ := hsh true w hw hw'
      obtain ⟨hye, hyO, hyU⟩ := hsh false z hz.le hz'
      rcases (heq a _ hxe b _ hye).1 e with ⟨hab, hxy⟩ | ⟨s', c, u, hu, -, hb, -, hyu⟩
      · exact disjoint_left.1 (hOd hab) hxO (hxy ▸ hyO)
      · exact hyU hz (mem_iUnion.2 ⟨⟨(s', !c), hb⟩, u, sphere_subset_closedBall hu, hyu.symm⟩)
  -- the data
  have hor : ∀ s, ∃ R : E ≃ₗᵢ[ℝ] E, ∃ τ : ManifoldOrientation (𝓡 3) E,
      (τ = standardOrientation 3 ∨ τ = -standardOrientation 3) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) τ R ∧
      IsTopologicallyOrientationPreserving τ (o (piece s true)) (disc s true) := fun s => by
    rcases isTopologicallyOrientationPreserving_or_neg (o (piece s true)) (hd s true) with h | h
    · exact ⟨LinearIsometryEquiv.refl ℝ E, _, Or.inl rfl,
        isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
          (isOrientationPreserving_id _), h⟩
    · exact ⟨PuncturedSum.reflect 2, _, Or.inr rfl,
        isTopologicallyOrientationPreserving_of_mdifferentiable
          (fun v => ((PuncturedSum.reflect 2).toContinuousLinearEquiv.toDiffeomorph
            |>.isLocalDiffeomorph v).mdifferentiableAt (by simp))
          (isOrientationPreserving_reflect 2), h⟩
  choose R τ hτ hR hRd using hor
  have hcomp : ∀ {T : ManifoldOrientation (𝓡 3) SphereThree} s {g : E → SphereThree},
      IsOpenEmbedding g → IsTopologicallyOrientationPreserving (τ s) T g →
      IsTopologicallyOrientationPreserving (standardOrientation 3) T (g ∘ R s) :=
    fun {T} s {g} hg h => isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨hg.continuous.comp (R s).continuous, fun v =>
        (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
          (R s).continuous.continuousOn (R s).injective.injOn isOpen_univ (mem_univ _)
          hg.continuous.continuousOn hg.injective.injOn ((hR s).at v)).2 (h.at _)⟩
  let D : SphereGluingData ι σ :=
    { part := fun a => { orientedSphereThree with orientation := o a }
      piece := piece
      disc := fun s c => disc s c ∘ R s
      isOpenEmbedding := fun s c => (hd s c).comp (R s).toHomeomorph.isOpenEmbedding
      orientation_true := fun s => hcomp s (hd s true) (hRd s)
      orientation_false := fun s => hcomp s (hd s false) (hpair s _ (hτ s) (hRd s))
      disjoint := fun u v huv => disjoint_left.2 fun z hu hv => by
        obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hu
        obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := hv
        obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
        exact disjoint_left.1 (hdisj u v huv e₁.symm)
          ⟨R u.1 p, by simpa using hp, rfl⟩ ⟨R v.1 q, by simpa using hq, eq_of_heq e₂⟩ }
  refine ⟨D, rfl, fun a => ?_, f, ?_⟩
  · show AreOrientedHomeomorphic (o a) _
    rcases ho a with h | h <;> rw [h]
    · exact .refl _
    · exact AreOrientedHomeomorphic.symm (exists_reversing_homeomorph_sphere (n := 3))
  have hmem : ∀ a z, (⟨a, z⟩ : D.Parts) ∈ D.exterior ↔ z ∈ ext a := fun a z => by
    refine mem_exterior_iff.trans ⟨fun h => hext.2 fun s c hc v hv e => ?_,
      fun h s c v hv e => ?_⟩
    · subst hc
      exact h s c ((R s).symm v) (by simpa using hv)
        (Sigma.ext rfl (heq_of_eq (show z = disc s c (R s ((R s).symm v)) by
          rw [LinearIsometryEquiv.apply_symm_apply]; exact e.symm)))
    · obtain ⟨rfl, e₂⟩ := Sigma.mk.inj e
      exact hext.1 h s c rfl (R s v) (by simpa using hv) (eq_of_heq e₂).symm
  refine ⟨?_, ?_, ?_, fun a => ?_⟩
  · rintro ⟨a, z⟩ hz
    rw [ContinuousWithinAt, nhdsWithin, Sigma.nhds_mk, ← Filter.map_inf_principal_preimage,
      Filter.tendsto_map'_iff]
    refine ((continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).tendsto _).comp ?_
    exact ((hf a) z ((hmem a z).1 hz)).mono fun w hw => (hmem a w).1 hw
  · rintro ⟨⟨⟩, y⟩ -
    obtain ⟨a, z, hz, e⟩ := hsurj y
    exact ⟨⟨a, z⟩, (hmem a z).2 hz, Sigma.ext rfl (heq_of_eq e)⟩
  · rintro ⟨a, z⟩ hz ⟨b, w⟩ hw
    refine Iff.trans ⟨fun e => eq_of_heq (Sigma.mk.inj e).2,
      fun e => Sigma.ext rfl (heq_of_eq e)⟩
      ((heq a z ((hmem a z).1 hz) b w ((hmem b w).1 hw)).trans ⟨?_, ?_⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨s, c, v, hv, rfl, rfl, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨s, c, (R s).symm v, by simpa using hv,
          Sigma.ext rfl (heq_of_eq (congrArg (disc s c) ((R s).apply_symm_apply v)).symm),
          Sigma.ext rfl (heq_of_eq (congrArg (disc s !c) ((R s).apply_symm_apply v)).symm)⟩
    · rintro (e | ⟨s, c, v, hv, e₁, e₂⟩)
      · obtain ⟨rfl, e⟩ := Sigma.mk.inj e
        exact Or.inl ⟨rfl, eq_of_heq e⟩
      · obtain ⟨rfl, e₁⟩ := Sigma.mk.inj e₁
        obtain ⟨rfl, e₂⟩ := Sigma.mk.inj e₂
        exact Or.inr ⟨s, c, R s v, by simpa using hv, rfl, rfl, eq_of_heq e₁, eq_of_heq e₂⟩
  · refine isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨?_, fun z => ?_⟩
    · exact ((hf a).comp_continuous continuous_subtype_val fun z =>
        (hmem a z).1 (mk_mem_exterior_of_mem_interior z.2))
    · refine (isTopologicallyOrientationPreservingAt_restrict_iff z).2 (hoN a _ fun h => ?_)
      obtain ⟨⟨⟨s, c⟩, rfl⟩, v, hv, e⟩ := mem_iUnion.1 h
      exact notMem_interior_of_eq_discIn (D := D) (a := piece s c) (x := z.1) (s := s) (b := c)
        (v := (R s).symm v) (by simpa using hv)
        (Sigma.ext rfl (heq_of_eq (e.symm.trans
          (congrArg (disc s c) ((R s).apply_symm_apply v)).symm))) z.2

end Canon

end
