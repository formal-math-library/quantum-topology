/-
A null-homotopic circle off circles none of which bounds a free disc bounds a disc off them.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surface.InnermostRim

/-!
# Discs off a family of circles

In a closed surface let finitely many circles be given, none of which bounds a disc free of the
others.  A null-homotopic simple closed curve off the circles bounds a disc off them: otherwise
the disc of the curve holds one of the circles, and an innermost one bounds a free disc.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_disc_compl_circles`
-/

open Set Function Topology Metric

namespace NormalSurfaces.Haken.Hierarchy

/-- A closed set with finitely many components, all circles, is covered by arcs. -/
private theorem hasArcs_of_components_circle {P : Type*} [TopologicalSpace P] {K : Set P}
    (hK : IsClosed K) (hcirc : ∀ x ∈ K, Nonempty (connectedComponentIn K x ≃ₜ Circle))
    (hfin : ((fun x => connectedComponentIn K x) '' K).Finite) : Canon.HasArcs K := by
  rintro ⟨x, hx⟩
  obtain ⟨e⟩ := hcirc x hx
  set A := connectedComponentIn K x
  have hsub : A ⊆ K := connectedComponentIn_subset K x
  -- the component is open in the set
  have hopen : IsOpen ((↑) ⁻¹' A : Set K) := by
    have hcl : IsClosed (⋃ B ∈ ((fun y => connectedComponentIn K y) '' K) \ {A}, B) := by
      refine (hfin.subset sdiff_subset).isClosed_biUnion ?_
      rintro _ ⟨⟨y, hy, rfl⟩, -⟩
      show IsClosed (connectedComponentIn K y)
      rw [connectedComponentIn_eq_image hy]
      exact hK.isClosedMap_subtype_val _ isClosed_connectedComponent
    convert (hcl.preimage continuous_subtype_val).isOpen_compl using 1
    ext ⟨y, hy⟩
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, exists_prop, mem_sdiff, mem_singleton_iff,
      mem_image, not_exists, not_and, and_imp, forall_exists_index]
    refine ⟨fun hyA B z _ hB hne hyB => hne ?_, fun h => ?_⟩
    · subst hB
      rw [connectedComponentIn_eq hyB, ← connectedComponentIn_eq hyA]
    · by_contra hyA
      exact h _ y hy rfl (fun he => hyA (he ▸ mem_connectedComponentIn hy))
        (mem_connectedComponentIn hy)
  -- an arc in the circle
  let φ := OpenPartialHomeomorph.univBall (0 : ℝ) 1
  have hφs : φ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hφm : ∀ t, |φ t| < 1 := fun t => by
    have := φ.map_source (hφs.symm ▸ mem_univ t : t ∈ φ.source)
    rwa [OpenPartialHomeomorph.univBall_target _ one_pos, mem_ball_zero_iff] at this
  have hφ : IsOpenEmbedding φ :=
    φ.isOpenEmbedding hφs
  let l : ℝ → Circle := fun t => e ⟨x, mem_connectedComponentIn hx⟩ * Circle.exp (φ t)
  have hl : IsOpenEmbedding l := by
    refine .of_continuous_injective_isOpenMap
      (continuous_const.mul (Circle.exp.continuous.comp hφ.continuous)) (fun s t h => ?_)
      ((isOpenMap_mul_left _).comp
        (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp hφ.isOpenMap))
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
    have hn0 : n = 0 := by
      by_contra h0
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h2 : |(n : ℝ) * (2 * Real.pi)| < 2 := by
        rw [show (n : ℝ) * (2 * Real.pi) = φ s - φ t by linarith]
        exact (abs_sub _ _).trans_lt (by linarith [hφm s, hφm t])
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith [Real.pi_gt_three]
    rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
    exact hφ.injective hn
  refine ⟨fun t => ⟨e.symm (l t), hsub (e.symm (l t)).2⟩, ?_, 0, Subtype.ext ?_⟩
  · let i : A → K := fun a => ⟨a, hsub a.2⟩
    have hi : IsOpenEmbedding i := by
      refine ⟨IsEmbedding.inclusion hsub, ?_⟩
      rw [show range i = ((↑) ⁻¹' A : Set K) from Set.range_inclusion hsub]
      exact hopen
    exact hi.comp (e.symm.isOpenEmbedding.comp hl)
  · simp [l, φ]

variable {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]

/-- **A circle off the circles bounds a disc off them.** -/
theorem exists_disc_compl_circles (hP : Canon.IsClosedTopologicalManifold 2 P) {K : Set P}
    (hK : IsClosed K) (hcirc : ∀ x ∈ K, Nonempty (connectedComponentIn K x ≃ₜ Circle))
    (hfin : ((fun x => connectedComponentIn K x) '' K).Finite)
    (hdisc : ∀ f : closedBall (0 : ℂ) 1 → P, IsEmbedding f →
      f '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ⊆ K →
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → f z ∉ K) → False)
    {j : C(Circle, P)} (hj : Injective j) (hjK : ∀ z, j z ∉ K) (hnull : j.Nullhomotopic) :
    ∃ f : closedBall (0 : ℂ) 1 → P, IsEmbedding f ∧ range f ⊆ Kᶜ ∧
      f '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = range j := by
  have hX := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hP.interior_eq_univ
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hrestrict : ∀ {g : ℂ → P}, Canon.IsDiscMap g →
      IsEmbedding (fun z : closedBall (0 : ℂ) 1 => g z) ∧
      (fun z : closedBall (0 : ℂ) 1 => g z) '' {z | ‖(z : ℂ)‖ = 1} = g '' sphere 0 1 :=
    fun {g} hg => by
    refine ⟨((hg.continuousOn.comp_continuous continuous_subtype_val fun z => z.2).isClosedEmbedding
      fun a b h => Subtype.ext (hg.injOn a.2 b.2 h)).isEmbedding,
      Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  -- the curve bounds a disc
  let ι : C(P, (univ : Set P)) := ⟨fun p => ⟨p, mem_univ p⟩, by fun_prop⟩
  obtain ⟨F, hF, -, hFj⟩ := Canon.Chartwise.exists_disc_of_nullhomotopic (ι.comp j)
    (hnull.comp_right ι)
  obtain ⟨G, hG, hGs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hX hF fun a ha b hb h =>
    congrArg Subtype.val (hj (show j ⟨a, ha⟩
      = j ⟨b, hb⟩ from ((hFj ⟨a, ha⟩).symm.trans h).trans (hFj ⟨b, hb⟩)))
  have hrim : G '' sphere 0 1 = range j := by
    rw [hGs]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hFj ⟨z, hz⟩).symm⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨z, z.2, hFj z⟩
  refine ⟨fun z => G z, (hrestrict hG).1, ?_, (hrestrict hG).2.trans hrim⟩
  rintro _ ⟨v, rfl⟩ hv
  set A := connectedComponentIn K (G v)
  have hAball : A ⊆ G '' ball 0 1 := by
    refine (hG.subset_or_disjoint_of_disjoint_rim (X := univ) ?_ (mapsTo_univ _ _)
      isPreconnected_connectedComponentIn (subset_univ _) ?_).resolve_right fun h =>
        disjoint_left.1 h (mem_connectedComponentIn hv) (mem_image_of_mem G v.2)
    · exact hX.subtype isOpen_univ
    · rw [hrim]
      exact disjoint_left.2 fun p hp ⟨z, hz⟩ => hjK z (hz ▸ connectedComponentIn_subset _ _ hp)
  -- a circle in the disc bounds there, so an innermost one bounds a free disc
  obtain ⟨e⟩ := hcirc _ hv
  let δ : C(Circle, P) := ⟨fun z => (e.symm z : P), by fun_prop⟩
  have hδ : ∀ z, δ z ∈ A := fun z => (e.symm z).2
  have hδi : Injective δ := Subtype.val_injective.comp e.symm.injective
  have hmem : ∀ z, invFunOn G (closedBall 0 1) (δ z) ∈ ball (0 : ℂ) 1 := fun z => by
    obtain ⟨w, hw, hwz⟩ := hAball (hδ z)
    rw [← hwz, hG.injOn.leftInvOn_invFunOn (ball_subset_closedBall hw)]
    exact hw
  let δ' : C(Circle, ball (0 : ℂ) 1) :=
    ⟨fun z => ⟨invFunOn G (closedBall 0 1) (δ z), hmem z⟩,
      ((Canon.continuousOn_invFunOn (isCompact_closedBall _ _) hG.continuousOn
        hG.injOn).comp_continuous δ.continuous fun z =>
          image_mono ball_subset_closedBall (hAball (hδ z))).subtype_mk hmem⟩
  have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  obtain ⟨f, hf, hfb, hfδ⟩ := Canon.Chartwise.exists_disc_of_nullhomotopic δ'
    (by simpa using (id_nullhomotopic (ball (0 : ℂ) 1)).comp_left δ')
  have hGf : ∀ z : Circle, G (f z) = δ z := fun z => by
    rw [hfδ z]
    exact invFunOn_eq (image_mono ball_subset_closedBall (hAball (hδ z)))
  obtain ⟨g, hg, -, hgK, hgfree⟩ := Canon.exists_innermost_rim (X := univ)
    (f := fun z => G (f z)) (hX.subtype isOpen_univ) hK.isCompact
    (hasArcs_of_components_circle hK hcirc hfin) (subset_univ K)
    (hG.continuousOn.comp hf fun z hz => ball_subset_closedBall (hfb hz)) (mapsTo_univ _ _)
    (fun a ha b hb h => congrArg Subtype.val (hδi (show δ ⟨a, ha⟩ = δ ⟨b, hb⟩ from
      ((hGf ⟨a, ha⟩).symm.trans h).trans (hGf ⟨b, hb⟩))))
    (fun z hz => connectedComponentIn_subset K (G v) (by
      show G (f z) ∈ connectedComponentIn K (G v)
      rw [show G (f z) = δ ⟨z, hz⟩ from hGf ⟨z, hz⟩]
      exact hδ _))
  exact hdisc _ (hrestrict hg).1 ((hrestrict hg).2.trans_subset hgK)
    fun z hz => disjoint_left.1 hgfree (mem_image_of_mem g (mem_ball_zero_iff.2 hz))

end NormalSurfaces.Haken.Hierarchy
