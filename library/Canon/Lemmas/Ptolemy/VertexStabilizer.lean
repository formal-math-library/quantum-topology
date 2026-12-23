/-
The stabilisers of the vertices of a lifted triangulation are the peripheral subgroups.
-/
import Canon.Lemmas.Checks.ConedBoundary
import Canon.Lemmas.Ptolemy.CollarSystem

/-!
# The stabilisers of the vertices of the lifted triangulation

Let the 3-manifold `M` with collapsed boundary be triangulated, with all cone points among the
vertices. The stabiliser in `π₁(M)` of a vertex of the lifted triangulation is a peripheral subgroup
if the vertex lies over a cone point, and trivial otherwise. All peripheral subgroups arise.

Route: a vertex over a cone point is the same as a component of the universal cover over the
boundary, whose stabiliser is the image of the fundamental group of its boundary component.

## Main results

* `Ptolemy.stabilizer_cusp`: the stabiliser of a component over the boundary.
* `Ptolemy.LiftedVertex.exists_stabilizer_mk_eq`, `Ptolemy.LiftedVertex.stabilizer_mk_eq_bot`: the
  stabiliser of a vertex.
* `Ptolemy.LiftedVertex.exists_stabilizer_eq`: every peripheral subgroup is a stabiliser.
-/

noncomputable section

open Set Topology CuspChains TetrahedralGluing
open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}

/-- Two points of the universal cover over the boundary are in one component if and only if their
classes of paths differ by a path in the boundary. -/
theorem mk_cusp_eq_iff
    {w w' : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)} :
    (ConnectedComponents.mk w : Cusp x₀) = ConnectedComponents.mk w' ↔
      ∃ α : Path (⟨w.1.proj, w.2⟩ : (𝓡∂ 3).boundary M) ⟨w'.1.proj, w'.2⟩,
        w'.1.2 = w.1.2.trans (.mk (α.map continuous_subtype_val)) := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := locallyPathConnectedSpace_coverBoundary (x₀ := x₀)
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M
  have cov := isCoveringMap_coverProj x₀
  have hend : ∀ (Γ : C(unitInterval, UniversalCover M x₀)) {a b : M} (γ : Path a b)
      (c : Path.Homotopic.Quotient x₀ a), (∀ t, (Γ t).proj = γ t) → Γ 0 = ⟨a, c⟩ →
      Γ 1 = ⟨b, c.trans (.mk γ)⟩ := fun Γ a b γ c hΓ h0 =>
    (cov.monodromy_mk_eq_of_lift γ ⟨⟨a, c⟩, rfl⟩ Γ.continuous hΓ h0).symm.trans
      (UniversalCover.monodromy_proj hX c _)
  constructor
  · intro h
    have hj : w' ∈ pathComponent w := by
      rw [pathComponent_eq_connectedComponent, ConnectedComponents.coe_eq_coe.1 h]
      exact mem_connectedComponent
    obtain ⟨Γ⟩ := hj
    let α : Path (⟨w.1.proj, w.2⟩ : (𝓡∂ 3).boundary M) ⟨w'.1.proj, w'.2⟩ :=
      ⟨⟨fun t => ⟨(Γ t).1.proj, (Γ t).2⟩, (cov.continuous.comp
        (continuous_subtype_val.comp Γ.continuous)).subtype_mk _⟩, by simp, by simp⟩
    have h1 := hend ⟨fun t => (Γ t).1, continuous_subtype_val.comp Γ.continuous⟩
      (α.map continuous_subtype_val) w.1.2 (fun _ => rfl) (congrArg Subtype.val Γ.source)
    exact ⟨α, eq_of_heq (Sigma.mk.inj_iff.1 ((congrArg Subtype.val Γ.target).symm.trans h1)).2⟩
  · rintro ⟨α, hα⟩
    let γ := α.map continuous_subtype_val
    have hl : ∀ t, (cov.liftPath γ w.1 γ.source t).proj = α t :=
      congrFun (cov.liftPath_lifts γ w.1 γ.source)
    have h0 := cov.liftPath_zero γ w.1 γ.source
    have h1 := hend (cov.liftPath γ w.1 γ.source) γ w.1.2 hl h0
    have hm : ∀ t, (cov.liftPath γ w.1 γ.source t).proj ∈ (𝓡∂ 3).boundary M := fun t =>
      hl t ▸ (α t).2
    let Γ : C(unitInterval, ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹'
      (𝓡∂ 3).boundary M)) :=
        ⟨fun t => ⟨_, hm t⟩, (cov.liftPath γ w.1 γ.source).continuous.subtype_mk _⟩
    exact (ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component _ ⟨⟨Γ, Subtype.ext h0,
      Subtype.ext (h1.trans (Sigma.ext rfl (heq_of_eq hα.symm)))⟩⟩)).symm

/-- **The stabiliser of a component over the boundary is a peripheral subgroup.** -/
theorem stabilizer_cusp (a : (𝓡∂ 3).boundary M) (γ : Path (a : M) x₀) :
    MulAction.stabilizer (FundamentalGroup M x₀)
        (ConnectedComponents.mk ⟨⟨a, .mk γ.symm⟩, a.2⟩ : Cusp x₀) =
      FundamentalGroup.peripheralSubgroupB ((𝓡∂ 3).boundary M) a γ := by
  have key : ∀ (p : Path.Homotopic.Quotient x₀ x₀) (α : Path.Homotopic.Quotient (a : M) a),
      .mk γ.symm = (p.symm.trans (.mk γ.symm)).trans α ↔
        (Path.Homotopic.Quotient.mk γ.symm).trans (α.trans (.mk γ)) = p := fun p α => by
    rw [Path.Homotopic.Quotient.mk_symm]
    set c := Path.Homotopic.Quotient.mk γ
    constructor
    · intro h
      have e : p.trans c.symm = c.symm.trans α := by
        conv_lhs => rw [h]
        simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans]
      rw [← Path.Homotopic.Quotient.trans_assoc, ← e, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    · intro h
      have e : p.trans c.symm = c.symm.trans α := by
        simp only [← h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]
      rw [Path.Homotopic.Quotient.trans_assoc, ← e, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  ext p
  rw [MulAction.mem_stabilizer_iff, smul_cusp_mk, mk_cusp_eq_iff]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨_, ⟨FundamentalGroup.fromPath (.mk α), rfl⟩, (key (FundamentalGroup.toPath p) _).1 hα⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    induction w using Path.Homotopic.Quotient.ind with | mk α => ?_
    exact ⟨α, (key _ _).2 rfl⟩

/-- Components over one component of the boundary are translates of each other. -/
theorem exists_smul_cusp_eq {c c' : Cusp x₀} (h : cuspCone c = cuspCone c') :
    ∃ p : FundamentalGroup M x₀, p • c = c' := by
  have := locallyPathConnectedSpace_boundary (M := M)
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨w', rfl⟩ := ConnectedComponents.surjective_coe c'
  rw [cuspCone_mk, cuspCone_mk] at h
  have hj : Joined (⟨w.1.proj, w.2⟩ : (𝓡∂ 3).boundary M) ⟨w'.1.proj, w'.2⟩ := by
    rcases Checks.ConedBoundary.eq_or_mem_of_mk_eq h with h | ⟨-, h⟩
    · exact (Subtype.ext h : (⟨w.1.proj, w.2⟩ : (𝓡∂ 3).boundary M) = ⟨w'.1.proj, w'.2⟩) ▸ .refl _
    · rw [connectedComponentIn_eq_image (show w.1.proj ∈ (𝓡∂ 3).boundary M from w.2)] at h
      obtain ⟨y, hy, e⟩ := h
      obtain rfl : y = ⟨w'.1.proj, w'.2⟩ := Subtype.ext e
      rwa [← pathComponent_eq_connectedComponent] at hy
  obtain ⟨α⟩ := hj
  let w'' : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M) :=
    ⟨⟨w'.1.proj, w.1.2.trans (.mk (α.map continuous_subtype_val))⟩, w'.2⟩
  obtain ⟨p, hp⟩ := (proj_eq_iff_exists_coverSMul_eq w''.1 w'.1).1 rfl
  refine ⟨p, ?_⟩
  rw [show (ConnectedComponents.mk w : Cusp x₀) = ConnectedComponents.mk w'' from
    mk_cusp_eq_iff.2 ⟨α, rfl⟩, smul_cusp_mk]
  exact congrArg ConnectedComponents.mk (Subtype.ext hp)

namespace LiftedVertex

variable {τ : Type v} {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}
  {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices}

variable (h hcone) in
/-- The vertices over cone points are the components over the boundary, and the others are points
of the cover over the interior. -/
theorem exists_equivariant (k : Collar M) :
    ∃ f : LiftedVertex g (g.complementMap h hcone) x₀ → CuspCover x₀ ⊕ Cusp x₀,
      (∀ t ξ i, Sum.elim (collapsePoint Subtype.val) cuspCone (f (.mk t ξ i)) = h (g.vertex t i)) ∧
      (∀ (p : FundamentalGroup M x₀) v, f (p • v) = Sum.map (p • ·) (p • ·) (f v)) ∧
      ∀ v c, f v = .inr c → MulAction.stabilizer (FundamentalGroup M x₀) v =
        MulAction.stabilizer (FundamentalGroup M x₀) c := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have hS := k.isCollarSystem (x₀ := x₀)
  obtain ⟨V, hVp, -, hV⟩ := exists_ballVertex (hcone := hcone) hS
  obtain ⟨f, hfh, hf, hfV⟩ : ∃ f : LiftedVertex g (g.complementMap h hcone) x₀ →
      CuspCover x₀ ⊕ Cusp x₀,
      (∀ t ξ i, Sum.elim (collapsePoint Subtype.val) cuspCone (f (.mk t ξ i)) = h (g.vertex t i)) ∧
      (∀ (p : FundamentalGroup M x₀) v, f (p • v) = Sum.map (p • ·) (p • ·) (f v)) ∧
      ∀ v c, f v = .inr c → v = V c := by
    refine ⟨Quot.lift (fun x => g.coverCell h hcone hS x.1 x.2.1 (stdSimplex.vertex x.2.2)) ?_,
      fun t ξ i => g.elim_coverCell h hcone hS t ξ _, ?_, ?_⟩
    · rintro ⟨t, ξ, i⟩ _ ⟨j, hj, rfl⟩
      refine (g.coverCell_acrossPoint h hcone hS (t, j) ξ (stdSimplex.vertex i)
        (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) (Ne.symm hj) 1)).symm.trans
          (congrArg _ (Subtype.ext (funext fun c => ?_)))
      change Pi.single (M := fun _ : Fin 4 => ℝ) i 1 ((g.vertexMap (t, j)).symm c) =
        Pi.single (M := fun _ : Fin 4 => ℝ) (g.vertexMap (t, j) i) 1 c
      simp [Pi.single_apply, Equiv.symm_apply_eq]
    · rintro p ⟨t, ξ, i⟩
      exact g.coverCell_smul h hcone hS p t ξ _
    · rintro ⟨t, ξ, i⟩ c hc
      exact hV t ξ i c hc
  refine ⟨f, hfh, hf, fun v c hv => Subgroup.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have e := (hf p v).symm.trans (congrArg f hp)
    rw [hv] at e
    exact Sum.inr.inj e
  · rw [MulAction.mem_stabilizer_iff, hfV v c hv, ← hVp, hp]

/-- **The stabiliser of a vertex over a cone point is a peripheral subgroup.** -/
theorem exists_stabilizer_mk_eq {t : τ} {i : Fin 4}
    (hi : h (g.vertex t i) ∈ BoundaryCollapse.conePoints M)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    ∃ (a : (𝓡∂ 3).boundary M) (γ : Path (a : M) x₀),
      MulAction.stabilizer (FundamentalGroup M x₀) (mk t ξ i) =
        FundamentalGroup.peripheralSubgroupB ((𝓡∂ 3).boundary M) a γ := by
  obtain ⟨k, -⟩ := exists_collar_range_subset (M := M) isOpen_univ (subset_univ _)
  obtain ⟨f, hfh, -, hfs⟩ := exists_equivariant (x₀ := x₀) h hcone k
  have e := hfh t ξ i
  rcases hv : f (mk t ξ i) with z | q
  · rw [hv] at e
    exact absurd (BoundaryCollapse.preimage_conePoints.subset (e ▸ hi :)) z.2
  · rw [hfs _ _ hv]
    obtain ⟨⟨⟨a, c⟩, ha⟩, rfl⟩ := ConnectedComponents.surjective_coe q
    induction c using Path.Homotopic.Quotient.ind with | mk γ => ?_
    exact ⟨⟨a, ha⟩, γ.symm, by rw [← stabilizer_cusp]; simp⟩

/-- The stabiliser of a vertex that is not over a cone point is trivial. -/
theorem stabilizer_mk_eq_bot {t : τ} {i : Fin 4}
    (hi : h (g.vertex t i) ∉ BoundaryCollapse.conePoints M)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    MulAction.stabilizer (FundamentalGroup M x₀) (mk t ξ i) = ⊥ := by
  obtain ⟨k, -⟩ := exists_collar_range_subset (M := M) isOpen_univ (subset_univ _)
  obtain ⟨f, hfh, hf, -⟩ := exists_equivariant (x₀ := x₀) h hcone k
  have e := hfh t ξ i
  rcases hv : f (mk t ξ i) with z | q
  · refine (Subgroup.eq_bot_iff_forall _).2 fun p hp => ?_
    have e := (hf p _).symm.trans (congrArg f hp)
    rw [hv] at e
    exact eq_one_of_smul_eq_cuspCover p z (Sum.inl.inj e)
  · rw [hv] at e
    exact absurd (Set.mem_of_eq_of_mem e.symm (k.isCollarSystem.cone_mem q)) hi

/-- **Every peripheral subgroup is the stabiliser of a vertex.** -/
theorem exists_stabilizer_eq (a : (𝓡∂ 3).boundary M) (γ : Path (a : M) x₀) :
    ∃ v : LiftedVertex g (g.complementMap h hcone) x₀,
      MulAction.stabilizer (FundamentalGroup M x₀) v =
        FundamentalGroup.peripheralSubgroupB ((𝓡∂ 3).boundary M) a γ := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨k, -⟩ := exists_collar_range_subset (M := M) isOpen_univ (subset_univ _)
  obtain ⟨f, hfh, hf, hfs⟩ := exists_equivariant (x₀ := x₀) h hcone k
  obtain ⟨_, ⟨⟨t, i⟩, rfl⟩, hti⟩ := hcone ⟨a.1, a.2, rfl⟩
  let ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)) :=
    .mk (PathConnectedSpace.somePath _ _)
  have e := (hfh t ξ i).trans hti
  rcases hv : f (mk t ξ i) with z | q
  · rw [hv] at e
    exact absurd (BoundaryCollapse.preimage_conePoints.subset ⟨a.1, a.2, e.symm⟩) z.2
  · rw [hv] at e
    let w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M) :=
      ⟨⟨a, .mk γ.symm⟩, a.2⟩
    obtain ⟨p, hp⟩ := exists_smul_cusp_eq (e.trans (cuspCone_mk w).symm)
    exact ⟨p • mk t ξ i, (hfs _ _ ((hf p _).trans
      ((congrArg _ hv).trans (congrArg Sum.inr hp)))).trans (stabilizer_cusp a γ)⟩

end LiftedVertex

end Ptolemy

end
