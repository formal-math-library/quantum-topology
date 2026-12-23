/-
Surfaces in 3-manifolds: the setting of incompressibility.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Surface.BoundaryModels
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.BoundaryParallel

/-!
# Surfaces in 3-manifolds

`Manifold3.IsIncompressible S` carries its setting: the ambient space `M` is a topological
3-manifold, the subset `S` is a surface, every boundary point of `S` is a boundary point of `M`,
and `S` is closed in `M`.  This file names that setting, `Manifold3.IsSurfaceIn S`, and gives the
ways to establish it.

## Main statements

* `TopManifold.IsProperSubmanifold.isTopologicalManifold`: a proper `k`-dimensional submanifold
  of an `n`-manifold is a `k`-manifold.
* `TopManifold.IsTopologicalManifold.exists_notMem_boundary`: a nonempty manifold has a point
  that is not a boundary point.
* `Manifold3.IsSurfaceIn.of_isProperSubmanifold`: a proper 2-dimensional submanifold of a
  3-manifold is a surface in it.
* `Manifold3.IsSurfaceIn.of_homeomorph`, `Manifold3.IsSurfaceIn.of_torus`,
  `Manifold3.IsSurfaceIn.of_boundary_eq_empty`: surfaces given by a homeomorphism with a model.
* `Manifold3.IsSurfaceIn.image`, `Manifold3.isSurfaceIn_image_iff`: invariance under
  homeomorphisms of the ambient space.
* `Manifold3.not_isBoundaryParallel_of_subset_boundary`: a nonempty surface that lies in the
  boundary of the ambient space is not boundary-parallel.
-/

open Set Topology

namespace TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- A proper `k`-dimensional submanifold of an `n`-dimensional manifold is, with the subspace
topology, a `k`-dimensional manifold: the submanifold charts restrict to charts of it. -/
theorem IsProperSubmanifold.isTopologicalManifold {n k : ℕ} [NeZero n] [NeZero k] {S : Set M}
    (h : IsProperSubmanifold n k S) (hM : IsTopologicalManifold n M) :
    IsTopologicalManifold k S := by
  have := hM.secondCountableTopology
  have := hM.t2Space
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases h.2.2 x x.2 with hx | hx
  · exact Or.inl (hx.exists_chart_subtype h.1 x.2)
  · exact Or.inr ⟨inferInstance, hx.exists_chart_subtype h.1 x.2⟩

/-- A nonempty manifold has a point that is not a boundary point: next to a boundary point, a
chart into the half-space shows points off the bounding hyperplane. -/
theorem IsTopologicalManifold.exists_notMem_boundary {n : ℕ} [NeZero n] [Nonempty M]
    (_h : IsTopologicalManifold n M) : ∃ x : M, x ∉ TopManifold.boundary n M := by
  obtain ⟨x⟩ := ‹Nonempty M›
  by_cases hx : x ∈ TopManifold.boundary n M
  · obtain ⟨Φ, hΦ, h0⟩ := hx
    let c : ℝ → EuclideanHalfSpace n := fun t =>
      ⟨(Φ x).1 + |t| • EuclideanSpace.single 0 1, by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
          smul_eq_mul, mul_one, h0, zero_add]
        exact abs_nonneg t⟩
    have hc : Continuous c :=
      (continuous_const.add (continuous_abs.smul continuous_const)).subtype_mk _
    have hc0 : c 0 = Φ x := Subtype.ext (by simp [c])
    have hmem : c ⁻¹' Φ.target ∈ nhds (0 : ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by
        rw [hc0]
        exact Φ.open_target.mem_nhds (Φ.map_source hΦ))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have ht : c (ε / 2) ∈ Φ.target :=
      hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
                exact half_lt_self hε)
    refine ⟨Φ.symm (c (ε / 2)), fun hb => ?_⟩
    have h1 := (mem_boundary_iff_of_mem_source Φ (Φ.map_target ht)).1 hb
    rw [Φ.right_inv ht] at h1
    simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
      smul_eq_mul, mul_one, h0, zero_add, abs_of_pos (half_pos hε)] at h1
    linarith
  · exact ⟨x, hx⟩

end TopManifold

namespace Manifold3

open TopManifold

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}

/-- `S` is a surface in the 3-manifold `M` with `∂S ⊂ ∂M`: the space `M` is a topological
manifold of dimension 3, the set `S` with the subspace topology is a topological manifold of
dimension 2, every boundary point of `S` is a boundary point of `M`, and `S` is closed in `M`.
These are the first four clauses of `Manifold3.IsIncompressible`. -/
def IsSurfaceIn (S : Set M) : Prop :=
  IsTopologicalManifold 3 M ∧ IsTopologicalManifold 2 S ∧
    (∀ x : S, x ∈ boundary 2 S → (x : M) ∈ boundary 3 M) ∧ IsClosed S

/-- The ambient space of a surface is a 3-manifold. -/
theorem IsSurfaceIn.isTopologicalManifold (h : IsSurfaceIn S) : IsTopologicalManifold 3 M :=
  h.1

/-- A surface in a 3-manifold is a 2-manifold. -/
theorem IsSurfaceIn.isTopologicalManifold_coe (h : IsSurfaceIn S) : IsTopologicalManifold 2 S :=
  h.2.1

/-- A surface in a 3-manifold is a closed subset of it. -/
theorem IsSurfaceIn.isClosed (h : IsSurfaceIn S) : IsClosed S :=
  h.2.2.2

/-- A proper 2-dimensional submanifold of a 3-manifold is a surface in it whose boundary lies
in the boundary of the 3-manifold. -/
theorem IsSurfaceIn.of_isProperSubmanifold (hM : IsTopologicalManifold 3 M)
    (hS : IsProperSubmanifold 3 2 S) : IsSurfaceIn S :=
  ⟨hM, hS.isTopologicalManifold hM, fun x hx => (hS.mem_boundary_subtype_iff x).1 hx, hS.2.1⟩

/-- A closed subset of a 3-manifold that is homeomorphic to a surface `Y`, by a homeomorphism
under which the boundary points of `Y` come from boundary points of the 3-manifold, is a surface
in it. -/
theorem IsSurfaceIn.of_homeomorph {Y : Type*} [TopologicalSpace Y]
    (hM : IsTopologicalManifold 3 M) (hY : IsTopologicalManifold 2 Y) (e : S ≃ₜ Y)
    (hb : ∀ x : S, e x ∈ boundary 2 Y → (x : M) ∈ boundary 3 M) (hc : IsClosed S) :
    IsSurfaceIn S :=
  ⟨hM, hY.of_homeomorph e.symm, fun x hx => hb x (by
    rw [← preimage_boundary e] at hx
    exact hx), hc⟩

/-- A closed subset of a 3-manifold that is a surface without boundary is a surface in it. -/
theorem IsSurfaceIn.of_boundary_eq_empty (hM : IsTopologicalManifold 3 M)
    (hS : IsTopologicalManifold 2 S) (hb : boundary 2 S = ∅) (hc : IsClosed S) : IsSurfaceIn S :=
  ⟨hM, hS, fun x hx => by rw [hb] at hx; exact hx.elim, hc⟩

/-- A torus in a 3-manifold is a surface in it: it has no boundary, and it is compact, hence
closed. -/
theorem IsSurfaceIn.of_torus (hM : IsTopologicalManifold 3 M)
    (e : Nonempty (S ≃ₜ Circle × Circle)) : IsSurfaceIn S := by
  obtain ⟨e⟩ := e
  have := hM.t2Space
  have : CompactSpace S := e.symm.compactSpace
  refine IsSurfaceIn.of_homeomorph hM isTopologicalManifold_torus e (fun x hx => ?_)
    (isCompact_iff_compactSpace.2 inferInstance).isClosed
  rw [boundary_torus] at hx
  exact hx.elim

/-- The image of a surface in a 3-manifold under a homeomorphism of the ambient spaces is a
surface in the image 3-manifold. -/
theorem IsSurfaceIn.image (e : M ≃ₜ N) (h : IsSurfaceIn S) : IsSurfaceIn (e '' S) := by
  obtain ⟨hM, hS, hb, hc⟩ := h
  refine ⟨hM.of_homeomorph e, hS.of_homeomorph (e.image S), fun y hy => ?_,
    (e.isClosed_image).2 hc⟩
  have hx : (e.image S).symm y ∈ boundary 2 S := by
    rw [← preimage_boundary (e.image S)]
    change e.image S ((e.image S).symm y) ∈ boundary 2 (e '' S)
    rw [Homeomorph.apply_symm_apply]
    exact hy
  have hM' : e ((e.image S).symm y : M) ∈ boundary 3 N := by
    rw [← image_boundary e]
    exact ⟨_, hb _ hx, rfl⟩
  have hy' : e ((e.image S).symm y : M) = (y : N) :=
    congrArg Subtype.val ((e.image S).apply_symm_apply y)
  rwa [hy'] at hM'

/-- Being a surface in a 3-manifold is invariant under homeomorphisms of the ambient space. -/
theorem isSurfaceIn_image_iff (e : M ≃ₜ N) : IsSurfaceIn (e '' S) ↔ IsSurfaceIn S := by
  refine ⟨fun h => ?_, IsSurfaceIn.image e⟩
  have h' := h.image e.symm
  rwa [← image_comp, e.symm_comp_self, image_id] at h'

/-- A nonempty surface that lies in the boundary of the ambient space is not boundary-parallel:
the product region over it would lie in the boundary, whose points have neighbourhoods in the
boundary that are homeomorphic to open subsets of the plane, and an open subset of 3-space does
not embed in the plane. -/
theorem not_isBoundaryParallel_of_subset_boundary (hS : IsTopologicalManifold 2 S)
    (hne : S.Nonempty) (hsub : S ⊆ boundary 3 M) : ¬ IsBoundaryParallel S := by
  rintro ⟨h, hemb, -, -, hside⟩
  have : Nonempty S := hne.to_subtype
  obtain ⟨x, hx⟩ := hS.exists_notMem_boundary
  obtain ⟨ψ, hψ⟩ := not_not.1 (mt (hS.mem_boundary_iff x).2 hx)
  -- the product region over the chart domain, as a map into the boundary
  let F : EuclideanSpace ℝ (Fin 2) × ℝ → boundary (2 + 1) M := fun p =>
    ⟨h (ψ.symm p.1, Set.projIcc (0 : ℝ) 1 zero_le_one p.2), hside _ (hsub (ψ.symm p.1).2) _⟩
  let W : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := ψ.target ×ˢ Ioo (0 : ℝ) 1
  have hW : IsOpen W := ψ.open_target.prod isOpen_Ioo
  have hF : ContinuousOn F W := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (hemb.continuous.comp_continuousOn ?_)
    exact (ψ.continuousOn_symm.comp continuousOn_fst fun p hp => hp.1).prodMk
      (continuous_projIcc.comp continuous_snd).continuousOn
  have hFinj : InjOn F W := by
    intro p hp q hq hpq
    have h1 := hemb.injective (congrArg Subtype.val hpq)
    have h2 : ψ.symm p.1 = ψ.symm q.1 := congrArg Prod.fst h1
    have h3 : (Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ) =
        Set.projIcc (0 : ℝ) 1 zero_le_one q.2 := congrArg Subtype.val (congrArg Prod.snd h1)
    rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp.2),
      Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hq.2)] at h3
    exact Prod.ext (ψ.symm.injOn hp.1 hq.1 h2) h3
  have hp₀ : ((ψ x, 1 / 2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ W :=
    ⟨ψ.map_source hψ, by norm_num, by norm_num⟩
  obtain ⟨Ψ, hΨ⟩ := exists_chart_boundary (F (ψ x, 1 / 2))
  have hU : IsOpen (W ∩ F ⁻¹' Ψ.source) := hF.isOpen_inter_preimage hW Ψ.open_source
  have hle := Brouwer.finrank_le_of_continuousOn_injOn hU ⟨_, hp₀, hΨ⟩
    (f := fun p => Ψ (F p))
    (Ψ.continuousOn.comp (hF.mono inter_subset_left) fun p hp => hp.2)
    (fun p hp q hq hpq => hFinj hp.1 hq.1 (Ψ.injOn hp.2 hq.2 hpq))
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at hle
  omega

end Manifold3
