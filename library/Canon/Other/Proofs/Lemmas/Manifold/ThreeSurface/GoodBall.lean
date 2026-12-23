import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Mathlib.Analysis.Convex.Contractible

/-!
# Small balls in a 3-manifold with boundary

Every point has a path connected open neighbourhood in which paths with common ends are homotopic
and whose part in the boundary is path connected.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Inside every open set around a point of a 3-manifold with boundary is an open path connected
neighbourhood in which paths with common ends are homotopic and in which any two boundary points
are joined in the boundary. -/
theorem exists_goodBall_subset [IsManifold (𝓡∂ 3) ∞ M] {x : M} {U : Set M} (hU : IsOpen U)
    (hxU : x ∈ U) :
    ∃ B : Set M, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsPathConnected B ∧
      (∀ (a b : M) (η η' : Path a b), (∀ t, η t ∈ B) → (∀ t, η' t ∈ B) → η.Homotopic η') ∧
      ∀ a ∈ B ∩ (𝓡∂ 3).boundary M, ∀ b ∈ B ∩ (𝓡∂ 3).boundary M,
        JoinedIn (B ∩ (𝓡∂ 3).boundary M) a b := by
  set c := (chartAt (EuclideanHalfSpace 3) x).restrOpen U hU
  have hxc : x ∈ c.source := ⟨mem_chart_source _ x, hxU⟩
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 c.open_target
  have hxO : (c x).val ∈ O :=
    (Set.ext_iff.1 hOt (c x)).2 (c.map_source hxc)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hxO)
  -- the convex model of the neighbourhood
  set K : Set (EuclideanSpace ℝ (Fin 3)) := ball (c x).val r ∩ {p | 0 ≤ p 0} with hK
  have hKconv : Convex ℝ K :=
    (convex_ball _ _).inter (convex_halfSpace_ge (IsLinearMap.mk (by simp) (by simp)) 0)
  let j : K → M := fun p => c.symm ⟨p.1, p.2.2⟩
  have htgt : ∀ p : K, (⟨p.1, p.2.2⟩ : EuclideanHalfSpace 3) ∈ c.target := fun p =>
    (Set.ext_iff.1 hOt ⟨p.1, p.2.2⟩).1 (hball p.2.1)
  have hj : Continuous j :=
    c.continuousOn_symm.comp_continuous (continuous_subtype_val.subtype_mk _) htgt
  set B := range j with hB
  have hcoord : ∀ y ∈ B, y ∈ c.source ∧ (c y).val ∈ K ∧ ∀ h, j ⟨(c y).val, h⟩ = y := by
    rintro _ ⟨p, rfl⟩
    have h1 : (c (j p)).val = p.1 := congrArg Subtype.val (c.right_inv (htgt p))
    exact ⟨c.map_target (htgt p), h1 ▸ p.2, fun h => congrArg j (Subtype.ext h1)⟩
  have hBeq : B = c.source ∩ c ⁻¹' (Subtype.val ⁻¹' ball (c x).val r) := by
    ext y
    exact ⟨fun hy => ⟨(hcoord y hy).1, (hcoord y hy).2.1.1⟩, fun hy =>
      ⟨⟨(c y).val, hy.2, (c y).2⟩, c.left_inv hy.1⟩⟩
  have hBo : IsOpen B :=
    hBeq ▸ c.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)
  have hxB : x ∈ B := hBeq ▸ ⟨hxc, mem_ball_self hr⟩
  have hpc : IsPathConnected B := by
    have hne : K.Nonempty := ⟨_, (hcoord x hxB).2.1⟩
    have := isPathConnected_iff_pathConnectedSpace.1 (hKconv.isPathConnected hne)
    exact isPathConnected_range hj
  refine ⟨B, hBo, hxB, fun y hy => ((hcoord y hy).1).2, hpc, ?_, ?_⟩
  · intro a b η η' hη hη'
    have : ContractibleSpace K := hKconv.contractibleSpace ⟨_, (hcoord x hxB).2.1⟩
    let h : K ≃ₜ B :=
      { toFun := fun p => ⟨j p, mem_range_self p⟩
        invFun := fun y => ⟨(c y).val, (hcoord _ y.2).2.1⟩
        left_inv := fun p => Subtype.ext
          (congrArg Subtype.val (c.right_inv (htgt p)) :)
        right_inv := fun y => Subtype.ext ((hcoord _ y.2).2.2 _)
        continuous_toFun := hj.subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp (c.continuousOn.comp_continuous
          continuous_subtype_val fun y => (hcoord _ y.2).1)).subtype_mk _ }
    have hs : IsSimplyConnected B := h.toHomotopyEquiv.simplyConnectedSpace_iff.1 inferInstance
    exact hs.path_homotopic (range_subset_iff.2 hη) (range_subset_iff.2 hη')
  · rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rw [mem_boundary_iff_chart_zero c (hcoord a ha).1] at ha'
    rw [mem_boundary_iff_chart_zero c (hcoord b hb).1] at hb'
    set K₀ : Set (EuclideanSpace ℝ (Fin 3)) := K ∩ {p | p 0 = 0} with hK₀
    have hconv : Convex ℝ K₀ :=
      hKconv.inter (convex_hyperplane (IsLinearMap.mk (by simp) (by simp)) 0)
    obtain ⟨γ, hγ⟩ := (hconv.isPathConnected ⟨_, (hcoord a ha).2.1, ha'⟩).joinedIn _
      ⟨(hcoord a ha).2.1, ha'⟩ _ ⟨(hcoord b hb).2.1, hb'⟩
    refine ⟨{ toFun := fun t => j ⟨γ t, (hγ t).1⟩
              continuous_toFun := hj.comp (γ.continuous.subtype_mk _)
              source' := by simp only [γ.source]; exact (hcoord a ha).2.2 _
              target' := by simp only [γ.target]; exact (hcoord b hb).2.2 _ }, fun t => ?_⟩
    refine ⟨mem_range_self (f := j) ⟨γ t, (hγ t).1⟩, (mem_boundary_iff_chart_zero c
      (hcoord _ (mem_range_self (f := j) ⟨γ t, (hγ t).1⟩)).1).2 ?_⟩
    show (c (c.symm ⟨γ t, _⟩)).val 0 = 0
    rw [c.right_inv (htgt ⟨γ t, (hγ t).1⟩)]
    exact (hγ t).2

/-- A point of a 3-manifold with boundary has an open path connected neighbourhood in which paths
with common ends are homotopic and in which any two boundary points are joined in the boundary. -/
theorem exists_goodBall [IsManifold (𝓡∂ 3) ∞ M] (x : M) :
    ∃ B : Set M, IsOpen B ∧ x ∈ B ∧ IsPathConnected B ∧
      (∀ (a b : M) (η η' : Path a b), (∀ t, η t ∈ B) → (∀ t, η' t ∈ B) → η.Homotopic η') ∧
      ∀ a ∈ B ∩ (𝓡∂ 3).boundary M, ∀ b ∈ B ∩ (𝓡∂ 3).boundary M,
        JoinedIn (B ∩ (𝓡∂ 3).boundary M) a b := by
  obtain ⟨B, hBo, hxB, -, h⟩ := exists_goodBall_subset (x := x) isOpen_univ (mem_univ x)
  exact ⟨B, hBo, hxB, h⟩

end Canon
