/-
Pointed curves on a glued surface with the coordinates pulled back along the collapse.
-/
import Canon.Lemmas.Bordism.GlueingHomeomorph
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Curves pulled back along a collapse

A complex structure on a glued surface in which the collapse is holomorphic near the points makes
a pointed curve, with the points and coordinates pulled back.  Every component holds a point when
each component of the unglued curve holds a further point, as a component of the glued surface
lies over whole components.

## Main definitions

* `FarTopology.ConformalBlocks.glueingPointIndex`: the index below a point of the glued surface.

## Main results

* `FarTopology.ConformalBlocks.mem_connectedComponent_of_collapse`: components over components.
* `FarTopology.ConformalBlocks.PointedCurve.exists_of_collapse`: the pointed curve.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The index of the point of `S` below a point of the glued surface. -/
def glueingPointIndex (G : S.Glueing p q g S') : PointIndex S' m → PointIndex S m :=
  Sum.map (fun y => ⟨G.collapse y, ((G.mem_points_iff _).1 y.2).2⟩) id

/-- The index below a point of the glued surface is that of neither of the glued points. -/
theorem PointedCurve.glueingPointIndex_ne (G : S.Glueing p q g S') (i : PointIndex S' m) :
    glueingPointIndex G i ≠ Sum.inl p ∧ glueingPointIndex G i ≠ Sum.inl q := by
  rcases i with y | k
  · have hy := G.bijOn_collapse.mapsTo ((G.mem_points_iff _).1 y.2).1
    exact ⟨fun e => hy (Or.inl (congrArg Subtype.val (Sum.inl_injective e))),
      fun e => hy (Or.inr (congrArg Subtype.val (Sum.inl_injective e)))⟩
  · exact ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩

/-- The seam is connected. -/
theorem isPreconnected_range_seam (G : S.Glueing p q g S') : IsPreconnected (range G.seam) := by
  obtain ⟨P, Q, A, B, Ψ, ε, -, -, -, -, -, -, -, -, hΨ, hΨ0, -, -⟩ := G.exists_polar
  have e : range G.seam = range fun θ : ℝ => Ψ (0, θ) := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun θ => ⟨_, (hΨ0 θ).symm⟩)
    rintro y ⟨u, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
    refine ⟨θ, (hΨ0 θ).trans (congrArg G.seam ?_)⟩
    rw [hθ]
    exact (Module.Ray.map A).apply_symm_apply u
  rw [e]
  exact isPreconnected_range (continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (g := Ψ) (f := fun θ => ((0 : ℝ), θ)) (hΨ θ).contMDiffAt.continuousAt
      (continuous_const.prodMk continuous_id).continuousAt)

/-- The collapse of a clopen set off the seam is clopen. -/
theorem isClopen_image_collapse (G : S.Glueing p q g S') {C : Set S'.surface.carrier}
    (hC : IsClopen C) (hd : Disjoint C (range G.seam)) : IsClopen (G.collapse '' C) := by
  have hoff : ∀ y ∈ C, y ∉ range G.seam := fun y hy => disjoint_left.1 hd hy
  refine ⟨(hC.1.isCompact.image_of_continuousOn fun y hy =>
    (G.contMDiffAt_collapse (hoff y hy)).continuousAt.continuousWithinAt).isClosed,
    isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact G.nhds_le_map_collapse (hoff y hy) (image_mem_map (hC.2.mem_nhds hy))

/-- **A component of the glued surface holds the points over whole components.** -/
theorem mem_connectedComponent_of_collapse (G : S.Glueing p q g S') {y z : S'.surface.carrier}
    (hz : z ∉ range G.seam) (h : G.collapse z ∈ connectedComponent (G.collapse y)) :
    z ∈ connectedComponent y := by
  have : LocallyConnectedSpace S'.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hC : IsClopen (connectedComponent y) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  by_cases hd : Disjoint (connectedComponent y) (range G.seam)
  · obtain ⟨w, hw, he⟩ := (isClopen_image_collapse G hC hd).connectedComponent_subset
      (mem_image_of_mem _ mem_connectedComponent) h
    exact G.bijOn_collapse.injOn (disjoint_left.1 hd hw) hz he ▸ hw
  · obtain ⟨w, hwC, hwS⟩ := not_disjoint_iff.1 hd
    have hS : range G.seam ⊆ connectedComponent y :=
      connectedComponent_eq hwC ▸ (isPreconnected_range_seam G).subset_connectedComponent hwS
    have hd' : Disjoint (connectedComponent y)ᶜ (range G.seam) :=
      disjoint_left.2 fun x hx hxS => hx (hS hxS)
    have hy : G.collapse y ∉ G.collapse '' (connectedComponent y)ᶜ := by
      rintro ⟨x, hx, he⟩
      by_cases hys : y ∈ range G.seam
      · exact disjoint_left.1 hd' hx
          ((G.mem_range_seam_iff x).2 (he.trans ((G.mem_range_seam_iff y).1 hys)))
      · exact hx (G.bijOn_collapse.injOn (disjoint_left.1 hd' hx) hys he ▸ mem_connectedComponent)
    exact not_not.1 fun hn =>
      (isClopen_image_collapse G hC.compl hd').compl.connectedComponent_subset hy h ⟨z, hn, rfl⟩

namespace PointedCurve

/-- **A pointed curve from a complex structure on the glued surface** in which the collapse is
holomorphic on an open set off the seam over the points: its points and coordinates are pulled
back. -/
theorem exists_of_collapse (G : S.Glueing p q g S') (c : PointedCurve S m)
    (J : ComplexStructure S'.surface) {O : Set S'.surface.carrier} (hO : IsOpen O)
    (hoff : O ⊆ (range G.seam)ᶜ)
    (hhol : ∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := J.Curve)
      (M' := c.complexStructure.Curve) G.collapse y)
    (hpts : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∃ y ∈ O, G.collapse y = c.point i)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x) :
    ∃ c' : PointedCurve S' m, c'.complexStructure = J ∧ ∀ i,
      c'.point i ∈ O ∧ G.collapse (c'.point i) = c.point (glueingPointIndex G i) ∧
      c'.coordDomain i = O ∩ G.collapse ⁻¹' c.coordDomain (glueingPointIndex G i) ∧
      ∀ y, c'.coord i y = c.coord (glueingPointIndex G i) (G.collapse y) := by
  have hidx : ∀ i : PointIndex S' m,
      glueingPointIndex G i ≠ Sum.inl p ∧ glueingPointIndex G i ≠ Sum.inl q := by
    rintro (y | k)
    · have hy := G.bijOn_collapse.mapsTo ((G.mem_points_iff _).1 y.2).1
      exact ⟨fun e => hy (Or.inl (congrArg Subtype.val (Sum.inl_injective e))),
        fun e => hy (Or.inr (congrArg Subtype.val (Sum.inl_injective e)))⟩
    · exact ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
  choose pt hptO hpt using fun i : PointIndex S' m => hpts _ (hidx i).1 (hidx i).2
  have hinl : ∀ y : S'.points, pt (Sum.inl y) = y := fun y =>
    G.bijOn_collapse.injOn (hoff (hptO _)) ((G.mem_points_iff _).1 y.2).1
      ((hpt _).trans (c.point_inl _))
  have hinj : Function.Injective pt := by
    intro i j hij
    have he := c.insertion.point_injective ((hpt i).symm.trans ((congrArg _ hij).trans (hpt j)))
    rcases i with y | k <;> rcases j with y' | k'
    · exact congrArg Sum.inl (Subtype.ext ((hinl y).symm.trans (hij.trans (hinl y'))))
    · exact absurd he Sum.inl_ne_inr
    · exact absurd he Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr_injective he)
  have hcont : ContinuousOn G.collapse O := fun y hy =>
    (G.contMDiffAt_collapse (hoff hy)).continuousAt.continuousWithinAt
  have hopen : IsOpenMap (O.domRestrict G.collapse) := IsOpenMap.of_nhds_le fun y => by
    have h := G.nhds_le_map_collapse (hoff y.2)
    rw [← map_nhds_subtype_coe_eq_nhds y.2 (hO.mem_nhds y.2), Filter.map_map] at h
    exact h
  let e : PointIndex S' m → OpenPartialHomeomorph J.Curve c.complexStructure.Curve := fun i =>
    have : Nonempty J.Curve := ⟨pt i⟩
    OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((G.bijOn_collapse.injOn.mono hoff).toPartialEquiv G.collapse O) hcont hopen hO
  let f : PointIndex S' m → OpenPartialHomeomorph J.Curve ℂ := fun i =>
    (e i).trans (c.insertion.coord (glueingPointIndex G i))
  have he : ∀ i, f i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω J.Curve := fun i => by
    have hA := (c.insertion.2 (glueingPointIndex G i)).1
    have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e i) (e i).source := fun y hy =>
      (hhol y hy).mdifferentiableWithinAt
    have hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e i).symm (e i).target :=
      RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn (e i).open_source (e i).open_target
        hd (e i).bijOn (e i).toPartialEquiv.invOn (e i).continuousOn_symm
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact ((contMDiffOn_of_mem_maximalAtlas hA).comp
        (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn (e i).open_source hd
          |>.mono inter_subset_left) fun y hy => hy.2)
    · exact ((StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn (e i).open_target
        hi).comp ((contMDiffOn_symm_of_mem_maximalAtlas hA).mono inter_subset_left)
          fun z hz => hz.2)
  let P : CFT.InsertionData J.Curve (PointIndex S' m) :=
    ⟨(⟨pt, hinj⟩, f), fun i => by
      refine ⟨he i, ⟨hptO i, ?_⟩, ?_⟩
      · show G.collapse (pt i) ∈ c.coordDomain _
        rw [hpt]
        exact (c.insertion.2 _).2.1
      · show c.coord _ (G.collapse (pt i)) = 0
        rw [hpt]
        exact (c.insertion.2 _).2.2⟩
  refine ⟨⟨J, P, hinl, fun y => ?_, fun y v hv hray => ?_⟩, rfl,
    fun i => ⟨hptO i, hpt i, rfl, fun z => rfl⟩⟩
  · obtain ⟨k, hk⟩ := hp (G.collapse y)
    exact ⟨Sum.inr k, mem_connectedComponent_of_collapse G (hoff (hptO (Sum.inr k)))
      (show G.collapse (pt (Sum.inr k)) ∈ _ from (hpt (Sum.inr k)).symm ▸ hk)⟩
  · let x : S.points := ⟨G.collapse y, ((G.mem_points_iff _).1 y.2).2⟩
    obtain ⟨D, hD, hDray⟩ := G.ray_eq y x rfl
    have hy : (y : S'.surface.carrier) ∉ range G.seam := ((G.mem_points_iff _).1 y.2).1
    have hx : (x : S.surface.carrier) ∈ c.coordDomain (Sum.inl x) := by
      rw [← c.point_inl x]
      exact (c.insertion.2 (Sum.inl x)).2.1
    have hx' : rayOfNeZero ℝ (D v) (D.map_ne_zero_iff.2 hv) = S.ray x := by
      rw [← hDray, ← hray]
      rfl
    have hr := c.coord_ray x (D v) (D.map_ne_zero_iff.2 hv) hx'
    have hd : mfderiv (M := S'.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (c.coord (Sum.inl x) ∘ G.collapse)
        y v = mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (c.coord (Sum.inl x)) x (D v) := by
      rw [hD]
      exact DFunLike.congr_fun (mfderiv_comp (y : S'.surface.carrier)
        (((c.contMDiffOn_coord _).contMDiffAt ((c.insertion.coord _).open_source.mem_nhds hx)
          ).mdifferentiableAt (by simp))
        ((G.contMDiffAt_collapse hy).mdifferentiableAt (by simp))) v
    exact hd.symm ▸ hr

end PointedCurve

end FarTopology.ConformalBlocks

end
