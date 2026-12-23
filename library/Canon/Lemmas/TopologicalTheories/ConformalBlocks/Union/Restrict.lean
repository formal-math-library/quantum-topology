/-
The restriction of a pointed curve to a part of the surface.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Piece
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Pieces

/-!
# Restricting pointed curves to parts of surfaces

A complex structure of a marked surface restricts to its open and closed parts, and a pointed
curve restricts to a pointed curve on the part, with those further points that lie in it.

## Main definitions and results

* `FarTopology.ConformalBlocks.IsPiece.restrictStructure`: the restricted complex structure.
* `FarTopology.ConformalBlocks.IsPiece.restrictCurve`: the restricted pointed curve, with
  `IsPiece.map_point`.
-/

open Set Filter Function Topology BordismB CFT
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.IsPiece

variable {A W : MarkedSurface} {ι : A.surface.carrier → W.surface.carrier}
  {e : A.points → W.points}

/-- The complex structure of a part: the charts of the surface read through the inclusion. -/
def restrictStructure (h : IsPiece ι e) (C : ComplexStructure W.surface) :
    ComplexStructure A.surface :=
  letI := C.chartedSpace
  haveI := C.isRiemannSurface
  letI cs := h.isOpenEmbedding.isLocalHomeomorph.pullbackChartedSpace (H := ℂ)
  haveI hm : IsManifold 𝓘(ℂ) ω A.surface.carrier :=
    h.isOpenEmbedding.isLocalHomeomorph.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  { chartedSpace := cs
    isRiemannSurface := { toIsManifold := hm, toT2Space := inferInstance }
    contMDiffOn_chart := by
      rintro _ ⟨φ, c, hφ, hc, rfl⟩
      refine ((C.contMDiffOn_chart c hc).comp h.contMDiff.contMDiffOn fun x hx => ?_).congr
        fun x hx => ?_
      · show ι x ∈ c.source
        rw [congrFun hφ x]
        exact hx.2
      · show c (φ x) = c (ι x)
        rw [congrFun hφ x]
    preservesAt_chart := by
      rintro _ ⟨φ, c, hφ, hc, rfl⟩ x hx
      refine ((h.preservesAt_comp c x).2 (C.preservesAt_chart c hc (ι x) ?_)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      · rw [congrFun hφ x]
        exact hx.2
      · show c (ι y) = c (φ y)
        rw [congrFun hφ y] }

/-- The inclusion of a part is holomorphic. -/
theorem mdifferentiable (h : IsPiece ι e) (C : ComplexStructure W.surface) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := (h.restrictStructure C).Curve) (M' := C.Curve) ι := fun x =>
  letI := C.chartedSpace
  haveI := C.isRiemannSurface
  letI := (h.restrictStructure C).chartedSpace
  ((h.isOpenEmbedding.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω
    (X := W.surface.carrier)).contMDiff x).mdifferentiableAt (by simp)

/-- The restriction of a holomorphic function is holomorphic. -/
theorem isHolomorphicOn_comp (h : IsPiece ι e) {C : ComplexStructure W.surface}
    {f : W.surface.carrier → ℂ} {U : Set W.surface.carrier} (hf : C.IsHolomorphicOn f U) :
    (h.restrictStructure C).IsHolomorphicOn (f ∘ ι) (ι ⁻¹' U) := fun y hy =>
  MDifferentiableAt.comp (M := (h.restrictStructure C).Curve) (M' := C.Curve) y (hf _ hy)
    (h.mdifferentiable C y)

/-- A coordinate of the surface read through the inclusion is a coordinate of the part. -/
theorem trans_mem_maximalAtlas (h : IsPiece ι e) (C : ComplexStructure W.surface)
    [Nonempty A.surface.carrier] {ξ : OpenPartialHomeomorph C.Curve ℂ}
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve) :
    ((h.isOpenEmbedding.toOpenPartialHomeomorph ι).trans ξ :
        OpenPartialHomeomorph (h.restrictStructure C).Curve ℂ) ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (h.restrictStructure C).Curve := by
  have : Nonempty (h.restrictStructure C).Curve := inferInstanceAs (Nonempty A.surface.carrier)
  set φ : OpenPartialHomeomorph (h.restrictStructure C).Curve ℂ :=
    (h.isOpenEmbedding.toOpenPartialHomeomorph ι).trans ξ
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn φ.open_source ?_)
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn φ.open_target ?_)
  · exact ((contMDiffOn_of_mem_maximalAtlas hξ).mdifferentiableOn (by simp)).comp
      (h.mdifferentiable C).mdifferentiableOn fun x hx => hx.2
  · have hs : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ξ.symm φ.target :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hξ).mdifferentiableOn (by simp)).mono fun z hz =>
        hz.1
    refine ((StableMappingClass.Moduli.mdifferentiableOn_invFun (h.mdifferentiable C)
      h.isOpenEmbedding).comp hs fun z hz => ?_).congr fun z hz => ?_
    · obtain ⟨a, -, ha⟩ := hz.2
      exact ⟨a, ha⟩
    · obtain ⟨a, -, (ha : ι a = ξ.symm z)⟩ := hz.2
      show (h.isOpenEmbedding.toOpenPartialHomeomorph ι).symm (ξ.symm z) =
        Function.invFun ι (ξ.symm z)
      rw [← ha, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ h.isOpenEmbedding]
      exact (leftInverse_invFun h.isOpenEmbedding.injective a).symm

/-- The connected components of points of a part lie in it. -/
theorem connectedComponent_subset_range (h : IsPiece ι e) (x : A.surface.carrier) :
    connectedComponent (ι x) ⊆ range ι :=
  IsClopen.connectedComponent_subset ⟨h.isClosed_range, h.isOpenEmbedding.isOpen_range⟩
    (mem_range_self x)

variable {n k : ℕ} {c : PointedCurve W n} {j : Fin k ↪ Fin n}

/-- The point of the part over a point of the curve, for the further points which lie in it. -/
def restrictPoint (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j) :
    PointIndex A k → A.surface.carrier
  | .inl a => a
  | .inr l => ((hj (j l)).2 (mem_range_self l)).choose

/-- A point of the part lies over the point of the curve. -/
theorem map_restrictPoint (h : IsPiece ι e)
    (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j) (i : PointIndex A k) :
    ι (restrictPoint hj i) = c.point (i.map e j) := by
  rcases i with a | l
  · exact (h.coe_point a).symm.trans (c.point_inl (e a)).symm
  · exact ((hj (j l)).2 (mem_range_self l)).choose_spec

/-- The marked points of a part go to different marked points. -/
theorem injective_points (h : IsPiece ι e) : Injective e := fun a b hab =>
  Subtype.ext (h.isOpenEmbedding.injective
    ((h.coe_point a).symm.trans ((congrArg Subtype.val hab).trans (h.coe_point b))))

/-- **The restriction of a pointed curve to a part** of the surface, with the further points
that lie in it, listed by `j`. -/
def restrictCurve (h : IsPiece ι e) (c : PointedCurve W n) (j : Fin k ↪ Fin n)
    (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j) : PointedCurve A k where
  complexStructure := h.restrictStructure c.complexStructure
  insertion :=
    ⟨(⟨restrictPoint hj, fun a b hab => by
        have hmap : a.map e j = b.map e j := c.insertion.point_injective
          ((h.map_restrictPoint hj a).symm.trans
            ((congrArg ι hab).trans (h.map_restrictPoint hj b)))
        exact (h.injective_points.sumMap j.injective) hmap⟩,
      fun i => haveI : Nonempty A.surface.carrier := ⟨restrictPoint hj i⟩
        (h.isOpenEmbedding.toOpenPartialHomeomorph ι).trans (c.insertion.coord (i.map e j))),
    fun i => by
      have : Nonempty A.surface.carrier := ⟨restrictPoint hj i⟩
      refine ⟨h.trans_mem_maximalAtlas c.complexStructure (c.insertion.2 _).1, ⟨trivial, ?_⟩, ?_⟩
      · show ι (restrictPoint hj i) ∈ (c.insertion.coord (i.map e j)).source
        rw [h.map_restrictPoint hj i]
        exact (c.insertion.2 _).2.1
      · show c.insertion.coord (i.map e j) (ι (restrictPoint hj i)) = 0
        rw [h.map_restrictPoint hj i]
        exact (c.insertion.2 _).2.2⟩
  point_inl _ := rfl
  exists_point_mem x := by
    obtain ⟨i, hi⟩ := c.exists_point_mem (ι x)
    have hsub := h.connectedComponent_subset_range x
    have hpre : IsPreconnected (ι ⁻¹' connectedComponent (ι x)) := by
      rw [← h.isOpenEmbedding.isEmbedding.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset hsub]
      exact isPreconnected_connectedComponent
    have hcomp : ι ⁻¹' connectedComponent (ι x) ⊆ connectedComponent x :=
      hpre.subset_connectedComponent mem_connectedComponent
    obtain ⟨i', hi'⟩ : ∃ i' : PointIndex A k, i'.map e j = i := by
      rcases i with p | l
      · obtain ⟨a, rfl⟩ := h.exists_point p (hsub ((c.point_inl p) ▸ hi))
        exact ⟨.inl a, rfl⟩
      · obtain ⟨l', rfl⟩ := (hj l).1 (hsub hi)
        exact ⟨.inr l', rfl⟩
    refine ⟨i', hcomp ?_⟩
    change ι (restrictPoint hj i') ∈ connectedComponent (ι x)
    rw [h.map_restrictPoint hj i', hi']
    exact hi
  coord_ray a v hv hray := by
    have hw : rayOfNeZero ℝ v hv =
        (W.ray (e a) : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) := hray.trans (h.ray_eq a).symm
    have hd := h.mfderiv_comp (c.insertion.coord (Sum.inl (e a))) a
    rw [← h.coe_point a] at hd
    exact hd ▸ c.coord_ray (e a) v hv hw

variable (h : IsPiece ι e) (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j)

/-- The points of a restricted curve lie over those of the curve. -/
theorem map_point (i : PointIndex A k) :
    ι ((h.restrictCurve c j hj).point i) = c.point (i.map e j) :=
  h.map_restrictPoint hj i

/-- A point is in the domain of a restricted coordinate when its image is in that of the
coordinate. -/
theorem mem_coordDomain_restrictCurve {i : PointIndex A k} {x : A.surface.carrier} :
    x ∈ (h.restrictCurve c j hj).coordDomain i ↔ ι x ∈ c.coordDomain (i.map e j) :=
  ⟨fun hx => hx.2, fun hx => ⟨trivial, hx⟩⟩

/-- The inverse of a restricted coordinate is that of the coordinate, near zero. -/
theorem eventually_map_coordInv (i : PointIndex A k) :
    ∀ᶠ s in 𝓝 (0 : ℂ),
      ι ((h.restrictCurve c j hj).coordInv i s) = c.coordInv (i.map e j) s := by
  set ξ := (h.restrictCurve c j hj).insertion.coord i
  obtain ⟨-, hsrc, h0⟩ := (h.restrictCurve c j hj).insertion.2 i
  filter_upwards [ξ.open_target.mem_nhds (h0 ▸ ξ.map_source hsrc)] with s hs
  have hξ : ξ (ξ.symm s) = s := ξ.right_inv hs
  have hmem : ι (ξ.symm s) ∈ (c.insertion.coord (i.map e j)).source := (ξ.map_target hs).2
  exact ((c.insertion.coord (i.map e j)).left_inv hmem).symm.trans
    (congrArg (c.insertion.coord (i.map e j)).symm hξ)

include h hj in
/-- Every marked or further point of the curve in the part comes from the restricted curve. -/
theorem exists_map_eq (i : PointIndex W n) (hi : c.point i ∈ range ι) :
    ∃ i' : PointIndex A k, i'.map e j = i := by
  rcases i with p | l
  · obtain ⟨a, rfl⟩ := h.exists_point p (by rwa [← c.point_inl p])
    exact ⟨.inl a, rfl⟩
  · obtain ⟨l', rfl⟩ := (hj l).1 hi
    exact ⟨.inr l', rfl⟩

end FarTopology.ConformalBlocks.IsPiece

end
