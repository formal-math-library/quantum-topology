/-
Plumbed curves whose coordinates are lifted with their whole domains.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRecoordinate
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Collapsed

/-!
# Lifted coordinates

If the coordinates of a curve `k` away from the two points of a glueing lie away from those at the
two points, a curve plumbed from `k` has, up to restriction of coordinates, these coordinates with
their whole domains.  It is then ready to be plumbed again with the radii of `k`.

## Main definitions

* `BordismB.MarkedSurface.Glueing.collapsePartial`: the collapse off the seam.
* `FarTopology.ConformalBlocks.PointedCurve.IsLiftAt`: a lifted coordinate.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsPlumbed.exists_lift`: the lifted curve.
-/

noncomputable section

open BordismB CFT Set Filter Metric
open scoped Manifold ContDiff Topology

namespace BordismB.MarkedSurface.Glueing

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The collapse, as a homeomorphism from the complement of the seam onto the complement of the
two points. -/
def collapsePartial (G : S.Glueing p q c S') :
    OpenPartialHomeomorph S'.surface.carrier S.surface.carrier :=
  haveI : Nonempty S'.surface.carrier := ⟨G.seam (S.ray p)⟩
  OpenPartialHomeomorph.ofContinuousOpenRestrict (G.bijOn_collapse.toPartialEquiv _ _ _)
    G.contMDiffOn_collapse.continuousOn
    (IsOpenMap.of_nhds_le fun y => by
      have hy : (y : S'.surface.carrier) ∉ Set.range G.seam := y.2
      refine (G.nhds_le_map_collapse hy).trans (le_of_eq ?_)
      rw [← map_nhds_subtype_val y |>.trans (G.isClosed_range_seam.isOpen_compl.nhdsWithin_eq hy),
        Filter.map_map]
      rfl)
    G.isClosed_range_seam.isOpen_compl

end BordismB.MarkedSurface.Glueing

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S₁ : MarkedSurface} {m : ℕ} {p q a b : S.points} {a₁ b₁ : S₁.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The coordinate of `k₁` at `y` is that of `k` at `x` lifted by the collapse, with its whole
domain. -/
def IsLiftAt (G : S.Glueing p q c S₁) (k : PointedCurve S m) (k₁ : PointedCurve S₁ m)
    (y : S₁.points) (x : S.points) : Prop :=
  k₁.coordDomain (Sum.inl y) = (range G.seam)ᶜ ∩ G.collapse ⁻¹' k.coordDomain (Sum.inl x) ∧
    EqOn (k₁.coord (Sum.inl y)) (k.coord (Sum.inl x) ∘ G.collapse) (k₁.coordDomain (Sum.inl y)) ∧
    (k₁.insertion.coord (Sum.inl y)).target = (k.insertion.coord (Sum.inl x)).target

/-- A point of a pointed curve is in the domain of its coordinate. -/
theorem mem_coordDomain_self (k : PointedCurve S m) (x : S.points) :
    (x : S.surface.carrier) ∈ k.coordDomain (Sum.inl x) :=
  k.point_inl x ▸ (k.insertion.2 (Sum.inl x)).2.1

/-- A coordinate at a point away from the discs of a plumbing, read through the collapse, is
holomorphic. -/
theorem IsPlumbed.isHolomorphicOn_lift {G : S.Glueing p q c S₁} {k : PointedCurve S m} {s : ℝ}
    {k₁ : PointedCurve S₁ m} (h : IsPlumbed G k s k₁) {i : PointIndex S m}
    (hp : Disjoint (k.coordDomain i) (k.coordDomain (Sum.inl p)))
    (hq : Disjoint (k.coordDomain i) (k.coordDomain (Sum.inl q))) :
    k₁.complexStructure.IsHolomorphicOn (k.coord i ∘ G.collapse)
      (G.collapse ⁻¹' k.coordDomain i) := by
  obtain ⟨-, δ, ρ, w, -, -, hol, -⟩ := h
  intro y hy
  have hout : G.collapse y ∉ k.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
      k.coordPreimage (Sum.inl q) (closedBall 0 ρ) := by
    rintro (h' | h')
    · exact hp.notMem_of_mem_left hy h'.1
    · exact hq.notMem_of_mem_left hy h'.1
  exact (((contMDiffOn_of_mem_maximalAtlas (k.insertion.2 i).1).contMDiffAt
    ((k.insertion.coord i).open_source.mem_nhds hy)).mdifferentiableAt (by simp)).comp
      (M := k₁.complexStructure.Curve) (I' := 𝓘(ℂ)) (M' := k.complexStructure.Curve) y
      (hol y hout)

/-- The target of a lifted coordinate is the target. -/
theorem target_lift (G : S.Glueing p q c S₁) {k : PointedCurve S m} {i : PointIndex S m}
    (hp : Disjoint (k.coordDomain i) (k.coordDomain (Sum.inl p)))
    (hq : Disjoint (k.coordDomain i) (k.coordDomain (Sum.inl q))) :
    (G.collapsePartial.trans (k.insertion.coord i)).target = (k.insertion.coord i).target := by
  refine inter_eq_left.2 fun z hz => ?_
  have h : k.coordInv i z ∈ k.coordDomain i := (k.insertion.coord i).map_target hz
  show k.coordInv i z ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _)
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨fun e => hp.notMem_of_mem_left h (e ▸ k.mem_coordDomain_self p),
    fun e => hq.notMem_of_mem_left h (e ▸ k.mem_coordDomain_self q)⟩

/-- **The lifted curve**: if the coordinates of `k` away from the pair have domains away from
those at the pair, a curve plumbed from `k` has an extension, plumbed from `k` as well, whose
coordinates are all lifted with their whole domains.  Its complex structure is the same. -/
theorem IsPlumbed.exists_lift {G : S.Glueing p q c S₁} {k : PointedCurve S m} {s : ℝ}
    {k₁ : PointedCurve S₁ m} (h : IsPlumbed G k s k₁)
    (hd : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q →
      Disjoint (k.coordDomain i) (k.coordDomain (Sum.inl p)) ∧
        Disjoint (k.coordDomain i) (k.coordDomain (Sum.inl q))) :
    ∃ k₁' : PointedCurve S₁ m, IsExtension (Function.Embedding.refl _) k₁ k₁' ∧
      k₁'.complexStructure = k₁.complexStructure ∧ IsPlumbed G k s k₁' ∧
      (∀ i, k₁'.coordDomain i =
          (range G.seam)ᶜ ∩ G.collapse ⁻¹' k.coordDomain (glueingPointIndex G i) ∧
        EqOn (k₁'.coord i) (k.coord (glueingPointIndex G i) ∘ G.collapse) (k₁'.coordDomain i) ∧
        (k₁'.insertion.coord i).target = (k.insertion.coord (glueingPointIndex G i)).target) ∧
      ∀ (y : S₁.points) (x : S.points), G.collapse y = x → IsLiftAt G k k₁' y x := by
  let e : PointIndex S₁ m → OpenPartialHomeomorph S₁.surface.carrier ℂ := fun i =>
    G.collapsePartial.trans (k.insertion.coord (glueingPointIndex G i))
  obtain ⟨hs, δ, ρ, w, hρ, hrad, hol, hband, hP, hQ, hslit, hseam, hpts, hfur⟩ := id h
  have hoff : ∀ i, k₁.point i ∉ range G.seam ∧
      G.collapse (k₁.point i) = k.point (glueingPointIndex G i) ∧
      k₁.coord i =ᶠ[𝓝 (k₁.point i)] k.coord (glueingPointIndex G i) ∘ G.collapse := by
    rintro (y | j)
    · rw [show k₁.point (Sum.inl y) = y from k₁.point_inl y]
      exact ⟨((G.mem_points_iff _).1 y.2).1,
        (k.point_inl ⟨G.collapse y, ((G.mem_points_iff _).1 y.2).2⟩).symm, hpts y _ rfl⟩
    · exact hfur j
  obtain ⟨k', hC, hpoint, hcoord, hdom, htgt⟩ := k₁.exists_recoordinate k₁.complexStructure e
    (fun i => ⟨(hoff i).1, show G.collapse (k₁.point i) ∈ k.coordDomain _ from
      (hoff i).2.1 ▸ (k.insertion.2 _).2.1⟩)
    (fun i => (hoff i).2.2.symm)
    (fun i y hy => h.isHolomorphicOn_lift (hd _ (glueingPointIndex_ne G i).1
      (glueingPointIndex_ne G i).2).1 (hd _ (glueingPointIndex_ne G i).1
      (glueingPointIndex_ne G i).2).2 y hy.2)
  have hev : ∀ i, k'.coord i =ᶠ[𝓝 (k₁.point i)] k₁.coord i := fun i => by
    rw [hcoord]
    exact (hoff i).2.2.symm
  have hlift : ∀ i, k'.coordDomain i =
        (range G.seam)ᶜ ∩ G.collapse ⁻¹' k.coordDomain (glueingPointIndex G i) ∧
      EqOn (k'.coord i) (k.coord (glueingPointIndex G i) ∘ G.collapse) (k'.coordDomain i) ∧
      (k'.insertion.coord i).target = (k.insertion.coord (glueingPointIndex G i)).target :=
    fun i => ⟨by rw [hdom]; rfl, fun y _ => by rw [hcoord]; rfl, by
      rw [htgt]
      exact target_lift G (hd _ (glueingPointIndex_ne G i).1 (glueingPointIndex_ne G i).2).1
        (hd _ (glueingPointIndex_ne G i).1 (glueingPointIndex_ne G i).2).2⟩
  refine ⟨k', ⟨by rw [hC]; exact mdifferentiable_id, fun i => ?_⟩, hC,
    ⟨hs, δ, ρ, w, hρ, hrad, by rw [hC]; exact hol, by rw [hC]; exact hband, hP, hQ, hslit, hseam,
      fun y x hx => ?_, fun j => ?_⟩, hlift, fun y x hx => ?_⟩
  · cases i <;> exact ⟨hpoint _, hev _⟩
  · refine Filter.EventuallyEq.trans ?_ (hpts y x hx)
    have h' := hev (Sum.inl y)
    rwa [show k₁.point (Sum.inl y) = y from k₁.point_inl y] at h'
  · rw [hpoint]
    exact ⟨(hfur j).1, (hfur j).2.1, (hev (Sum.inr j)).trans (hfur j).2.2⟩
  · obtain rfl : (⟨G.collapse y, ((G.mem_points_iff _).1 y.2).2⟩ : S.points) = x := Subtype.ext hx
    exact hlift (Sum.inl y)

end FarTopology.ConformalBlocks.PointedCurve

end
