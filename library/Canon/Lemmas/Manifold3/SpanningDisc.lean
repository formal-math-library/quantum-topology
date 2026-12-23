/-
The spanning disc of the solid torus: incompressible, boundary-incompressible, not
boundary-parallel, and an essential disc.
-/
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.EssentialDisc
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.BicollarSlice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The spanning disc of the solid torus

The solid torus is `D² × S¹ = Metric.closedBall (0 : ℂ) 1 × Circle`; it is the exterior of the
unknot.  Its boundary torus is `SolidTorus.boundary = {(z, w) | ‖z‖ = 1}` and its spanning
(meridian) disc is `SolidTorus.spanningDisc = {(z, w) | w = 1}`.

## Main statements

* `SolidTorus.isLoopContractible_spanningDisc`, `SolidTorus.isPi1Injective_spanningDisc`,
  `SolidTorus.isBoundaryIncompressibleRel_spanningDisc`: the spanning disc is incompressible,
  π₁-injective and boundary-incompressible.
* `SolidTorus.not_isBoundaryParallelRel_spanningDisc`,
  `SolidTorus.not_isIsotopicIntoBoundary_spanningDisc`: it cannot be pushed into the boundary
  torus, by a product region or by an isotopy, because its boundary circle, the meridian, is not
  null-homotopic there.
* `SolidTorus.isProperDisc_spanningDisc`, `SolidTorus.isEssentialDisc_spanningDisc`: it is a
  properly embedded, essential disc of the solid torus (`SolidTorus.isProperDiscRel_spanningDisc`,
  `SolidTorus.isEssentialDiscRel_spanningDisc` for the pair (solid torus, boundary torus)).
* `SolidTorus.isBicollared_spanningDisc`, `SolidTorus.isTwoSidedRel_spanningDisc`: it is two-sided:
  it has a bicollar, which is a neighbourhood of the disc and meets the boundary torus in the
  bicollar of the boundary circle.
* `SolidTorus.not_isLoopContractible_boundary`: the boundary torus is compressible.
* `SolidTorus.isBoundaryParallelRel_torus_half`: the torus of radius `1 / 2` is boundary-parallel.
-/

open Topology unitInterval

namespace Manifold3

namespace SolidTorus

/-- The boundary torus `∂D² × S¹` of the solid torus `D² × S¹`. -/
def boundary : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | ‖(p.1 : ℂ)‖ = 1}

/-- The spanning (meridian) disc `D² × {1}` of the solid torus `D² × S¹`. -/
def spanningDisc : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | p.2 = 1}

/-- The parametrisation `z ↦ (z, 1)` of the spanning disc. -/
noncomputable def discMap : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1 × Circle) where
  toFun z := (z, 1)
  continuous_toFun := by fun_prop

theorem discMap_apply (z : Metric.closedBall (0 : ℂ) 1) : discMap z = (z, 1) := rfl

theorem injective_discMap : Function.Injective discMap := fun _ _ h =>
  congrArg Prod.fst h

/-- The parametrisation of the spanning disc is a topological embedding. -/
theorem isEmbedding_discMap : IsEmbedding discMap :=
  (discMap.continuous.isClosedEmbedding injective_discMap).isEmbedding

theorem range_discMap : Set.range discMap = spanningDisc := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl (Eq.symm hp)⟩

theorem discMap_preimage_boundary :
    discMap ⁻¹' boundary = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := rfl

/-- The spanning disc is homeomorphic to the closed unit disc. -/
noncomputable def spanningDiscHomeomorph : spanningDisc ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun p := p.1.1
  invFun z := ⟨(z, 1), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Eq.symm p.2))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The spanning disc is two-sided: it has the bicollar `((z, 1), t) ↦ (z, exp t)`. -/
theorem isBicollared_spanningDisc :
    Topology.IsBicollared
      (Subtype.val : spanningDisc → Metric.closedBall (0 : ℂ) 1 × Circle) :=
  Topology.isBicollared_slice_circle (Metric.closedBall (0 : ℂ) 1) 1

/-- The spanning disc is two-sided in the solid torus, compatibly with the boundary torus. -/
theorem isTwoSidedRel_spanningDisc : IsTwoSidedRel boundary spanningDisc :=
  isTwoSidedRel_slice_circle (Metric.closedBall (0 : ℂ) 1) {z | ‖(z : ℂ)‖ = 1} 1

/-- The spanning disc is compact. -/
theorem isCompact_spanningDisc : IsCompact spanningDisc :=
  (isClosed_eq continuous_snd continuous_const).isCompact

/-- The spanning disc is contractible. -/
theorem contractibleSpace_spanningDisc : ContractibleSpace spanningDisc :=
  have := Circle.contractibleSpace_closedBall
  spanningDiscHomeomorph.contractibleSpace

/-- The boundary loop of every compressing disc of the spanning disc of the solid torus is
null-homotopic in it (as in every disc). -/
theorem isLoopContractible_spanningDisc : IsLoopContractible spanningDisc :=
  have := contractibleSpace_spanningDisc
  isLoopContractible_of_contractibleSpace

/-- The spanning disc of the solid torus satisfies the loop condition: every simple closed curve
of a disc bounds a disc in it. -/
theorem isLoopIncompressible_spanningDisc : IsLoopIncompressible spanningDisc :=
  isLoopContractible_spanningDisc.isLoopIncompressible_of_disc ⟨spanningDiscHomeomorph⟩

/-- The spanning disc of the solid torus is π₁-injective. -/
theorem isPi1Injective_spanningDisc : IsPi1Injective spanningDisc :=
  have := contractibleSpace_spanningDisc
  isPi1Injective_of_simplyConnectedSpace

/-- The boundary circle of the spanning disc, the meridian `u ↦ (u, 1)`, as a loop in the
spanning disc. -/
noncomputable def meridianInDisc : C(Circle, spanningDisc) where
  toFun u := ⟨(Circle.toClosedBall u, 1), rfl⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The boundary circle of the spanning disc is path connected. -/
theorem isPathConnected_spanningDisc_inter_boundary :
    IsPathConnected {p : spanningDisc | (p : Metric.closedBall (0 : ℂ) 1 × Circle) ∈ boundary} := by
  have h : {p : spanningDisc | (p : Metric.closedBall (0 : ℂ) 1 × Circle) ∈ boundary} =
      Set.range meridianInDisc := by
    ext p
    constructor
    · intro hp
      refine ⟨Circle.ofNormOne (p.1.1 : ℂ) hp, Subtype.ext (Prod.ext ?_ (Eq.symm p.2))⟩
      exact Circle.toClosedBall_ofNormOne p.1.1 hp
    · rintro ⟨u, rfl⟩
      exact Circle.norm_coe u
  rw [h]
  exact isPathConnected_range meridianInDisc.continuous

/-- The spanning disc of the solid torus is boundary-incompressible: every arc of the disc with
end points on the boundary circle is homotopic, with fixed end points, to an arc of the boundary
circle. -/
theorem isBoundaryIncompressibleRel_spanningDisc :
    IsBoundaryIncompressibleRel boundary spanningDisc := by
  intro x y α hx hy _
  have := contractibleSpace_spanningDisc
  have hj : JoinedIn {p : spanningDisc | (p : Metric.closedBall (0 : ℂ) 1 × Circle) ∈ boundary}
      x y := isPathConnected_spanningDisc_inter_boundary.joinedIn x hx y hy
  exact ⟨hj.somePath, hj.somePath_mem, SimplyConnectedSpace.paths_homotopic _ _⟩

/-- The meridian `u ↦ (u, 1)` as a loop in the boundary torus. -/
noncomputable def meridian : C(Circle, boundary) where
  toFun u := ⟨(Circle.toClosedBall u, 1), Circle.norm_coe u⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The projection `(z, w) ↦ z` of the boundary torus onto the circle. -/
noncomputable def boundaryAngle : C(boundary, Circle) where
  toFun p := Circle.ofNormOne (p.1.1 : ℂ) p.2
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

theorem boundaryAngle_meridian (u : Circle) : boundaryAngle (meridian u) = u := rfl

/-- The meridian is not null-homotopic in the boundary torus. -/
theorem not_nullhomotopic_meridian : ¬ meridian.Nullhomotopic :=
  Circle.not_nullhomotopic_of_comp_eq_id meridian boundaryAngle boundaryAngle_meridian

/-- The meridian is an embedding of the circle into the boundary torus. -/
theorem isEmbedding_meridian : IsEmbedding meridian :=
  (meridian.continuous.isClosedEmbedding fun u v h => by
    have := congrArg boundaryAngle h
    rwa [boundaryAngle_meridian, boundaryAngle_meridian] at this).isEmbedding

theorem range_meridian :
    Set.range meridian = (Subtype.val : boundary → _) ⁻¹' spanningDisc := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro hp
    refine ⟨boundaryAngle p, Subtype.ext (Prod.ext ?_ (Eq.symm hp))⟩
    exact Circle.toClosedBall_ofNormOne p.1.1 p.2

/-- The spanning disc of the solid torus is not boundary-parallel: a product region pushing it
into the boundary torus would contract the meridian inside the boundary torus. -/
theorem not_isBoundaryParallelRel_spanningDisc : ¬ IsBoundaryParallelRel boundary spanningDisc := by
  rintro ⟨h, hh, h0, h1, hB⟩
  have hc : Continuous h := hh.continuous
  -- the disc `z ↦ h ((z, 1), 1)` lies in the boundary torus
  let s : C(Metric.closedBall (0 : ℂ) 1, spanningDisc) :=
    ⟨fun z => ⟨(z, 1), rfl⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let G : C(Metric.closedBall (0 : ℂ) 1, boundary) :=
    ⟨fun z => ⟨h (s z, 1), h1 (s z)⟩,
      Continuous.subtype_mk (hc.comp (by fun_prop)) _⟩
  have hs : ∀ u : Circle, ((s (Circle.toClosedBall u) : spanningDisc) :
      Metric.closedBall (0 : ℂ) 1 × Circle) ∈ boundary := fun u => Circle.norm_coe u
  -- the sides of the product region give a homotopy inside the boundary torus
  let F : ContinuousMap.Homotopy meridian (G.comp Circle.toClosedBall) :=
    { toFun := fun p => ⟨h (s (Circle.toClosedBall p.2), p.1), hB _ (hs p.2) p.1⟩
      continuous_toFun := Continuous.subtype_mk (hc.comp (by fun_prop)) _
      map_zero_left := fun u => Subtype.ext (h0 (s (Circle.toClosedBall u)))
      map_one_left := fun u => rfl }
  obtain ⟨c, hG⟩ := Circle.nullhomotopic_of_extends_closedBall G
  exact not_nullhomotopic_meridian ⟨c, (ContinuousMap.Homotopic.trans ⟨F⟩ hG)⟩

/-- The boundary of the spanning disc, as a surface of its own, is its boundary circle. -/
theorem boundary_spanningDisc :
    TopManifold.boundary 2 spanningDisc =
      {p : spanningDisc | ‖((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1} := by
  rw [← TopManifold.preimage_boundary spanningDiscHomeomorph,
    TopManifold.boundary_complexClosedBall]
  rfl

/-- The spanning disc of the solid torus is not isotopic into the boundary: an isotopy into the
boundary torus that keeps the boundary circle in the boundary torus would contract the meridian
inside the boundary torus. -/
theorem not_isIsotopicIntoBoundary_spanningDisc : ¬ IsIsotopicIntoBoundary spanningDisc := by
  intro h
  let s : C(Metric.closedBall (0 : ℂ) 1, spanningDisc) :=
    ⟨fun z => ⟨(z, 1), rfl⟩, Continuous.subtype_mk (by fun_prop) _⟩
  refine not_nullhomotopic_meridian
    (h.nullhomotopic (B := boundary) TopManifold.boundary_solidTorus s (fun u => ?_) meridian
      fun u => rfl)
  rw [boundary_spanningDisc]
  exact Circle.norm_coe u

/-- The spanning disc is a properly embedded disc of the solid torus. -/
theorem isProperDiscRel_spanningDisc : IsProperDiscRel boundary spanningDisc := by
  exact ⟨discMap, isEmbedding_discMap, range_discMap, discMap_preimage_boundary⟩

/-- The spanning disc is an essential disc of the solid torus: its boundary, the meridian, is
not contractible in the boundary torus. -/
theorem isEssentialDiscRel_spanningDisc : IsEssentialDiscRel boundary spanningDisc := by
  refine ⟨isProperDiscRel_spanningDisc, ?_⟩
  rintro ⟨γ, hγ, hγr, hγn⟩
  exact not_nullhomotopic_meridian
    (Circle.nullhomotopic_of_range_eq hγ isEmbedding_meridian (by rw [hγr, range_meridian]) hγn)

/-- The spanning disc is a properly embedded disc of the solid torus, whose boundary as a
topological 3-manifold is the boundary torus. -/
theorem isProperDisc_spanningDisc : IsProperDisc spanningDisc :=
  (isProperDisc_iff_of_boundary_eq TopManifold.boundary_solidTorus).2 isProperDiscRel_spanningDisc

/-- The spanning disc is an essential disc of the solid torus. -/
theorem isEssentialDisc_spanningDisc : IsEssentialDisc spanningDisc :=
  isEssentialDisc_of_rel_of_boundary_eq TopManifold.boundary_solidTorus
    isEssentialDiscRel_spanningDisc

/-- The boundary torus of the solid torus is compressible: the spanning disc compresses it. -/
theorem not_isLoopContractible_boundary : ¬ IsLoopContractible boundary :=
  not_isLoopContractible_of_isEssentialDiscRel isEssentialDiscRel_spanningDisc

/-- The boundary torus of the solid torus fails the loop condition: the boundary circle of the
spanning disc bounds no disc in it. -/
theorem not_isLoopIncompressible_boundary : ¬ IsLoopIncompressible boundary := fun h =>
  not_isLoopContractible_boundary h.isLoopContractible

/-- The torus of radius `1 / 2` in the solid torus is boundary-parallel: the region between it
and the boundary torus is the product `(p, t) ↦ ((1 + t) z, w)`. -/
theorem isBoundaryParallelRel_torus_half :
    IsBoundaryParallelRel boundary
      {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2} := by
  have hnorm : ∀ (p : {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2}) (t : I),
      ‖((1 + (t : ℝ) : ℝ) : ℂ) * (p.1.1 : ℂ)‖ = (1 + (t : ℝ)) / 2 := by
    intro p t
    have hp : ‖(p.1.1 : ℂ)‖ = 1 / 2 := p.2
    rw [norm_mul, hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]
    ring
  let h : {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2} × I →
      Metric.closedBall (0 : ℂ) 1 × Circle := fun q =>
    (⟨((1 + (q.2 : ℝ) : ℝ) : ℂ) * (q.1.1.1 : ℂ), by
      rw [mem_closedBall_zero_iff, hnorm]
      linarith [q.2.2.2]⟩, q.1.1.2)
  have hcont : Continuous h := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    fun_prop
  have hinj : Function.Injective h := by
    rintro ⟨p, t⟩ ⟨p', t'⟩ hq
    have h1 : ((1 + (t : ℝ) : ℝ) : ℂ) * (p.1.1 : ℂ) = ((1 + (t' : ℝ) : ℝ) : ℂ) * (p'.1.1 : ℂ) :=
      congrArg (fun x : Metric.closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) hq
    have h2' : (h (p, t)).2 = (h (p', t')).2 := by rw [hq]
    have h2 : p.1.2 = p'.1.2 := h2'
    have ht : (t : ℝ) = t' := by
      have := congrArg norm h1
      rw [hnorm, hnorm] at this
      linarith
    have ht' : t = t' := Subtype.ext ht
    have hne : ((1 + (t' : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have : (1 : ℝ) + t' ≠ 0 := by linarith [t'.2.1]
      exact_mod_cast this
    rw [ht] at h1
    have h3 : (p.1.1 : ℂ) = p'.1.1 := mul_left_cancel₀ hne h1
    exact Prod.ext (Subtype.ext (Prod.ext (Subtype.ext h3) h2)) ht'
  have hcl : IsClosed {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2} :=
    isClosed_eq (by fun_prop) continuous_const
  have : CompactSpace {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2} :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  refine ⟨h, (hcont.isClosedEmbedding hinj).isEmbedding, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  · refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 + ((0 : I) : ℝ) : ℝ) : ℂ) * (p.1.1 : ℂ) = p.1.1
    simp
  · change ‖((1 + ((1 : I) : ℝ) : ℝ) : ℂ) * (p.1.1 : ℂ)‖ = 1
    rw [hnorm]
    norm_num
  · have h1 : ‖(p.1.1 : ℂ)‖ = 1 := hp
    have h2 : ‖(p.1.1 : ℂ)‖ = 1 / 2 := p.2
    rw [h1] at h2
    norm_num at h2

end SolidTorus

end Manifold3
